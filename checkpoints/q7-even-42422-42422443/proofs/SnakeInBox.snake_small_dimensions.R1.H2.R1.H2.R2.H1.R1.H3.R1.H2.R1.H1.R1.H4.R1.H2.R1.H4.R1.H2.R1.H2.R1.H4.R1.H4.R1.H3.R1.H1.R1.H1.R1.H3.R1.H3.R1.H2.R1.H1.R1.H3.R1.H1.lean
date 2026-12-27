import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s26791 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144021519279570988) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 900822192135553076) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 738665111048454152) (lf 1728707) (lf 1728707)) (node (lf 9298226494919463764140) (lf 129753110380576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113260302033030) (lf 98966247473176) (lf 113260302033030) (lf 113260302033030)) (node (lf 130304812884133) (lf 135798813491208) (lf 130304812884133) (lf 130304812884133)) (node (lf 16376365269) (lf 9445453618654073847820) (lf 16376365269) (lf 16376365269)) (node (lf 2023639) (lf 8707908141265799938108) (lf 2023639) (lf 2023639))) (node (node (lf 4093878299) (lf 13423345728) (lf 4093878299) (lf 4093878299)) (node (lf 1564851) (lf 16577151002) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 7305649321597894688782) (lf 1843297) (lf 1843297)) (lf 70927023841401)) (node (node (lf 432380750814478360) (lf 8855247889082935050268) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 139101174472891) (lf 120958292295760) (lf 139101174472891) (lf 139101174472891)) (node (lf 66527500755045) (lf 8707655920994969059354) (lf 66527500755045) (lf 66527500755045)) (lf 3539301))) (node (node (node (lf 11074084997) (lf 1035935129162006586) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289445) (lf 8855446067257749012544) (lf 128104984289445) (lf 128104984289445)) (node (lf 127556839325832) (lf 9445624753240890982408) (lf 127556839325832) (lf 127556839325832)) (node (lf 141303419314353) (lf 9445624768634053771300) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3489890328) (lf 14228357148) (lf 3489890328) (lf 3489890328)) (node (lf 62125695688749) (lf 891811141905858572) (lf 62125695688749) (lf 62125695688749)) (node (lf 8053850136) (lf 103363488743436) (lf 8053850136) (lf 8053850136)) (node (lf 17114816747) (lf 9445777909713082318918) (lf 17114816747) (lf 17114816747))) (node (node (lf 103914654638235) (lf 15302557796) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120705081) (lf 1112518861070893088) (lf 8120705081) (lf 8120705081)) (node (lf 6510223393) (lf 8191201123528620867598) (lf 6510223393) (lf 6510223393)) (lf 70926621089889)) (node (node (lf 1008911880453062808) (lf 8855473069064303984668) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298010295745849426076) (lf 14898937907) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132506789404841) (lf 8560280126788628873242) (lf 132506789404841) (lf 132506789404841)) (lf 3359103))) (node (node (node (lf 1610686470) (lf 138551888470140) (lf 1610686470) (lf 1610686470)) (node (lf 128654538801314) (lf 1026943873765376096) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925339) (lf 129751499767816) (lf 1925339) (lf 1925339)) (node (lf 2056419) (lf 140748495257636) (lf 2056419) (lf 2056419))) (node (node (lf 270361) (lf 131951999451166) (lf 270361) (lf 270361)) (node (lf 864788446912544936) (lf 806234502782550030) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68176164135002) (lf 120955675049996) (lf 68176164135002) (lf 68176164135002)) (node (lf 141304224768237) (lf 15838576720) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 52229017165839) (lf 138555109113976) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124558541550665754) (lf 11006271524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007331) (lf 8191345238716696985614) (lf 15504007331) (lf 15504007331)) (lf 141303956119745)) (node (node (lf 450388552992489509) (lf 1035937876733116456) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 12819226783) (lf 17181892736) (lf 12819226783) (lf 12819226783)) (node (lf 9150666052578913616040) (lf 8707601881097975398432) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 15033983072))) (node (node (node (lf 1155085) (lf 1080989267981631588) (lf 1155085) (lf 1155085)) (node (lf 12685025453) (lf 9372026976508780085344) (lf 12685025453) (lf 12685025453)) (node (lf 62128917192783) (lf 8117261023746805940236) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712114389) (lf 8707854091473201627184) (lf 16712114389) (lf 16712114389))) (node (node (lf 3320675158540593283082) (lf 136350985551916) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 4094074917) (lf 16577052686) (lf 4094074917) (lf 4094074917)) (node (lf 69825498701911) (lf 8117261024846317568014) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345000124) (lf 140752387571806) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218043535) (lf 1026937273474383896) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860077) (lf 1153019922709741616) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062977070778040484) (lf 8117288053041151606810) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3375413)) (node (node (lf 8412490009117514285188) (lf 8265006130714777223212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691323553) (lf 639585919246123016) (lf 106115691323553) (lf 106115691323553)) (node (lf 558507933760831588) (lf 9445624766435030515744) (lf 558507933760831588) (lf 558507933760831588)) (lf 1144021518205829148)))) (node (node (node (node (lf 1106053) (lf 1116999921649516590) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 1135017069340753972) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 56080328089606) (lf 9445471630853560107016) (lf 56080328089606) (lf 56080328089606)) (node (lf 62129722695761) (lf 7305703376888051138596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 14228324376) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 9127223304) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 8707601870102859120652) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956185273) (lf 990900775847329862) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569883) (lf 138551351017536) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564823) (lf 806241101060374560) (lf 1564823) (lf 1564823)) (node (lf 53332690051105) (lf 8707601871202370748430) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808625)) (node (node (lf 106113677910169) (lf 8855301932278463594524) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138605) (lf 129754385449040) (lf 106115557138605) (lf 106115557138605)) (node (lf 66527500754985) (lf 8560136011600552755226) (lf 66527500754985) (lf 66527500754985)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 1144021520219095098) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222793) (lf 9150666030031676768320) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 9127460872) (lf 876635) (lf 876635)) (node (lf 140753663492272) (lf 1062939679261327396) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 10268893331) (lf 136349911810076) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605737) (lf 990890333708189708) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087579) (lf 8707754992490189996044) (lf 6376087579) (lf 6376087579)) (node (lf 9372081034554964132026) (lf 999920069864292432) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121508719730843) (lf 123159664394326) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526453) (lf 846766893926080548) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212065) (lf 891790796914212878) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002305)) (node (node (lf 1351843) (lf 9298275991627431346204) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 1062977062656868403) (lf 4362592287) (lf 4362592287)) (node (lf 136905372803301) (lf 8560289133987883630618) (lf 136905372803301) (lf 136905372803301)) (lf 13087473688))) (node (node (node (lf 110511187370117) (lf 136353670520952) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 1080990367828803686) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 7305550241306580729868) (lf 15906480269) (lf 15906480269)) (node (lf 1859763) (lf 8117459201921619902512) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349897) (lf 94569274638376) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880040) (lf 1112492471583473678) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68176164134940) (lf 122055186694156) (lf 68176164134940) (lf 68176164134940)) (node (lf 139105067049149) (lf 8707863122861712195676) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521357615255) (lf 6641530511643681980440) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 1153057305299779620) (lf 12819325083) (lf 12819325083)) (node (lf 59930430971941) (lf 9445723835731228196878) (lf 59930430971941) (lf 59930430971941)) (lf 9482770506747171569856)) (node (node (lf 99517413499043) (lf 1008922876038610984) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356162593) (lf 7305541231908302716936) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906726115) (lf 792721500716531744) (lf 15906726115) (lf 15906726115)) (lf 16644595832))) (node (node (node (lf 94568470126724) (lf 1080990367493259366) (lf 94568470126724) (lf 94568470126724)) (node (lf 11611185293) (lf 9298276037806919712880) (lf 11611185293) (lf 11611185293)) (node (lf 61579094270030) (lf 84671790792716) (lf 61579094270030) (lf 61579094270030)) (node (lf 16980549813) (lf 122057602613296) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073901723) (lf 131953073193006) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 738675004706947098) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 3542202753600629358622) (lf 9445426598155821203470) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 2089087) (lf 140753327095916) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 954855490448588828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 12617932860) (lf 68723839311925) (lf 68723839311925)) (node (lf 13208400238713586335782) (lf 6936714446720102334490) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3359031)) (node (node (lf 3154452519) (lf 1117002670294368300) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 6936669400828223897608) (lf 141300197728433) (lf 141300197728433)) (node (lf 558507933760782380) (lf 1062937480238071840) (lf 558507933760782380) (lf 558507933760782380)) (lf 878307491728326696)))) (node (node (node (node (lf 1204359) (lf 116561320247348) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678565896) (lf 8265006138411358617658) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486430125394151096454) (lf 96766150443016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722499121) (lf 8707655926492527198244) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161240211) (lf 86871887822876) (lf 14161240211) (lf 14161240211)) (node (lf 11879702671) (lf 806222408020246540) (lf 11879702671) (lf 11879702671)) (node (lf 1108007568553853078) (lf 8117360102938608271372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 8191345269503022563398) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537319477261) (lf 15034024032) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023575) (lf 1112497970349654048) (lf 2023575) (lf 2023575)) (node (lf 70925010329681) (lf 792711605111881742) (lf 70925010329681) (lf 70925010329681)) (lf 70927023743041)) (node (node (lf 123705863938201) (lf 1117002669220626460) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472877) (lf 2023504) (lf 139101174472877) (lf 139101174472877)) (node (lf 66528037642281) (lf 9445624763136495632410) (lf 66528037642281) (lf 66528037642281)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 1080971125838446656) (lf 11208302727) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 9372062987713613070400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679555) (lf 120955406614536) (lf 1679555) (lf 1679555)) (node (lf 2056437) (lf 8707854084876131860516) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 95668115193886) (lf 10671546515) (lf 10671546515)) (node (lf 4132358929828213522472) (lf 9395658764) (lf 4132358929828213522472) (lf 4132358929828213522472)) (node (lf 14832853147) (lf 999876089399083020) (lf 14832853147) (lf 14832853147)) (node (lf 70926889361469) (lf 1153042459476590672) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730829) (lf 136354475212896) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526441) (lf 90165322604580) (lf 12953526441) (lf 12953526441)) (node (lf 123709958095008) (lf 8707754993589701623822) (lf 123709958095008) (lf 123709958095008)) (lf 141304358904001)) (node (node (lf 1351717) (lf 6641602572536254922782) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 15570108467) (lf 8523341871) (lf 8523341871)) (node (lf 136904835899561) (lf 127553684439066) (lf 136904835899561) (lf 136904835899561)) (lf 13087637548))) (node (node (node (lf 900803497552822404) (lf 1144031966183538774) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538393350157) (lf 1080987070099226720) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465167) (lf 8559928838321111941132) (lf 5436465167) (lf 5436465167)) (node (lf 8389599349) (lf 9445624775231123537968) (lf 8389599349) (lf 8389599349))) (node (node (lf 101165338640520) (lf 95669054717996) (lf 101165338640520) (lf 101165338640520)) (node (lf 483379) (lf 990869989521514510) (lf 483379) (lf 483379)) (node (lf 139103053717661) (lf 129751768203276) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653501) (lf 127558113624156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521357582479) (lf 7084360455804573614104) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 135801497845808) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307766132963) (lf 127552879132686) (lf 130307766132963) (lf 130307766132963)) (lf 3547567)) (node (node (lf 125905692598437) (lf 7084360466799689891884) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862469153) (lf 8559919828922833928200) (lf 70922862469153) (lf 70922862469153)) (node (lf 2056427) (lf 96767761055776) (lf 2056427) (lf 2056427)) (lf 116561320017944))) (node (node (node (lf 918828892453707908) (lf 1117024662070427760) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218125) (lf 135802302988339) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 6936696424625011425292) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040562678857908) (lf 140749300564016) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983818403986) (lf 123157382692916) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1098981675319574692) (lf 98416626106394) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 140202833862815) (lf 720654011073822734) (lf 140202833862815) (lf 140202833862815)) (lf 141304358985919)) (node (node (lf 35736342749213) (lf 6641602571436743295004) (lf 35736342749213) (lf 35736342749213)) (node (lf 33538661785629) (lf 1112516664597741638) (lf 33538661785629) (lf 33538661785629)) (node (lf 127008828350631) (lf 8707601877799440515098) (lf 127008828350631) (lf 127008828350631)) (lf 3375425)) (node (node (lf 11745435815) (lf 8855446056262632734764) (lf 11745435815) (lf 11745435815)) (node (lf 141300197630113) (lf 8707556831907562078216) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057823917) (lf 8707854082677108604960) (lf 132507057823917) (lf 132507057823917)) (lf 1135014319756378152)))) (node (node (node (node (lf 1597587) (lf 1116999922052169780) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 9298167921729048674362) (lf 128104984289447) (lf 128104984289447)) (node (lf 15570903238) (lf 103363220307976) (lf 15570903238) (lf 15570903238)) (node (lf 70926083956785) (lf 8707709969688055742500) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 28589181566994) (lf 98966515908636) (lf 28589181566994) (lf 28589181566994)) (node (lf 12819226767) (lf 806234502648332300) (lf 12819226767) (lf 12819226767)) (node (lf 8120885273) (lf 96766418878476) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 8707863110767084290118) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361933) (lf 16913072252) (lf 6241361933) (lf 6241361933)) (node (lf 3825639465) (lf 990879885126164512) (lf 3825639465) (lf 3825639465)) (node (lf 6510321697) (lf 8707655914397899292686) (lf 6510321697) (lf 6510321697)) (lf 70926889590849)) (node (node (lf 1008894837821505688) (lf 1135023664799907868) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7084401006900703232156) (lf 1112516666074136668) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108608659657) (lf 1062934181703188506) (lf 128108608659657) (lf 128108608659657)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 117661167542358) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034123400) (lf 139652205445246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794255) (lf 9445732839631948070920) (lf 1794255) (lf 1794255)) (node (lf 2056439) (lf 127554355527716) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 14228373534) (lf 14429642887) (lf 14429642887)) (node (lf 132504104607919) (lf 693632411363393550) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569883) (lf 1152998479011381260) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658288700) (lf 1153043558988234832) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224588) (lf 136354743648356) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622825) (lf 990890335318802468) (lf 16711622825) (lf 16711622825)) (node (lf 6913040483) (lf 1044913185855504398) (lf 6913040483) (lf 6913040483)) (lf 141304224686305)) (node (node (lf 55528894308389) (lf 954857690277183528) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 15838576691) (lf 17114341567) (lf 17114341567)) (node (lf 132506789159081) (lf 738678305187987488) (lf 132506789159081) (lf 132506789159081)) (lf 13087801408))) (node (node (node (lf 900812294652502148) (lf 1117015865977405536) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59927477723173) (lf 1135032464651026532) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972615) (lf 5903651734897633214476) (lf 14966972615) (lf 14966972615)) (node (lf 8389566517) (lf 1062946276331094064) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673631771) (lf 13423181868) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532083) (lf 1062947927880466446) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811278492) (lf 6051225688587089690638) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664395965) (lf 140752253354076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122608365609119) (lf 963880281621315608) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504365) (lf 999897535378866224) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705812644005) (lf 140747018862606) (lf 134705812644005) (lf 134705812644005)) (lf 3408169)) (node (node (lf 125906229502117) (lf 8855247897879028072492) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268019740704) (lf 5682236760618164142088) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930661) (lf 8707709967489032486944) (lf 68727060930661) (lf 68727060930661)) (lf 1008913529384468508))) (node (node (node (lf 351306060709052422) (lf 1144050657881211000) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 103915728511117) (lf 806229004821676040) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765695186) (lf 8191075021639542636556) (lf 14765695186) (lf 14765695186)) (node (lf 974935) (lf 8707854098070271393852) (lf 974935) (lf 974935))) (node (node (lf 18143888236557) (lf 123157785346106) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564857) (lf 1112511164086730778) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161194654) (lf 8707583856803861233678) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881521099733975230)) (node (node (lf 53330676293657) (lf 6862999529118679597084) (lf 53330676293657) (lf 53330676293657)) (node (lf 2361457992901419434012) (lf 16577511494) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 1108013067185733798) (lf 792718202181648410) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3547567)) (node (node (lf 11745419399) (lf 9150666019036560490540) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 8191075019440519381000) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9298240007368016167116) (lf 122056528871456) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 1026927928967725100))))) (node (node (node (node (node (lf 286727) (lf 878307492130979886) (lf 286727) (lf 286727)) (node (lf 57727649128485) (lf 8264979113515059462196) (lf 57727649128485) (lf 57727649128485)) (node (lf 1859779) (lf 8191093033839028895752) (lf 1859779) (lf 1859779)) (node (lf 9298240007367613317292) (lf 9445795903220870905888) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113261375774854) (lf 102264782405656) (lf 113261375774854) (lf 113261375774854)) (node (lf 130303739076749) (lf 990890333439754248) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 6936714439023520940044) (lf 1761367) (lf 1761367)) (node (lf 8658034793) (lf 127555966140476) (lf 8658034793) (lf 8658034793))) (node (node (lf 6241361947) (lf 123158187999296) (lf 6241361947) (lf 6241361947)) (node (lf 1466535) (lf 738678303241830432) (lf 1466535) (lf 1466535)) (node (lf 6510338141) (lf 738668409583337486) (lf 6510338141) (lf 6510338141)) (lf 70927023841393)) (node (node (lf 88521357631641) (lf 7084387479601361141788) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399665325) (lf 135804450734160) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273498665) (lf 96767358402586) (lf 57731273498665) (lf 57731273498665)) (lf 3408231))) (node (node (node (lf 11074117765) (lf 1080971125435793466) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 9150593972437638709312) (lf 101716168319113) (lf 101716168319113)) (node (lf 15570903176) (lf 990866690986868744) (lf 15570903176) (lf 15570903176)) (node (lf 140753663525096) (lf 990882084149657636) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 1112497969007476748) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794139) (lf 891789697402585100) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 129755660517446) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506840682651) (lf 16107864176) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825541145) (lf 10737836064) (lf 3825541145) (lf 3825541145)) (node (lf 8657838113) (lf 8560136005003482988558) (lf 8657838113) (lf 8657838113)) (lf 70926621089857)) (node (node (lf 2617548835) (lf 9150620974244193681436) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808193998979228) (lf 14899634270) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835915977) (lf 8707854079378573721626) (lf 136904835915977) (lf 136904835915977)) (lf 3383707))) (node (node (node (lf 2684428294) (lf 139651400097918) (lf 2684428294) (lf 2684428294)) (node (lf 128655344124076) (lf 1117015866312949856) (lf 128655344124076) (lf 128655344124076)) (node (lf 1053962173398220994) (lf 9445795890026731372552) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2056403) (lf 8707709976285125509168) (lf 2056403) (lf 2056403))) (node (node (lf 204809) (lf 136350046027806) (lf 204809) (lf 204809)) (node (lf 8855301943827497320616) (lf 792711603165724686) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52782799994908) (lf 9445723834631716569100) (lf 52782799994908) (lf 52782799994908)) (node (lf 141304224768221) (lf 1153051255569743952) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 34636696870927) (lf 139654620758136) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819341499) (lf 12013830180) (lf 12819341499) (lf 12819341499)) (node (lf 8634112179769926238370) (lf 8560280120191559106574) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141303419248833)) (node (node (lf 95119098552483) (lf 1080973873006903336) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 5682227753418909384712) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 90170691190816) (lf 1925227) (lf 1925227)) (lf 15302418532))) (node (node (node (lf 1879154698) (lf 1117018065000661092) (lf 1879154698) (lf 1879154698)) (node (lf 11879686285) (lf 9298276029010826690656) (lf 11879686285) (lf 11879686285)) (node (lf 61579094270030) (lf 8191048000041778364428) (lf 61579094270030) (lf 61579094270030)) (node (lf 16712114357) (lf 120958090969136) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421711769747) (lf 138550008840236) (lf 87421711769747) (lf 87421711769747)) (node (lf 93091568025198314593337380) (lf 1153057303823384590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690001951) (lf 8559982882616152113166) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513899808129212) (lf 129757942218856) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122608365592719) (lf 6641539521041959993372) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860061) (lf 990895278289027123) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099005867797004452) (lf 8560009910810986151962) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391797)) (node (node (lf 8412526037914533249156) (lf 116561655726124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744801) (lf 8190993954647226564616) (lf 141300197744801) (lf 141300197744801)) (node (lf 504463088763568172) (lf 990879885126402080) (lf 504463088763568172) (lf 504463088763568172)) (lf 1080971123556745246)))) (node (node (node (node (lf 1204357) (lf 1135014320159031342) (lf 1204357) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 1008922876843917364) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 127008023060679) (lf 792708306576998408) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722695729) (lf 792723699739787300) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 221203) (lf 123155503644696) (lf 221203) (lf 221203)) (node (lf 1360121175547961382) (lf 16577003528) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1108007568553951430) (lf 90169349013516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 1044943972181082182) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214830093) (lf 139650862661696) (lf 2214830093) (lf 2214830093)) (node (lf 2023615) (lf 846764694902824992) (lf 2023615) (lf 2023615)) (node (lf 6510338129) (lf 90169483231246) (lf 6510338129) (lf 6510338129)) (lf 70927023808609)) (node (node (lf 123705863954585) (lf 116561655595036) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557138589) (lf 135805524607056) (lf 106115557138589) (lf 106115557138589)) (node (lf 66528037642341) (lf 8707709964190497603610) (lf 66528037642341) (lf 66528037642341)) (lf 3375481))) (node (node (node (lf 4764852231) (lf 109964250579008) (lf 4764852231) (lf 4764852231)) (node (lf 128105521225897) (lf 9298239982621621616704) (lf 128105521225897) (lf 128105521225897)) (node (lf 876555) (lf 8191345235418162102280) (lf 876555) (lf 876555)) (node (lf 1007733) (lf 11006509092) (lf 1007733) (lf 1007733))) (node (node (lf 10671562903) (lf 138548935098396) (lf 10671562903) (lf 10671562903)) (node (lf 62125695672361) (lf 999897532962947084) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967087323) (lf 108861046964236) (lf 14967087323) (lf 14967087323)) (node (lf 2072701) (lf 1044956066809086032) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 125358687682646) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622761) (lf 846775147242684452) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490593) (lf 8117459183229922230286) (lf 141302345490593) (lf 141302345490593)) (lf 141304358969569)) (node (node (lf 15235063971) (lf 9372062967922403770396) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 1062977067421630568) (lf 8523358271) (lf 8523358271)) (node (lf 132506789388489) (lf 8707863086577828479002) (lf 132506789388489) (lf 132506789388489)) (lf 13087506460))) (node (node (node (lf 110512261111941) (lf 138552693776508) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538393350181) (lf 1117019164847833190) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 639588118269378572) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 8191246178216592326704) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635278472) (lf 95668786282536) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080969475564863656) (lf 78070694699022) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103322218709) (lf 9445732841830971326476) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719085) (lf 122060555403356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357615247) (lf 7084252369413516525592) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 846773490995847216) (lf 16845856923) (lf 16845856923)) (node (lf 7047258149) (lf 8560289127390813863950) (lf 7047258149) (lf 7047258149)) (lf 9482770506746634698944)) (node (node (lf 125906229436579) (lf 1117009267095699496) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221944865) (lf 630578719991365640) (lf 35738221944865) (lf 35738221944865)) (node (lf 16846266603) (lf 8191147090228696973344) (lf 16846266603) (lf 16846266603)) (lf 16913031292))) (node (node (node (lf 112160656171140) (lf 1117019164512288870) (lf 112160656171140) (lf 112160656171140)) (node (lf 15906218149) (lf 9372063014101892137072) (lf 15906218149) (lf 15906218149)) (node (lf 61579094270030) (lf 9445426597056309575692) (lf 61579094270030) (lf 61579094270030)) (node (lf 16443547861) (lf 8707908134668730171440) (lf 16443547861) (lf 16443547861))) (node (node (lf 837756402579759250) (lf 102266661453876) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857885867424759972) (lf 806241100657721370) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862875) (lf 6051252710184853962766) (lf 140202833862875) (lf 140202833862875)) (lf 14093889002893577470014)) (node (node (lf 8191210140627843104910) (lf 8486258964412544385052) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221912093) (lf 108857020432435) (lf 35738221912093) (lf 35738221912093)) (node (lf 13208400238163494748198) (lf 7305649328194964455450) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359035)) (node (node (lf 6912548903) (lf 1135017068803883052) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 7305604282303086018568) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104396091627) (lf 10738073632) (lf 139104396091627) (lf 139104396091627)) (lf 1008913530189774888)))) (node (node (node (node (lf 1335431) (lf 1008913530995081268) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 1135017069743407162) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 8117414143935113560072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084153425) (lf 96768029491236) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 945853788618670227) (lf 92369446043676) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 97318524477583) (lf 806229005090111500) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 8191147079233580695564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 8707854103567829532742) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129505521677) (lf 15436677222) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653869361316282518) (lf 87966299349024) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332689952801) (lf 8117360104038119899150) (lf 53332689952801) (lf 53332689952801)) (lf 70927023611969)) (node (node (lf 123708011454621) (lf 1135017067730141212) (lf 123708011454621) (lf 123708011454621)) (node (lf 103915996946589) (lf 140749501890640) (lf 103915996946589) (lf 103915996946589)) (node (lf 504460889471877160) (lf 990876586591518746) (lf 504460889471877160) (lf 504460889471877160)) (lf 3473785))) (node (node (node (lf 13355786375) (lf 1116999922857476160) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 123159531028576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794253) (lf 9445723832432693313544) (lf 1794253) (lf 1794253)) (node (lf 2007267) (lf 120957285662756) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 98966650126366) (lf 14429642899) (lf 14429642899)) (node (lf 504438345926279208) (lf 12013633548) (lf 504438345926279208) (lf 504438345926279208)) (node (lf 14967070931) (lf 1044912086343876620) (lf 14967070931) (lf 14967070931)) (node (lf 68727329235005) (lf 1044957166320730192) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 846764701413228684) (lf 138553498501216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526425) (lf 98417297195044) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564941984) (lf 108861181181966) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358772929)) (node (node (lf 24741763391523) (lf 8855211861385427648542) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953575611) (lf 16577790056) (lf 12953575611) (lf 12953575611)) (node (lf 128108474212521) (lf 129752707727386) (lf 128108474212521) (lf 128108474212521)) (lf 13087653934))) (node (node (node (lf 900812293645844612) (lf 1026943873429831776) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477755949) (lf 1117015867118256224) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 8707502790911056789516) (lf 6375989319) (lf 6375989319)) (node (lf 8121131109) (lf 990888681219424304) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635278472) (lf 98967589650476) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417827) (lf 990890333842407438) (lf 417827) (lf 417827)) (node (lf 9298167940976811344076) (lf 9445795892225754628108) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224522429) (lf 9445777921807710224476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606352326807) (lf 7084387477402337886232) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026797) (lf 990888681219186736) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307497681061) (lf 9445777878926756741134) (lf 130307497681061) (lf 130307497681061)) (lf 3383707)) (node (node (lf 125906229469349) (lf 900818893063749676) (lf 125906229469349) (lf 125906229469349)) (node (lf 96716463925156082222497824) (lf 8707493781512778776584) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1941613) (lf 7305757417884556427296) (lf 1941613) (lf 1941613)) (lf 1080971123154092056))) (node (node (node (lf 1171471) (lf 1135039060579942512) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 16576544819) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 7305631306099873546252) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 108864268189756) (lf 991351) (lf 991351))) (node (node (lf 981886983952621714) (lf 138550545711156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466983) (lf 135800021450778) (lf 466983) (lf 466983)) (node (lf 140202699579599) (lf 8117288046444081840142) (lf 140202699579599) (lf 140202699579599)) (lf 141304358756543)) (node (node (lf 35736342749209) (lf 6862963500321660567580) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810925) (lf 1062958375723958342) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108013067185963206) (lf 90170288537626) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3408193)) (node (node (lf 15503532199) (lf 9150593961442522431532) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 84671522357256) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091565) (lf 120957017227296) (lf 139104396091565) (lf 139104396091565)) (lf 1144021519011135528)))) (node (node (node (node (lf 1597603) (lf 1135014320561684532) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 116561655889984) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490503816) (lf 891787498379329544) (lf 13490503816) (lf 13490503816)) (node (lf 141303419347177) (lf 891802891542118436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1879244818) (lf 102265050841116) (lf 1879244818) (lf 1879244818)) (node (lf 855780697969049742) (lf 806241099718197260) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120967193) (lf 8117414146134136815628) (lf 8120967193) (lf 8120967193)) (node (lf 17114833147) (lf 122059079008326) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241624093) (lf 17047289982) (lf 6241624093) (lf 6241624093)) (node (lf 8120639541) (lf 990890335050367008) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313297) (lf 96766553096206) (lf 70925010313297) (lf 70925010313297)) (lf 70926889525345)) (node (node (lf 8265006124671624773784) (lf 9150593952646429409308) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401697964) (lf 14764703795) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608659625) (lf 10335420442) (lf 128108608659625) (lf 128108608659625)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 123158725681248) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 1008923977697722454) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925327) (lf 8707908112678497615880) (lf 1925327) (lf 1925327)) (node (lf 2023651) (lf 9445777891021384646692) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 720654009127665678) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846119067) (lf 8191345237617185357836) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672121417788) (lf 1062977062656868432) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 1112510065246175268) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 1062927584633421838) (lf 15504023779) (lf 15504023779)) (lf 141304224555201)) (node (node (lf 55528894341157) (lf 954865386858692648) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 15839158380) (lf 12819325103) (lf 12819325103)) (node (lf 136904835670185) (lf 8117306070738196004896) (lf 136904835670185) (lf 136904835670185)) (lf 1638595))) (node (node (node (lf 106507) (lf 1135030264486920288) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 8412724221582542372950) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 6051225687487578062860) (lf 13893165199) (lf 13893165199)) (node (lf 7852564533) (lf 11811815472) (lf 7852564533) (lf 7852564533))) (node (node (lf 2139957435934103977994) (lf 14228488236) (lf 2139957435934103977994) (lf 2139957435934103977994)) (node (lf 1466531) (lf 1112518859862933518) (lf 1466531) (lf 1466531)) (node (lf 9298154428528259072156) (lf 6936669404126758780942) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104127525053) (lf 127558247841886) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87421577519247) (lf 1008916277895102488) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 11811577904) (lf 33539064504349) (lf 33539064504349)) (node (lf 134706081079461) (lf 6051252716781923729434) (lf 134706081079461) (lf 134706081079461)) (lf 3457321)) (node (node (lf 125906229436549) (lf 7084387488397454164012) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228420168508112928) (lf 5903597689503081414664) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 62129722662957) (lf 103364830920736) (lf 62129722662957) (lf 62129722662957)) (lf 1080971123422527516))) (node (node (node (lf 351306061715726346) (lf 1144052856904466556) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 130304812916909) (lf 806234502379896840) (lf 130304812916909) (lf 130304812916909)) (node (lf 134155184283858) (lf 8560009903114404757516) (lf 134155184283858) (lf 134155184283858)) (node (lf 2040055) (lf 120958896275516) (lf 2040055) (lf 2040055))) (node (node (lf 33537319477275) (lf 125356808634426) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515687) (lf 1112518860668239898) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161129118) (lf 87970459942926) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153061708849987774)) (node (node (lf 288248520107065368) (lf 7084360458003596869660) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 106115557187765) (lf 1153030368271532102) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108012517094375590) (lf 8117360110635189665818) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795)) (node (node (lf 15503581351) (lf 9372026947921477763116) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 8707583853505326350344) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9298240007368016167084) (lf 8707908125872637149216) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1035935128222482476))))) (node (node (node (node (node (lf 286739) (lf 1035935128356700206) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 8265006135112823734324) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 8707601867903835865096) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 140748226822176) (lf 1974385) (lf 1974385))) (node (node (lf 113261375897743) (lf 105563317338136) (lf 113261375897743) (lf 113261375897743)) (node (lf 130304812884109) (lf 1062947927477813256) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376054855) (lf 738667310071709708) (lf 6376054855) (lf 6376054855)) (node (lf 113643749955258445950943288) (lf 129754989428796) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537051025421) (lf 131954281152576) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466519) (lf 1112479278651703328) (lf 1466519) (lf 1466519)) (node (lf 53332690051153) (lf 8191093037137563779086) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841377)) (node (node (lf 106113677910173) (lf 900822190524940316) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021045) (lf 127555362160720) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642343) (lf 9445525683944693301274) (lf 66528037642343) (lf 66528037642343)) (lf 3424615))) (node (node (node (lf 1105927) (lf 1116999922454822970) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 9298167925027583557696) (lf 128105521160357) (lf 128105521160357)) (node (lf 745551) (lf 1044909887320621064) (lf 745551) (lf 745551)) (node (lf 132506990739632) (lf 999889283538616356) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 2080579607) (lf 125354795368476) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 98415686582284) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376104027) (lf 8117459182130410602508) (lf 6376104027) (lf 6376104027)) (node (lf 17114816699) (lf 9445795924111591833670) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914386186381) (lf 16644735096) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639529) (lf 12013797408) (lf 8120639529) (lf 8120639529)) (node (lf 70925010214945) (lf 8707709957593427836942) (lf 70925010214945) (lf 70925010214945)) (lf 70926084087873)) (node (node (lf 6644080675) (lf 9150666010240467468316) (lf 6644080675) (lf 6644080675)) (node (lf 4362592315) (lf 16577708126) (lf 4362592315) (lf 4362592315)) (node (lf 136904835915945) (lf 120956614574106) (lf 136904835915945) (lf 136904835915945)) (lf 3408255))) (node (node (node (lf 2684551177) (lf 123159530987616) (lf 2684551177) (lf 2684551177)) (node (lf 128655344107682) (lf 1080989268317175908) (lf 128655344107682) (lf 128655344107682)) (node (lf 15906611405) (lf 140746616209416) (lf 15906611405) (lf 15906611405)) (node (lf 2056371) (lf 103365904662576) (lf 2056371) (lf 2056371))) (node (node (lf 2214797321) (lf 138549069316126) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026328744) (lf 846754799298174990) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 558499136593936412) (lf 8560289126291302236172) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 139105067180253) (lf 17180917840) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882915343) (lf 139654889193596) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 16577232932) (lf 12685107355) (lf 12685107355)) (node (lf 1876069) (lf 8707854072781503954958) (lf 1876069) (lf 1876069)) (lf 9482770506747171700960)) (node (node (lf 99517145063587) (lf 1117002670025932840) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 5903588682303826657288) (lf 17114325151) (lf 17114325151)) (node (lf 7315742819) (lf 9445471644047699640352) (lf 7315742819) (lf 7315742819)) (lf 15436636262))) (node (node (node (lf 2952896522) (lf 1135032463510175844) (lf 2952896522) (lf 2952896522)) (node (lf 15906250925) (lf 9372063005305799114848) (lf 15906250925) (lf 15906250925)) (node (lf 6443114574) (lf 8559982881516640485388) (lf 6443114574) (lf 6443114574)) (node (lf 16980549861) (lf 8560289146082511536176) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008792731) (lf 139649520484396) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 720660606197432346) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701855) (lf 8707556835206096961550) (lf 69825498701855) (lf 69825498701855)) (node (lf 9335178535360133824700) (lf 9445795942803289505896) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7010483411371519295630) (lf 7084261378811794538524) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 1112518862949941308) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820260004) (lf 8707583863400931000346) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473717)) (node (node (lf 8412526040113556504708) (lf 1026930677746794540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 8707502788712033533960) (lf 106115557171377) (lf 106115557171377)) (node (lf 558507933760831532) (lf 999887084515360800) (lf 558507933760831532) (lf 558507933760831532)) (lf 1116999920575774750)))) (node (node (node (node (lf 1335429) (lf 878304193998700596) (lf 1335429) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 1026937275353432116) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8486466157489772093634) (lf 8560081958509419560968) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 70926084186193) (lf 8117360116132747804708) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 1153019920025387016) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951382) (lf 7305703363693911605260) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812360888) (lf 13288210502) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4093911069) (lf 1736904) (lf 4093911069) (lf 4093911069)) (node (lf 1368215) (lf 846775146974248992) (lf 1368215) (lf 1368215)) (node (lf 8657838175) (lf 9445471634152094990350) (lf 8657838175) (lf 8657838175)) (lf 70927023808577)) (node (node (lf 123708011454623) (lf 963880281889751068) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472885) (lf 655411) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129454227497) (lf 103364428267546) (lf 62129454227497) (lf 62129454227497)) (lf 3408249))) (node (node (node (lf 9597689991) (lf 116561320345664) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289417) (lf 9372026958916594040896) (lf 128104984289417) (lf 128104984289417)) (node (lf 58280156708874) (lf 8560280116893024223240) (lf 58280156708874) (lf 58280156708874)) (node (lf 1007715) (lf 1153011673150914596) (lf 1007715) (lf 1007715))) (node (node (lf 10268893319) (lf 92369580261406) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446957) (lf 1062947927746248716) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853203) (lf 9445624755439914237964) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492573) (lf 1062970465587003472) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 139652339056726) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622745) (lf 891811143516471332) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474209) (lf 8191246159524894654478) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969537)) (node (node (lf 1368227) (lf 9372080982320913285148) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 1062977063395098728) (lf 4228341791) (lf 4228341791)) (node (lf 132506789388457) (lf 122056126218266) (lf 132506789388457) (lf 132506789388457)) (lf 13087522846))) (node (node (node (lf 110512261243017) (lf 1080981571400237142) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055082509) (lf 1117024662405972080) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8117206980551277395980) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 8707755012281399296048) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87971199107208) (lf 105564391079976) (lf 87971199107208) (lf 87971199107208)) (node (lf 1466419) (lf 98415820800014) (lf 1466419) (lf 1466419)) (node (lf 123709890928797) (lf 127552744914956) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719069) (lf 9445732885811436437596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014166282395) (lf 954848893110288408) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 846775148047990832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 122055320911886) (lf 7315693605) (lf 7315693605)) (lf 9482770504547611443392)) (node (node (lf 99517413531813) (lf 8855446054063609479208) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862567473) (lf 8117197971152999383048) (lf 70922862567473) (lf 70922862567473)) (node (lf 1941739) (lf 8560081971703559094304) (lf 1941739) (lf 1941739)) (lf 17047249022))) (node (node (node (lf 112161729912964) (lf 1135033563021803622) (lf 112161729912964) (lf 112161729912964)) (node (lf 12684992653) (lf 9372081028500401651824) (lf 12684992653) (lf 12684992653)) (node (lf 7516979281) (lf 6051252709085342334988) (lf 7516979281) (lf 7516979281)) (node (lf 16443547829) (lf 127555160834096) (lf 16443547829) (lf 16443547829))) (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098981675520925874) (lf 846761396367941658) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202833862871) (lf 6493974567954688507918) (lf 140202833862871) (lf 140202833862871)) (lf 14093889002893308837950)) (node (node (lf 8191210140627843072142) (lf 8855193845887406506012) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311917) (lf 990900781685899334) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608643271) (lf 738675006653104154) (lf 128108608643271) (lf 128108608643271)) (lf 3506491)) (node (node (lf 6912598055) (lf 1080980470345105452) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 693629114774667272) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127639781) (lf 1153009474127659040) (lf 139104127639781) (lf 139104127639781)) (lf 1080971124227833896)))) (node (node (node (node (lf 1597575) (lf 1026927929504596020) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 1026937275756085306) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 8560136001704948105224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084153393) (lf 7305757420083579682852) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1946361875) (lf 94568469331996) (lf 1946361875) (lf 1946361875)) (node (lf 105015240155279) (lf 1112473779751305228) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120967255) (lf 8560081960708442816524) (lf 8120967255) (lf 8120967255)) (node (lf 2056315) (lf 120959567364166) (lf 2056315) (lf 2056315))) (node (node (lf 51131384602653) (lf 16107765872) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515577) (lf 98417028759584) (lf 1515577) (lf 1515577)) (node (lf 6510321745) (lf 8191147080333092323342) (lf 6510321745) (lf 6510321745)) (lf 70926889590897)) (node (node (lf 123708011454617) (lf 1008922875233304604) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971885) (lf 140754065293392) (lf 139100905971885) (lf 139100905971885)) (node (lf 540493534982864936) (lf 999883785980477466) (lf 540493534982864936) (lf 540493534982864936)) (lf 3539321))) (node (node (node (lf 10134610055) (lf 1135014321366990912) (lf 10134610055) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 131955624050800) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925325) (lf 8707863076682223829000) (lf 1925325) (lf 1925325)) (node (lf 2007251) (lf 8707863092075386617892) (lf 2007251) (lf 2007251))) (node (node (lf 10671546503) (lf 102265185058846) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 16577036300) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846151899) (lf 1062926485121794060) (lf 16846151899) (lf 16846151899)) (node (lf 68726792364093) (lf 1062971565098647632) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990895282853224602) (lf 139653010145376) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16711688377) (lf 135800692539428) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 9445624756539425865742) (lf 140752589668512) (lf 140752589668512)) (lf 141304224751841)) (node (node (lf 29140078370853) (lf 1117009266424610846) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 1153049059969204328) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803273) (lf 9445795899922336022554) (lf 136905372803273) (lf 136905372803273)) (lf 13087703092))) (node (node (node (lf 7379454317793297612932) (lf 1035951072684589152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 1135030265627770976) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 78074720927756) (lf 5302181903) (lf 5302181903)) (node (lf 8121131061) (lf 999895880608383024) (lf 8121131061) (lf 8121131061))) (node (node (lf 101165808427144) (lf 102266124582956) (lf 101165808427144) (lf 101165808427144)) (node (lf 417811) (lf 1112510063769780238) (lf 417811) (lf 417811)) (node (lf 8265136760400524181660) (lf 140746884644876) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527069) (lf 129757136912476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282383) (lf 9298023787849274884120) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026781) (lf 990890336124108848) (lf 35738222026781) (lf 35738222026781)) (node (lf 134706081112293) (lf 129751902421006) (lf 134706081112293) (lf 134706081112293)) (lf 3490079)) (node (node (lf 125905424130181) (lf 8264952087519248678956) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 76974940848136) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68727060930667) (lf 8117414157129253093408) (lf 68727060930667) (lf 68727060930667)) (lf 1116999920173121560))) (node (node (node (lf 207182076540174342) (lf 1144046259834699888) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 97318390243469) (lf 2023475) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 720652911562194956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040503) (lf 12617121852) (lf 1040503) (lf 1040503))) (node (node (lf 1286173) (lf 105565599039546) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 990876586591281178) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161194702) (lf 8191075022739054264334) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153061709118619870)) (node (node (lf 53330676293663) (lf 7084324429206577840156) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810909) (lf 13288128563) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108013067185963174) (lf 6936768489915630878746) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3440961)) (node (node (lf 11745419427) (lf 9298167914032467279916) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 6936696422425988169736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127590605) (lf 8560289137286418513952) (lf 139104127590605) (lf 139104127590605)) (lf 878300894926897196)))) (node (node (node (node (lf 873787397950718084) (lf 1144021519816441908) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 1026937276158738496) (lf 101716705222821) (lf 101716705222821)) (node (lf 127556839325832) (lf 8707754990291166740488) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057856689) (lf 8707755005684329529380) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3489857554) (lf 105563585773596) (lf 3489857554) (lf 3489857554)) (node (lf 1450033) (lf 1112485874379390988) (lf 1450033) (lf 1450033)) (node (lf 6443155480) (lf 8560136003903971360780) (lf 6443155480) (lf 6443155480)) (node (lf 16980599019) (lf 9445732873716808532038) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 14363033686) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543145) (lf 999887084515123232) (lf 4362543145) (lf 4362543145)) (node (lf 53332555735073) (lf 7305757407988951777294) (lf 53332555735073) (lf 53332555735073)) (lf 70926889525313)) (node (node (lf 1008911880453079196) (lf 9298167905236374257692) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401697948) (lf 14765416540) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136905372803303) (lf 1153006175592775706) (lf 136905372803303) (lf 136905372803303)) (lf 3473789))) (node (node (node (lf 1122313) (lf 131954818703472) (lf 1122313) (lf 1122313)) (node (lf 12550791341) (lf 1026938376207237206) (lf 12550791341) (lf 12550791341)) (node (lf 1794243) (lf 127552476479496) (lf 1794243) (lf 1794243)) (node (lf 2023635) (lf 129753378816036) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 806232303759261710) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810525) (lf 8560280119092047478796) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 15570108496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18144022454287) (lf 138554572243056) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 1062947929356861476) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 9530114062) (lf 15772459235) (lf 15772459235)) (lf 141303956250849)) (node (node (lf 450384154677518370) (lf 116561655693352) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 12819325087) (lf 16577822828) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063144) (lf 8191093047033168429088) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 1736899))) (node (node (node (lf 122891) (lf 1144037463741677664) (lf 122891) (lf 122891)) (node (lf 59927477723149) (lf 9150666047623862812768) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972559) (lf 6936669403027247153164) (lf 14966972559) (lf 14966972559)) (node (lf 16980582645) (lf 8191345257408394657840) (lf 16980582645) (lf 16980582645))) (node (node (lf 3320549056651515281418) (lf 125355869110316) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 1466515) (lf 9529876494) (lf 1466515) (lf 1466515)) (node (lf 9298167940976408625308) (lf 7305604285601620901902) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345131228) (lf 9445777922907221852254) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014032031887) (lf 1117002668952191000) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 12013928496) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008067021611234) (lf 6936696432321592819738) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3522857)) (node (node (lf 6641602578041397330052) (lf 8855274919476792344620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 6493893499862860808200) (lf 106115691421873) (lf 106115691421873)) (node (lf 68727060930605) (lf 8707755003485306273824) (lf 68727060930605) (lf 68727060930605)) (lf 1116999920441557020))) (node (node (node (lf 2877899257575230226438) (lf 85772107743256) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 130304007577741) (lf 806241099449761800) (lf 130304007577741) (lf 130304007577741)) (node (lf 16376307922) (lf 8707583855704349605900) (lf 16376307922) (lf 16376307922)) (node (lf 2089207) (lf 8560289152679581302844) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521691) (lf 136351925076026) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515671) (lf 10335182874) (lf 1515671) (lf 1515671)) (node (lf 9371954918370892693662) (lf 6493992582353198022670) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1148555360443547838)) (node (node (lf 432363708182921240) (lf 900818891990007836) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 106115557187757) (lf 1153057307581481030) (lf 106115557187757) (lf 106115557187757)) (node (lf 1908841) (lf 8191147086930162090010) (lf 1908841) (lf 1908841)) (lf 3391845)) (node (node (lf 8486285992611741450374) (lf 9372062976718496792620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602263833815416992) (lf 87970057289736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8855504637150434525356) (lf 127554087092256) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1080971124496269356))))) (node (node (node (node (node (lf 18692905713670) (lf 1080971124630487086) (lf 18692905713670) (lf 18692905713670)) (node (lf 57727649128457) (lf 116561655791668) (lf 57727649128457) (lf 57727649128457)) (node (lf 47284235067398) (lf 90169080578056) (lf 47284235067398) (lf 47284235067398)) (node (lf 70926084186217) (lf 6936768495413189017636) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 927837191354310790) (lf 13423018008) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8707709976289488437388) (lf 1112518859460280328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609976631495) (lf 8117306059743079727116) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956283625) (lf 140750105870396) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237069837) (lf 136352327729216) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564839) (lf 792721498770374688) (lf 1564839) (lf 1564839)) (node (lf 70925010329693) (lf 8560027918612425900046) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841345)) (node (node (lf 123705863954589) (lf 954868684588318748) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100906021021) (lf 135805256138832) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454243881) (lf 8117414153830718210074) (lf 62129454243881) (lf 62129454243881)) (lf 3539303))) (node (node (node (lf 1006706695) (lf 1135014320964337722) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 9371954901322555981888) (lf 128104447385737) (lf 128104447385737)) (node (lf 876623) (lf 1062924286098538504) (lf 876623) (lf 876623)) (node (lf 140753663525040) (lf 1044925280483409956) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5838725143) (lf 131951865233436) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446959) (lf 135799081926668) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869851) (lf 8560181039900245147660) (lf 6241869851) (lf 6241869851)) (node (lf 16846119099) (lf 140750776959046) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 16913170556) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120639513) (lf 806241101328810020) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490653) (lf 103363622961166) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002361)) (node (node (lf 11208532131) (lf 9298239962830412316700) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 1153057309192093790) (lf 4362592303) (lf 4362592303)) (node (lf 128108608430249) (lf 9445723842328297963546) (lf 128108608430249) (lf 128108608430249)) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 131955624009840) (lf 110511187370119) (lf 110511187370119)) (node (lf 128655344124066) (lf 1117018065336205412) (lf 128655344124066) (lf 128655344124066)) (node (lf 14832738445) (lf 6493893502061884063756) (lf 14832738445) (lf 14832738445)) (node (lf 1859795) (lf 891809488611885104) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 139648580960286) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564880044) (lf 846775145766289422) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68175962783772) (lf 8707863078881247084556) (lf 68175962783772) (lf 68175962783772)) (node (lf 139105067180221) (lf 8560289170271767347292) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86441664369572614550798358) (lf 6346382606463792283672) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16845873339) (lf 1153019921904435236) (lf 16845873339) (lf 16845873339)) (node (lf 7315726437) (lf 120955809267726) (lf 7315726437) (lf 7315726437)) (lf 9482770506747171700928)) (node (node (lf 125905424130211) (lf 963886879764824104) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 6936606350433440595976) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 7305703374689027883040) (lf 8255283307) (lf 8255283307)) (lf 16107724912))) (node (node (node (lf 24191134965770) (lf 1144039662764933220) (lf 24191134965770) (lf 24191134965770)) (node (lf 12684992677) (lf 9372081019704308629600) (lf 12684992677) (lf 12684992677)) (node (lf 7516856398) (lf 8707556834106585333772) (lf 7516856398) (lf 7516856398)) (node (lf 16980549845) (lf 8707863098672456384560) (lf 16980549845) (lf 16980549845))) (node (node (lf 102814874558611) (lf 105564793733166) (lf 102814874558611) (lf 102814874558611)) (node (lf 134702859460773) (lf 806232304564568090) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825364418591) (lf 84671925010446) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872510601273245884) (lf 140753058660456) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191075032088930599054) (lf 8412426952121298173980) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977629) (lf 12616958003) (lf 35738221977629) (lf 35738221977629)) (node (lf 1099008067021611172) (lf 87971265249306) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3522869)) (node (node (lf 8412526040113757855876) (lf 1035937877001551916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557105825) (lf 78074452492296) (lf 106115557105825) (lf 106115557105825)) (node (lf 558506284292014124) (lf 1044923081460154400) (lf 558506284292014124) (lf 558506284292014124)) (lf 1144021518340046878)))) (node (node (node (node (lf 1597573) (lf 878307492533633076) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 9298167918430513791028) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7896134315035445444742) (lf 8707655911099364409352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 70926084186161) (lf 8191147092427720228900) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161207443) (lf 138548666662936) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 1153057303420731400) (lf 12819243183) (lf 12819243183)) (node (lf 1108003719927611542) (lf 792710505600253964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284664) (lf 1153030364848586822) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241394717) (lf 14362935382) (lf 6241394717) (lf 6241394717)) (node (lf 2023591) (lf 1112492472791433248) (lf 2023591) (lf 2023591)) (node (lf 6510338081) (lf 7305703364793423233038) (lf 6510338081) (lf 6510338081)) (lf 70927023743073)) (node (node (lf 106113677893785) (lf 1008916278163537948) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557073053) (lf 1466448) (lf 106115557073053) (lf 106115557073053)) (node (lf 66527500738601) (lf 108861986488346) (lf 66527500738601) (lf 66527500738601)) (lf 3424633))) (node (node (node (lf 10134560903) (lf 1035935129564659776) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 9298276011418640646208) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695949) (lf 8707854069482969071624) (lf 1695949) (lf 1695949)) (node (lf 2023669) (lf 8191345250811324891172) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 94568603549726) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446953) (lf 1112518859728715788) (lf 62126769446953) (lf 62126769446953)) (node (lf 16846135515) (lf 990868890010124300) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492541) (lf 14764703824) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719763613) (lf 131956428636256) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622837) (lf 1112497970618089508) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668572) (lf 8560181040999756775438) (lf 140752589668572) (lf 140752589668572)) (lf 141304358904033)) (node (node (lf 1859747) (lf 954855490582806558) (lf 1859747) (lf 1859747)) (node (lf 4228243487) (lf 1112518865902731368) (lf 4228243487) (lf 4228243487)) (node (lf 136904835899593) (lf 9445732849527552720922) (lf 136904835899593) (lf 136904835899593)) (lf 13087604776))) (node (node (node (lf 756688309476966532) (lf 1117010368419266646) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416805) (lf 1026938377012543574) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 8190993956846249820172) (lf 6376005711) (lf 6376005711)) (node (lf 2007157) (lf 108863462883376) (lf 2007157) (lf 2007157))) (node (node (lf 101165808427158) (lf 131952670539816) (lf 101165808427158) (lf 101165808427158)) (node (lf 434227) (lf 135799216144398) (lf 434227) (lf 434227)) (node (lf 139103322218653) (lf 9445777877827245113356) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 8707908158857985982556) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606352326811) (lf 954857689203441688) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 96762392371248) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 8707908115977032499214) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 9482761497348356702400)) (node (node (lf 95119098552453) (lf 6862999537914772619308) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862567457) (lf 8190984947447971807240) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925347) (lf 8707655924293503942688) (lf 1925347) (lf 1925347)) (lf 878307490654584856))) (node (node (node (lf 112161730035853) (lf 1144040762276560998) (lf 112161730035853) (lf 112161730035853)) (node (lf 15906349229) (lf 135800021213210) (lf 15906349229) (lf 15906349229)) (node (lf 14430150867) (lf 6493974566855176880140) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 129754184122416) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983952629915) (lf 13423247412) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1098979476296319140) (lf 84667764465690) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862863) (lf 6936696425724523053070) (lf 140202833862863) (lf 140202833862863)) (lf 141304358985951)) (node (node (lf 1318945) (lf 9150341751067296202780) (lf 1318945) (lf 1318945)) (node (lf 68723839311901) (lf 1044943973187911750) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108608413863) (lf 8560027925209495666714) (lf 128108608413863) (lf 128108608413863)) (lf 3522875)) (node (node (lf 11342766243) (lf 1135023665873649708) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695649) (lf 8191047997842755108872) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091621) (lf 8560280130087163756576) (lf 139104396091621) (lf 139104396091621)) (lf 1116999921246863400)))) (node (node (node (node (lf 1335443) (lf 1080971125033140276) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 1117009268303659066) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 8707709954294892953608) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454063665) (lf 8117414159328276348964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3557007385) (lf 95667980976156) (lf 3557007385) (lf 3557007385)) (node (lf 11745419407) (lf 806232303625043980) (lf 11745419407) (lf 11745419407)) (node (lf 6510272537) (lf 8707655913298387664908) (lf 6510272537) (lf 6510272537)) (node (lf 8523849851) (lf 9445723866517553774662) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093878285) (lf 16644636792) (lf 4093878285) (lf 4093878285)) (node (lf 4362543157) (lf 135800424103968) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 8560081961807954444302) (lf 8657838173) (lf 8657838173)) (lf 70926889590881)) (node (node (lf 864779649745649816) (lf 1080980469271363612) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905906333) (lf 999920075568562268) (lf 139100905906333) (lf 139100905906333)) (node (lf 132506789404901) (lf 1044919782925271066) (lf 132506789404901) (lf 132506789404901)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 14228717763) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 136353670561912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695939) (lf 122054918258696) (lf 1695939) (lf 1695939)) (node (lf 2007219) (lf 122056797306916) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 105563719991326) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849705) (lf 1153057303689166860) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967070875) (lf 9395896332) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419772) (lf 14898937936) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282651873420) (lf 131956697071716) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416524441) (lf 990882084149420068) (lf 12416524441) (lf 12416524441)) (node (lf 140752589652128) (lf 990869989521752078) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751809)) (node (node (lf 55528357437477) (lf 6641602578033813061672) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 1153057309863182440) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803241) (lf 6936714450018637217824) (lf 136905372803241) (lf 136905372803241)) (lf 13087752250))) (node (node (node (lf 900812294652502150) (lf 1080987068958376032) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538124849165) (lf 1080989269122482276) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989263) (lf 9445372553860781031436) (lf 6375989263) (lf 6375989263)) (node (lf 8389566565) (lf 1044931877553176624) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 1482931) (lf 999877188910473230) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344028) (lf 5903651735997144842254) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664527037) (lf 9445795936206219739228) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606352326799) (lf 116561655562264) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311931) (lf 1112510066051481648) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132901) (lf 9445795893325266255886) (lf 130307766132901) (lf 130307766132901)) (lf 3375401)) (node (node (lf 99517413499013) (lf 8412526040109193527340) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241696) (lf 9445363544462503018504) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722712109) (lf 8560136014899087638560) (lf 62129722712109) (lf 62129722712109)) (lf 116561320050716))) (node (node (node (lf 351297264616030214) (lf 1135043458626453624) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 130304007577765) (lf 806221308240166920) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283858) (lf 8117288045344570212364) (lf 134155184283858) (lf 134155184283858)) (node (lf 974951) (lf 8560280145480326545468) (lf 974951) (lf 974951))) (node (node (lf 2214830107) (lf 14228602938) (lf 2214830107) (lf 2214830107)) (node (lf 1515699) (lf 990890334647713818) (lf 1515699) (lf 1515699)) (node (lf 8265145767599913156766) (lf 8560009904213916385294) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153061709118619838)) (node (node (lf 53330676293661) (lf 954857689471877148) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570745373) (lf 13289021510) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076843046387410583718) (lf 7305703371390492999706) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522881)) (node (node (lf 15503515811) (lf 9371954890327439704108) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 720650712538939400) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104127590573) (lf 8707863089876363362336) (lf 139104127590573) (lf 139104127590573)) (lf 878307491996762156)))) (node (node (node (node (lf 9463472261) (lf 878307492936286266) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 1135023667215827008) (lf 97318121808009) (lf 97318121808009)) (node (lf 127556839325832) (lf 108860778528776) (lf 127556839325832) (lf 127556839325832)) (node (lf 141303419347121) (lf 108862657576996) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3489890322) (lf 13423050780) (lf 3489890322) (lf 3489890322)) (node (lf 26941189365801) (lf 846775145632071692) (lf 26941189365801) (lf 26941189365801)) (node (lf 8053768216) (lf 8707709956493916209164) (lf 8053768216) (lf 8053768216)) (node (lf 16980598971) (lf 127556637229126) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223397517) (lf 15034122336) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543129) (lf 1062947929088426016) (lf 4362543129) (lf 4362543129)) (node (lf 8657838161) (lf 8117414147233648443406) (lf 8657838161) (lf 8657838161)) (lf 70926889394241)) (node (node (lf 1008911880453079192) (lf 9371954881531346681884) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401632412) (lf 1153042459476590643) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132506789404873) (lf 8191345245313766752282) (lf 132506789404873) (lf 132506789404873)) (lf 3539325))) (node (node (node (lf 21991843241990) (lf 136352865214584) (lf 21991843241990) (lf 21991843241990)) (node (lf 102266259734690) (lf 1117010368754810966) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925315) (lf 9445777875628221857800) (lf 1925315) (lf 1925315)) (node (lf 2023603) (lf 9445795905419894161444) (lf 2023603) (lf 2023603))) (node (node (lf 2214797321) (lf 125354929586206) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607913) (lf 1112477078420455438) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725987057693) (lf 8707854071681992327180) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 1153049056546455632) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52229017165851) (lf 139654083887216) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751533025091634) (lf 1112518861339328548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15369789603) (lf 1152999578523009038) (lf 15369789603) (lf 15369789603)) (lf 141303956250817)) (node (node (lf 450388552992464930) (lf 1026930677478359080) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 17114325179) (lf 17180917811) (lf 17114325179) (lf 17114325179)) (node (lf 9150634525732254580904) (lf 8560027928508030550048) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 14362894422))) (node (node (node (lf 221195) (lf 1035953271707844708) (lf 221195) (lf 221195)) (node (lf 11879686309) (lf 9298240000213807661152) (lf 11879686309) (lf 11879686309)) (node (lf 122059683840142) (lf 693631313797922828) (lf 122059683840142) (lf 122059683840142)) (node (lf 16712114405) (lf 8560280138883256778800) (lf 16712114405) (lf 16712114405))) (node (node (lf 3320675157441081655306) (lf 131952938975276) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 1482805) (lf 12013649934) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 693632413309550606) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 129757271130206) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606218076303) (lf 1008922874964869144) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064438813) (lf 16577331248) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074085041039229092) (lf 720660608143589402) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522863)) (node (node (lf 8412526040113757855906) (lf 900825490133614636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 6936615357632695353352) (lf 106115691421857) (lf 106115691421857)) (node (lf 68726792429613) (lf 108862389141536) (lf 68726792429613) (lf 68726792429613)) (lf 1135014318951071772))) (node (node (node (lf 95668115988614) (lf 86871619387416) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915460010125) (lf 846775145363636232) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283858) (lf 87970325725196) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023655) (lf 122058407919676) (lf 2023655) (lf 2023655))) (node (node (lf 1946378253) (lf 138550948364346) (lf 1946378253) (lf 1946378253)) (node (lf 2023609) (lf 12013748250) (lf 2023609) (lf 2023609)) (node (lf 9371950412022486253726) (lf 6936714440123032567822) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2105473)) (node (node (lf 432380750814494748) (lf 954862087518453788) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 106115557187741) (lf 120952453726259) (lf 106115557187741) (lf 106115557187741)) (node (lf 62129454243941) (lf 8560081968405024210970) (lf 62129454243941) (lf 62129454243941)) (lf 3457381)) (node (node (lf 1384489) (lf 7084387492795500675124) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 6936714436824497684488) (lf 1630403) (lf 1630403)) (node (lf 9298240007368015970476) (lf 9445777888822361391136) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1135014320024813612))))))
set_option maxRecDepth 524288 in
private def p26791 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0424644918d02124231fc63f1f351b9e13586e68a8316c42a0504b8522052c042843b0dc5412601b845b1e25411e02d80ff00cd411612f86e2a087009c80b504184be078281fc1dd0cda3d42809c4af202540f6341893a9f3b00847ce503b8a7e007281cc0c90452013a81bc42f0872135281ac293062540ce12f8291035208fc371843b0ba20d340424f8588ba12ac2948f84a0631214203502f888e408a816c3ed064508260f48208a057096c03250298d3e0912191c02f0645409e2239025825a408e131806ea043147c231501f80b6018a191c0310625082602180410646082280ec447025a406e00f806aa033048c2b350178186010280ac51108d10166116805780ae002402c41e78d6a13120efc1e7001a077a0adc15b0625404e256864c9fe7000c01f4fd98a1e3f627ebcff31fad08be11783129feb404c0888ff4a02731d40828d5ea0230b8404f500f86620fca6aec6870e9d31c66ae8c7118ba03f464d4d5d9aba03e40898d869abb37540838d5ca01b10042214efd805240026cfc2d91df9318e6cf8cbb0212318a6cfc105023a367a37cc6a30df1402e1288064a0130a641895005876e40140b6434d85b20ef41a64c5998b2044407d811518c13166804811d02123162804cc77020a3582803c2d90699401617e83f2891f1a0424750038d561792800c0c500813ffe1348791835209123c2c7910f091dee129877a9ffb045c08d8cae9ff711bc3264ff9840e3c627fbc01303c11dee35a85e48eab1dec3aa4ff581f6317a7f9c4531d6d3fc623c89229fdf14642614f7981563de27f6c33307e60c240684feb86120fca7f4c0c3040e01127f3c0c1013525464a8835d12a53f9606180449fc706a40f14fe18b9e19327efc02d01053dbe2558f6e9fbb00b400f80529ebf1a047af4fdb8116026a7ecc3cb02fd3f5e7468fd5889e3a6a7e9c14f1f4d3f4604580989f9f12dc0774fcd8042032411180589f6f008c7db4fcb880619327e4c2690dc53f1e0d481dc9f87047c7e1806a9f8b0ccc1f945078a0e13127e1c43301d93f0600580f09f7f11041234fbd80463ec60d48fb09f7712dc0794fb98026020a7dbc26900e13ed67d2800901013ece290846c9f6309a40ee4faf895613ea7d6c51b08d91b7e33386de9f5700b40404fa98a3e11b27d3c4b701d93e96223812d00d53e8e12985e49f4310cc21784f58d0219f427a4f9f886a0a5c0d682409f3b06a400e4f9b860619242ba4f99825e06827cbc34501dd3e561338f93835207827c8c25500c93e3e13982c09f1b0f8c1f783129f1710c47c4c2dd05b600727c3c51519753e160ab84f69f0711947c0c42509853b367c08f830a1614547664f839f023ac42818eb89f03143428f85171d513dfe0058f7d889201c2791c4451e453dee02d810b00c53de60298051066e033a7bbc15102aa0c4a27ec51d08d913e627e843909f13dd6059848c8ed319f41df87688df319f437c4f738d2e19d438186ea9ee30b5c19682ec9edf14a426c4f6d87720fd2240c67b09011a4e33d83350b6a1a4a7b5c67b0d253c5e33d8f169ed30cec78b4f678b6e3d923d1c3b90e620fea1a0c2d101b20d023d0c2d106811dc63b887a30f413d9633d83390d193d8e254814501b93d8618483fa890316ec2404f5f88de123a3bbc7770ef21e7a3b5c7a30ed53d762d0857783e615da7adc5510c993d1e33d83391e8d3c2e33d85b10d191d5e30c860f1d810bd633d8f468413082417a8f0b0ead1d9e08d8c608ea31d443b34f598cfa1a6c37a4f5785ae0e34194866905d91d6e3c4875a8be717cc2b0478f8f221e3a7aac6650dc10bc616b82f09ea71d6c3c487929ea30b5c19482ec82d71d8c3c6416782ce0c240b54f4f820631627a6c6690dc13d2e3a887769e9319ec331832f0d191d8e3cd87628ed31a9437c47538ea61da417a4f478cba1a327a2c64506253d0e33682ee9e831dc41e94f3f8cfa0f0c37d4f3385b219f4352864c85d70b5c17542ef85ae0bba535c699067f0b4419f49c98d361bda373c5cd0dc706a4120463388de11f22b3c4b101d90ba616b82e88ac31b9c31886e28a8319ec32f8f3287fb19ec4e441f78cfe07dc2a0857481ab15843198566819b035417e80cc87f30ff417c83f894d3289c530872314c928a65148a690e0e29aa79ec66b0ab93cee1418449004601b211cc33104723ce618383f49e6f0cd4349441187fe104279ac67b09030ce4349447988f218d4240457984ea01b211dc1f30af108d611a82fb04753cce19c869093970cec34949c986761a424e3c9cb139212544e34f3183f614ec2ba4f2f8cbe1a2a796c24d00c93cae040808300a6014405b83c1066e3bfa794c5470bc53c9e19483f69e4b08140214f238b9a110a790c2710bf93c7e259864c9e3b0f04189406580b6019278dc2011e3300a40214f178cba1a3a03cc05d00f13c56101854b03793c4e14880829e23004c006822d00a53c3e19b82329e1b0bd43b08f0b8f461da2784c2890c0a0b12783c21f00a53c1601580789e07089c0294f01818e0c4a77fc67f03e60c4a77ec3bf0d4a0d3277dc1c703aa007277cc333031e033a77bc67d1deb07ec2bd428b83da0a2a779c1f30ae9258624d849512c13bc62bf85390a9d25864b08a4f1ddf02bc2464219845608641894eed80721052775c5390ad1070e0e181cf0039) (q (ReplayFast.packedGroup 6 0x27c1ae84c6a3331ad42635081894e42028cbc271075f17341224209804e413403b804300820ebc052829f041146562858464a32710d42198345232303c48c7c017048946360148406a31714542325189820e407a8c3c05100a602ac7cd5185868a03c288cc4492231460e0f58583041946060ee81e10b523d22301c6310d1d17ee2fd84350c0545fe0fd857483eb00747c481f5062515262a485e2a2fb0ecc803517b806e116c04146eb8d2e1baa1ebc3ab07ad45e6317863d08f945de2138466a2eb18443cd517388a2119a8b8c59700121042283c4a50a0d40ce3c49032a2df097c0d48441096212bc3718245051e401a8b6c27500e145ae1e286fca2bf047c8af5169824e01ba2bcc0230af1459e3ad8764a2cb11042fe47599de21df43ac5163825a43828b0c4b101e1457e0a78198a2bb041c25384c2a2b719ec2de515981fe407a8abc12322a1455622e81570101454e367852d09b211042fc5151829e06728a7c0c3013545361f882caa297114423251498a3a11928a3c6cf09a54516226879b005210242c38f18a287113473951418a4e136289fc459082144f625b816c83b319b40ec513b840244e60de8003008544de34f9006a14b1124852513583fe0b12899c263226505860b08080a2670a440368083086a004c12051318056115403b41d983b20baa897cfab07823f7a0b1c45d02c63eaa775c45b00661044775840ea25b007c889512b888e049c0355129863619ca893c08b1fcd4496892809a8d3b136426a86670d3a1932892c00100810576045815ca2471a94890c3bf0ded447e258816d077a03c288ec45d02be3eaa88dc7990d6d446613e806c9ef33de40285117827a414288ac02721e5444e131806ca22311142fe510f816e1242886c02d1e2508be10d822ea2170a44851510989563c8a274c4a9027e13a281ac081206a020a883c4750c994416089901ea0130a5c8045035878240d2881c021005a3c1a880c473091d43fe284908ca1fb000404d508f839600720aec13f211d056e0ae815aa1f7116c87cc3ff1e4543de253813d01b943d600981e2807700ec18950f388ae050403b50f18056115409e8076a08306a482050ef817e21f2102c2051e31034e19680d2a1db031482750eb848209140f883bb0535439622490e4a1d3080483c50e788920a0c0118070a1cb09c403850e384e201ba870c44904fa01ba86fc08b01fe026a2a1c1af0a8542d633190b4a107008484150dd8cc60bb286dc331046543661468240a1af115c0a2807aa1ab1a7c1a650d382ae11747d550d18a5a1362867c5cb0b92193285ec4452179433633682f0a19706d44b450c98a562652376c08b01fe1bb2863c1af0ac543160ee81e10ab60bb2861c61f21831b3c2ff4089802e02240ee82df013942fe809864d0b96110a85ec5fd0c021b3c31450bb8aea191c24650b988ae413285bc2650bf942a622b90a8a16b0cbc34750b3802e0782858c4af0962401a857c5cd04ca0902856c24900c942ae25c864ca01b1b543629013201a1932838c0ff20e142a60a28076a14f112400f90a584e201b2851c265045a187416250a18d96193284fc4450d9e17e284ec32b0cde0bb284dc3bf0d4a1bf27adc5551eb5426629d8574a12f10bc21d85fca12b020401a8312a127007c036508ba00e18c4320869f0bfe1874845509185221b9a847c4a901b9423625284c29e0303247805077894a41da845c5630c01422614486e6a0cf0eec803415387e214ac16382cb051e3e6c063815320cd421e33386e0a10b008c13a8068a107089c02750818116040c06e507f8d4e0d3283ec313016202d400e507b88f2248283cc027018600fa83bc503098541d6019801ca0e70804021507181160372836c02320d941be191804ea0db09a4034506b84c601a2834c3f1032d419e1f8819ea0cb0a3c1895063845a0b22830c119203d417e21484c4a0bb0034120505b8232019a82cc4a701bf022c06f50558042415282bc1ff0085415610f804ea05b0f848165053851a0c4a828c02700ed413e0138040a09b009c03c504b88760902043c45b006e021a7ebc02b20613f560a286ed1f3b000403b4f9b842e08a41894f738056101a7b4c45b006e02027b1c03307fe3e723c1c7830f321ae2795c0f5203d3bae0168f2a8f371134233478984be412a376c05f1ec51a16337847c8cef19dc775456b8cee15aa2b4c6770ad119ce33986848ceb19d437646eb8cea1baa070c05f01c1036e02f80da81bf017c06f40dd80be037203dc05d00f50b8e16782e280eb017403a407d80ba01f203bc05d00ed019e02d80668ef33f5c2268fd48edf1de43b7475f8ef21d7a3aec7790eb91dfe3c4877e8f331e6c3cc477d8f361df2782c45500ba3c1239fc67b1ed11a4e39f869287630ec47b945778cfe15da7aec67f1eb93dd62398f74939319f44e44f0b86723c2a4e5c67b13953cbe33d8f2e9e6f19ec79b4f318cfe3cc211dc67f047510561ff8414881b0ffc2064eed87fe3bb237ac67d0de91bf633e86fc8def19f437b4475880211d2348c67b0d211a3633d868c8d1719ec34546fb8cfa1bea049c2dd01251a3e33d868e85db0b5c1764ef58cfe3bd22bdc67f0af515ce33f85729de719fc77945758cfe15d2209c3ff0825103e1ff840e8a87100c2a14eef8d023bba245c6810915124e3408492891b) (ReplayFast.packedGroup 6 0x4b3455892c908a22ee470c8bb097734b4c5dc85cd08a24b4496585570bfa181430d9021177d4b4622292d0a5a74b347c88ab0a5a3462c5cd52cf803e01a2966d2cb259a009c544801f00d203d416a82cf013d4b3602e82d505a6001a965d2cb04e22ee41348b410492153416982cf037d4b2e8568ab0a5933cb45a0437985a20b3c08883cb06f14b1e258812909b54b0e0a792c2a58b09841a1828f047d4b0e25b812101d94b062e6834304854afe142806c9e0f008478352bd8b9a1b9c1dd9132a577008411381a90aae078219dc33b0d1d4ae6228918aa56f116422152b5803e41aa959c0ed08720202958c0f5253d4abe2268464a55b111426a52ab889e141423251118b9a444294ec44f25393f2e2008fcaa24f03dc893415d81ee0572954c42508c94a9e05f810f22494a96330868aa26b0a2489a52a3894a114c21652a1805240c294fc0c3224941fe2e682408087009c228807900860a9423340e981d241fa94ec51308c94a6e2289148a53311bc24552978c121e6a94ac45123914a4e1268066a50306248f6416ba50205ac894503188a640c2948c119022e304a947c6fb0ed20ee41cf528d8d321ae2945c6570d32176435b4c7181fe040c65f4c5998b231c2944c66f1ee119de0f68676a50f0db42ef86b694d7194c2c78771864a19ca33ac7710ce91dae3b58a6aa50b19442c88672a50716dc79a52818caa0b8a78bc737066a3c5a93fc21f03c10f6e38e83daa4fb1b4c26c527b865619b40e982eea4f3198c1978690a4ef0cbc33182eaa4eb19bc7a852738db617fa938c3ff080247aa937c7c100393db619a872d1ed93f0e0a5811f1f8601ac008842f010102d602980b5045d49b60858066a4d70ccc06752698cc20ff2933c6f302b213ea932c4811396013a931c38f07f1498609e807a85cb0084172822303b9497e00f921ea4bb09b44e752438262490a92dc12700e14966302879aa4af1454234525580a216e40275253896246127cbc4b102523e5a928c31320120d0c11f524f827601d2926c0370039492e172822503b9492619e80dea48f045c03342b384960aca8eec45723b94916136806ea487008c13f80709f6b11740ab8fb4a4830cb4174523f817e47ea0bec0c102f948f60198052a47710d4122505d84c6417291cc47912193fde0048ff6a46f004c0fb8410a0830084820523580661042919c53b0ae548c611f801701e148be05e8044a45b02f4280819ea45700b411482171eee01fa7ccc3e71f3148a6095827900d1489e223812720354896046814901d9488e19582e8a44309b490fc12b00d1487613386e2a43708540d381dca433087c16552178502173490152158ab6154c32652138a0a11aa908c3eb07ce18a28b2c43322c9483e19680d0a41b185c236520b868a090a7b9c4551ee544ce1358790a0bb0a4482e806d001200348258082a0bb0a44217843520ba44ca845c26308921734036800d04820914147908aa4131124142806e85670f2c1594509894e03f406e41e7822a142425281e6a40f044403352059ef23eaa8d7c51f08c93dce0158f7300ee120c8d74f25804e3c92901c1a9068a09122f5c445088217ac26d52018aae17ea8ffc14b1ed147f625b8487012211d28fdc201008947e60ab8f68a28f1b442fd403b8956149c8a34039807200ea4b8c2e1049625c28fbc117021637627f1cfe3050d47d61db816905fa0fda8f9c44f08c925261708948a3e303e480f51ef806e116c20751ed86660fda8f5c0af091d47a620d890ca3cf11448f151e5889a478e2908464a3c3005c0f150f5a1ea013a444c0c11111477e22a8f72a3bb051482851db80464766134806ca39b045c89fc25700cd341e223812d00dd292e054809293ff13c41e286fa93b7276c68385471a11276e2a5854d1a9d273e223813100e11236247913f0919271602685b9084125d60d3843d004200c400e436b86d60dc41af89fe92e725cc1aa897106a225d21aac97306aa0d6c4e849c1949627142c289c092e725cc4e7836713b52c9e1708b26a3970b6416b91cc947f472c51f51d79486325a6aec6cd1ab91e1e097839e8ebf1d7c3c340ad815a02a400e51d5889e46528e9c26d1ce94746228904ca39f04bc36984d6a39b04bc1f586d30739472e12a8a42a39318242334fd588ae3f52721c5512025386630b84669c0f02cc00e4c9f8cde0bba641c25d04b6381a521ca431c86095c7084a4384a2093470c4a3f9906327c4aec24b1911256e058801c8f4b1b3433584d680eb009c03a46eb8d2e1bac35c87990f4925664ac8a3b12b612544ae4a3b8932125c52149599476256424d8a3e839f073c11951c78056115403e4a1386ea0d6c50951c58a1611ae227846a990709541278253190544a632a9128a3871d443cf49a18b1226828e0c76b0f2d292e2c88587149546fe2288d0ea37b022c80851bb888210cc038800d048946e60828066a36f12b423e49bf822e407a2c6c9bf0b1a29142c78a4c8b1b16342c88a46937f270c4e2858b137d46d630b879aa367184423451b18242464a8d7c13b09ed46b600f8050a357129428284c2a3531ad426450ff821e43fa8d3c4a701fa3fba8d2c25d00c91376015840889af135c21984dc816b02d405580509e1f014402981f11e1d468e00f9118a34304c413c806ea33f0cdc11b519d896e053c27b519ba0b2))) (q (q (ReplayFast.packedGroup 6 0x11b42908c7ea5bf057c7cb52d78a424832594c45b16514b2e2a687c2a5933f0473a525b800a027a8ddc447024e3eda8adc0ab011a159a85fc44724b542ae0d490aaa16f023407950b3824e12c426d4181821a0602855c34504ce08fa7e0c26d068a04948c991bb1f8201c2847c12720cf12c40775035868a0e7a77fc54d049e178a6b0c02d003e481261cc02d00423e225d0cea91bc605746c94b9f81fe042c08c8d6096ff076c8474b6783be3d5c1654b63801642ca5adc111023a378a0b0c03502c12d4e253810709892d3e1ff841d0f752d2e1f383a2966f10cc22085fe966300dc7b4815120692ca633f8681006e105258ec14b01dd17ae22285fb0bd6180214ac29502aa01fa025c04b00ad2c4e2278eca960f141428d8c3896070f9c1f88e8684570fb411582ca95fb09ec36d85fa95eb173485b4aed889a377a537c4450db629bc5684ae9823237ba4adc67f0829012e8bd82951ed2116c016822d0452256c0258411081e18fc05b8efe92b708a4116917b052a0a4c7b4845b07fe00b47c48eeb1682105433f81f712b52b5e20c805295a309ec9394acb888a42fa562c42f25c12b0e22784a908592aee30e92009573129c2528d9495131734148824294e31734148920a93030b7416c80f086f3113c80a42d38b9a17e2112d0ad15120b4c1128ac306f2402c562437985a60894565822505a60de48308ad10db611140978f6f15ae113c538437985a6089455d8ab905a6089455d8a8915860de44c08ac4957347c455c4ae58446013a539c66b08f9276608e901e93033cb490b8f7b16050b368058e74844b089454489d9169508964c0822515120b345768b4f14e63cb459885570ab6154c8308ae916fe1b6c097901309b214b45724aef897642aa576c98115da111436d812f1ede29c42278ba095db2d8c4c04ae58b9a18a42ff4a718db6111423384650c0a14049398a6f888213624c0c98116b52766032825116cd26064c08225151227645a78b1314e247c457749d995124b24572901f01ea3cb436d844513b2140426c8441095a12ac257927314de181407c8b1c95cb1b6c22281290962136428089d988da181457e4981951227644c092e715c929c679692171661260654489811e5a485c59b9105160526065a99105160d08965448af516960894805898093bb0914833824093034564576422595122bd45a5900b13ba12c45cf814b024603b400b800b244a2a2457a8b4b130201945388445059a09342e682411652180480481e10d9e08943144b4b937e2d2a5cfcaf516b72a245ad900b25c92c768e28b1c96b72d2c96c8b0688d7144c23549dd95ea2a244ee4af596b62bd45b1cb6320c24b7a5b1c1210296166e2e6859a95eb2bd45adc44516b52c662198b0b8882180257ad0612595260654489812222277683089dc93b327648828b0716162b76128811d00cd277696b8b6293b32d8c5a98379163126062fd86db15ba2a2483085fb0da21b6c1678b53173e18644ec824d166e485c8998af501fe26024ecc2d1059e27641c289dc95bb41845bf4a8995122b72042c45d02ae021284ac42f08761802175c66d05d52dd631886410ac52dae7bb909496831a0405b8312964719fc8ad4a8996d6173414890910482004c544904900fe020c20e842f087211745918b41239a2d9a591c5cd048609040d681af16d6482c5ba82cf16460f9c1608237065623ba5bac3bd059e05bc0b482fd046e0b041c0837f06f618042b1866b09b62dd444c52e796ea407a972cf7b16152b96572918916312dd608980f915e92a2630e829116d641241628a8916ea4b8e0ff8f18a51f17341229133218d26061c3838513012e6e22286db025e3dba06dc0ff01b5256e0168f9b0096256a5c6c6650ac52dae1698b8d16d626fc5624b8d96d62d9c8e6909116812dae56e8b9b0c0a4434225845b16d61e6c5c64b9b95fa41845cd52878156033a87bc25d00cd03f607e90f6a2a73d64947508b8cae4a1a1b5cf3b21150d561b5835481bf03fc06f45bd888a454a2a4c25b0a910c6e13b85bc82d70c6c0b552678a56499a942c71525093f5e22a8fd69907095464152bb84d64aea960c26f25814afe22492bea5030edc94046778afe19da90dc0212435137622a84dca407099c90151cf8a5a473a8d0c447234141660819058a487111c9215275871649d2899c5cd2265150e2e78542993f0cb464f4f5f815e3d7a7bac6811ee93c2e32f8f0a95bb0b4c56e52e1887617fa574c44516fd29be1668ae914de48524a2c94312161c644a24b6b88ce2daa96fd15915e949ce2229272a5bb0f9c16552db8056115403c828921454b66088901ea5af402c5a945c185fe43122dec22d0c3a00842ab81df03c2069c0d585fb0d9e16f400985c08b7b105c2bd90b50b79170602a873f0b814b5622891aea5a711641ff9108a5a312c409184d8a59b26fc73a52cb9ef62c62964cf7b160d49fe1da829a97631b6c9634b5b8b9a1b6c3004afd888a1b6c558c5cd0bfd29d611380568b370d148c780ea86f309441bc453b804249fa169c2d317190b5629d859b1de50b4e5d88b5b25922c8c9668ab125722e6c22892cb00ba0b541698007004e2a2453a82cd08ca119c2808605137e407c5b380f501fe0f9c7cc8afd033a0b2c055814d1f354b269668f7b15612efe28084649773184c28d84689763) (ReplayFast.packedGroup 6 0x27746cf8643091e13fa058d0d3003e407405892e19cc639a428284a52442391435a84c08163007c7e190d30c224bc491080b1238a184497052f18c22471480e90d31d954bbe620801f1f86434c91092ef1dbe36cc742810920ed4bbe80e8ed4a5db3c04117804ea43f035449b427f84fe487a892c24904d230c4603854d224a3062973c6810cfa13e2058c01f016209a40d4863900da10d44ee52e19c6e39fc2a6824f224b1ad42f44fa388b610447b4856f02aa054424fc22f1e02015a0decc9919a218440de8c73198106f60de800325c2113c6688611084e33247c284831f5213a4308901701860004022809d093e4494103816b06ea3e8a970c59319a106f60de8bd4a5bf052c80c52c9874608f41ce41bd837a000c869861122834714664512f8cda0bb27bbd28905da19a426b41fb87fe116c8bd8f6902aa3ddc0fa81fb20633dd420a4ae5804203245724f9f876a0fd22e3d0d3199106f600190d323aa331a001c0030b8e3e7c0de8e5a9fe73f046bc409984b202fc170810d013206fa7eec0fb017e3f461708fd0837b06f46f54ba1879a37b20dec1bd18523f748048ba1224e2a8c9648d6c97432e848184fdd9d6a143c0ae8d9925920f2c0c04ba1a4862e847e091409743490c7ee90ff01ae2e827eed2a71d5102660028098837b44bc6148fdd01864b7c6dc854d049e08047f981bca5bf030c06692df1abe057c8dd847912ae3da420d52df8116026c08081031cea490c6f152b1a01236e2897cfdd1852449c804912f1ada4a9c5518e2325be39d2897d12f22823f048185141a54e364a897d24320632a8c73a45998b321052804c54d049e44ea7eecc291bd203147ee91fb1c513f766148de91fba366495391bb1d593f768938de8907312142458838830303040c04f9f8b8e32da7c9c3b90df5171e00192e10b8e30446e88aa3224e39147e08d829dff14840e0c483038137de08784c89ab70cb48044c738a2a11b22e3c5c71ab613a46398dc28bcb113c8e445c79ab6184463985c708da179428a8df28bcb1844236850108ce113c2138447248637e46ed84ab04a6179435592b109b135861008fe49ab73804639c5c7017e14847d990171546483430c8001013a1284022820102d52d1621a8fc89547405c0868a9c945b1c045164a9d80023f9a2e3c5c717f9293e25591408b8f4bb462045c5804609a47c944e98c224bba054c4231229000e0018b91000602a45af8bbd0c2218f418884e90b26109c77f8b4489d3007c0168269035241b4036842f08623eac00e80e3012502a60018b29155e2a748ba8aa28007000c0548e5a8387449c6bc40a9800602a42e281c31bd6293c6b0841718e61de46f58e8d1d6e143c24285c71cea13a47e08d9a98e744748938d9a949f37ac00f842f08ba01b413685c71ce924ae0ae8d9a8b8f171c75781e71d6d171e9138d9b02ba3ada0e1c625016203542e38ebc8163007c0168269035201b47cf842f086244bc7d58fdf003a02c40e145c78a8e182c49b41c3803e070c6fb8a4f009d17160018cb68933143c158c4850383030424e40a99d82000e0e082b118e6000c0548dd082c704ec84040a9800602a40b184990c2247146fc4499817a117488e8fab0276184424c8eff0852359c840808b0b8e37ca24ccd5b2102022c6dd84470b8a026a0b1c0030152007c016804f00a2106492a85b30c2224dc2a68dc28153007c0168fdd1256058c0268a4f04d206a424c806d03c20774054843116fd3f76028908308313ec62a681bc9d470edc1c783f289330a6424c4df783e2007c11181c280073a8c00180bd25da39a472785211bed3a8e976911d14b7449c6c14a4f865a3ec2495cfdf08763f22446c36902d514c6226846289330a5c0e1c31304d23a8a0b1cfdd066e007c0168d61085e10dc03681c30152033a001d2ed003e00b4027805103fe106484185b30b76058c2988499085e01b47348e131c9e09242a681bd000640c224ccfab016e293c2a68939125612644464a4fa53a383a298c02d003e014402784190b66420c24892e7085e406c7348e131c9e1484242854d14b614c42668a4ea5cf44bc5ae822e82c72d740b14fef811a00720b1c45d02c605841174f8b9ea619ca78ac44d089e392a3c1c01f0f053a8e7c5806c98e731cc7004df7890a1272639c1c123c631be2268ea28f07111c8ec45c781ba111c2e2c0f520350ac61588cd08b2b088c10a8312856307041588c8d089a478c63742b1a2ea0ac22c9c61108cd15ae0558312856307049768c72838300b41ff840508b64b9c978801f1fbe3e247758417038239bc202845b1fbe00b41ff801f1f123bac20b81c1056237046fd82030a96185c2ca91c51bee44746b2856b0a2a126c6f88447203603d47ed456ba41a37ea158c52125d211b20e0c1c11ba2007c73686090a42118c21284271e520924034806d01ea111c7f78e6283830a2430892ed1bfa151c6e1824f0b26080c2f18f15084e17142e381a30bd20ac40e0859508c615ac38c83690caa14543c152f199a2326497392ed0c2231b4977c54d049e45dc2f152ed8c223eca2c9c2030b254b9e97392e0a5d7182473652e98c2e3b8a973d2e708b6058488e8fdf07fe30e40108269035241b4804806d05ca111c09a52e788b63eac8978f6320da02c40718168a5c34b8464c52e58c123eca970ccd10c22)) (q (ReplayFast.packedGroup 6 0xe62570c22100ca09741248c3d00ea00845708e871f2a08844ed8605004216ac13f80571e2200c40ee82d722e62e549628f0095c30884032825d049230f499e8605267e0f9c160930122e62b843568517268304642645301844201941248c3d04ba4cf4302933f07ce0b041448021247a04bc8b99300a67f09748b98e74a67b08844ed930d1ce94cee21484c0a6730984160533784be0b1299ac6af12794c8e2d58058a6033a348e38fd702764c0475b531784be0912986c60d22e5493e2a685e8987b019412d8c3d1a1543de28f860d08c53c0e08b905b1a3d357603a806504b63c0c87b8d5d208630026aec25b1aba4b546044d5d84ba45cc302860d1606357287bcf0320a7019412d80751a1a4c0c6814f0380ca30f499882211e064c7c12e89db18313c0e12491d10512338e98f82c4987b019469e8075187a18147d48d58987b088412e824905964c0c58149db87ce43da1dfcf2b034101f633d867d0e9901d61df860500ea4c34032825b22e638aa03ac3bf0c0a30f403a83f10ba6008410f89db00fa092412e82c122e639d467181a9051e0a347ca81dd05ae19b4780863b0ab9338e10f905500ae00cc20c4ae1843e00845c08b8319c501f68b98ae10a8e178c21385c300ce097c371828f01ea0a2498b905520d2009409d807c95c345cc10f802107e2491c73a827305823c0c82d8eaa93b7276c124825d187a087c1f882c10042349c56f8ae119c53c0e1f8852d23963e6409791cf0da6031c064819d22f22d2c34283c1080211c419181f499c706a4147828d05ca4c4a4edc3bf1a7a181461e83f113b63c0c21385c315be2b84033846304be1b8c14780f50a020a3478081a093b7181482d807507e2350c296806701ea03fc0ce8ce3029e47146a543bf80ea0efc4ed806504b638ac12d8451239238e24edc3bf13b6096c68549db877e01d41f8806713b6414c296924ea0a703d40d0905b022e34dc73a86d32645276e2e9807513b6019c07a80d5187a0fc46a886091e0617a452284270d56118c28084bf03420674993874b009a032499183c520a60b221dfcc3d07e20efa999c1ff20f14ca68158e2a987b4ca461e9331a08630a2997c14f02420d147e75327a64e0682991d32309ad4cb68308eaaa65740ac6815329987a34f2993c0ab03394c962e18d272406339a991d2690e9d30f6986807500ca11448e483f1187a4c866ae931f8c0a45ca986d30d261d4c5e5c78b91263d01d61f880750c4208b498b531f851a3c0298cc44d24ad01d698c80752056301a98ecaef01e54c6e21784f6a633088431083f1262f019412482caa62b04ec0ce523d882e48f2989cf0120dd43de13982caa0af047487b43bf84be486203ac62107e201d4989902b20ae019203ac221077e18841f8931300ca092412e8d5d1cea0b0c144807502763abc0de91891b354c4e1df930ea623156433481dea61f41846a3524fa0b634da1dfc06504b618841f8930d077e415e7158d5d804e09248e8828920ae0b0a1dfc25d049214b431083f11aba0884161828923a239d429683f1025e1b4c8e787870e960efc35286fd0c6612ac7b7842f249e13da986c06504ba09241f8901f1a4e1b4c3c3834501fe339a985c0ff19bd4c2609d819aa0a72b4c56a9052a60f00dc20752fb89b203d40334d5b896204a426c40039ab639bc6ad800325f64bf6032825b1c254bee6ad800325fa4c1c97d408980160222983c25d1c8a407c979930581fe360a981c60d1f514bf60018d5b1f0b3dec6e84d5b8006356c7c292fd1e5a38a297ec0031ab63e1497e901f022e03fc73a92f31b314c06294819c83f700b4572802121a60ffc5948c3903f53e167c880029e533dec6f44d5ba5fa000c97d824904a209546ad861905563a1479491d51dbd3ca677483eb21a6055c2958c41203e03d4917819a9ab73ca4639815726022ca4043846d1f523a145dd8ed50a023ba40978f8507d61b4c244819b1ab60e8a980cc6f08cd4bfe2948faea5fb000c7c88e011ef6000a97dc065000546662529198963b048c2588b1ca5f3182c75e41ab880606ac00e52f78a9a151c71352f5896203ca70ec24d1c394bce0a581bca5670ca41894f2988ce113c76f4f038c123ca213fc0211e0502c6011827e800702c400192f525e6366c7e1d2b31f854bd6058800325e64bd400f808b1852030c978809b1d5e04048e98d06a5eb000c97980b11f4a4bd475784a7244239d40849198a5eb02c476052f3816232da978c0c30206026a970c029202d36169108e74837b480c1a28121088203ba058c003037a02c49798d850012008c95991551cd2142c9708d0725e2398a970cd831c2609b40458e451ca30b8404fc101013d361697a92f31f4a4b847d28fc325ea4bcc01e91f90836398c28a8479146614ac72884630c1a05846c24e51884a113426086ad1ca14bce97a861109d24bcc004802322aa471471b52f3a5ea184463992f50c2247147d292f31d954bd673792f50012008c8aa91d51ac238d297ad1d51f4a3b5497a91f91dbd4bd6637918aa5e745540129016a5e305846c152ef8a0a0582959c0090016052c08f92b282c3129c08184c28163000c0de92ef0162304497780b10c220584004915522490586977861101620584892d1c5186d05867d28fc30c2211740ab91f922aa05840099221224a01b42198435048a) (ReplayFast.packedGroup 6 0x3c9e36d84450c013c2683c913520993c0e228914b00f6140498a4079804e41e4228917300f207fc7844dbf867a0e7a31ec63d08ed35be30e85cd15a117ae36d85ea9abf05048984ac39e06019a031c06504ba018c01a901f0216376a1f2d0b50d1e197c0f143dd87ca4a1a031c06300c90b0e1f482ca80c70f742e9824905862b0c0314ceb85ae0b6c0ee4ce388ba057c0404ac3843e440c3038f270b56292a031c3dd058600b412d8249006a4434148844b0876117403f920b0482090c006834302d202ac027822d00c64724994406380b636fc0318d6e85873dec56182c30492407c1ee821f004215f401a85d30c0e06a40ee82e70aba14f49018ce3252a03fc6af4a4b843e008430381a9258a0b940ee82d705ce157431d8647080614f48378323003a480c5254b91899a11e2161cf7b158600d46fe8249172200d46f583dd203e087c01a8451261a381467582c3200304ec7efc28900f52e46124803517212b0e7bd825b15853c9e14893369b8b04a49294d29822e2fd2680c1171bb533ae83080ff1be63e5c6b34ce3806a33ea66bc2d725652e468308cf3203e06a49628abd157e03d407f8cd721560d14258828d01e2002c046924b06250f761ee8f7b006a37aa1eec3dd006a3dec5fe43dd87ba2e446718f7b006a41142e18435088237f42a38609203e03d42f0846d0d5612fc28084d91be5338e01a828923a23dec1488cfa80c703e403142c38c420b0a043c291010d0f7603283dd17223dec12e8291006a376c8558c1ba2b2359a06dc08b01b50b0e1f482c297233dec8158ac3806a370a1eecb9107ba2f8401a8ac320563004032822117ee092412e82c5058239d48558f2717da43c460d43dd97222b0c6718065205615f4124825d1cea3f7c11091c7058a0b041ee90450352174411f86f706f60e040ef85ab0b52246448d88ef122e1c040b54ce3806a4cac032822119e2092416282c11e4e34a25c8cac319d62e44032902b0492338c6034b91972233ae0328ceb158609246808ce38442338a680c249205600d4680862126660b12680c02720024c346e24ceb9586019401a825d22e233ac7bd8cef2156407c07f8cd699d740ac01a8ceb1dfa3402985c3e9058d45c6124902b006a342c11082c505823c9e3108221208a06a421d823f076645c41bd8f26a2e3077c0ee85ab22e134a677e8d28972300d47bd8bda95872e44561930b205630048e38064a61701945c88ac32616471c7ef530b806a2c028e3c24904ba4c2c1f48e7495872e4456180652056301c124825d26160fa460c4ac397222b0c14491d100ca00d4124825d26160fa47bd8cee9fbf40ac0138035200236e26aec0ab01952e465c88fdf1aba2f9a7efc28923a2471a561c289006a2b0a5c8cb91006a3dec5fb4b91806a410c580cf7b19e12b0e81591d11ef633aa522c3f1005a01fc0a58fdf087645ec14a82c104c22b5c0068247069a18e43208a450ae607f2522c0851e02106402b478987e2188483141978242065a31fc779015318142334035806a0192042c2d905b6091a03ac11d020a364a01ac0a900ea092412d825d0c7e45ec522932100ea016c0429033208a4c5c0d487890876170c109821d258a08fc04182d9006a2dac5808b9115862e92990c075010a45ec70f8e371c72114c8e48e2aa617088431082ca948b2c0c16382c10c0a18841108e2d0f36388231fc29100e9012e016829508b62ca48bd804b08220a4c31f8f0081530194054825d1cea0f9c124930b0dfe01d42e9862305220b1a054c60d26161bfc03a85d30152188c9908419220603548208a4481531bfc98585d30c46183405453498a9a179a7c7c3e71f1d4d0e8248e94a6174c2c032532585220212990d04900e94c2e03a82492616088498bd03307ce0a44160530b84b64c0c715505384c24d0a820c54d0a8e38e2580caff16020c4a7b8c27305853a0e3368f70987b0884010923c984b00cc2094ae1851242aa49bc38504891ab62b685428c0f087c820407580ca2b8430380750d5a097494a8e748d5b0974741407595c224dc03a86070d5a0f9c12485d30c46486494a93308d5b24dc03a8ae10c0e1ab41f382490ba6188c90c8988945b41847684989a0863092356c3e71879181e12e8d2700ea356435693210c0e151c12e8249126e2b8403a85d3145a3cac35583e716960e7c7a483450c464c2c4c48719134928b60d485e10852170c992931701fe4922356c07515c224dc12493210a8e181c1f385d303524b1482986230d561ab46a3812f0f0e2d2c1a38f490dee28a438c8a2ca68f084c9a1c28d05814c865708d50987b09242e9932122e6188c90c8c3ca0a74d0c8bb85e0926f2b8403a9053126e01929a2c6af0bd14bde08b8e749c77045c7434e279e56136249bce3b25ee096c2e980d50ba638b471386230c0e24da71dc451205647249868e3aa68718243068d52a67f178c2138462a38f4c0c6ac4d5da2e630f63068c4495c3019461e807515c2357412e825b049208b48e3933f07ce4b74160860522e60f9c59a8e2d1666388c28b86ad051a0a3c2608f01094e12946b68e250242053c0cb533f9cea4ae470b51c7845a097412d8249267e0f9c96e82c10c0a45cc144812f07ce2cd4599828d051e3c0402c8197082e04ec8e38e1aa67f3a1c96a8e7495c32b846ae533da0c23aba980c2d705b2)))) (q (q (ReplayFast.packedGroup 6 0x1440c58183010a48ac8bc9037009618ec5b8931917312906124802d00a6003451ed10d0522412a4f4ca3d14821254523463b970e2e14915423b938605dc025802d00c64434148843b00fe02140a5863b047648ac2c0904715f518ee0bb802d052201fc0a5910d087610e4217829521a6270c02b8053148a062c0c1800d215e2b0a0bbc29102ed0f7630f82c282ef270c031802d010627a40bb8b04862300b403f8057058a0b041ee861f250105de124802d0106117421d807f22062a240428ad5215e0ef4188862f0c7600340b4856300a629c4072909713ca187c15f85351202227c0bb891087bb00b403f805707ba0b02582c44b1c02478c76049e993ce45ec4e189e9047616024f4cba913cf018c9368e0093cb2c1412b8b0e8b0300b4041843b220609940428ad513ce18bc31d867b0ac627a44f2858117652ea60168053001a42ba57ec6db1ab5270e14889c321a608b402b802d052a3c44041807f0f1210bc21c843b029606240c581830582418c124861d1587018c5268247200e1a7c97d8ecd1586263a4e1c291045a015c7888063005a020c03f89c308ba02ac30e86210a6a033c17c81690876293412391f7069603944c786df1d992b56016807f04ca2a2483f83bd15a92b6e12d806695ab00348c34ad38252456a526c261048118e631c8f448dbf10e421790370dbe1362524cac50101270e016807f059202ac93549c193822934524858913852b1e08b80ff17d12b0e5618105023a368a561cd8b020e39e2323cf3d0c8e11f236cc6d900c9292e10f8021035240fc30346d98db2407c08580631c011b6680f86d901ea045c5638e75012a2b0c124857d14960254830857d00c603545698e310a9641ea569c0f504920f9c98086d901fe2b1c031824917162b6a563c24915a640a41f88ac695a70f9c5634ac99d060772563d1731e06181414482c695871b648218abb80c63102543c6131d0d1b6603186d9150d084e10e82130625142609e8f9d0a11025604a81b3145929be8d88c330bf90c6e840808b02c204ec916809a83f30eec3c3409583f202540d9806514de0c6c222824921e2407c085811701fe375c6198d6294df2aec18dc31b04324b3480f831b0432045c07a8451088a46548148e7d0d9e293a18dc61f063604bc5378ebc957718148b98f7b1bcd07e60d981f91ef633da10cc12f07ce09ec36d83a315fa49ec96e41f9836634e40d981f9137e348a0fcc1b3012a111436d812f1ede47546a540958366018c6a780631d76018c04a8c3b229645cc280860523ce37ec032806320c23b3c5d58baf049207e403189bf1d0107e696e812f07ce08a410b9327033a3c74163409588a22eb45d48065012a407a0d9c219036607e455d8ac3158d294e529871514a12b1e0329061158e3dec6f14ac788a2478c95d845120c209246dd82570b9a375480f80f5173e166c800920a958707e40d9806515a618741248dd9229640a428086cf182d2aee0d9821903f20194986822d0c3a092416583f1063726fc8148e7483f308640d981f906363dec8308cf286374c345618249157633ba0fcc1b31ade2b540d982191ade44d42aa8551063633bc03380f5022e03fc5638ac919b6404c0fc4d21812203c2677cd2704ae342a0fcd2250c3a428c132828d051e08ac18941f583ea07e4189421980ca08649668219036635bc99e4219836608646778d209a53407c0858d289a4334847844f29a522407a784d01f20c2045c73d4d21849206cc222861d0b9a17fc367902899df06cc10c8cef049218742288f0899df37645b3d06118612aee30e82210aae2d9c55d4219a0c2086469b8ad39ade4b3210cc21915a62b5680f810b022e33ba569c21920c22b4c4df8d1e95a7407c12480ff022e336c2588ad3089643e48a14ad395922b1c222861d0b9a2bd42ff85510aaa1b3c362864d1d0e024480c8465029e14446904219a0c208646b78f7b19e508668308d6f203e092407a80ff19c22b5456983e70c3a166c0a6814904320b2a6eccf2b14dd305e2228b371c4d06ce03281b300c63ca460b81b300c611448308dd91fc2478c6f84dd980c63dec4df8dd89fc306cc80f8c1708a2092403180f5021603fc6b284b11f2e40045c4c345246106ce0d98065182e41bc0318b8b17120924830901f137e3ab407f8e751fc23662837c249045a4c7c96e82cb07e240a680f92d51c753f861f386c8982f018c6aa41b380c606cc60b8f7b17f5305e0d9904300c62a1e7bd8cf88367019436c80630366305c5438d25a0c23ab2543d01f00c62a1c1f38ce5a0c2045c73c4c17a0c230ba543c0f519c906ce543901f00c6410c08b8c16812b009c02d8209209e41e40d98095000d2a1e543901e99cb009c8374a87825e09241f3930100c6410c54386c901fe2fc256dc6c91b311b6603186d9137e349236cc06320c2351456d8ad904920f9c80f80ff19ca1b26258812f068a1e1c07886c90db2005c0488fe1048930ce2e69252985740a44ee4b07960e30ac2888c32a62b09942ff530d845a187413d92dc8a0f04743588506a61304fc66f514784f6451a960c44109b50aee15d82b704814ace35884c8a4a70d142ff86d7251d29be8a591730a021814537524b882e103a8e3c28f258145c695c8df0a2cb459425c8f5aa26b1874878c44515e941be8278451229601dc05e85012611) (q (ReplayFast.packedGroup 6 0x3cb459548899112043423d8ab300ce259e12483ae92a714747c09148911322244a8c26f075f0b6c16c83ae91132c34012847b152e0944444806688f703f4012829d0006254456c847b09d22b024a8c02512a213a40ba4951853a000c23d8b3d120718448b948f587961ee2440c3cb0fed11ee134817887bb01b421a8ffe82f30c0c18082db05b20a6c11f417586060c0417b830507b903f616d82d9232d035e324863705b60b5c13a802300ee15740f2402582ea22045928953004a2b7a03bc275004623d2012c6d90c9218dc06b80fd02f2240c00f847b062201dc012802b1f122dcc5968565259501de22880770276259c4a8431184ea0c424b3c2d905ba03cc219912c920705e406b845125362a0c013890320a1254694d8af682f303f406b8179129643b453c494b888e44b207ec0d708a22a4c4a8894b01ea2a7403b40d788a2035c07e8509155103f604580fd027a114488b913115062db44aac01f08f5035e180830501ae05944aa844712ce43b48968a8492cf111c8d0813d0af244b417b830505ae032c43f80bf14fe29ec13182e104b226c24aac301060a035c0b28955153e03ec556813d01ae1144324863705ba445c8988a7715423d8c54c8565026615344b34955827a114416d82d904c23f7c11f4953916605d24a8c13b05b20b745488a93028203cc25b8aaa92970c0418282d905ba03ac89e8980920743cc09d82d905ba2bdc7dd8b9691eb088467548f18ba6192431b82d703620b8412c854d0aca275a475c49708c922ce16d82d904ca0eba188c21f062122060ba88811166417454b48b385b6018c31d8b1e911303d408c80ff16362cbc5734881910205d444488b3116b018c55948b39ef62ab2444c2db0c75220682e817488f70b6c16e83ff20e905d60ba888082f3049c597417582ea2c2431b82f70c960c1423d80cf111105d60ba8b0906020bdc29383fb16c203040bc817516120bdc18280cf05b20b5c4598b4d116a0e740948b3a916b133c5978b3a91670b6416b83cf12a2254c4aa835b099e252a440cb59089e478c584417996120bdc18282d7019e0304440417582ea05e2441c659251905e654d8f7b161105d653e8b4d06020bdc1f98b0905b20b5c0ba8b550a3a23e44788351120505d618082f714fa0fcc5a68b09021a2bac16d830505b20b5c16e8127116623ac47c88f50f6e2c9c0ba8179004622d4441801d02ca00b406548b386020bdc53e83f3169a2c240868aeb024e0c1416b8b7111e223b40ba8179116622040b28b0f01952dc61ac8b2706a209a446b4aeb85b20b5c44d889906a2227253ecb0905ee0c145b88131088e2cbc80d8aeb14fa032c07b90ee96e32c245aa851d0c6e192c23f891e96cb0a147be4b3f811603f259dd12715d52cbe2588980961f429c0014b058aaa2b2a57ec11523511a263a7874b0d121bcc1894a3d8522098451e4afb8aaa390a56ac43909b52b0e1968f76952b111457e4a8981fe3592538c45d2211291e1a2920b047e10ec7dc4a4584ae416a520c10d05c2028204cc54d013128f62588129171127a633482f093cf097c98b49e58296020421c80f28dbf099454444918a4a11a211dc43b085e430a0dfc7f503721fe2057c0af0921061e17081be81c3060c7d540dda24e31a2025d05d030e012c8698cc9005a0a44041807f087604ec0a58c690952022c06e80e102020cf465082610485061e0258cb7009631fc0c38cd104763334304846b0dbe332211dc04b18fe00b40608521224e1274634848319c608ec22d8417260d1b7e22e910c8383116c20b81c1260d061e0c391a300961b7c55a8ab3052248aa36fc6df2219270e54a8a9306251b7e22d802d22162b5c006863b852242ba2c0c403086210fc2ff8b8d0bf90c460108cea830f443402591a3196e0c4402591a308ba112c302861f030d0c46188821f221616041249097158a19942b1853f14790c46148910b0b02092422d8419062116061489049221642bc0fb84190b0108ee63f8cc9047632aa158c44f19910a563098cd484771484158418788c6061c23585251995061e640901518f1056e9208056810b03fc6c3404b8096056c0c3808507ce08b40fdc2912671061e11d808521a6018c0c38ce5052905460a881fa852b3b5483b8ede830f012c0ad8085045a08ec0168187052a013a1eecbbb177a0c4a14ac02d221a0a4403f87890316060c36f90370c8618c423e4187801a061c1248a3c830f021400592df001a00b414a910d052210bc21c843b00fe091c80386430c621a7c23e92fb030e136a1dec6132029065e0a581968477012c885815ba092106206dc27b07b902ae13d861f2615021601680630522443421d845d00fe08ec1248a3d001a06b405582291ef60a441248243067a04ec822808501b6359a042c249010a056c90589e48157092412183bd010a411416282c1009e0ccc05581690626482c940861f167e095c5b2423ba092012c20c910b13cd012e148804a82ef184c720404b805a05dc14a89c30476290410b822900fe054431c814b010610ec124804b21a6440c51e80850486124400681af2456401c028862f0cf645e41f3818b0306158c81b82c70c0a18ec522854b13d1291659a8b2f26322cea31dc23b049205dc01682951386290410b822900fe054431c814b010610ec121900707ce0b1c3028a3d001a) (ReplayFast.packedGroup 6 0x24a1a0c3ad0681024e9448927065a3194317830707e6063c0ca928909ae247c4d6832d18ca18bc18383f50dfe0fcc0c480cb251212fc04989b5142e0eb406c83630d321e843b7879f05da193c4d74093935a12fc1968c650c5e0c1c1fa86ff07e606240ca830f01964a2416b86510d7e26ec2c78591142a0d8c7228203040e385c609832300420bb431a866d12c2295c3988092942b4a24196912f142926ee37f84bf0ca21dc43c6879911ee26be1b1928c8d7f26bc4dd83ad01b20d8c34c86bf251926b6632862f065a0c1c1f9818f251222824d1c02d00fd18be4d18c65251218bc1fc818f114126ae38b8705135507160e281cd047d18be16b862f06163e3454e49a3865a268c4d641c9885e2b52049c0f5158649047e784e70126021403881c9003a10dc21e84fa935b03d431783b7135a032c6d080eb01de005c7df4cbb997647546574da181ea2b0c920808507bb008c1ee41d783ae249a631c1171c8922ee6d086831b4d139e217843309f5138e27384e3118e138445d492d98c639fa271c4e309ca24b2317c32d0c5d26b619683b50c5f18bc66b4093865a024a4cfc32d1345267638589ac9337266c4ce8701133d269e38b89a698cb0cb4068832d05da19b43039240957b319464e81091979268e0ca80ce8ecf069c0f0462f8c5e0bb2042c7671346046404249a38ece2af24d0c105023a368246ac43525810d8644a889b06c222aa1afc8d511fe0d7c47148d586ee0d8c46a496f9fea39d2273c9351252139c45e496d8cf619f43a2496b92de26844b5858512d926862c889a092df25bc4d285871345361e33e83b919ad2a7619680ce827304e497a81328ecf045c080876681270bb431a80928197032c9204975897e2112247c11504b21ad46c341d7897e247a065c32d0766075c1f981a904be032a205c4850f7d075e944832d05da18bc31a82d7076606544ba823d03ae073466b866303520344191805303fa102c48f891d092a2492205c40b091d25d61d9832d05da18c4317917d0cda06a416b897500322a7406849758312063c19682ed076618bc66b863122fa03b44ba80d09dd71ad408d899881970cb417680cb0cda14ea751c4a50a0a4a8c26085d52425044e28e81131f0505f60a0817c9d03049c87244b98b9a09ac89981a90bfa17fc2ad855318561a7c7e5864d0972110a73ec68b1e5e19742fc4e7988a244c48ef84e308c919d633a83d88c8f16ac323458b8ca6162c33943dd84d20f72350c6a10de9389e22284ab0d9e389a721c1f105353876081831a9bb31954894911b0f1936a62e682428d4f1a9c4ee441f87fe107a6c5ca0f06a228926c3d05f2691190631886410ac935d627881689adf050409e8da89acb16942bb4d63837238e26adc30705f208c2284c4510a11348e0a58faa99ef03e47ea4cf3876e0fd2677c4a7172d33ae08491bc964f1c741ab83d50eee4a2a35fd1c10f410d562c781b906a91aee0f88b268c571aec31586be99cb0b5c195831299b71c9c7ac4b6d88922db2641c201040e38e2592c70d16492c262228b0891070d744414c7b84be4d1a62ec61125f130ee30892e8986718449754bbd830a3a8a2cdc26f0b352a6e5948a9a93cb27947754981825626025ddcf3b01ad2ebe30f9146975b0c9494240b38166440258ac02516291a76220869c807f43f401f4bab83c242740f24ba981ea130a5ccc08b25e12e5e28a84c2971b047c95a4b8989c639fa5c3c4512329114e2299194960b35d40258cda84ff00cc13f45518aa22c125c2c2710c012dce30f86cf166e2c225b8c447025a3eda5b6c2710b9a01b4221800d01d209125b0cc2b0c012d661e88e8696ab10ec2fc436ba1c2047c1b54b4d84922ac25a0c44d23152cf612a8e1c8f23099c3c84b3b849a416a598c3c30ded2cbe02586d8965b0c641064a6d801600440294a439906290a517c013001a014a515c24d04aa38c2514c945145e28a45368a2a945f1c243888703145d29b6391870d14d928ae3848701145529b638c8a6c964f0f045a04b258e021c2c5124b1b856a0cc47cf4b0d88922bda0bec50f02f92c2636790d095ef047c80d4aeb82364662574cb3709b12b9e25b83ff256d2b6614289ce958300cc20882d500a5260e098924492f3033443f4973829e406219ec33d20b1223600f92be8077111401d4359809602521aac71911190836171916704190d4e4b9835506b225e41a9897a86b30d941ac898294632b045188a230e222992518c70f0e4a28c2560c7230e421c245134abd9936040c62e4aad9d9a247a555c70112112a8604183c1010113be2778ae918f513be087810b197913ae27784eb08852a7601081e1065616541918fee9537116c5984a97820a2a4e1288066952311cc0598092950b008c8b64a83824e40ba466c8cf119a0a9c4654a7f87720ecc3544a7d804a00d407e4a7b85b60b6412f823e8a9318248bb854894f300dc22d841092cf04ac8734889896e0b6416e888882eb09dc110855703bd03f60ba80fd12ce2aca53bc12b2411279616d82dd07fe49324ebc123165d259e4b380649363012c001498185b20b5c13c83e7073122260a780f288f70b6416e89e4804b009414e88890006222423d8025053a05e4124898100ca2ab24c0c0250c2226048b98abc93031484012861108d922264a8847b004a0b648998889153e))) (q (q (ReplayFast.packedGroup 6 0x2e605c8e068637272c1fe865d0e950c463bf8764860b0e1c89b43038d423d642ff42db845a48f215bc28502621b6c574423f826248220c4c189006200bc24f418980a2014c10d8f0082cb114462a40ef899611da06bc0fd01de062407782b71cea08fc58a85d316ba192431b8301060a035c13c85651666153416d8af120ba2b340b2813d117d0b6e16c82dd024a03c4219806e847f2d744c0823e856f03bc2e98b5d056e035c599826311e1035e06b8b5c856f03bc0c4c31116b903be5ae8025006a2acc0128b5d177626041318b4311e22da202ec0fd00ba2d745c780250312222401a8b4315fe2acc00f89811f4a2da46758b9c80bb2d7402580ef171e2b7c5d180fd00ba00d4559801f12aa3e945bb8ea3173908fe5ae8035154905e608c907681df00945c74093852229ea03bc09304920ebc03b80930492000c0bc4077916601dc04980fd047e03bc15b8b3304b239d482e8fc113022b345788b15234204f48408b80856f18dc324855f01fa0924322864b004a2604683904108fe1b9415b825916d10ade5958b390d6a2962077c07701fa024c16d80ef14fa2a62077c09300ee03f415b82db004a0b6412482d707ce0e6409080f501de472c181830105ee0c1412d8aa90636270a11fc0fd00ee024c1248621047e0adc077802505b72ccc12d8aa4847f188407e80770126092411f802501de0e2c5b4423f81fa01dc04982490c8a18dc16d82d905ae2ccc12c8e75047e0ae41cd91a10db90ade15b825b04ba2caa1c5c25916850ade54c8259153d03be1f382b680ef03bc03b88b501f90c460318aa481df22cc04982490c9218dc16d82d905ae157407781de856f191431b82d905ae0e6c1cc812f0db9075e2c18d6281df0adc11f409381de024c0eb905d15bd075e98f8b8e838b1ad4927418994fa0c4455940ef80ca2aca075c75d0f2a1dc2049cb8f0c0a024c8b98ade812703f42e980028093009c228904f11d6101a023d20f133e0124049838b06f60e341968a9d03120f7c1f58f4324f6076c07781c5008e03aa0e2c4d70cda11f4200847116fd03be23c82d7065a024c1bd838b153a06241ef80491e86072c0ed8767133e0f9c1f5838924be11cc93d838d1142071473881d716ae3244191805301de265445185ab1cbe1a0c45440ef81fe35ec7e780ef0df2138a450c2d7065a024c1bd838b153a06241ef80491e86072c0ed8767133e11cc93d89c688e71a049388323003a3dd47e78a90838b024c1c488db012601243b3899f153a0fac1968f430396076c93d83df03120e2c1bd838d03ae03ac23988a081d70b5c0298a6d00620c8c0758d87038911ce02388b912461ef4492891f11ee03642d5801d092a22ec48e84731f9e3bba46dc2ab11b51a8e201843f0ac6159430d86a291fb100421884d908fd228e45189a90e362692451c721134d0fee02588fd07f51aa63548fca913f18a42ab86268d4710c42ff85648c7b235493945bf876a0ae41fd40d3973e034c63080f718ed13e63518f1e8093483c04983890092327c33785bf065a0b5c1a080cf07be18f47804341804213e2024c32d0092033a069c10f1e9d0126049838b071a06540eb809307d60f7c0c483e7032a0d042df80d307120e2c1bd8049113e32444518791087611042e886f709f632ea024c09300920e2446c489f80d2227c03748ff849a38e21a0c99f068123f61db83b513450d06049838911b6024c1c5838d03ae0d0247dc8a31c1917ae10f85ea913f003491d43418ece01242df80d301260e2c1c68911113e24641a0818911f6177c49048fb8b7e034c0858df086830e241c5837b069e0d042ef88fb01de03ac220918e91f7018447c4341927223ec45f87170ca21a641a091c1135d23e66388da289c7138c72e47678cc6024c19688f90d1d034622c841c80930124049838911b5012690780d1133e1d9c2df80d301260e241c5804d009201a447e8e611922096c7ca8e0c91fb0cb404983e7019d1d9e049838b071a075a068c32d01a2024c54e83df0312065447e838907160dec1c6804d009223fc5b1876701d6361c0e28cd691ff024c1c48a9d24be06542df80d307160e3446d81d7114728ac45148fd81260cb447cc3eb019d228e65f824f190d1cc600f89ce8b7f267c049838b071a135c64f838b071a0dec2df84d9086a1e422dfc4410f2113e610a8766838b4b9c2df40d385ae0cb4049838d06f60e2c1c481c51b0e034c27c80ce8bd700847fb805289f32c640ca818907be3c041f580ef09f216fa069c1c51b0e024c1c6838916320e2c1bd80d3032a06241ef83eb01de13e466b85bf8cf61a042718af9174e17ac2df41c581260e341c481c50bf60dec15c8da883af075c450462f820603fc66145eb8bd618bc06c88a30e2e22aa317c8ff0e2e23e22f5c8bd0e2e23122dfc8a911fa036446141c581260e341c4832d038a033c90885fa83df10c421f8600838b024c1c5832d071a0e242fd83070196071430d83fb031207bc3b38c9f0bd60bbc31886f7155a13e684a84e7161613ea0f7c09306f644cc049838d07120cb418385fb0c360fec0c4838b0196071464f82ef0bd618d431886630dee034402485bf0ade47ac27c8aac838b024c1c481f103de0dec11f40cb832a1d0c1fd4093819618bc04981f1038a4902049cf5701251afe3e387b3054a1eba049c32d21ba) (ReplayFast.packedGroup 6 0x11bc26a80f509e6407c6288cc5199e14348a544f3931234e2275c4eb09e627dc38489f291932f4460a809504a2303233fc44b231911d626587271219117636785571e5e1c9c36286db00420754011800b0bee19942f7867f0896117422d9233075e270423a86330996289c464890f194e331424288d0921f03fc08b810b25be375a464c98d132212544c7467f8d9e155c797872703aa003c2a985ed0bea17dc33285ef08860ebc809867f13822eca241ce8704a239c223ac557004210e4225802300162ecc90a847509062324468cca7231a2f42464c44b203e03d497b8bbf206d1c9e2ab85758042108a27cc0951a2d13ce387872113f913ae4fc89fb0e1627c21a9c6cf0aae17b42fa85ef1cf90b6646f88c9054a2342068c5f7075e0b640ed802103aa003c2a985570bda17d42fb86650bde034434d867d0046002c3938f5922d61bf484d86d10d9e1ca498e8575026e02141a9896b09d63272068c67d09f2034422144eb8d9e1b4434d867d0046002c8b5909b263a021480f42d98bee0ebc16c81db03aa154c2ab85f70cca17bc53342d98bda17d400784eb0cfa154c2ab86650e4e0b644e4830109f2110c279890f12211c9e39382f505f2272216cc6cf0da217d433e800b0aa619942f78a6b05b23ccc27c84b909e611e423a4a6b8aae17dc332928e94cf1a6c33e8023001606c466d8f5922d61bf484d86ff0da21b3c394931d0aea04dc04289c113220d4c0b5897c94cb100c81d4575860e15d2454c291115128ae6f6811f1971269619b89a4944f1344843462d876e06141f942bf86620afc3d1458f836e177c32b858f14d61e4c3c6877f0f32153c316908a90170f1c30282af11990b960d4826705c9202634f86e48f17202c38c88088eef088c0108057145e0cb40ee46499f160842315c02f1fdd0ea605283a90ea50c4615a864885c70b8c1888ef087b7177415683db0eee18aa3b5c76b0f15285e0c78fc4942b0ca41c483f2938f00e420a414781fe318206cc0d9028d196e26f8f92841b196c0dc820c938716ac20c49bb88a211a20bec10b02f926d630d86c10bf126960f883988bd309bc2ff419b8a8e17a20abc157033524e632292149243297452f8719144103fe49c80ff12422fca492c52d24f9248649089a48b7b2c2430d85bc9243249408580ff1ace248408b8b2f1b1a2e6c10c86050c3e47547d48dae924b03fc49293051f2236ca4d7c6191f5116f657d85bc924b248408580ff1ace045c4928e45173647546be4925924a26bc4da86171b6126d65cd91c51b5926be6c4861723aa3ea473f85271d0d24964928065049a4aec6b449ada15a18024d3c5cd04de49ca206c6810cfe1032487c90f092a245a49cc939134b03fc6cd499f806a3a1247bc26f0b9a3c8c47b8f26932b24e407f81191b2524e649c8920930329945338719144d24e608580ff1ace045c49c8d8d1b0647540318dad173636ca4b0c0730db124e614e89390086339a49ccd8d000624968ea8b9b1b59248607f81191b49247e368861b0bf5247617e82f902d918f636d863c91ef12b421c855091e310fc218828511d71b1c2ff48db84da01b245dc20700c922e6007843100d922d67c88cec8f431b1c14081ee8d8f1b1c36b8fca8bc3046c35a84c7085217820d6c1ad052e41fa3b6cd5b201d1d5604584a723350eb62238070828f0eb43d081470eaa1db2459c3b702d922a696f814b002201fa450c1210b35222695484c08f2339d44448e170a2a1e446db88a1256a2ffc28a904302c233fc7e18d689143047c45047919cea222470b879117fe012c94d8cfe9147030425048a182c235a2444d0271b6e111c3c8912d17fd1e4682e90ed19fd17ae10f85eb145e2b2402b40558066105c02a476784ca08ec7914765849e39123aecc2b0bfd1be62e6844908851b7639686f68c930cc40f8823086973dcc28092ae85cf185c6fd42078492093412a825106962c847428dc1163e06a432286f9040e00841a082e503ca0b9c7e591591ace480c1a290ab0b9e0e6c32680912639081e1a5825504a23a141268dc10df209245fd82071bba37048308df10c92002c6e28c1a8c934b8c7ca42078c921104103800b203e03d407f91851acd081e10384410d5a19140d48b1f1642079417386dd0c99081e5fd8dfb040e3f945fd46f98df209541a582511d0a09346e08645163e2c8480f875d0cd6193429e920315111d76124825506960944742824d1b821be480f80f50c8a2c7c59091591ace480c8c985cf023219346f88665258d1be612a834b04a23a148308df1095a1b7680f80f501fe359c1a28d208c8b17441a387908697094412682490c8a370c2ab85cd069619246eb434b8dba185c1a546dd8b9a39d4324d20318350d2e2e686e3075e01843cd901f1c3245cc225844f0c920d2c5768cfb0aae00dc7988df9090e10521a5d133242a0d2c1a383ff1ba5192655f8b2916210d2e2a9855b22664854565834706963162322c649049a0924128864520c236ea324c24904a2191432492170abd192e33482ec8c9341846ea46458b9a3c9c6ed45278a4e389a0b4caa102d118de30d90c08b0f02b4067403f818602840da803e8ad712f42afcb9f203d138e2c3879a893f0b3c1d48f0d071911ce19a868c87370f0483e4399878215aa1c6c65906d20b8a1c5c38924810cbe331832f05dd)) (q (ReplayFast.packedGroup 6 0x21cc390887688171c6c38b8870877b0ef4388871d10f50ef643a870710e5032606488350e2a20ca064c7230e3a21da012c40b103e0ef406486910aea009440f873f09d6181430e8e710f621e6c2f644eb8aea13ac7388025087e1cfc21885fd0aae17fc7968065168e2d24363848289d700942ba857d003618ec04a4025804a33541de840b103e160473887270f42203c27586c4901f1cfc24187b089d70ef479680770816207c200880f1ff213aa407cf2d1ff22a3c49c8c088f4303241de881f1bfe3bf461f47278b02102c39f80c9087e10c43938dff176a2edc77288eb0f411c9e1de85811ce2207c39f843f08621c9c2ff80651ff2120c5478a8d0d8d1c9e1de85811ce2102c40f86c59ff2310a2c0c3bd0816207c06485810d23310c77e8e028b030a7406b86c50e7e160421884370d211b16302881f0f363b12348cbc10d2212e2205c57500c6102a2bac0250e4d102e40f83bd004a032441c86c519010ef601283ff081632b44078e71077a03241ff840b1bc20094656880f0f422df45bd8401110215d4752488187fe102c0128cad101e20e67c88e70903f0ffc753480f87fe102c0258d35019237848f38e8e8f43120c738873f01921e84743440b8192203c2058dec8bdb2e4c12682551c5a17b4761480f8192479470247a187f222023aac5770f89102e7bd840a893710041ff87c9093612543d491eb0f7d102e012840b0ea919fe00d800f002a0064937440b804a102c62b867f1971102e012840107fe4474665848b08151d5663580c9224e320239fc025215a1c9e1ff8cad019232048f28cb889ff10f421b927109fd07ce0f9857a8d8b3bf45eb40258862003c03682630862003c035806d004a03246f68e7124c61ee41e591d28bef203c1ae881e804b17dc064802507fe1c9c6f04025804a0a7436286268e6b10c4007806d071e01aa393d25900491b16064829d004a181436283f911ea3a1a362c00f07fe2b645b280f50f36254c74b4025804a1f1a33ac51d137500963088ee917820a74064802511e23a1c1fc88f51c09115622a806508ce0a84782465381fe407a1decf2d1c4103260648e710862003c8898cd50cea194c0648e71001e00541ff8b4f15ae012c10f8d5922e618141de8e41239a3a1a348c43f086209ec4754675819239c4218800f222615f40648e710cea025466a4649864a192233fc3ff195a10f421b8e790696332a33ac0c91ce2005421b8f128ca70ffc32986658afa10643dd465387fe3a3c3298cb9019239c4200801506b2025420d915510723ae2329c0c90bef39c4218800f222503260b78431001e03243298cb91f4a01ac7588a2b025617dc6ce4653819214e4329843d086e19945eb91d51996434c1a58c568ccb032429c8653089a119c0078fa50cca18448528ed68ccb10c4007806b023e14e40958e870192194c22684ef24ae18448528db48ca710c41ff8cad1842407457b901b1d2e364409585f789de3a1a29cc3ff007a14e2064c0c90a9f0ffc29cc41b0f7503261ff80c91d1e17d420080190a7247ac3df901f20c2121407f8eb112e63ae229cc01521060f967968e2c819317d43dd843f0862006c0078539019201343d7854f0f9242d42d785b50e7e0f943da87c30f8e17e40dc86111c7d153e3dd85f50a7201343d780c70afa3cb40328251055205ac3dc80470f6914e63dd857d001e005402787a924aa16cc2dd85a70f8e1f0c3e487c50c2214e432983270ce61e4c3bf8f2d0a9d17d63dd83ff083117b65ca829d0802120c2bac9390f4113ce30b8ee689df04043aa44eb951e310c3d08c0888eb42b41d1445d801e0054932441388f21ef21dec6d9043e09ec2c043af85fa3d821d5c03324950d4e090814b0b350c6e1a2826f23210c5628d92b285bb0b74048921485db0bec176921a8293052485b40d18aae15d40684225889e0ef2104c6131ce103462f781d5041203441128735075d089610481d50aae17b42fa85ef044a39f44e0420981a2140410480230aae1aac1a98315063647cc763431584120084011800b0aae0c521a9c0d10046155c3558353196614049a043538412155c75540d18412008c2ab80d106a64cb4659435381a2082401080230016155c1a98315999a0c5480f80f509de3f4c4ca43538d560c6c65e8ec7089e407c08b8e7708ca1b442888ed286374184662850511110c56616906117a1076e39b847281a308240ed85570bda17d42fb85ef08f20d4c73e8f170da2034473a89e3140e0d9450d40d18bde17d42f680d1041211e41a98f170cca155c34883151cfa1bfc18d86d107560824011847903b617dc4f18a071436255c1b28097203e326a1d5ca35146628e450d86170a3a14141d5867486a708240ea85ef08f226f451a8591146d08262f781d50e4e0d4c10483af844a2702104c35308ea117439386cf0db603440108023001e155c2f685f5041212ac221845909e623446288bd10092329a104c209044b154c2ab917f0dcd08261a9847508ba1c9c36286cf0db6034400785570bda17d42fb85ef0826082422184ad075e2ecc90a42098896008401181b1121e089480f8e3b09d6232433f8d2f16de082233fc67f005228ec020490f97a233149508ca691a3407c71d891112361c2c48b441388ea117439386c50d9e008401180090aae17d42fb8411082610e434083af242a) (ReplayFast.packedGroup 6 0x7be03e868883db275c36441e1886a1a720ddc44516e506d608789528197097c52540a788060ffc6b240a38f96025e04b80250146029c440880e812f036401280a3014e102c04b843d0862006415e926307f21f6426c883f06fa03c406940a781b2025c0dd81ed066614d405382bd0f46032c1db84fe814f06ec06c809703da0ccc2df87bb07fe271400a801b0832167c0fe841b107e15f41fd8537138601dc053800f03c21f3433e83b90f4647b4189809515a61bdc31882ef03de06d43d741ed814e1f3404b80d903761eec15f800f002a0ffc3ea41e5814e1f320ddc02503761c543e341bb8f92028e0f680d9066a19ec04b80a708060ffc05184eb07ee0c0418383b907663f2c85a881d105215ec327865f06ba210c24081e48147036419a80a7069e06ec05184810b4616bc85a868f0c9e18c40f283b90db907be636912718b5079643a87f310de219c40e85d90632075e0dc82e28377029c421885901b1062e0f481eb100902960a28d66812f06ec04b80a5031620b20ddc0a50376064c0c58195216a1f443eb41bb814a029c21e8401086e0ffc0dd830906020ee41db83b301920f7c42e88290fce13ec3318493103a21441ae8b8883770ae4052833507ea0b3c0dd82b904de189a0ddc0a5057222e416881ef014e10fc21e843100360914106837f03ae079426c87e110ba200440e8867097e06ec47d42cf8572029419a83f5087e10f4218801b062e09141bf84d9087e006c179843f086217fc45c8025014e0b3c0528019074207943b487df10d64b0c422871b0ffa1f6c43089750bbe23e218bc2b9014a0cd41fa838f10d60094422871b108d0ae601280a705720b3c1f080a5066a180c36e42cf90ea1c6c42e40d9812e1ee2052c0970f7200943e48717014e006c0078015003249bc0128717062e03d40b7843d003206340ca80ed0f5a1f343d480a5059e1eda052c0a50d320d8c32d80d8862f19fc0c987aa859f075c6cf420d87660ca41bd83f483af10fc00d86a506fa2cc412040a7814e1f2c01287010f91032621f843d06160ecc35440a7804a029c0c5884b0e06211a053c0a70d26062c41b40a7812e009441a8703106223244154097804a025c37487070fe20ef44648840812f025c43d802503ae0f1c43b8321041a21942ba80c908020ffc891882708361064425803d0b3e16e434285810bda029c40d420d804a0f1c0eb857503ae00941e380c907fe270a0ebc0971096062e2008870814f160c0f583510419025e012871f0316029c04b880310ae2cc43188f6703ad025e04b818b059e21cc012871d108d029e0c58025014e0c5c4ff83bd1192210a18bc0250e3e0cea0ebc31703ad029e0c580250e3e029c19dc85725060cec0ebc1d710a60b461e282d08677009442b83178b6a20ea0ebc5450fd6006c0078f490ae6078c40981d710a90b3e2008661062e1f7423b40a7859e029a168cf0b0b521b12053c18b004a1c742018401077a201c3f1873f074e213433c80a707a62184785865f0fda0cec799831d03d20a8c3e9882302e60b441ab83a91e810f4e012871d107a12043f690b5063a07a440b81b9093d0f162f885fc862f10042668878859f062c0f6c8c90f75062e01287190f91028e22e841e812f025c85a80250e32028c42484010cde11fa051c0f5087a10c420088ea812f0dbc07a80250e320f1c21e8431080610041ff8811097a136426d885b01921fc440c8839059e0c5c32c80970f9e3d7c427847d0cf218c43358b3110c61b1c1d383c50bda3d7419b858103da028c3a987610f2e0e342a686bd0d32448441240a38146029c067818b0fc90f161d38679062e0b3c0dc81e905460e343b087630ea61dcc05180a707a61f940b783c51ae92046012871d102211e44238873919220da408c71908f221223e8c811012e1f4242dc43d0862100443884da90af215c439872510b5215e38e871f10ad20e621e801901e220e407647f18fe21c64386887a91d71a1426d469b8cfa1a6c03b8fca91a3100423b45fd8806197c2d4855c83cb006c00785fd03c923261ff85b5083122261e18e428e7f10041ff873e910310fc00d8241087e006c59886a5048921e633084768fbf100c32f85648fbb009421e843108021f7c26d87190fba21c6330847c90db199c23e486b887a198447e4391887e006c1c84859866a0ee430186f68ff317643fc483f8862003c39a806d057a0fe23ecc7df0fba1c5c3ec483989e21da215cc2bd087e006c15c8240810b02143d5483390c2177c439481f801e00541ff881595ae2d3a407c80f102a2174380885a902b1c2c38b887a901f21dc43c870510b10bce1bd824484230a6c120420b8b6a1eea0dfc21105e6082a0dac1bf036a06dc40a4803900621ec389885a90071c7c383885c872b0e5449b40ef8cce03ba3f8c8790e0e21da3f7c43f086216dc2d885f887230e041c882448fab013c20d47cf8faa1c643e747a1887e006c7cf87a107e91fa658d86e68f430ecc123478b85f63ce22b9c40307fe15ca39fc4ed09151c9e33e869b1f950e3618b838c8d8f1e2c40145ed8bda1fc2362c4030036003c8c086918cbe158a2fecf0b03b916062c0886c8bdb1fa438c87ee8b0321ac38c882e8aeb20ac41f8719108113ae21f843d066a29fc1fb40c9819221cc43887191061102e205885910b61c5442b440b8816))))) (q (q (q (ReplayFast.packedGroup 6 0x21400d800f03c610fc21885f9037e01b415d822e816b1ebc3e382af0f71029e042800f002a0ffc2a7803d00a610642be85af0f96168c05387af0f6a1f0c06487c5063219640eb40a78fda218440b88690372195c0f58b2c810b0c743e58085016a02ec04287cb063a029a05dc1d1019102d604285d30f96025c05d81f1063a06fc2188403001e0ffc06c831104620ce418487471dee02d4171806c816b0c743e581bf016a02142e9817081b302d404285d30f960c740df80d902e30a1c05340d9810a174c3e580bb063a06fc218800f002a01b411e819501b203542d983090afa01440b883b506f502d605a80bb06221f2c04b83eb03e206fc1988233001e005421b81950b66481493f41958f960c740648084816b02143e5831d016a036406440b5816a0ffc3e58097063a02ec3a384031dee02142e98309054d02d605d831d0f96021411e80a78f8e17743d84085863a10fc21880a70bf217fc05a808506560762042c0bb08620c7421f80a70bfe08f43e5831d087e10c405385f901b20e0c04280bb012e1d1c1ff84031dee0a9a05ac31d087e10c42f480a7816a10c400788db016a02140ca832b01764b241ff8403063a1f2c04b83390e8e3bdc0538309039a0b8e11e82a78f8e1f243e2858502e1073607a831d010a06fc3dc87c70f620ab480f8c96832b02d41a780fd063a1f2c04b808505c6029c37f80bb03e20a240df843f0862100c00d800f08020ffc119819500da1f1c3dc87b1055a09141a383451c9a325c72c8d810c9a000c22686871a321f24930918906420f6a0cac0b5069e021405387cb012e1bfc05d831d047a1f1c3dc87b70d320c6c3b7879f25161adc3e180d9061102d605380bb03e206fc0ca80b5046506567428085014e1f2c05d81bf0862003c1958301047a01b40ca87f706d21fd205ace85010a029c3e580bb037e0a9c11e80b5039a49dc180c3070bed073621b8015010202ec0df831d0f96025c04288890e8d05c604b86ff039902d60df80bb03e2029c15382310afa03f418e87cb012e0214171800f002a0f0405a85bb02e10a9e218800f00da08be0ca87b082e30c240b841cd862e1ee2042c0bb03e206fc0538331046615f418887cb012e1bfc18e843f0862003c00a81cd0bf217fc3f785b30f9201441c587b5010a0d3c1be8dd90d321eda042c3b5001e0054028837b087a00641f98a17047a03c45848084839b07c411741959d0a290c4ae91d6814f1f2c04b86ff063a100c1ff81b1014e03640e881d30f8e1f243d887b506e605ac2be85850ea9029e3e5809701760c7420183ff01fa065415381cd014e3bdc3a342e38cf619f43a341cd8362025c37f840308021f1c3d487b90f861f1418f86571de21e043be877f0ea21e343ce838d0b161ed43e48663039a19ec32687b10d2a422a153c43f063a10c42fc80bb03e206fc117c00324fd06560ca82270a9d065619f87ba82e31ee404b86ff047a0c5a064c7c30bb21f1a05dc31d017605c40df87cb0f9a1ecc3e387c5012e1c0c1d887a70f0a1e3c33b87c301b21d1c3a287c90ca216143399129064e1ed43d482d703a619b40ca86a30192285206cc5b105c502ee18e80bb0772036437982a70e561f2c11787b8854f19f405d8301080610041dc80d90de219341d287ca81771f2c04b80bb0e661cb419d41f389de35e20b8c40307fe07ca05dc7cb012e0c740df801b001e005400c87b90f661f1c15380bb02e208bc395926f1cb6144c734422f8f661f1c15383a70f920c8432880970dfe426c3db8357164e0f543e1877505aa1e3c3e285850ce505c60df87b9063a1f1c1538b5d012e19f420184010dde19341d284f10f5a05c43d58b910f7902ee0df87b30f720c743e382a716ba1f2c04b822f01761eea1d2c31d012e1d3c33087bc845f1ecc3dc831d0f8e0a9c1d38097086e005404181bf087a10c400d800f003208bc1d2926f21361edc72d8e6906ae141472282bf1cc50e9604b86ff07fe1cac3e4865106420f643ba878f0cca19ca117ccfb037e372c5c38dc8817719f400a801907fe106420d83a5045e013427884ed01750e9618e83ff0e9e16ec20c43a188020ffc05b8492870719643288818863b0c742fa437f877644ca1bdc431001e01ac39a8a1686a307c493f433f87fe013420e433b8036003c00a801905e50c762dc87ba86371a641d28357067d0c5e3e487b7064219cc1d283570ed50bce24d926e85c710fc218840305c6197c0e885ff0ab90aee15d87ff0ff21ff215dc8330bba176c43241bf837e0aec116854e85772d3c1ff8403037e15dc3e282bb0f8e087c17985850afe1f2417187c285e7012c0df821f0f960aec3e3800f012a333488c80d51dc617643e142bb887e006c15d41bf853a003c00a83ff0f5e1f2c04b81bf0f9207a43e38621102907a62c881e90a720bca0f4c40307fe07a40f587b31dea1f120dfc097053a207c31081b78f8e153c2be87af001e005401e80530b5e168c3e187c50cae17640df81b703721ec43da8317036249da18bc38907061ee43db831d074a2c9a0dfc759037d0c26201864f0cae19442b2886285e70c94179430786d20d5c40642f3841e3d4c5d642ef874a0d5c1ea42e388061a42064c3b901910b462e6831a859f172c4da42bf825e249215ec10319dd0ae6223898283b719740ed40978d56025a0fec00d2149) (q (ReplayFast.packedGroup 6 0x47243cd82750c0a18347688221229a3b620d2cb41071a0f3a02fcb411b4a2d041e7805f071a4b840a141a39a86012c61641439862012c6a3405f879e2d041c6808b053a38cc003c02b089a472402f800722623c1426e81a50346050c145875f0ad10f6e0d4822e87b3022c72843d797de468c6d543d589de2c0c70e43d3a3aa39721e7c3cf003e2d048528ed4879f11e420291e8878f05842778e1d0a3639141f58e70878b1b3c4b685bc877b186462243b984e217340fe8b60876f09c42e681fd0eb90ed67bf8fa68763096446e43a98a163b221d3ce191cc50e962028334874334645f28f1b1a110e6e0018bdc872f1ad499d877a872712d417143919cf20d2c734438f968a3eda1c6d1751cc50e2e57d8306870712c41c143898b9a09bc793438382520b421bec0031a9d0dee136873086570cac73883cf1c890dd63088c9886e31e44722436f936233621b3c279024a4b3a1adcfc11d090d564d88d54868f26c468441878496061a1a1d05d17cd061e0868186867f0b8406080a0867711242e68f20866b47940f4432b87962d62194c6d10c3617fa0f4c1e91bbd0c9e1a38244801f003c3154325801e23da190c00f073507d600781f48173003c05c431f801e161a18ec00f0df102b600780ac8637003c5b64319801e29c218bc00f0aa10c460078c388613003c8844307801e3c8a180c00f1df50b8e0078442803b003c00e424386860a6412141e985c607a403182e303d2019412a8dd085ff469472242e39c0207a417182ed05ef1b6c179d0ad0f364abc3028501182d0bbe140920085db41846f942e785124872171c1e91a02407a0f4c1e918fd07c64df8e4482b7488c0ad41e985c607c40f48447225a2ff20f8cddf05c6374417381f083d707ac8b942eb85da0a6a173c44704e217343cd86050c3217fc3678e0485c72bb48c58df285af184417342cf89663d6a15dc6a704890abe08d91aa854f429c4d842418c36427a117c5cd0eb9083e13c89ce841714040eb41f18f3607ae3088e0083d34b846ef41e58c1a3eb20f1c6c12141076e4d1829725d90766007876683af1b3c8568c1683a319ac7fd418785c2496c0c341cd800634520dfc7070e1a25020dcc4b1255906de1ba837111c506561ae835b1155062e19581d305d505c600783c303e903c64e08f310b1903be27184dc804b0da401240eb84821b8c86340d987d61d3a069c2590ec903267e08d668177114469340a78b221922051c2fd1fd50216226861908cd01ae2ab82ce804b19641c691c30d6d006e0928b64802b2dd430d8640801f1ef406c806b0f72104c042800f09a21ef2007c413010a10f421887ab09aa199c00a80250da61b0c367801b0f6a0d9c0078e8500ee035c0df87c68037021420986c30d9a1b4c201840105ae193417f864a80330e5c2f940158f8201ac3dc80850e4a1c4c3e3869b0f99003e00d8019001e00549378085087a100c20084370e4e19343e684f5014e39fa035c0bb010a1ef4333806b001e006c00a801911a2132c93780a301920be43d040a380360064007801501460212064c0bb010a1ef4333806b004a0fd417b83350e4e1f2438587cc81770e44042406b8862003c064806b010a10f4201801b0802005421b8019053a02ec394873b07e20fa406b87bd24de1f343d58667014e034c32684f51749034e21e80190d3e1b0c0788c5881770a7404280d70f7a199c39387cd0176034c3e040d9810a100407740d3810a100407787bc8193021420087bd0cce134423f40bb804a0214385870f0f921f1c10581da814f029c06c40a38e761cdc1794097812e395c62e8eba812f30ec6198e6a810b021400780150a9e013c0298097014616d493487bc8147028c3e440b5864a07ac2c480eb041d028e05180850a9e006c00c800f002a49bc0279271092a1efa051c085001e00542a780a300a6025c1ff8743138610642be859f019202d43dc80a30dfe1f2c32887710f261d6c1928085001e00542a7804f007a025c15487c30f8a1ec405d835523061eac3da81b107264902064c0850f5e1f2c32880a30dfe153c01e83250ee21e4c3ca875b1e96083c0f5818b105e217c177858f104208f43fd40bb86de1bfc32886730f2a3d2c3c687990e5e1f3434b83d7021e1ae2053c4df09c20e843df40978176025c93c80a7010a06dc3e540bb814e05c205ac0850f5d029e04287af0f96025c04280b5065210fc21887c70d7e0aac3d8838903b217e4064823d1d0a1edc1b187ab24ea1ef204bc1950f96025c37f80a70706021405a80bb0afa10f400c87af0f8e1f243da877105561e343d8879903721cd41f5838f06fa1eac07887b701a612f444141b9810a1ebc05387c9032a1f2c3da80bb0afa025c37f81b90f8e0aac3d886bf047a1edc34c8dd9037f184473a41b9832a02143d787c705561ec435f87b50f960d7411e87b6832b029c0b8c0850f5e1f2c3e381e90f9102ee042881e814f021405380bb0cbe003c00a8053009e16bc1fe40bb814e2d3c2d787ba814f029c042801b001e078c21f84310bf206fc05d81951c2102ee04281b8814f021400d800f03c610fc21885f9014e0d3c0df80b5066a3db40f2874101763f8c0358bbd02e206e63d787b503721f0a0b8c43f086217e40b8819581921f2a0b8c43d086e13ec00a801b001e006471a87cd24de036627287ac8177) (ReplayFast.packedGroup 6 0x16c003844d005201cc07786d91882164c60840ef800e407c077805b05ee045c60c4029800e016c226802915760e6c1d2402983e2016c014909117cd07c600380ef05ee08ec722811703e108ee00382f30d9e016c1de879a81df08ec1e78b4100e6001c1a5809501de3c621a5c34b1cc50f3e02d83ce847708ec003806316823b5411d8b411a8e42440144401833a06844d282c6847707c411d80071682318c00383a780ca094473d439b8b260e6a1d2c00317c908ee11d85d3089a000c2c9843e847707c45a0840b005207640034089843e3e3a02dc007010a018c11d81f101ea0214014800700b611340328249074a089c07f879b0bae10b489891df09464abc09d8497011203b21d2cc3322e508ee0f880850ba6001c22684050b26042c0f491d507420732042c007010a012c11d86d886ab3d4490c423b83e200a413b8007080a042c0f48029043e001c3cd83590c0a184c96e914d1c7507c680f8006810b02140f8834b1cdd07c61aa808580524aec11d800703e202141d284551cd50e9611d8085236a39ba042c007203e0bdc17986cf00ca120c0428c6283e308ec1aa81f11cda001c17986cf010a3b9a0f8c00705ee46d40f8434b88aa001a11dc007145a11345a083a683b3485c07f4049888a2ec201dc4ad2429001e8f2840503d2001c01d8cd103b208ec1a5840700922f521a5c00718aa114c9928cc8847700ec003844319a1076601d800719a24a5c666403b800e076462a823b198200a401d85570f36181413591108477076400381d1a572315201dc007156a174c07e8029199a100422283a504ee1e6c22986050c264abc6648cd50a0212ac898823b069600ec09d829909ee154c0e843a5800e333400384770f350e4e00591e08533172c1c941d9a5c200a40ec83a5257610da070c52d0c3609041e2843b01c1081630d920083b310140f48007040a07642be840503d200a400383a5009600b423b8ae5053218a466a8f6b20790a6626f8445080a0a620ecc40503d2001c0ec82058b8e0e920ecc00725563302014c1d9000e322c014820508ba00a42be844d080a10648ef8465092a125c48b888724d2243222ec1d9000e010401491b503b2117223bc617193101060208bd483b300a48a29061092211f42408477089a38cc71b84ab03b246bc720448188ee00a424092951c7912465c3848188fa11dc603804b1a1511fe6038d0b21a638da23ec4771c2646d4014447788ee081401442998a16121414c4477805215f4202841908ee1e6c309901f01ea042c07f811703d248e42588b0905ee3a1a23bc44d005238642a48c41165e39ba19ac32f0e9d027e045809e80534b840148007191600a419a8437800e333219ac029066a0e9220fc61d07e7099423b43a5800e2f5219ac40500520cd41d28007089a10dc8c5804107e64b6c65f43f3889a46bc21b83f3053a035c20f434b8956427c21d834a886f001c0208407800e1e6c3068f0505121e2466a404180963152014c44d086e00a420392af092e010221bc44d080a10dc8f181e8886f0e941ac844d231602540318065049210dc23e8c2c886f0e9404a8437203d11f6617861d08ef1b7c31d829100260b1c041807f07ce2b140a590d487170e2c8884437915203fa1d2c3a5086e11760038c9888870dd43cd4437886e0e947094437886e0e9403282571c8a11348c582f71cc510fe8c58d12887b47347224437874a40ac73743a5800e0e94645879b09d210141d28335000e0fcc66684370803001c2268400886f186427480fd083f001c20f4431a3aa313a20fcab519aa16f407a8123025e31a48de8ca08803462c66043f3800e33421d2c44d23160e947968e32874b3cb41d282f30d9e1e6c30c8e40874b11342c98e3c87434c1408b932f1c890e4699780fe853314b436789292532122c25684d282ab0a640aa89a280571834248400780560e440938006805700ac817839080570e840158007080a47940f48fc31a350e861c883a50722001c09384471f6e001c20283a1066a0e442028fc308010e86003840507e600ac8ba83a080570e44003802b0827049c22390e28803049c2588271063a3dfc4b9845e80570e4401583a5a03a0e92015c02b082610040218c40882700ac48190171821102e0018d448807047c84243ff836a07a21fdc01f24410e465a08391000e101419a8fc31a8d0fce7e183348723101419a8391000e047c2028479256a47a21c8d04307e6001c6088af7085e10cc1c843f3a2ea0fec00383f318822bdc21784331cf20d2c76f43f3800e2c341e7cb411861017e1578c34800f017c00383f31b05017e02f8447080a409419a4007a3ca017c223840503d204b4811800700be10140f4901d07e60f3c2e992e10735001e045805f080a07a409683cf07e6111c0038fb71c250fee0159016879f479420281e9079e017c096901d07e6111c54290e725c2303a1e7c40503d20fcc02f83fb07fe39141e78a7707f90f3e02f901d07e600ac1e78401a02e303a1ffd1a122c63a121fdc40507f607a21fec0031a310fee080808b00be04b4223902307e60f3c8088e1087e70e942268593053a0f3c00183f287ef040445343f3879e017c80e8c41008635521e7c05f025a017c223827121ca003492c838d8b9a49cc117428b8c1239ba0d2c51d03d1017e2028335079e2d0402f81a5089a))) (q (q (ReplayFast.packedGroup 6 0x3447e340ed9d9a14bc25f40858c26025466640258a92009201cc8cd0072202c0cc4039920a0a8c4744025804a11142e6826b0bfd009679d8085004a00e43c5927f0dcd00e60128f930072021413b85fb0ab611cc0768e8701e632e44ec8eb081e7001c74b92ab1d3903b6297849e80eb185472d404d8c320824736402584d600e40428025060217ec2ad91330dce0eec17540258bf606c42e99219083a0b2c163818b1e7e009201cc03908920a0c558403984d600e40108033010a071c79b8ac50bf62cdc2688ac115ca14bc03a821f05aa01341fa841507663dd4079813680eb17ec2ad855300423e4c0428541009e005c0e5818f250213fc07683b300ea065201cc26b010a071c562803909a2002400987e90b8102e65719079151d01d625d8075125a132c2888613029100e62fd8553158a071c042803904720f8405c4039810a071c79b8f9300721e2c93f829f1ce239141de835f041a06da01cc5fb0aa62b140e383ed07c200e4211841122fe0b120e3c26b038d07562178b5483a700cc8bf90311ec5071e2fd855b038e1a2c27141c7810a12d407a8376810b0a045628b37010a0c1c187830b043a0752042c1c7050217ec2ad8085088a49cc09788d50606433c952841903a60f7c1f383010446014a0e9c2810bf6106491983a31452074c4e08edd1d7e2e1c6a94085810a0c8c15a86e6877b064c1b04323810a0a040e3821d0aca0c02042d2bd0502259c0e3821d0602174c37d83231452154404283bc86470a0410e83010bf6156c172868c860317ec919855b083a101c48c891506022404239854f0646001c75e43018e3a147210ec2810bf6259c2ad83e7238e1bec4ed8f6503a628a41d181210921071e4b38281158a071c20684d10066108a0eac29b0dcd071e1408b37158a0c1c14085fb0ab6071c0ea84731d9a14bc27d41d5838e0a042fd855b0aa62b143458ecd0a5e135473881d5006613c47799031060107562118910838f0a042fd855b0aa62b141f39219238e1bec05c8f710d16108c8bf8a291382137205cc1c7043a3bcc10981d50172271a24fc57f093e24ec385893e8aff24d44988709125d07c661981f08af7146445143db84d60f6a1c6c445071903c62be80f0879f29dc1e74441888a18da15dc4410575102e016908286a3113420543278ba20c9a15ac2b506a115de222900c8aeb00842f5432592a20c922b9c5151f0515a6335864683330a94473404d87f20cc40268198880f107446c4323922a245c2c28912835706ac88342238042088c0e384070b29014e01080530eee0c8a2b2d133004208347e3455d91c2238c38088e48aa33a5c8308cac804b2464477891b12021a5c38380248a9f246448b89150e2a3a3c75086171ce1152613592008a832b9401090c48a7302949848cf08a3b0ab473844ff818e011c90d8f0089f711e41f584ff1ce213ec52844ff88f213fa0a4ca5d0292297a27fca5314a913c614084f109f70ef430b84dc89e328844f882a91399138e27184f10e3a1c8c4a044f1920e1c5448442d99e923d940ef429f853e0b62248c377028f18bc0a3906118d50a7e24888cf053e23a21b0c4f106c113d649d893f0e0224f2278c49f127e1c1449e449f8e421c3c4a1449185560a844654361892224ca1afc35f06c10dde24f83bc836f13c40db88f306ee234a278c899112a0dcc455414d912a229c155889282931c0453040f381e605240a6859489db0074073913289cb0084111832d009d133626684e50e461c444a144eb9ffa39d2272c93b0e1a24fa25ace87096a2274455836d1129138e49e893b0e322412270c0a324d5137e4ef89d306d227aa1b1ca9100390d761ae8a1314020d8c50444dd999e418476944d59242135453187231449135638e871b0e2a288a1aec993130a0d744be41bf928a06fc55589068333066467981a08977266c4d5899d1351065674384bb0329134e4c08b2514c61c1c51144d18d02256a1abc3571b1628621abc35706d20d74508435794060d5c50244cd920a241c384890a88ef11dc65944cb957a26846c481071ced115672f8455192901d603a8e74832b22640ca889a8977132c25d8cc2899704740828da6877b32e48308eb080eb01d41de8cae81db2bbc07644bf946229a452e870d144112ee0848c6a896b045c08d8cc2893f407c24f44b3812a333a24fcccb2556330a1b2c49f0966283c1b28a2489670dcc1b68a04893f27544fa836913c1126e0808d78892f147c73844958236130a249ce0f04a239fa248c92f0e2a24c20b4c505229502060b48080890732cc6cb8cf71d650ace30b8203253a0acc73f40db81b615043a344818a4a144c74e401b803e006a23ec14100f511de7558ebf0a0e3aca22ec1190985095e12b806488ab46246bf4453886e33fc1288cfc84af114412b8a8708cd082630b82088887046c83b443f886e38241288e14886f095c1268e448817113c2288d2c880f0c8c047801c864f09bc1934405897645921e7c44904e20edc08f806e876f11241db40599e0201621dec10918bd0e9600f8e8087370a1493940a5828202921a5c24904a249cc73a42f782420b42179c12b21c10a2e7a48fc684bb39d41958ba11b9108ee3048ed083e30a2c73540ef84ba0954722405b8aae4442003d2e1000d00a61f381a905224b144f38c7b149a087421d8b6a800f) (ReplayFast.packedGroup 6 0x3a0a127c3011d5e000c106832305ea0c2c191820d0606093c011826900da10d47e482892172008c134806d086a3f24144845708fa2fda127c003049e009c88a90731b71093e6008bf7049e079c0a08e7504da3f040b388ae86470834181835f094a000c28184c10d6a0c8c73a435f86be0834185830306c2129485c85030512130c07a838e86c32bac73a812b1f820e3c5f6828921ad0d7e0018d3d06160c0c1af8e75041a3f041b08c0123ba35b21b0d0e918510d7e221820c8657046c263430b86163aba191cfc102c2337a185c20d0606129428184c3098203d435a91d3259d05460a88f6886070be4180c20d0c22471217ccf91196d0bd687f8cf085d714b409783eb01b2473c93481a085970b2c65140d98a5a1b4c06c42dda1360e7216cc02d1e1e020a16ace8b1fae34e2168c10d1291061e0c3925d1ce90b2e82d8e88832f0fac0cb42c5838e32da15bc02d00a10ad67968e22853f14bc4ac4293849e095464240d381a60712145c1671ade26ca13fd041243d09f628a811b099108e626085d5085908de20b827e8447001c74d421d88a246ca106ce691dbe3adc00189031a99041e00f841713c903c613388de816f03fc660810318d102060788eb7041a020437f805b03fe041c07885251cd2186405b4107841a07fc04080f100b61bfc299852508921bfc7348619020e0a14849822283ff020407881ff1962395410e82138b9a0d2c03241ff851603c411b821303fd08de02d808101e231e445d8dca810303c475b8293046e09f422280f100b608348b48525088a1bfc4d3827d047215e400391191d360024040429381e2083411b828b04271bfc02d82131cfe4b64664428b81e2016c6fc8cc923e236b211bc0f1043a08dc1064283a2e6350211cd14b1a9908de8d182239d964a9c61b421d81e208340ff8ea9220a32c20ffc0f103fe083602d80f11bf107fe66481131d9503c607881ff041a0874209892a8443049c222806e843b083407881ff134e39d496c8cb6842714d454a42119ca64184647420d83fe03c487f8eae832b065475741ff81e2016c6f540b78a6a02da0facb2916f102de0fa81068103012c22d917b1ed2020414991f505fa02dc77682cb23de169c11b41f5888a0ada083c3f906562882076c10f2119016e0768eb700b6041c0fa80ed0962001c87d8e9a83eb041c07681f5134e39fc0ff8619199208346d641ff81da041c0fa81fe841b04b41fb41ff9cd2458c66441f581da016c0ff8e7f201607d20ffc9a7020f016c0838fc301da332407681ff1cfe276476541ff80b60d4c083c0ed00b607fc7548d951572041c1e78cb0820f3aa40838e7f0d621bfc7668b52820f3aa453b8cb107e639540838b3b1c49041e53b8cb1020e492489941ff81da07fc73f8ecb1b5a146c3588109094e13120ffc0ed14ee194c66441f587e639a20e5cab90952364a0c5d0611ca5052654d827b045503b60c581cb029238ac07683cf196d05260a4818b039639d479d81dfa01632da0e5c9a703163abc53b8195a0c232da0c5c1950293016c0a483f31cb505260a481df03ea062c0e541df80b605240ef81f51c26111406b8b5f000e393c22d84b883eb0fcc02d41df87e6398c722850703970f3c64c4149934e016c1f9814880b70f3c02d41b7991e062c705405b836e016c37f8b8f1cb632dc01281c79e5a38aa0dbc05b01e239a46a681998c3245ca0cac61906f1062e21b806482eb4ae47314149a556398a078c44f0a221192042c26f0b9a03c4537405b879e016c65b805b19921444158846480b7016c04281491cea473437f829d01ae00940428e2a829b09941c54085836602140a691731a990536112809482931bfc36d8ad1025e09ec1f38b4b0d4242d4514405b80b632dc02d814798aa4ae4660405b8dfe0a7406b802500b601d2079cecb2572353203ad0611cf64734719405b80ea0a7406b86ff261a016a076d1cd1ce901d60768075036632da078c121080a0b42076c0750afa025466080d1a556332203ac6ff053a035c012805b00ea39d423b80d1239a03b203ac6ff010a01d423640ed97963c9462540d19c4a32142838e2280b7016c7ac83e701da016c36b868a80eb2c1c288851b1a8238bc7928ec680b7016c1428ac5166e0c7202dc02500b603442718f9306c20ef40c684f504de166c2ae804d00ea32cc47f845481a3009402d826f0bf6197c2b1868d0a7e14f417d82f90421016e13d83e70bf62dd437a8f2f14510096012844921ce259c08f83da804b016c0128f59035244cc13586e70d3e0eec721829b061a0c3c17d80f301e21334738814722220e3406882dd03e9051e899869f04d6051c7aa864b03bd051e1359133242e0e1c0a3814c81e309ac899865d05ea155c88880f103bd03ce1c0878a81730484690405b817203cc13b805a81e702e4110802504ee4c440ba913301e31a7c1c286e0817309dc0799111004a03cc0c586db088a09dc06886e7051a0a3c8b783db0292048c91280b907da2f0418940b9824645bc912828f243212cc07881ff0172084a078c42301e1062e01280f30db609dc7ac81a90dce44440688149099a0fb415a90c482933d1c14540f381e633548308ed881e709dc0128f5922661b9c34f80f307ce0ad47a68f5503bd03ce899869f01e61b8432e84cc81e709dc26681a90b9a0e5436b8f4705b2)) (q (ReplayFast.packedGroup 6 0x462c724406b80d6001c04b85d301fa01ec070813b027202348ea8e9c8273174c07e813b0272174c07e813b0ef2465209dc02d082e2ca47d14139800e1de48c58e9081c3025c07081391ce20bac72284450d9e2d34923413980d601ec039803d02721de422781511e5a11fa09cc09701c201ac04684f308cd038603d80e100d503ce73481791cc503868ea80e1084a112c5898b971a4602da070d18b1d9501ee03d806b012e47540468ee0815f11446a6408d8a5a075a042d1d51cd101ee03580f323aa01ae04b814500d639c45ae8b511caa05e472984450a5a1b3c9688d79095201ec2de812f1cea4aec09c407b8a5a111436792d11af200b41758e750936019c838824902762922035c145041a01ac04b807b010a03fc03385cd069502165c98b95005a2c7496f814b0016023403f83bb03b501ee03d83110aae0384205407b8a5a111436792d100f6079a035c24f041a051404b806b1d9a3ac4252845c80d701ac0e580af081602f404290df1b2502be0e580851c4603fc94940858a0603fc261406b805a052c23d8d231ed211e42178439010a00842ab840b044e01ac572909703aa02bc59182810d96192c1c981aa810b052c7b48213032e388c1268b83248e02120cbc4850a062b7424e8e75017a065a109c2cb049a386a106c0971d8a3adc0bc8eaf0a5a111436782eb25a2079e73a8a971b35051604b814503ce39c20a2c20d1caa05e4729852d088a1b3c9688d79028a12a4729852d088a1b3c96890711af10836109820c810b021473a424fa0c23aa2118d0610569083675781791d6d079e5c9802507c905d60ba8d1a83a7392c72492ef1aed070e2528494828b34440a28d7881e3007c72c8e6101e236048d5810924423a12078ce610a0a129424a835a812f025c007820d23aa396204bc20d001e025c07881d323aa372472980031a2243b46058dc9244e070a0e9c20d001e025c07892ab1b92079c73a91a71fe503c6106800f012e4754078801f1b0a061e80e8aeb1ca505f68e48f7b1b99025e10691d5012e08340078c8f1b92000c0be8d1081e3302c00190431a21025e00780f11ce2323c1f5818b0da614b43a5809700c905b62178439057d04e68e68e0a81e308348ea800f191e03bc03240978492426c3c3407b825e14b436983eb01b21d2c19782dc80732f6c09f8bd8804f001c624400f801e47541064011a3923332007c24f041a003c01380111bd2000c69d9115184d004603d837b000600e46cc8d3b1bd20504008403980f6111c09380391f6e025a01cc0030071025e714800300f6049c69d8de90282007c1d6826d024e39d41e5810d05c2025c48e900505d225ea04bc127211e258c4b28349142901ee0018d3b1bd2050422b8cb519ee366404b8e29059a34ec570807a812f3cb465a40278006003c1278ec3004e04b42238d3b012e3edc7144097a03a43a461340278a5a32d4032824904a23a1409786d307d61d2c84d839e801f000c127820d0646003c0138be119e20d7c05f803902ce14e466f887f01ee03c40988890807346ec01c40278646003c127820d012e009c071c44723b5009e1068323001e038c01382551796477462f40e3841a093c191800f0006038c09c891d02da04a46ae80c110fa042c1b0416d800624740718e75200a0f2c0608d5d110904e60718141018225e2078ce751fda0f2c45b40e3a0862fda04bc003058a00e40b38539012e0ae473a83cb116e3fb4060887e8073111c8958127001601bc8b08567123a00e41868231057240141c54097a5622fda013c09701c633dc85480271795038e0328c5e812f019463a403982da22cc6ad8038801f08341278323001e000c078853919be038c00f809719e103c6001800f19e203c400f8447024e04e47db8d02827315340c340f1801e038e0018b01189501561138054801f003c913892b1bd5025e92e80119cea03ec7ec400f88ae000c13f800f02ce14e41c388c1044e22b4152807a801f000c07880f5004204a473a8253012e089c0e9814107960e040d48011001e2474316816d00730f0401c4011844e230445688b7054a028c77c88b1210608f40088138812f03d41bb81d302823d8c07188c10c16025a0e9d01f18e903c607881670a720e1c1c288c1044e22b41558267115d03c6199828701e2094c73a9203215610ec2e781d281e30ccc16a838f060603c21c7ce75200a0e3c73a88a7120a4bdc1e58c7485ab3e5c73a82d5071f182c9238cb285ab229c1c788c0850f106414382d486670ccc48e928721060044017911e8667089c010856720ce004400b808d2106033c272833303ba0e2e11e803886ef0e2c20c82878c16245213fc27f06ee03d41498003025239d4143838118ea2b6c6dc438182820f2c45788d7123a18b213fc27f06ef32dc6f58cf71b3509fe13f829306ee00cc20b8381072a37140058f7886ef0a4c1bb43959f2e0a1c44a88af071f4bdc0a08c7484ff0354820827f114a182c6f3810b19650e2e6f38d5f1d150e1e0b385391182182c2418de6870b059c29c896f11210e061498287112a4bdc65b437780ca31d46af8ca286470c8c001824f06ee2f848048d0316e20d7e001835e86ef0c8c9984361a0862f2a1afcf9118950c8e1278f910617407465b43038c160194659424f841a47541278ec0860312942818ba920d90bd62e28fbd1f82) (ReplayFast.packedGroup 6 0x475424941d980f606f402d80470c520664023860522e6114c03241c7837a016c03d8047000e1814032843f17360d4423341bd80b601ec02386250c4e06f40198417038e04bc0b691cf07d61b4c20786330cde11d20e3c07b203a28fc03241bd800e2cf4032405b80f60c2c02381bd00f6016c0e382cd0397105c36d812f071215542cb8c25246a18cc0e441c7837a01ec02d900b1cea07147968b3480b7407402d8064838b2e6c22f8324837b01ec80e80470c52189465b82cd03331114296812f07120afc8e787a5236d016e149805b1969065e016925508320ada0c9d31f008d02ce11385c51f7a16ac7418a7480f7064c869807b01662c4c0548046832701ec05980470c0a06368b98d468313011c30292568167011c3028c7300f701ec00f90a500f6007c0ba80b3031248840238ead00f6181473a86af04a6493c71182270319062603d801f244202cc37f8e750ac21ac423c8926816701ec0c480b11cea02cc7588ec30ac211e42778eeb023e3672059c1891d5e05d403d8237016239d40c983011d6a14ac0598196832705d403d80b11cea089c12986b5031b11e42e283dd04d2156440489ee83133abc023807b003e18149108e7503123b040e28e2a8313092c1298e2880f732dc023807b0dfe18a40c492bb038d0626023807b0dfe189a0bac625008d01ee65b807b02ea062412a92bb1a4906260ba807b2576416c7c88eac82eb01ec0238175049a016c30d8e2c82eb416c757407b996e011c312823100ca094473a81d9203d016e149824d1c51011e0c4807b008e016c22c830900f60f3c0c9807b008e016c869818d02e9064e108818d808e26bc0c4807b008e016c22c818d0612064c03d418d80f638ac1e78f2d196d06260c6819900f60624023805b031a391c03d90d321123c146884189831a06240ccc0071c9d065600391731a1d062603d804700b606347058189191e41847298b9b0879063603d804700b606340ca901d1736434c00381991892402c68e4195808e01ec02d818d173639d480e81de831b011c0c6807b00b6434c00383cf032a31248308d2a832b011c0cc818d80f606340c9cf3b032906360c48e2b196e2cec7574189879e01ea0a2c9cb216a3cd479790f4825711442278c4e81df1144624407b80f603bc09583fd25aa011a095c07b2606011a077c07b135e011a03dc07b1cb503660328c8e817303bc647407b80f6007c910807b203a02e475680470dfe39d42b083cd02361ac423c8517133229540c98a1e817301ec1fd807b008e183c80e86ff1cea158499a407b808e1d5c17c8cb5171603f48058e7500ca09347148ff100d7194c133812f096206f41a280b9240607b42e7818d03c1011e03d901d003e011c03590d301b239c40958d490a2a05846748b0d023e355c034861104924cfc1cb854d1d0e02c4686412b808e01ec06c8e71079e407422892b90b263b5a06cc07b079e01ac295807b003e036409589550066116420b923d082213440c440d9828a01ec80e806b0a56011c86981f101b206ae30b86111a9d036623c80d91a8a350c2a38a5701aa02c41348d1f04a627b20a2c06b0a5601ec00f812b12aa00cc22c84d1039605120c4c1ab031105160a281f180f6407423c804703e2248a0a2c04700f6407423c92b91246185c3088ece8257011c03d901d00d614ac86980b302560514731412b88f2001c491861102563a4a0f7c6171aa1058e67384ef1a4d05161e38d8280f7011c035816300f6051422c830921a635640edd2b91db105160038ea680f70514023816300d6434c03d8459061205d203dc0071a1e3234228852700f50516035804702c6174c07e90d303b605140f781651c3233320f7c06b02c6011c2e980fd03b607bc0a2c03308b21344295814483df434c0f7852722e6185c95c8ed083df3544293861703c731cc6a341db808e001c6558047000e058c03590d303c641840ed41e388a2001c8c585271d29076e2938d2a83ab185c74f416380d6058c0ed81d5192d076e0b1804700d6434c0ea8c4706ea45ca0eac3a1203d058e035816319a2019480f825101fe4cbc742416380d6011c7c8861121a60594233412b800e4ae469840d98a2a2942023c06b01b2011c73883cf0a56407472981d502560fac090819d02c635e20eace7502f3396480e8e5303e614ac80e811f15ee053c273819d0e5205e2023c0d9079e011a0cdc40f246e0d8a023c0d9008e007c910901d1d623b0c73a8561033613bc6ce419ba03a3ac408f817988f23baa023c0d9003e488403580d9203a3abc80e84790a56007c0bc89550066116426880470336072e20b923d031248d40d5c6f307c616943a6419b9cea065c12986b509de365c305819a832f13bc6cc40478066116426889550a56007c08f8af7096e053c8fe915f1f9e4894034819d086a139c11e80471f1a1bbc394872d1f92065c06a84171581065e338864d0ae2150a0bcc52b016639d42778d9a8167047c57b84b7029e02cc7d34145882e0eac91a8489090e15b42b78f8d03c607ba06cc06b028a39c4647852b02f2046472981171cea473c06c816d0cc218cc8ce80fe82f3051480f8c8e81df396473a80ef248d051665b806b201639d41c8901e8243053c090819c816702cc98d406b812e0f3c0354139800e32aa070c5bd19a901ae0358cc923aa01ac65b407b800e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c71b41bd804e410c2184149888a0552013c0d1004e1b640038149036f4b4c6994149812a11448e882891e4a15f436c852708ce1b9c08b4027836e03448218149004d06de0318197a08631520c3c0c301410346068905d030d064e0da8df8830f061c0688193032e02bc8c54197832e35540cc90e105e6047c0b14197832e06660da8cfa832f07946ac83d507e214ac6738195823e45420c9d2b9030f061c068418b88920a6419d82cf063906262288d46830f351c1318078830b31cc95c860918a1052e0848b9681a3052c0689061000e4d0a068c14b030a05dc0a58185000e32ac8fc80d0830b001c8248ca48297051c83080950db2351c792814b1c6505e6031813882ef06d463f4175835209ac8998307064a0aec1a490b082db33941d14029805240ca074c45b010e1b7c074830682a3108c0a8414d8c3a05320adc59923dd0556367861f0105054654d8a7923de0bf417d90ba829742248e84149a5a6314a09dcd510c26356208bc1771c7103ce30282950102333a078d09b22a61b441cf40eb8a16331a073c50b1f0d036615e8d76812f1814306809681a7114468d40b988420a7a059c14b00ed02960038c1e8073029401c40838b9a4c5203fc29104c2291a03dc61d029101de148863b002601fa036c26f0b9a0ca2035d04101aa22fa02dc6b50a9a131c21485e68063112400f85cd21ca09c419d85ff0d96158c075928f07760c1414d80e700622992028c13520d9011e1379034803301ac853801921a6016c02380770c0a01b402880b302a204ec04180f300f502ce036806b0032434c02d80470c0a3c54059861b204239c2059c0510032434c02d80b301e63262059c0470c5201ac00c81df01050146036801921a6016c023860500a201ee8e28c9280a3011c00c805102a2016c722806d0c0a01ea028c06d00a2016c023806b0c3639c400c90d31e2a1814810405180b63264035806d0032434c02d8419008e18a4722802d0c0a03cc22286cf0a5a4b4403d802100a22b5c063821502a901ee08b90d3238a44fc707406d80b6396a035c9b1003301ec02d80470c0a01ac00f901d017202cc30d84491e764afc7388497203601b4722801901a600cc20b923d24aa056c2d085b70322063c91a84d306ae11643b440d381a6118a059c06b07f602ca069c44d237d02ce05c806b203a007c03d805b008e01dc72280b3006608dc20b923d235a03c4313815b043616842d680c708f2309491a8681091a11647c686350c860364372854d141a29641b48a1c8167016c72280b900d6407403d80470c0a034c05980f19c22383435a827c81a7398c72280d318de495a06cc0f11ccd02e6035801f214a007c910805b1cb2011c72281871caa05e4313406b80b601ec03580b9008e186c24b860508d902e602d804700f601ac05c817503962d440e2406b80b6011c302806b0312036403580b900f6016c0238605032a189c856816c81b301ac02d80470c0a03646398d1281b3064c035c0b900b6323c0ba80d91c162d44023807700d5036602d8c8f1cb2096c06c417580b6084205cc18500b601ec05c92bb036d02e602d80470c0a02e40ba8189a2e6311a0bac0470c0a0bfc8b98d188173016c05c407b80f6011c0c581c702ea429c0c5805b00f605940c48c90831701ec02d8c8f003e429402d807b191e395c1fd8e45203a394c02386051cb2151c2f0407b830a016c03d804720c206f4729407b80f6061602d80470c0a45cc68d407b80b6011c314807b030a0664705902b1cb10616023862900f614b402d8e0b1c8a10dc31284450d9e4b448dc8d7880f7062c02dc05b030a000c95d807b030a000c222805b02a200b401080470c522b5c29681df0d9e08549688197018e05560168ae5035205542e6826b0c7227720c2c18500b601ec0ec81cf046e078680e8138837b00840de41d9830a0c2c03d41cf80f6073c02d418583c2016c0ec81510309078603d81d900b6000c222804702aa173413592bb226642f431485ef0a5a077c73a90b104a24bea057c44f015d077e22286cf0a5a01dc1408b9b24220afc3c3909b095e12b458c87490cf648520ecc1d9000e016c010807b008e06f495d8627263e077c133816d1f2234c20efc047004206f495d806504a2095474241bd835206f20ecc04700b601ec0e792bb00ee019412882551cea2e2c03541cf8352008402381bd80ee18a431284450b9a09ac37390bd21d60dfc14d855b0aa60c3c17d9013057e43120b6c52d082e04bc0b691cf07d61b4c1d5923508de1e1c1d1859d0ada19bc7998748834315349a24083808e18a436983eb239e04bc29690d3034249a464f82dd0e91016e02d808300f6011c302830b203a434c8a0408380b6055403d804700ee020c594917b0276116c14b862916d63c0429683ef077d020e041805b030b434c31f8046810706f402d807b008e01dc041813b08b618a4691819903cd020e0de805b02aa01ec023807701060b340978389070609bc2d585ad035a015c780917901fe262a041c1bd00f6011c314819900f606f402386290d9e14b4222805b02aa00b48698e7504a2106497d815b087212bc85880831f560b6437e835d052e06140c1874909be015c19c81ce837b26c402dc07b00b606f402381c7a03a059405441bd80f6011c0de81c703b2072c0de807b038e4b4c02d8f2d00ca) (ReplayFast.packedGroup 6 0xc64022403781b2116c5948045004e0a742e980fd04e202ec183822105762bec006803708b6108c0cd4147806e116c594831708de056a06cc04508b6036409fd1330dce0c1c1dd90b081b302dc6508045004e322c100824b227215142a58ccd01b2173418c824119920de466a40d9888a181430c82d30d9e335205dc45b165211142e68271017502fe2e6826b02ea42f205dd0bd0c021ab42bb4045816e009c05d8045017e051c22492bf001a04fc6a380d922e504fe224824901b245cc2e68fc1048a0cf467340d98c320a848e881ef00da356205fc0450176009c06c80b7017e3cec09f40d98496036469382a122e504fe0218d0a81b347441258d26817f010c62a4045817602dc01380d902be330453b8df3017e3ecc1558044817702dc0138157017604fc6a38cc122e60a140b4413f816e009c0e8828518e6186495c81ef1ab205dc48f40bb82ae009c05d80431a8d02ee8c5813f017505de2a28557008644ec6854157816e009c06c815702be33046f982851f6605a630286170c323b4476c86d1123e0bbc2a2913b1c65057e0ab80d918e602dc8c58425089e11840bb828503264a9c0b084c31ace03d40af83b482af036405b802714ee33046398a770c0a185c30c8ccd19aa0fac36882ef1916462c2b98201056203d4295922f02ad036606c81691be63ecc06c81691be602dc660845b1652009c2e980fd0c0a185c76891e303162c4a0b4cc7301b2116c05b860502ee462c230842504e20c7459b86ab0981036605b80d9016e037466040d981b2328409fc11b0ae502de0138007016e04fc699816900c904fe05b8027000e04fc03282511ce60c6431f89a6827f02dc00390611d2902de01380b7027e019412881691a4e0e0c329413f804e0194126825108b62ca405b85d301fa0c6409f91c51cfe38dc1c483070c8a00ea09fc2510c2e475476d83251cfd02de01380b7027d05a622891730542413209fc13f00ca093483081891a8e38cc82685cd05cd04fe03282510086349a05bc0b720c2475476540b7806e02dc671855e816f018409f932f016e407a09fc02720c20e9a068c00b004e034409f8151a53a30da082c60504150346043802701a24b4c0bc400b8016009c05240db84f603c4368861f01b62eba03dc5150472495a005c00b010e009c03d91a107ce3f045f98e1d186101ee06b8027010e002c068807b037204bc5cd827b037602bc2328c370a22311203dd1f902a201ec0828c4081a3009c01ccb6717a9002e04380d100722a0c005802702d234a45e34169804e002c5fe92d917a904fe8ea8bf88073009c043800b007241740748d6723ce2f62074d12717f900e6003800b004e071401380870016034407481b925a600e40b48bf4807309940b389bf17862f145e780fb027e144c01c88bd115e05fc267836d1189072e5e48063183903a601380870016034400380e9038b07a45f591f1179103a6074817995762f520b4cbe923e22f1a068c0271862009c00581b517f900e60b3889100722fe45f7813d17c5017e28a84c88017002c0439027004e021c005816901ae017c45481b91152048c2588b0901a20094302912481a312c40918b0901a207141128c4481a302540bc80d0838b2f3c5f18c0304ae02520b4c00b010e409c02f8087004e05a40e98be91cfe2f1c0e286ed17bd05e630e817882d3009c5ea8169203d017e0058087004e072c02f8a83264a02440dcc6d917a902464b980910a52048c22281b910da4b420e5c0271831017e0058087204e021c02f8027020b00d45ea405f8016021c8138087004e017c5f88bd3020a072c60290330db1072e89f8bd282d32b1c0808bc280bf009c00592d30149002e0138c190396009c0058c3100be2bac61b400b810e05a40eb811f029e3e9c005906a83af009c61884ef17e5074e4cf8bc68397021c1b58169804e021c0b48f29179a2f1c1578bce82d34c940b441c5a122099436f863b07e601dc009861d21aa0d347898b75212905e60ff8bd682d33ca40e88bcc81a302545e840a98ae630c2043c0271821021629680a903ad009e01380850006030c8278d1a810b009c0428007010e009c9698e4e810f009c7318087004e06d46e84087804e021c06883d281b329dc06e40d1810e009c0038e4923f2410c689408781b2009c04380d12315021e06c8087004e05e40e281691cd107169558d1482f3001c7e18a7703a6037622d831b1ed103660438007004e0364069918a81b33f0c8fc80d881a3114422781cc8133113c7344087804e326401390611cc5009e013905d004e034404383190132001c8248779029212042324099863241240f48099000e023420f8ea71d3e089474d4099a09204e2043c027010e412404c800723aa3a6204cd04902f1021e04c8007010e05e47bd8ca8810f02640138f7b19a2021c0af806301b9026601380d1264a026463e901f23ee28f407f409980c604e48fc8c7e804f034401381c5208602640e581cf815e478a0e5d16323aa33d20e2c0d1208602640dbc007036d0266013826301a2009c821902719f6026401190bf00f1026603c8fc11aaa342c04c8d26837b11646994079a24e339a013c0d1004e06f40e28079038f353494e8cfa80f301941248078838b1b6405780950afa02340e2813b08cd07168ea81c4811b187c04641c5812a1b648e882891e4a)) (q (ReplayFast.packedGroup 6 0x17e05a80b70016007c914901d01a639dc252850500be130a069d1c515d6002c80e823a80b7096408d805a816f179405acedb0016007c9148e7f203a02a62a386090bc23b2a04dc09b0c12333204dc00b13620014095809b0a16118a04dc12b2392331203dc8bf06ce059a02fc0f52569010613a85748023252c00540058082017c002861109f9001602f8611000a0044001818c80bf01040028011036a398a020c0050022000c005801900ae010428a821d19f5015e005805180323742020c00b003237ca002c011016e0014005804100a2004c005823707fd014602080d1005706d4005802b083200cc82a80bd210a03d4028800b0136022c6b3836701dd0146005834f010d0106005908501ea010411b801303d2002c02582370a4215f40d891e71a56113406080a1094243dc0b5834f0151004e2bc842f04ea421410f801f2452100c2ba801320aa013c0c88fa08027087c0098ff703ba15642d583548083002c84280f501a200ac20c803320aa02f4028800b0096010402b83671a3e4a5473b40578016012c06940419baa0d9c7ed8d66805709d410f801f0eee015c517831e800b002c05b801f01b20b6c008805f03d201ec0d28041091e4a6c005801f05b6012c14e803d234e040c1b38d1d089a14c408780c11fce15ec6fb802b0142001400086550bba3ec405a84088207002c00f82db045a012c14e8b0519ba09e42268531005618141618ce88083002c57e879106ce040c020407b801600f48f3814280bf002c05b801f01b20b6c914810900be450c8c5405f80be096435a9349084e10a4215807a80bf0a74005801f24520dc435a82630016007c03480f500bd042600580b7003e036416d8011000e3a52081c509000e35aa06cc01101b103be6eb860901d3495c2128b9681b30354820907a81a7479c8938ce080bb410413183b11c724b946dd404f886640e414e805d009e031c0c8818f03060b0427384f7152205c2028c00b04ea087c1a78575083200cc82a82f5069e0144068c00b0af210bc13a9085043e007c14e805d245215d420c803309a2415481c8191031e060c056931305820f0c27340b7802203440058007009611e44868417016e462c65240d18016012c00881850016012c6269295197902de22680ee808700cc05b40418016449c1b740118086010400880d10006034c48184e91a15034e0018dd101a6478a068c4470016007c8ec40118016034409c82370082000c0b2801081a3010464584e91931032e00f820e8083002c4a5800b008600f463f91e7008101c622385788087002c00c807100661164268829d00ba14a480e84ab0086105c1168c3d1e2248d42b7805907c205649338faf22460f0c16482c10c0a092412385c30bc61534645404380160064038803308b2134414e805d0a52010c10f8f0715ca415406583e7025e3e3c4ed8273033a188c1cc91cf0ad20d02065c00b003201c40198043016f021c82a40ad834e14ec741921a8087002c80e8ccd00e2002c00c829d00ba182402140a984be181c065808726464862043c21f0042181c12f8e831f8d01c60f0800a8087002c00c803308b21344294804307ce3e6409780c7033a05647808f9b20a5010e005808721a640740b2804300e209640d08cd48087002c80e801907e2029465082e1008502962949156810f002c80e8c8a80e343dc7434043813e31a201cc0071c9e07547d94037815a2a72013c1f721b24262011c5150751002e013800b120600da005c00b00462ff48f38026806f008c01b8c40804f009c01b8023053a000c5f34027804e021c0118342804f001c011808701a200dc0e54023804e010c0138039053a00dc01180030c223ecc67d4023804e00dc011829d000601168ea8d4c8047011401c8037004e0a7400185290956001c0de84e90c22342c7c88c55088e04b4011807105c6136412485c32005011601b8027053a000c01c861103c500e601b8027053a000c6aa4037806e029401c80451f8200dc5f980a901d200dc0228b9b016d02a601b8c31020602a2022c037008a4b4c05bd1d5186d011601b8c191862011408d8037007211242e68ae7235630da022c037186230645f98109015100e601b804517fa00e401b815080734b4c01c4045806e00e405b8b9b186e01145c38be6808b02dc01c803715162f54068829d08b601141268c070712269c19281df113d02de01b8bd501a2402c60c4045806e01945ea4039807200de0138007016e00dc06c814703d201140ab9243247e387a0abc037004e02dc06c814703d2001c5518e72828f001c09c814714ee39ca0a3c12d21ce001c70f820116f2174c07e824b2272152c74f85bd1d4e18648b983791a663ed474d40d9806e036400383ff1d290366022803701b200dc0138007008634ca06cc00714ee3f0c74a8e7309de363a05dc4490771011601b80b7027100de01b802701b2011405d40e18b9a2e1205dc043038d011601b80d9015e02ec0228027025a439c233861901c2475477040e18c0a174c07e852d078a07bc641907881b34b4c02240bb806e02dc0cb4037808a009c2e980fd006e02ec06c8a77248603843028467089e37e491f8e3681c3490c09882850db60e6c2fd863d0b9219ac0a3856281b302ec01b8b29008a02dc0138cc901b24a7463f40d9825e45042e980fd0c2e18640708ccc8177) (ReplayFast.packedGroup 6 0x174c07e8ae51736431405680171e020f840ac82c102e24bfa013c61f2299008e7968e1e801b479c0068023004e00c645d8dd0804f01cc00681b3001a008c8b98dc30c0a00146fe86131c0a407c07a91cd1bb61b441f489a7008e15ac6f94023801a01cc005801922e606cc0118605001600642288073000a174c07e80950c26407c07a806508ca092428081db07e2453403e84008047008c302800b003211440398005012a021410c82568047002c00c8005011a045a008c005088a002c0aa8018801b45cc008800d23aa37e2008c00b22e600340f480110066181400285d301fa1164268818b18fd00468b9800d0c0a01cc002800b18fe468c0188209009a37fa006c00d0016001400c91a30c0a01cc2e980fd0b9a099400880e7004603cc66083f1229a0b1c1148217051e332455a84a51f363c047eb8b97098232ac07a86ab20d22b142fd86bb004e3bb2011c00b000a00648d180e704ca0204986822d229a332c66181c31d0d004600286050102002c00c91a30ba603f4222815501e62adc00890a308be0a3c146841700b1003600580050032468c0068cc1000a002c00c91a3156a18142e980fd04ca008c66a8613199a4c34851822b19420a3c146806b062a0c4c63480f5096e4892011c0050016006413285d301fa054a006c005088a002c00c860504ca024457a8083071a1b540d7800d0ac5004600284450016468c2e980fd029a055455b400d8016006400291a3156a0014222800b00321874116930d0ba603f41328091214608bc115828f051a003498940058046001402e800b1362001c6988011046e06ac7d980548023002c002802300ba004479683468023001400589b100460a7400c8007006e018c6298d310022001400589b100c6008c14e801919f24b5c1be4063a3ce002c01b800500460a7400c8c7d0016008c14e801903d200440058023053a006422882d708cd00de02a8005001626c402e8c53006e01a40da8d44806f001401b8e8480bb479c02ac00b00460a7400c8005136207ac67c4023800a39bc00589b10db2002c02e821f0362008c4d8800500c63a14086807b18a609d42bc85210182111c6a28495084a015202ec00b1362001402e8d1900f711448f1802280bb002c4d886d9000a39bc011800500ba3a14031c1b5001626c400291e718a6032c6a2405d804600de08680050016030405082e123ce0d1a011c00b1362017436c805d000a002c01b80210046018c1078367016242146b38df101ea33ba031c00518fa0014005821f04e6276c30289b118a611441f38aaf01fa495c8e28cbf198e04bc2948121033a3e646338159017a022c780809d05be486a011c00b00ba00dc10f81b1136200147428063210a09d42bc80f5088e008c67c81e91be211440199055017a015628a800b007a09f4050846908f21ac435983731372029c2504023800a3a14201800b0af2111c84280f5000a00f402a802300f613bc24a84a507ad01ee00589b1000a35146d18fd51d910156005801301a100de02e800b1362001401b8063003e083c02f917119f100de02e803700c6002c4d8800500aa01ec95c8cf880f7145404b40558016001403d894b1be100de02e8055006d025e302806300f6002c80e80051d0a11e404b8b8d00d60014170827d08861aac3588dab1b6a14ac1f883351415025e002827d023613bc24a86b11ae2129471f811f219238d203dc00b203a00147428e31203a0b8404f8b8d1b4501ae253814a80c70014668405f803e48a202ec005001600646e74055800a3a1428a9257084a125201bc00b1362001401b8c531a8a407467c403788a2001474280371be232fc7188463000a1404011851f1dae0fc40ca83d91b4500de22884630016001401b80051d0a002c02a894b18f9015628f8005001640740758cd307e20b84052809f18cd00de6e0901d191100ae08a833e800b00ac7c880048057001400589b1006e00ac02a8237000e018c687402b800a00ac00589b1006e4b9427c4055800a00dc031902b00f500ae0028055001626c401b802b116901560058035003100de48180050016015401b802b046e002c00c845102f900de002803725f901560058007006e00648f38dc6806f2584002402b80c60012008c01f00aa089c0d480371f79001602f800500ba025c005802b002201ac4d8846b1a9901ee00589b119f901ae005801903d2041c67d406986f6002a02fc00500ba025c8b9405d8056004400291d50016007c16d8222805700148ea8cc88023001404d8011012e47140158011012e002c4d8805f00d2352c02e800b0032352c7328097003e490c73f825304d242fc312828a80d3002c4d892951a99017e005801919ea4a546fa402b8022025c8e2802b1db5017633a8ec68057004404b800b13620174141802b039a13a4682402b8cea00aa02ec00b002200ac00f929524ba002c4d881cd05663412015c00b0032372c2748dbc8023017c034801123aa15e4223802b1d8d0046034805f001626c406a904100d6004402e80a90a2603b4005803d034639dc0a0807a8153002c6f78dd70a0a05841b38d6680bb017c03480d5002238e402d805c80d701a400589b11a9601ac95c8ec680d7017c0348df5001626c46a5922702ce35bc03540698bca1824005801f136202a473f820f04f20a0c03480f501d102a6005894b0151))) (q (q (ReplayFast.packedGroup 6 0x50404e813d81f604f41e580c102f505060a081270142003c08f83cb021a22720a0c0a1001e047c09d82530263481c08b400f81420a74063800f0c4e02d41e887571209031e05b80c7167e0272063cfc102760514050400f8da6003c06384470262293a063c0e10282045a007c0e1097a1bfc05080cb001e143c06341459f22045a070cf7b1f82045a063c6ff00e603840b388bd0e7a1ce43a1872f1186231445b88c70ca20f2c1e486ea8143031c050814502d6410c608416ba44e296a0a2c0a10289055e0ab804c82b7410c05f40a182ca031c0ad844700e2406c8d0922701ea03047ed80a11b1a0b846b94169a24e0272069c50f0a46034a063c0e7016e056c0b2813b0a32469c6fb80c7013905967bd811682b743b405f41459ef632620a0d1f10139048608f811b879614640c040e1827a0502063c3670d6a047a04bcb99012d02c62e6827103fa2772027c11b229d01064ec811e802702c400f80190af2100c020801304ea421410f842f083200cc268804e812700840a24029812600a2007c29d001d021e22480e0805f0064010802f08b200cc2688086805f006412f81a9043e008420c8ad70db23f34017815b218a2e6c09040899732040a043d0552072031c01081a902b6021c04482e507ce09cc10f81a920a60c8410f828d051e4c4c78083ed033e4864295862282c31ad4195415f840e416a0adc5cd04ca41fc86c906482b3001489f811e82ab047c0a1913e82a7049c0b7811f02aa055c08682e10796054c4bd4157824e047c1688155888e0bc4334866f2165054e8ad926a8283050404b4151818229020a7d25d023d05361008058800b0014275414b800a09720a3c0051571050e00292f6827f00145ad413b800a3b0209cc0051d7904b60028a80825700145794121800a2e0a08fc0051ce904760028aa4822f001465b4115800a32d2089c0051bd504260028b8e820f00145e54105800a31d2081c00518bd03f60028cb881e7001458b40ef800a2b3a076c005184d03ae0028e2881d3001472c40e7800a396a06dc0051ca503660028cae81ab001465840d3800a3ae2068c0051bc9032e0028eb6817f001461440b7800a3aba05ac0051d8902be0028e54815b00146e440a9800a37b2053c0051bc502960028cde813b00146cd409b800a35b204cc00515e1025e0028d94812b00145f6408d800a35e2045c0051bcd02160028e8c81070014651407d800a391a03dc005184501ae0028bf680d300146054063800a382a02ec005180101660028db880af00147114055800a3212026c0051c55011e0028c8e808b00146594043800a2a9a01dc0051a7900e60028cf0806f00146814031800a34da011c00517c1005e0028c4a8023001469d400d800a34fa005c0051a21001e1708186800b00147bd800b000e012c00c8005002e0bb2003c005001a005c987400580460044005852100620704003800b00aa0012018c017004605bc00681991a8d008e00680050016016462a8cfb2346006200bc0110046002c20b801714f215b422d8005006e001c0fa84450ba603f42e683070aee2bec4d64023806200dc0038011000a002c95d8022806f005c02c800b002200dc20b8eff23dd00de00b8059000e002c6559227224e363a00bc00d002e0112018c005001a00c401b8d1b00ae0c6402e4037802215f41ac800a80630014005803100960132018c00d000a002c62a91a31a350046006800b0022354402580191bfa00dc666803102263b42018c031002200dc666800d1aa2002c0258e6d000e3a7c22d8bb3049a00ec71c4031802200dc0328ccc8023011c00880390016012c0188521241a44147314039802200e422d80470016012c00381f50076010a02ec09923c5010e005804b0062010c290805d1e5a0264232405d80624b5c70940398022011c005804b007200c6005801900610046023800d0022351c02e811319f5017600680050022351c023800b00320174685821f04ee009c09d811901d1017600680050016006428a915d19ce01740578d4d177241dc6ac80f5023a0fc406d8d2680bb0034002814f239a22846934011801a004467d81cf002f00340db80048023003400280470016006402e8011043e09dc00b80271a9a04ec8e24011801a001468580111ab208946a68b9b239a349a02ec00d1a660044006813b1ab2147c2984055a14e32aa023c04700aa185c7d980598016012c00c8005214e31fa02ac00b008e012c002804da14e3262023c00d18aa002c00291a30032003468d92d719f5010e18c80048077001409f80050ba603f40d480bf060e0c9c01d4037800a429c005402580861062006c0050016003495d91e7001601348f38037001601440128005001a09dc005821f08a2462c6f9802725aa3b62012c04708a2001401292d508ca119c0828e04804b0014006804708a201cc2e980fd010a005c0124037800e00345bc80371c9d011e002800b001a4aec02391e70016013614e801908a238646fe4047808e00340028f3b19320154002804d1982145400682770016087c6668451004e33543098468809b013402ad1e718fd013609c8005001a09dc005821f004e005c0799140808f001400692bb001500de20c800504ee002c10f85d301fa1b9c1478052804b4c7c012401780160064019845920aa1344063800b20aa001413b821f0042) (ReplayFast.packedGroup 6 0x10c4d8801b04de06b400f800900aa00840d482e50c8a0074928808f242a0e24027401f800a00344d8804b00320414087800b00920362004c1b1003600140068017136217341378243035a010c0258019023a00444bb801f062600244c383af004a011486d820312d1009613785cd0882013a004c005001a26c40258019020a002415682a9132e25a430d8232803f25dc002800d1362010c0258019020a0bf400f898700120aa4368816d12d1007e17e8cd70662432c4bf401b800a012c00c800d002e0414008811f079604340608032802f004400b811f04a2050c0334017801e000400289b10036012c00c84450db6012426d80991ace04ac25784ad0712485400b401b800a26c402784450db6136c0e484d7094647c436d800500960064079832504de269c06f86290e8636fa00bc057013500460078005136200440278005009602bc4d885cd00a2111400b808d0036116c24c807c802f0014025815d00a1004618c8000801b0a9c002400b801603fc082400b81ee03fc0814009808e0f4407e4005809e003c00280190072002400b800d023e0444549800a801b003c00280190012005c01c800d23e20292006c00f000a00640048017001e04a401c800b0182042c43e8ad3019e49ac1968337113a224c1e882a3001a225c36992c88013003c00f80530062497400780050032014c01880090022029401c800b001e00dc06081528023003c0298031003e053c0078005003200e400480fb006e03047e84009801e014c0718030800b003c0048017203e003c004801702160012004c00f004a00dc8d180110012047c02d894b006100260078008804b003c8428071006200140128125234e0292012c00f00e200c48d18011023e1ad4842821f000a05bc0178134800b003c01c8035006e009400b901d00be100c0024025801e06cc0138035006e087c01c80ef0db200040128028804f06cc0078001001e00d401b8273043e00e4036800d004e1b62036c00f007200d401b821f13b61bfc0498623001e00e40978035006e09cc1f386db173603c40df4035801e00e4036800d006a0044027806f07ce09ec98686db025e2e6c8a98b4b24f206fa037c00f006a004408f800f2346473400b4035809e003c80e8035002d01b60078039009e407400b806d006a0042036c149009d015e007901f01f202940258f2d0119014e25e804f801e000201fc03f136d013686689e9010d0106873844904e217344b8803f93d24334300402f9f820f742e28fbd01ca19b47418f511012223c4848173118900a60108277053a035c3bb8f0700a628bc81690c505821b6c0fc400980be0d9c03c8038800b058c0184001807602dc000905d0002001408b91050225001e02580be800b0014003807f264a012c0048089020d0026025800901da04b4014905b04b60172004c11920ee025a003c005000e47fc992804b0012041c06a92a101050026819811f20ae0022003c005264a047c0a3800702c20452002c005264a09ec1f3804b05220fcc848904900ee06b40fd80ab0c3a443c8cf9283017100160598005026e4c94824804b07e6187c30e8ecd0a5e10844c74007823e40cc522804c8003001c000802f161e000c01780a700f6031406d807b1e7647ec02b402f814e3dec06c402b84a2481a000c007000600ac000802f111a4184023402f805602b400080cd005e03040878479129a449c092808c805f02b48828046805700bc0158001007e429c08791270206447483b80d4807f09bc23c8519019a03044a7895f0a6e1b44020806d040a112402a8107021e00fa020c42312ad00be882802b8002057c08282850892424c0358b99019100060018001015a00bc023811f1e7600ac0314033929a13844c34001824200bc08290a7023e01ac80b8001009d00be7c2811f027e2a4a003c007005e00cc06c8a77000500ce001901f06a603fa017c003000e41840178a770032041c5cc92f3020500be53b80470032041c6b08054800f001c001400980c205640754007800e3cec004800500324a7c08340099e76047c02080db04a200140334007823e01d4003805700aa3f0c277809a800f00bc08f8019000e041c7e182e1013e0252003c0190836001c2248fc3023e173413883cf03fa02ec05890a500de30ac866864316ea005400485a922aa122c2978ecd12b2063c1b2402f805e037402a402f803200bc06e8106805f0374003c11f000a001a009c3f90296235a007c15b0026003c00c91a3022e4184009800f0032468c08b8073016e00cc04080cb1736047c01791cd009900be00c91a3022e042495d802e81030274009800f0032468c37681168067004c0078091002612c40078123161202d400c91a3022e032c0408fd70a1a1874042813900661a0c25080bd20aa0e0c0aa804c8027004c0ad8019001d004e09d80a30026003c05080b7017e2e6404e84031f8202dc08f805b0099004e05180a1001e017c05b811f00b62bac02680130195028e050800f203a056a050c00f0276045c01a8f9101cd003e0078112803712c4171400f82d2056c0078165003602848d180b70242039a050c00f074a0592007c0a1001e02dc0638120801f059409d80a101c2047c129800f053a028c93580c1021a04f404e8127128e09a40ab40e181c205a2007c0a1001e047c0a0811b016d0506050800f023e)) (q (ReplayFast.packedGroup 4 0x2e0738009801a194c0048117001600460a1901e801b002408b400b80fe003a004d05d001d001e18c800e80030024003834f001e1734138905d1e760134005816f00020f2c1db81fd017602c4615801507f2004c47683731211000600080631fba0232005c2710016341c027400b800e0d3c026800f20ba09c42e690a7001211240568d6700d60164080800b00820b841258135007e08d43b6844102962742005c14d01590026209804e800f013c11f811e800b000408f8009009e001c0028383136100260b7800900c2002c80f4009800e000408f804f06f6001c0278001002e047a003c009000e00340018008801b000408f8f7b020e08fc0274001800200340348007001100360a8800100ba002414e80031e7600ac083400182a2013c006801100021e0c128811680231e0c0984001800a0044010802d00020d3c0d4826b003a2eac2388a7280231e0c002804b008e4694074400d800a012c031800d00560152007c00f0075002600780228003000408f800901ea0034002804b003200b4099801f002226c400d833f00a900460008009023e03d45498010803f0034002804b0032002407a901f0209006e01081a909d9000600480f5203e00340078001002f00144d8804b0032041418c838301aa05740814009801a00140168017023a) (ReplayFast.packedGroup 2 0x278003000a000408b800700163dec004808a800f0014005800d001e030c30d80070a6a222c06980d10a1a02a2002c0050017002c000811700ca407c12880ff023e12c417b4005800a044a007c9a70002004408b400d807a0332004cfe90015000e00780090005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26791 : (runProg 6 (evenMask 217) (s26791,get4 s26791 0) p26791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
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
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h55 h72 h74 h85 h98 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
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
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s26791 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4368,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1001,(R Z5588 u36 36),Z1001,Z1001⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6798 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2804,(R (R Z7486 u55 55) u119 119),Z2804,Z2804⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4738 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1139,(R Z6000 u104 104),Z1139,Z1139⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6945,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7727,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1383 91),(R (R Z6288 u55 55) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2435,Z7086,Z2435,Z2435⟩,Z3265⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z5123,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1530,(R Z6606 u104 104),Z1530,Z1530⟩,⟨Z2649,Z7340,Z2649,Z2649⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,Z5734,Z1028,Z1028⟩,⟨(R (R Z1869 u104 104) u108 108),Z6855,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2903,Z7538,Z2903,Z2903⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R Z4759 u8 8) u42 42) u72 72),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1205,Z6066,Z1205,Z1205⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R Z6990 u55 55) u119 119),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3142 121),Z7793,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z700,(R (R (R Z4870 u8 8) u42 42) u72 72),Z700,Z700⟩,⟨(R u27 Z1401 27),Z6340,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2453 44),Z7123,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3281⟩,⟨⟨(R Z829 u72 72),Z5183,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1551,(R (R Z6681 u55 55) u119 119),Z1551,Z1551⟩,⟨Z2680,Z7384,Z2680,Z2680⟩,Z3880⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R Z4584 u36 36),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5768 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R (R Z6881 u55 55) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2939 121),(R (R Z7566 u55 55) u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4780 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1248 u72 72),Z6114,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R Z7025 u55 55) u119 119),(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨Z3186,(R (R (R Z7815 u55 55) u104 104) u119 119),Z3186,Z3186⟩⟩,⟨⟨Z733,(R (R Z4901 u8 8) u72 72),Z733,Z733⟩,⟨Z1470,(R (R Z6393 u55 55) u119 119),Z1470,Z1470⟩,⟨(R u121 Z2529 121),Z7158,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3309⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R Z5377 u36 36),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u91 Z1596 91),(R (R Z6712 u55 55) u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2699,Z7408,Z2699,Z2699⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z4680,Z247,Z247⟩,⟨(R u85 Z1123 85),Z5849,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2019,Z6926,Z2019,Z2019⟩,⟨(R u121 Z2975 121),Z7675,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z644 u141 141),(R (R Z4810 u8 8) u72 72),(R Z644 u141 141),(R Z644 u141 141)⟩,⟨(R u10 Z1324 10),(R (R Z6164 u55 55) u119 119),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2388,Z7062,Z2388,Z2388⟩,⟨Z3207,(R (R Z7848 u55 55) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z768,(R Z5023 u42 42),Z768,Z768⟩,⟨Z1509,Z6490,Z1509,Z1509⟩,⟨(R Z2590 u98 98),Z7301,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3563⟩,⟨⟨Z932,Z5457,Z932,Z932⟩,⟨Z1640,(R Z6740 u104 104),Z1640,Z1640⟩,⟨(R (R Z2774 u38 38) u182 182),Z7460,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1011,(R Z5615 u36 36),Z1011,Z1011⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z6805,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2871,Z7503,Z2871,Z2871⟩⟩,⟨⟨Z406,(R (R (R Z4742 u8 8) u42 42) u72 72),Z406,Z406⟩,⟨Z1148,(R (R Z6021 u55 55) u119 119),Z1148,Z1148⟩,⟨Z2214,Z6956,Z2214,Z2214⟩,⟨Z3096,(R Z7770 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z681,(R (R Z4857 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1388 91),Z6302,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2439,Z7092,Z2439,Z2439⟩,Z3269⟩,⟨⟨Z809,Z5144,Z809,Z809⟩,⟨Z1537,(R Z6618 u104 104),Z1537,Z1537⟩,⟨Z2656,Z7349,Z2656,Z2656⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4512,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1032,Z5747,Z1032,Z1032⟩,⟨(R u37 Z1885 37),(R (R (R Z6861 u55 55) u104 104) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2910 u104 104) u119 119),(R Z7543 u104 104),(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4765 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1212,Z6078,Z1212,Z1212⟩,⟨(R u37 Z2291 37),Z7006,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3155,(R Z7803 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z707,(R (R Z4876 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1421 91),Z6357,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2465,(R Z7137 u104 104),Z2465,Z2465⟩,Z3294⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5190,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1559 27),Z6689,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2684,Z7388,Z2684,Z2684⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R Z4612 u42 42),Z182,Z182⟩,⟨Z1095,(R Z5779 u36 36),Z1095,Z1095⟩,⟨(R u101 Z1941 101),Z6892,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2943 121),Z7654,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z608,(R (R Z4784 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1252 u72 72),Z6128,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R Z7029 u55 55) u119 119),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3194,Z7834,Z3194,Z3194⟩⟩,⟨⟨Z751,Z4908,Z751,Z751⟩,⟨(R u85 Z1487 85),Z6400,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2554,Z7162,Z2554,Z2554⟩,Z3313⟩,⟨⟨Z914,(R Z5383 u42 42),Z914,Z914⟩,⟨Z1614,Z6722,Z1614,Z1614⟩,⟨(R u101 Z2732 101),(R Z7426 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4696,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1127 85),Z5869,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R Z6930 u55 55) u119 119),(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R u121 Z2979 121),(R (R Z7680 u55 55) u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z660,(R (R Z4822 u8 8) u72 72),Z660,Z660⟩,⟨(R Z1354 u74 74),Z6237,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2404 u175 175),Z7067,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3211,(R (R Z7852 u55 55) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z773,(R Z5079 u42 42),Z773,Z773⟩,⟨Z1513,(R (R Z6526 u55 55) u119 119),Z1513,Z1513⟩,⟨(R Z2616 u55 55),Z7309,(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3572⟩,⟨⟨(R u27 Z941 27),(R Z5470 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z6768,Z1647,Z1647⟩,⟨(R (R Z2779 u38 38) u182 182),(R Z7465 u104 104),(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4436 u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1015,Z5656,Z1015,Z1015⟩,⟨Z1814,(R (R Z6827 u55 55) u119 119),Z1814,Z1814⟩,⟨Z2875,Z7509,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4751 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1177 85),Z6030,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2221 u108 108),Z6976,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3102 u108 108),Z7782,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z685,(R (R (R Z4861 u8 8) u36 36) u72 72),Z685,Z685⟩,⟨(R u91 Z1392 91),Z6316,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2443,(R Z7110 u104 104),Z2443,Z2443⟩,Z3273⟩,⟨⟨Z816,(R Z5154 u36 36),Z816,Z816⟩,⟨Z1541,(R (R (R Z6624 u55 55) u104 104) u119 119),Z1541,Z1541⟩,⟨Z2665,Z7369,Z2665,Z2665⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4540,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1036,Z5751,Z1036,Z1036⟩,⟨(R u101 Z1890 101),(R (R Z6872 u55 55) u119 119),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2931 121),Z7554,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4770 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1223 u152 152),(R (R Z6093 u55 55) u119 119),(R Z1223 u152 152),(R Z1223 u152 152)⟩,⟨(R u101 Z2311 101),(R Z7011 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3174,(R Z7807 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z717,(R (R Z4886 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1425 91),(R Z6369 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7142,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3299⟩,⟨⟨Z883,Z5209,Z883,Z883⟩,⟨(R u27 Z1571 27),(R (R Z6693 u55 55) u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2688,(R (R Z7393 u55 55) u119 119),Z2688,Z2688⟩,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4648,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1109,(R Z5798 u42 42),Z1109,Z1109⟩,⟨(R u37 Z1962 37),Z6897,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2947 57),Z7659,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4799 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6145,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2374,(R (R Z7034 u55 55) u119 119),Z2374,Z2374⟩,⟨Z3199,(R (R Z7838 u55 55) u119 119),Z3199,Z3199⟩⟩,⟨⟨Z755,Z4980,Z755,Z755⟩,⟨Z1501,(R Z6464 u104 104),Z1501,Z1501⟩,⟨Z2568,(R (R Z7168 u55 55) u119 119),Z2568,Z2568⟩,Z3339⟩,⟨⟨Z922,Z5432,Z922,Z922⟩,⟨Z1626,Z6727,Z1626,Z1626⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7432 u55 55) u119 119),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,(R Z4088 u42 42)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4712,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1131 85),Z5910,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2100 121),Z6935,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2998,(R (R Z7687 u55 55) u119 119),Z2998,Z2998⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4831 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1358 u74 74),(R Z6262 u104 104),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2418,(R Z7074 u104 104),Z2418,Z2418⟩,Z3241⟩,⟨⟨Z780,Z5089,Z780,Z780⟩,⟨Z1517,Z6588,Z1517,Z1517⟩,⟨Z2636,Z7317,Z2636,Z2636⟩,Z3614⟩,⟨⟨(R u91 Z967 91),Z5490,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1652,Z6776,Z1652,Z1652⟩,⟨Z2792,Z7476,Z2792,Z2792⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z5691,Z1022,Z1022⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6837 u55 55) u119 119),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2879,Z7519,Z2879,Z2879⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R Z4755 u8 8) u72 72),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u85 Z1188 85),Z6046,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2233 44),(R (R Z6980 u55 55) u119 119),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3112 57),Z7788,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1396 27),Z6325,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2448 44),Z7115,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3277⟩,⟨⟨(R Z825 u72 72),(R Z5163 u42 42),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1547,Z6660,Z1547,Z1547⟩,⟨Z2676,(R Z7374 u104 104),Z2676,Z2676⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4560 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1040,(R (R Z5760 u36 36) u42 42),Z1040,Z1040⟩,⟨(R u101 Z1895 101),Z6877,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2935 121),(R (R Z7562 u55 55) u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4775 u8 8) u42 42) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1236,Z6105,Z1236,Z1236⟩,⟨(R u101 Z2320 101),(R Z7015 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3181,(R Z7811 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4891 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1429 91),Z6378,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2490 57),(R Z7148 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3304⟩,⟨⟨Z898,(R Z5318 u42 42),Z898,Z898⟩,⟨(R u91 Z1586 91),(R (R Z6701 u55 55) u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2692,(R Z7403 u104 104),Z2692,Z2692⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4664,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1113,(R Z5805 u42 42),Z1113,Z1113⟩,⟨(R u101 Z1995 101),Z6917,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2953 57),(R Z7664 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z621,(R (R (R Z4803 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6158,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2379,Z7054,Z2379,Z2379⟩,⟨Z3203,(R (R Z7842 u55 55) u119 119),Z3203,Z3203⟩⟩,⟨⟨Z760,(R Z5013 u36 36),Z760,Z760⟩,⟨Z1505,Z6474,Z1505,Z1505⟩,⟨Z2582,(R (R Z7172 u55 55) u119 119),Z2582,Z2582⟩,Z3509⟩,⟨⟨Z927,Z5439,Z927,Z927⟩,⟨Z1631,Z6732,Z1631,Z1631⟩,⟨Z2764,Z7441,Z2764,Z2764⟩,Z4164⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u135 135),Z4728,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1135,Z5966,Z1135,Z1135⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6941,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7720,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z673,(R (R Z4842 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1379 91),Z6276,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2431,Z7079,Z2431,Z2431⟩,Z3260⟩,⟨⟨Z796,Z5115,Z796,Z796⟩,⟨(R Z1521 u158 158),(R (R Z6596 u55 55) u119 119),(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨(R Z2645 u119 119),(R Z7335 u104 104),(R Z2645 u119 119),(R Z2645 u119 119)⟩,Z3620⟩,⟨⟨(R u91 Z979 91),Z5503,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,Z6788,Z1656,Z1656⟩,⟨Z2800,(R (R Z7481 u55 55) u119 119),Z2800,Z2800⟩,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4380,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,Z5591,Z1002,Z1002⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6801,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2805,Z7487,Z2805,Z2805⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4739 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1140,Z6006,Z1140,Z1140⟩,⟨Z2170,Z6948,Z2170,Z2170⟩,⟨(R u44 Z3069 44),(R (R Z7728 u55 55) u119 119),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4852 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1384 91),Z6293,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2436 44),(R Z7087 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3266⟩,⟨⟨Z804,Z5127,Z804,Z804⟩,⟨Z1531,(R Z6608 u104 104),Z1531,Z1531⟩,⟨Z2651,(R (R Z7341 u55 55) u119 119),Z2651,Z2651⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4500,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,Z5735,Z1029,Z1029⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6857 u104 104),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2906 u104 104) u119 119),(R Z7540 u104 104),(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨Z512,(R (R Z4761 u8 8) u72 72),Z512,Z512⟩,⟨Z1206,Z6068,Z1206,Z1206⟩,⟨Z2276,(R Z7001 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3143 121),(R (R Z7794 u55 55) u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z701,(R (R (R Z4872 u8 8) u42 42) u72 72),Z701,Z701⟩,⟨(R u27 Z1402 27),(R (R Z6341 u55 55) u119 119),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2454 44),Z7124,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3282⟩,⟨⟨(R u1 Z833 1),Z5184,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1552,(R (R Z6682 u55 55) u119 119),Z1552,Z1552⟩,⟨Z2681,Z7385,Z2681,Z2681⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z4588 u36 36),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5771 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6882,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2940 121),Z7640,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4781 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1249,Z6121,Z1249,Z1249⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z7026,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨Z3187,(R Z7816 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z738,(R (R Z4902 u8 8) u72 72),Z738,Z738⟩,⟨(R u85 Z1475 85),(R (R Z6394 u55 55) u119 119),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2537,Z7159,Z2537,Z2537⟩,Z3310⟩,⟨⟨Z910,(R Z5378 u36 36),Z910,Z910⟩,⟨(R u91 Z1597 91),Z6715,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,(R (R Z7409 u55 55) u119 119),Z2700,Z2700⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z4684,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1124 85),Z5850,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6927,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2976 121),(R (R Z7676 u55 55) u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z645,(R (R Z4811 u8 8) u72 72),Z645,Z645⟩,⟨Z1329,Z6168,Z1329,Z1329⟩,⟨Z2389,Z7064,Z2389,Z2389⟩,⟨Z3208,(R (R Z7849 u55 55) u119 119),Z3208,Z3208⟩⟩,⟨⟨Z770,Z5060,Z770,Z770⟩,⟨Z1510,Z6509,Z1510,Z1510⟩,⟨(R Z2591 u98 98),Z7303,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3564⟩,⟨⟨Z933,(R (R Z5464 u36 36) u42 42),Z933,Z933⟩,⟨Z1642,Z6743,Z1642,Z1642⟩,⟨(R (R Z2776 u38 38) u182 182),(R Z7462 u104 104),(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4416,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1012,(R Z5618 u42 42),Z1012,Z1012⟩,⟨Z1799,(R Z6821 u104 104),Z1799,Z1799⟩,⟨Z2872,(R Z7504 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4744 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R Z1170 u21 21) u55 55),(R (R Z6024 u55 55) u119 119),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z2217 u108 108),(R (R Z6957 u55 55) u119 119),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3099 u108 108),(R Z7772 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4858 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1389 91),Z6305,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2440 44),(R (R Z7093 u55 55) u119 119),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3270⟩,⟨⟨Z810,(R (R Z5148 u36 36) u42 42),Z810,Z810⟩,⟨Z1538,(R Z6620 u104 104),Z1538,Z1538⟩,⟨Z2658,Z7350,Z2658,Z2658⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4516 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1033,Z5748,Z1033,Z1033⟩,⟨(R u37 Z1887 37),Z6869,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u57 Z2915 57),(R (R (R Z7544 u55 55) u104 104) u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4766 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1214,Z6082,Z1214,Z1214⟩,⟨(R u101 Z2304 101),(R (R Z7007 u55 55) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3158,(R Z7804 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z711,(R (R Z4877 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1422 91),Z6358,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2471,Z7139,Z2471,Z2471⟩,Z3296⟩,⟨⟨(R u65 Z866 65),Z5191,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z6690,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2685,Z7389,Z2685,Z2685⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R Z4616 u42 42),Z183,Z183⟩,⟨Z1106,(R Z5780 u36 36),Z1106,Z1106⟩,⟨Z1958,(R Z6893 u104 104),Z1958,Z1958⟩,⟨(R u121 Z2944 121),Z7655,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4785 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1253 u72 72),(R Z6137 u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2367,Z7030,Z2367,Z2367⟩,⟨Z3195,(R (R Z7835 u55 55) u119 119),Z3195,Z3195⟩⟩,⟨⟨Z752,Z4910,Z752,Z752⟩,⟨(R u85 Z1493 85),Z6449,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u34 Z2557 34),Z7163,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3314⟩,⟨⟨Z918,(R Z5387 u42 42),Z918,Z918⟩,⟨Z1620,(R Z6723 u104 104),Z1620,Z1620⟩,⟨(R u101 Z2734 101),Z7429,(R u101 Z2734 101),(R u101 Z2734 101)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4700,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1128 85),Z5870,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6931,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨(R u121 Z2980 121),Z7682,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4826 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1355,Z6246,Z1355,Z1355⟩,⟨Z2411,Z7068,Z2411,Z2411⟩,(R Z3233 u55 55)⟩,⟨⟨Z774,Z5083,Z774,Z774⟩,⟨Z1514,(R Z6569 u104 104),Z1514,Z1514⟩,⟨(R Z2620 u55 55),Z7311,(R Z2620 u55 55),(R Z2620 u55 55)⟩,Z3589⟩,⟨⟨(R u27 Z945 27),(R Z5471 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,Z6770,Z1648,Z1648⟩,⟨Z2781,(R (R (R Z7466 u55 55) u104 104) u119 119),Z2781,Z2781⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4444,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,(R Z5670 u36 36),Z1016,Z1016⟩,⟨Z1815,Z6833,Z1815,Z1815⟩,⟨Z2876,(R (R Z7510 u55 55) u119 119),Z2876,Z2876⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4752 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1180,Z6038,Z1180,Z1180⟩,⟨Z2222,Z6977,Z2222,Z2222⟩,⟨(R Z3103 u108 108),Z7784,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z686,(R (R (R Z4863 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨(R u91 Z1393 91),(R Z6317 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2444,Z7112,Z2444,Z2444⟩,Z3274⟩,⟨⟨Z819,(R Z5155 u36 36),Z819,Z819⟩,⟨Z1543,(R Z6626 u104 104),Z1543,Z1543⟩,⟨(R (R Z2670 u36 36) u180 180),(R Z7371 u104 104),(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4544,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R (R Z5754 u36 36) u42 42),Z1037,Z1037⟩,⟨(R u101 Z1891 101),Z6873,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2932 121),(R (R Z7555 u55 55) u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4771 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1227 u8 8) u152 152),(R (R Z6094 u55 55) u119 119),(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,⟨(R u101 Z2313 101),(R Z7012 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3177,(R Z7808 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4887 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1426 91),(R Z6370 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2485 u104 104),(R (R Z7143 u55 55) u119 119),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3300⟩,⟨⟨Z884,Z5218,Z884,Z884⟩,⟨(R u91 Z1580 91),(R (R Z6696 u55 55) u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2689,(R (R Z7395 u55 55) u119 119),Z2689,Z2689⟩,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4652,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1110,(R Z5799 u42 42),Z1110,Z1110⟩,⟨(R u37 Z1969 37),Z6898,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2948 57),(R Z7661 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4800 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6146,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2376,Z7035,Z2376,Z2376⟩,⟨Z3200,Z7839,Z3200,Z3200⟩⟩,⟨⟨Z757,Z4991,Z757,Z757⟩,⟨Z1502,Z6469,Z1502,Z1502⟩,⟨Z2574,Z7169,Z2574,Z2574⟩,Z3341⟩,⟨⟨Z924,(R Z5433 u36 36),Z924,Z924⟩,⟨Z1627,Z6728,Z1627,Z1627⟩,⟨Z2753,Z7435,Z2753,Z2753⟩,Z4108⟩⟩,⟨⟨⟨Z300,Z4716,Z300,Z300⟩,⟨Z1132,(R Z5922 u104 104),Z1132,Z1132⟩,⟨(R u121 Z2106 121),Z6937,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7703 u55 55) u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4836 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1364 27),(R Z6264 u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2425,Z7076,Z2425,Z2425⟩,Z3247⟩,⟨⟨Z783,Z5090,Z783,Z783⟩,⟨Z1518,Z6590,Z1518,Z1518⟩,⟨(R Z2641 u119 119),(R (R Z7318 u55 55) u119 119),(R Z2641 u119 119),(R Z2641 u119 119)⟩,Z3615⟩,⟨⟨(R u91 Z971 91),Z5491,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,(R (R Z6777 u55 55) u119 119),Z1653,Z1653⟩,⟨Z2794,(R (R Z7477 u55 55) u119 119),Z2794,Z2794⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4464,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,(R (R Z5708 u36 36) u42 42),Z1025,Z1025⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6848 u104 104),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2896,(R Z7531 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4756 u8 8) u72 72),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1199 u119 119),Z6054,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u44 Z2242 44),Z6986,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3132 121),(R (R Z7789 u55 55) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z690 10),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1398 27),Z6326,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2449,(R (R Z7116 u55 55) u119 119),Z2449,Z2449⟩,Z3278⟩,⟨⟨Z826,Z5175,Z826,Z826⟩,⟨Z1548,(R (R Z6665 u55 55) u119 119),Z1548,Z1548⟩,⟨Z2677,(R (R (R Z7375 u55 55) u104 104) u119 119),Z2677,Z2677⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4564 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1041,(R Z5761 u36 36),Z1041,Z1041⟩,⟨(R u101 Z1896 101),Z6878,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2936 121),Z7563,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z560,(R (R Z4776 u8 8) u72 72),Z560,Z560⟩,⟨Z1240,Z6109,Z1240,Z1240⟩,⟨(R u101 Z2322 101),Z7022,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3182,(R Z7812 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z724,(R (R Z4898 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1430 91),Z6380,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),(R Z7149 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3306⟩,⟨⟨Z901,(R Z5354 u42 42),Z901,Z901⟩,⟨(R u91 Z1590 91),(R (R Z6702 u55 55) u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2693,Z7405,Z2693,Z2693⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4668,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1114,Z5817,Z1114,Z1114⟩,⟨(R u101 Z1997 101),Z6918,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2955 57),(R (R (R Z7665 u55 55) u104 104) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z639 u141 141),(R (R (R Z4804 u8 8) u42 42) u72 72),(R Z639 u141 141),(R Z639 u141 141)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6160,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2380,Z7057,Z2380,Z2380⟩,⟨Z3204,(R (R Z7844 u55 55) u119 119),Z3204,Z3204⟩⟩,⟨⟨Z761,(R Z5014 u36 36),Z761,Z761⟩,⟨Z1506,(R (R Z6485 u55 55) u119 119),Z1506,Z1506⟩,⟨Z2585,Z7293,Z2585,Z2585⟩,Z3512⟩,⟨⟨Z929,Z5443,Z929,Z929⟩,⟨Z1632,Z6733,Z1632,Z1632⟩,⟨Z2766,(R (R Z7442 u55 55) u119 119),Z2766,Z2766⟩,Z4176⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u135 135),Z4732,(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1136,Z5974,Z1136,Z1136⟩,⟨(R (R Z2166 u74 74) u108 108),Z6942,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7721 u55 55) u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z674,(R (R Z4843 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1380 91),Z6284,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2432,(R (R Z7080 u55 55) u119 119),Z2432,Z2432⟩,(R Z3262 u119 119)⟩,⟨⟨(R (R Z798 u8 8) u144 144),Z5116,(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1527,Z6598,Z1527,Z1527⟩,⟨(R Z2646 u119 119),Z7337,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3763⟩,⟨⟨(R u91 Z980 91),Z5505,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z6790,Z1657,Z1657⟩,⟨Z2801,Z7483,Z2801,Z2801⟩,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4404,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,Z5601,Z1005,Z1005⟩,⟨Z1765,Z6803,Z1765,Z1765⟩,⟨Z2859,(R (R Z7488 u55 55) u119 119),Z2859,Z2859⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4740 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1141,Z6018,Z1141,Z1141⟩,⟨(R u44 Z2175 44),(R Z6951 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z3074,(R (R Z7730 u55 55) u119 119),Z3074,Z3074⟩⟩,⟨⟨Z679,(R (R Z4855 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1385 91),Z6296,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2437,Z7090,Z2437,Z2437⟩,Z3267⟩,⟨⟨Z806,(R Z5128 u36 36),Z806,Z806⟩,⟨Z1533,(R Z6614 u104 104),Z1533,Z1533⟩,⟨Z2652,Z7342,Z2652,Z2652⟩,Z3787⟩⟩,⟨⟨⟨Z88,Z4504,Z88,Z88⟩,⟨Z1030,Z5736,Z1030,Z1030⟩,⟨(R u37 Z1879 37),(R Z6859 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2908 u104 104) u119 119),(R Z7541 u104 104),(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4762 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1208,(R Z6070 u104 104),Z1208,Z1208⟩,⟨(R u37 Z2278 37),Z7003,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3144 121),Z7795,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z705,(R (R (R Z4873 u8 8) u42 42) u72 72),Z705,Z705⟩,⟨(R u27 Z1403 27),(R (R Z6342 u55 55) u119 119),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2455,Z7125,Z2455,Z2455⟩,Z3284⟩,⟨⟨(R u1 Z840 1),Z5187,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1554 27),(R (R Z6684 u55 55) u119 119),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2682,(R (R Z7386 u55 55) u119 119),Z2682,Z2682⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z4596 u42 42),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5775 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1939 101),(R (R Z6883 u55 55) u119 119),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2941 121),(R (R Z7641 u55 55) u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4782 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1250 u72 72),Z6125,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7027,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z3192,(R (R (R Z7817 u55 55) u104 104) u119 119),Z3192,Z3192⟩⟩,⟨⟨Z739,(R (R Z4903 u8 8) u72 72),Z739,Z739⟩,⟨(R u85 Z1481 85),(R (R Z6396 u55 55) u119 119),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2541,Z7160,Z2541,Z2541⟩,Z3311⟩,⟨⟨Z911,(R Z5379 u36 36),Z911,Z911⟩,⟨(R u91 Z1598 91),Z6716,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2706 37),Z7410,(R u37 Z2706 37),(R u37 Z2706 37)⟩,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z4688,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1125 85),Z5851,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6928,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2977 121),Z7678,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z647,(R (R Z4812 u8 8) u72 72),Z647,Z647⟩,⟨Z1344,Z6233,Z1344,Z1344⟩,⟨Z2392,Z7065,Z2392,Z2392⟩,⟨Z3209,Z7850,Z3209,Z3209⟩⟩,⟨⟨Z771,Z5062,Z771,Z771⟩,⟨Z1511,Z6524,Z1511,Z1511⟩,⟨(R Z2592 u98 98),Z7304,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3568⟩,⟨⟨Z934,(R Z5467 u36 36),Z934,Z934⟩,⟨Z1643,Z6745,Z1643,Z1643⟩,⟨(R (R Z2777 u38 38) u182 182),(R Z7463 u104 104),(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1013,(R Z5619 u42 42),Z1013,Z1013⟩,⟨Z1812,Z6825,Z1812,Z1812⟩,⟨Z2873,Z7506,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4745 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1175 85),Z6026,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2219 u108 108),Z6973,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3100,(R (R (R Z7774 u55 55) u104 104) u119 119),Z3100,Z3100⟩⟩,⟨⟨(R u10 Z683 10),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1390 91),Z6306,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2441 44),Z7094,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3271⟩,⟨⟨Z813,(R Z5149 u36 36),Z813,Z813⟩,⟨Z1539,(R (R (R Z6621 u55 55) u104 104) u119 119),Z1539,Z1539⟩,⟨Z2660,(R (R Z7351 u55 55) u119 119),Z2660,Z2660⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4520 u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1034,Z5749,Z1034,Z1034⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z6870,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨(R u57 Z2923 57),(R Z7545 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4768 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1216,Z6090,Z1216,Z1216⟩,⟨(R u101 Z2307 101),Z7008,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3172,(R Z7805 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z712,(R (R Z4882 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1423 91),Z6366,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2477,Z7140,Z2477,Z2477⟩,Z3297⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5192,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1565 27),Z6691,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2686,(R (R Z7390 u55 55) u119 119),Z2686,Z2686⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4636,Z187,Z187⟩,⟨Z1107,(R Z5783 u36 36),Z1107,Z1107⟩,⟨(R u37 Z1959 37),Z6895,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2945 121),Z7657,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4788 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1254,(R Z6138 u104 104),Z1254,Z1254⟩,⟨Z2368,(R (R Z7032 u55 55) u119 119),Z2368,Z2368⟩,⟨Z3196,Z7836,Z3196,Z3196⟩⟩,⟨⟨Z753,(R Z4912 u42 42),Z753,Z753⟩,⟨Z1496,Z6450,Z1496,Z1496⟩,⟨(R u34 Z2560 34),(R (R Z7165 u55 55) u119 119),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3315⟩,⟨⟨Z920,Z5399,Z920,Z920⟩,⟨Z1621,Z6725,Z1621,Z1621⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7430,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4704,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1129 85),Z5871,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6932,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2981 121),(R (R Z7683 u55 55) u119 119),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4827 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1356 u74 74),Z6249,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2414,Z7070,Z2414,Z2414⟩,(R Z3236 u55 55)⟩,⟨⟨Z775,Z5084,Z775,Z775⟩,⟨Z1515,Z6578,Z1515,Z1515⟩,⟨Z2623,(R Z7312 u104 104),Z2623,Z2623⟩,Z3595⟩,⟨⟨(R u27 Z954 27),(R Z5477 u42 42),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,(R Z6771 u104 104),Z1649,Z1649⟩,⟨Z2784,(R Z7467 u104 104),Z2784,Z2784⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4448,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R Z5674 u42 42),Z1018,Z1018⟩,⟨Z1817,Z6835,Z1817,Z1817⟩,⟨Z2877,Z7513,Z2877,Z2877⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z4753 u8 8) u72 72),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1182,Z6040,Z1182,Z1182⟩,⟨(R u44 Z2229 44),Z6978,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3105,(R (R Z7785 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z687,(R (R (R Z4864 u8 8) u36 36) u72 72),Z687,Z687⟩,⟨Z1394,(R Z6318 u104 104),Z1394,Z1394⟩,⟨(R u44 Z2446 44),Z7113,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3275⟩,⟨⟨Z822,(R Z5158 u42 42),Z822,Z822⟩,⟨Z1544,(R Z6628 u104 104),Z1544,Z1544⟩,⟨(R (R Z2673 u36 36) u180 180),(R Z7372 u104 104),(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4548,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1038,(R (R Z5757 u36 36) u42 42),Z1038,Z1038⟩,⟨(R u101 Z1892 101),Z6875,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2933 121),Z7558,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4772 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,(R (R Z6096 u55 55) u119 119),Z1232,Z1232⟩,⟨(R u101 Z2316 101),(R Z7013 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3178,(R Z7809 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4888 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1427 91),(R Z6372 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7144,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3302⟩,⟨⟨Z894,(R Z5282 u42 42),Z894,Z894⟩,⟨(R u91 Z1584 91),Z6698,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2690,Z7396,Z2690,Z2690⟩,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z4656,Z191,Z191⟩,⟨Z1111,(R Z5800 u42 42),Z1111,Z1111⟩,⟨(R u37 Z1971 37),(R (R Z6899 u55 55) u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2950 57),(R Z7662 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4801 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6148,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2377,(R (R Z7036 u55 55) u119 119),Z2377,Z2377⟩,⟨Z3201,(R (R Z7840 u55 55) u119 119),Z3201,Z3201⟩⟩,⟨⟨Z758,Z5010,Z758,Z758⟩,⟨Z1503,Z6470,Z1503,Z1503⟩,⟨Z2578,(R (R Z7170 u55 55) u119 119),Z2578,Z2578⟩,Z3465⟩,⟨⟨Z925,Z5436,Z925,Z925⟩,⟨Z1628,(R (R Z6729 u55 55) u119 119),Z1628,Z1628⟩,⟨Z2755,Z7438,Z2755,Z2755⟩,Z4112⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u135 135),Z4720,(R (R Z321 u8 8) u135 135),(R (R Z321 u8 8) u135 135)⟩,⟨Z1133,(R (R Z5946 u55 55) u119 119),Z1133,Z1133⟩,⟨Z2112,(R Z6938 u104 104),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7710 u55 55) u104 104) u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z671,(R (R Z4838 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1377 27),Z6269,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2429,Z7077,Z2429,Z2429⟩,(R Z3258 u119 119)⟩,⟨⟨Z787,Z5091,Z787,Z787⟩,⟨Z1519,(R (R Z6593 u55 55) u119 119),Z1519,Z1519⟩,⟨(R Z2642 u119 119),Z7332,(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3616⟩,⟨⟨(R u91 Z973 91),Z5492,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z6782,Z1654,Z1654⟩,⟨Z2796,Z7479,Z2796,Z2796⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4468,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1026,(R Z5719 u42 42),Z1026,Z1026⟩,⟨(R (R Z1867 u98 98) u104 104),Z6853,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2898,Z7536,Z2898,Z2898⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R Z4757 u8 8) u72 72),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1201,Z6056,Z1201,Z1201⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6988,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3136 121),Z7790,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,(R (R (R Z4868 u8 8) u42 42) u72 72),Z691,Z691⟩,⟨(R u27 Z1399 27),Z6329,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2450,Z7119,Z2450,Z2450⟩,Z3279⟩,⟨⟨(R Z827 u72 72),Z5176,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1549,(R (R Z6666 u55 55) u119 119),Z1549,Z1549⟩,⟨Z2678,(R Z7376 u104 104),Z2678,Z2678⟩,Z3877⟩⟩,⟨⟨⟨Z141,(R Z4576 u36 36),Z141,Z141⟩,⟨(R u85 Z1070 85),(R Z5762 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1898 101),(R (R Z6879 u55 55) u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2937 121),(R (R Z7564 u55 55) u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z565,(R (R Z4777 u8 8) u72 72),Z565,Z565⟩,⟨Z1242,Z6110,Z1242,Z1242⟩,⟨Z2329,Z7023,Z2329,Z2329⟩,⟨Z3183,(R (R (R Z7813 u55 55) u104 104) u119 119),Z3183,Z3183⟩⟩,⟨⟨Z726,(R (R Z4899 u8 8) u72 72),Z726,Z726⟩,⟨Z1447,Z6390,Z1447,Z1447⟩,⟨(R u121 Z2519 121),(R (R (R Z7150 u55 55) u104 104) u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3307⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R (R Z5373 u36 36) u42 42),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u91 Z1591 91),(R (R Z6704 u55 55) u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2695,Z7406,Z2695,Z2695⟩,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4672,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1115,Z5847,Z1115,Z1115⟩,⟨(R u101 Z1999 101),Z6921,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2973 121),Z7673,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z640 u141 141),(R (R Z4807 u8 8) u72 72),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6161 u55 55) u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2381,Z7059,Z2381,Z2381⟩,⟨Z3205,Z7845,Z3205,Z3205⟩⟩,⟨⟨Z764,(R Z5018 u36 36),Z764,Z764⟩,⟨Z1507,(R (R Z6486 u55 55) u119 119),Z1507,Z1507⟩,⟨(R Z2588 u98 98),Z7296,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3515⟩,⟨⟨Z930,Z5450,Z930,Z930⟩,⟨Z1634,Z6736,Z1634,Z1634⟩,⟨Z2768,Z7458,Z2768,Z2768⟩,Z4180⟩⟩,⟨⟨⟨(R Z326 u135 135),(R (R Z4733 u8 8) u72 72),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨Z1137,Z5982,Z1137,Z1137⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6943,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7723,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z675,(R (R Z4846 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1381 91),(R (R Z6285 u55 55) u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2433,Z7083,Z2433,Z2433⟩,(R Z3263 u119 119)⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z5117 u36 36),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1528,Z6600,Z1528,Z1528⟩,⟨Z2647,Z7338,Z2647,Z2647⟩,Z3776⟩,⟨⟨Z985,Z5507,Z985,Z985⟩,⟨Z1658,(R (R Z6791 u55 55) u119 119),Z1658,Z1658⟩,⟨Z2802,(R (R Z7484 u55 55) u119 119),Z2802,Z2802⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z4408,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z1008,(R (R Z5608 u36 36) u42 42),Z1008,Z1008⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R Z6804 u55 55) u119 119),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2870,Z7501,Z2870,Z2870⟩⟩,⟨⟨(R Z352 u69 69),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1147,Z6020,Z1147,Z1147⟩,⟨Z2207,Z6953,Z2207,Z2207⟩,⟨Z3089,(R (R Z7732 u55 55) u119 119),Z3089,Z3089⟩⟩,⟨⟨Z680,(R (R Z4856 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1387 91),Z6301,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2438,Z7091,Z2438,Z2438⟩,Z3268⟩,⟨⟨Z807,(R Z5139 u42 42),Z807,Z807⟩,⟨Z1536,(R Z6616 u104 104),Z1536,Z1536⟩,⟨Z2654,Z7347,Z2654,Z2654⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4508,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,Z5737,Z1031,Z1031⟩,⟨(R u37 Z1880 37),(R Z6860 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2909 u104 104) u119 119),(R Z7542 u104 104),(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4764 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1210,(R Z6072 u104 104),Z1210,Z1210⟩,⟨(R u37 Z2285 37),Z7005,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3150 121),(R (R Z7796 u55 55) u119 119),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z706,(R (R (R Z4874 u8 8) u42 42) u72 72),Z706,Z706⟩,⟨(R u27 Z1404 27),Z6354,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2464,(R (R Z7126 u55 55) u119 119),Z2464,Z2464⟩,Z3291⟩,⟨⟨(R u65 Z859 65),Z5188,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z6688,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2683,Z7387,Z2683,Z2683⟩,Z3883⟩⟩,⟨⟨⟨Z176,(R Z4608 u42 42),Z176,Z176⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5776 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1940 101),Z6889,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2942 121),(R Z7652 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,(R (R Z4783 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1251 u72 72),Z6126,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z7028,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨Z3193,Z7833,Z3193,Z3193⟩⟩,⟨⟨Z747,Z4906,Z747,Z747⟩,⟨(R u85 Z1482 85),Z6398,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u34 Z2553 34),(R (R Z7161 u55 55) u119 119),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3312⟩,⟨⟨Z913,(R Z5382 u42 42),Z913,Z913⟩,⟨Z1606,Z6720,Z1606,Z1606⟩,⟨(R u37 Z2708 37),Z7425,(R u37 Z2708 37),(R u37 Z2708 37)⟩,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z4692,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u85 Z1126 85),Z5852,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6929,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2978 121),Z7679,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z650,(R (R Z4815 u8 8) u72 72),Z650,Z650⟩,⟨Z1351,Z6234,Z1351,Z1351⟩,⟨Z2401,(R (R Z7066 u55 55) u119 119),Z2401,Z2401⟩,⟨Z3210,(R (R Z7851 u55 55) u119 119),Z3210,Z3210⟩⟩,⟨⟨Z772,Z5067,Z772,Z772⟩,⟨Z1512,(R (R Z6525 u55 55) u119 119),Z1512,Z1512⟩,⟨(R Z2593 u98 98),(R (R Z7305 u55 55) u119 119),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3570⟩,⟨⟨Z935,(R Z5468 u36 36),Z935,Z935⟩,⟨Z1646,(R (R Z6746 u55 55) u119 119),Z1646,Z1646⟩,⟨(R (R Z2778 u38 38) u182 182),(R Z7464 u104 104),(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4428,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1014,Z5636,Z1014,Z1014⟩,⟨Z1813,Z6826,Z1813,Z1813⟩,⟨Z2874,Z7507,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4749 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1176 85),Z6028,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2220 u108 108),(R Z6974 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3101 u108 108),(R Z7775 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u10 Z684 10),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1391 91),Z6308,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2442 44),Z7109,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3272⟩,⟨⟨Z815,(R Z5150 u36 36),Z815,Z815⟩,⟨Z1540,(R (R (R Z6622 u55 55) u104 104) u119 119),Z1540,Z1540⟩,⟨Z2662,(R (R Z7368 u55 55) u119 119),Z2662,Z2662⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4536,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,Z5750,Z1035,Z1035⟩,⟨(R u101 Z1889 101),Z6871,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2930 121),Z7552,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4769 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1219,Z6092,Z1219,Z1219⟩,⟨(R u101 Z2310 101),(R Z7010 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3173,(R (R (R Z7806 u55 55) u104 104) u119 119),Z3173,Z3173⟩⟩,⟨⟨Z713,(R (R Z4885 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1424 91),Z6368,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7141,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3298⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5199 u42 42),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1570 27),Z6692,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2687,Z7391,Z2687,Z2687⟩,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4640,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1108,(R Z5790 u42 42),Z1108,Z1108⟩,⟨(R u37 Z1960 37),Z6896,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2946,(R (R Z7658 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4795 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6140 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2371,Z7033,Z2371,Z2371⟩,⟨Z3198,Z7837,Z3198,Z3198⟩⟩,⟨⟨Z754,(R Z4957 u42 42),Z754,Z754⟩,⟨Z1500,(R Z6461 u104 104),Z1500,Z1500⟩,⟨Z2563,Z7167,Z2563,Z2563⟩,Z3316⟩,⟨⟨Z921,Z5431,Z921,Z921⟩,⟨Z1622,Z6726,Z1622,Z1622⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7431,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z4080⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4708,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),Z5890,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2093 121),Z6934,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),(R (R Z7685 u55 55) u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1357 u74 74),(R Z6261 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2416,Z7071,Z2416,Z2416⟩,Z3240⟩,⟨⟨Z777,Z5085,Z777,Z777⟩,⟨Z1516,Z6587,Z1516,Z1516⟩,⟨Z2630,Z7316,Z2630,Z2630⟩,Z3596⟩,⟨⟨(R u91 Z964 91),(R Z5479 u42 42),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1651,Z6774,Z1651,Z1651⟩,⟨Z2790,Z7475,Z2790,Z2790⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4456,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,(R Z5677 u42 42),Z1021,Z1021⟩,⟨Z1854,Z6836,Z1854,Z1854⟩,⟨Z2878,Z7516,Z2878,Z2878⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4754 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1186 85),Z6042,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2230 44),Z6979,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3106 57),Z7786,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z688 10),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1395 27),(R Z6320 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2447 44),Z7114,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3276⟩,⟨⟨(R Z824 u72 72),(R Z5161 u42 42),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1546,Z6654,Z1546,Z1546⟩,⟨Z2674,(R Z7373 u104 104),Z2674,Z2674⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4556 u36 36) u42 42),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,(R (R Z5758 u36 36) u42 42),Z1039,Z1039⟩,⟨(R u101 Z1894 101),(R (R Z6876 u55 55) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2934 121),(R (R Z7559 u55 55) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4773 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1234,Z6100,Z1234,Z1234⟩,⟨(R u101 Z2317 101),(R (R (R Z7014 u55 55) u104 104) u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3180,(R (R (R Z7810 u55 55) u104 104) u119 119),Z3180,Z3180⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4890 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1428 91),Z6377,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7146 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3303⟩,⟨⟨Z896,Z5314,Z896,Z896⟩,⟨(R u91 Z1585 91),Z6700,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2691,Z7400,Z2691,Z2691⟩,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4660,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1112,(R Z5803 u42 42),Z1112,Z1112⟩,⟨(R u37 Z1973 37),Z6900,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2951 57),(R Z7663 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,(R (R Z4802 u8 8) u72 72),Z618,Z618⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6149,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2378,Z7053,Z2378,Z2378⟩,⟨Z3202,Z7841,Z3202,Z3202⟩⟩,⟨⟨Z759,(R (R Z5012 u36 36) u42 42),Z759,Z759⟩,⟨Z1504,Z6472,Z1504,Z1504⟩,⟨Z2580,Z7171,Z2580,Z2580⟩,Z3508⟩,⟨⟨Z926,Z5437,Z926,Z926⟩,⟨Z1629,Z6730,Z1629,Z1629⟩,⟨Z2757,Z7440,Z2757,Z2757⟩,(R Z4156 u42 42)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u135 135),Z4724,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨Z1134,Z5954,Z1134,Z1134⟩,⟨(R (R Z2164 u98 98) u108 108),Z6940,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7719,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z672 10),(R (R (R Z4840 u8 8) u42 42) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1378 91),Z6270,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2430,Z7078,Z2430,Z2430⟩,(R Z3259 u119 119)⟩,⟨⟨Z793,(R Z5093 u42 42),Z793,Z793⟩,⟨Z1520,(R (R Z6594 u55 55) u119 119),Z1520,Z1520⟩,⟨Z2644,Z7334,Z2644,Z2644⟩,Z3619⟩,⟨⟨(R u91 Z977 91),Z5493,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,(R Z6785 u104 104),Z1655,Z1655⟩,⟨Z2797,Z7480,Z2797,Z2797⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4472,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,(R Z5723 u42 42),Z1027,Z1027⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6854 u55 55) u119 119),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2900,(R (R Z7537 u55 55) u119 119),Z2900,Z2900⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨Z1202,Z6058,Z1202,Z1202⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6989,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3138 121),(R (R Z7792 u55 55) u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z699,(R (R (R Z4869 u8 8) u42 42) u72 72),Z699,Z699⟩,⟨(R u27 Z1400 27),Z6338,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2452 44),Z7122,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3280⟩,⟨⟨(R Z828 u72 72),Z5177,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1550,Z6669,Z1550,Z1550⟩,⟨Z2679,Z7383,Z2679,Z2679⟩,Z3879⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R Z4580 u36 36),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5765 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z6880,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2938 121),Z7565,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4778 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1245,Z6112,Z1245,Z1245⟩,⟨Z2345,Z7024,Z2345,Z2345⟩,⟨Z3184,(R Z7814 u104 104),Z3184,Z3184⟩⟩,⟨⟨Z728,(R (R Z4900 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1469 u21 21),Z6392,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2523 121),(R Z7151 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3308⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R Z5376 u36 36),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u91 Z1592 91),(R (R Z6709 u55 55) u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2697,Z7407,Z2697,Z2697⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4676,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1122 85),Z5848,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2009 u104 104) u119 119),(R Z6924 u104 104),(R (R Z2009 u104 104) u119 119),(R (R Z2009 u104 104) u119 119)⟩,⟨(R u121 Z2974 121),Z7674,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z643 u141 141),(R (R Z4809 u8 8) u72 72),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨Z1307,(R (R Z6162 u55 55) u119 119),Z1307,Z1307⟩,⟨Z2382,(R Z7060 u104 104),Z2382,Z2382⟩,⟨Z3206,(R (R Z7846 u55 55) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z765,(R Z5022 u42 42),Z765,Z765⟩,⟨Z1508,(R (R Z6488 u55 55) u119 119),Z1508,Z1508⟩,⟨Z2589,(R Z7299 u104 104),Z2589,Z2589⟩,Z3543⟩,⟨⟨Z931,(R Z5454 u36 36),Z931,Z931⟩,⟨Z1635,Z6737,Z1635,Z1635⟩,⟨Z2771,(R (R Z7459 u55 55) u119 119),Z2771,Z2771⟩,Z4184⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4734 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1138,Z5986,Z1138,Z1138⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6944 u55 55) u119 119),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7725 u55 55) u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4847 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1382 91),(R (R Z6286 u55 55) u119 119),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2434,Z7084,Z2434,Z2434⟩,Z3264⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R Z5118 u42 42),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨Z1529,(R Z6605 u104 104),Z1529,Z1529⟩,⟨Z2648,Z7339,Z2648,Z2648⟩,Z3780⟩,⟨⟨Z989,Z5587,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6795,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2803,Z7485,Z2803,Z2803⟩,Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26791 ok26791)
