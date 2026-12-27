import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114833089) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 954870334661230632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 8264916051025648255006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134706081112293) (lf 120957017227296) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 13490135177) (lf 3375401) (lf 13490135177) (lf 13490135177)) (node (lf 1342130966160048162) (lf 1135009370007896122) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 13893165199) (lf 9298023806540972556346) (lf 13893165199) (lf 13893165199)) (node (lf 8855486620552901755048) (lf 114359544709146) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10330428900450345598984) (lf 3211615) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639449) (lf 1135030264486920288) (lf 3825639449) (lf 3825639449)) (node (lf 8120967253) (lf 8560136001704948105224) (lf 8120967253) (lf 8120967253)) (node (lf 140203773485231) (lf 127556503011396) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52231030431759) (lf 109964250251288) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557073053) (lf 8265096191712208519192) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025162911) (lf 8560280119092047478796) (lf 123710025162911) (lf 123710025162911)) (lf 16712114361))) (node (node (node (lf 1204359) (lf 16175079617) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 109964250415148) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 1135017068535447592) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1802332) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3359031) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 1116999922857476160) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 1080990367828803686) (lf 16174948553) (lf 16174948553)) (node (lf 62129722712165) (lf 8560289133987883630618) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10404369013426366930962) (lf 3244397) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622825) (lf 1144046259834699888) (lf 16711622825) (lf 16711622825)) (node (lf 6376087579) (lf 103363488743436) (lf 6376087579) (lf 6376087579)) (node (lf 1657386792662171752) (lf 129757136912476) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 8191075032088930599054) (lf 1135014318682636312) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341807) (lf 9150620972045170425880) (lf 4228341807) (lf 4228341807)) (node (lf 6510338129) (lf 7231817309306648477710) (lf 6510338129) (lf 6510338129)) (lf 17114816731))) (node (node (node (lf 4630814725) (lf 3227913) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 109964250431534) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 6862999537914772619308) (lf 745551) (lf 745551)) (node (lf 1908841) (lf 129755526299716) (lf 1908841) (lf 1908841))) (node (node (lf 14027071629) (lf 3293509) (lf 14027071629) (lf 14027071629)) (node (lf 131403384938639) (lf 138551888470140) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820755) (lf 78074452492296) (lf 6241820755) (lf 6241820755)) (node (lf 139104127639781) (lf 8117450185926272122912) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 33537051025421) (lf 3473779) (lf 33537051025421) (lf 33537051025421)) (node (lf 137451705688218) (lf 6346436649659320827928) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332555767837) (lf 8559982881516640485388) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007715) (lf 8707854102468317904964) (lf 1007715) (lf 1007715))) (node (node (lf 10625612834976808796184) (lf 963877533110681628) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 6641602571436743295004) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 127552879132686) (lf 15101304993) (lf 15101304993)) (lf 16980599005))) (node (node (node (lf 11208302727) (lf 3490073) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 1035935128759353396) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 954873083842953262) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803303) (lf 130856782774366) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2080563219) (lf 3244369) (lf 2080563219) (lf 2080563219)) (node (lf 134153036562613) (lf 1026938375871692886) (lf 134153036562613) (lf 134153036562613)) (node (lf 5839151175) (lf 8117261021547782684680) (lf 5839151175) (lf 5839151175)) (node (lf 69826572574823) (lf 129753378816036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 121508719730829) (lf 3383707) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 9297933715856727310360) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520916) (lf 122055186694156) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389566517) (lf 8707863116264642429008) (lf 8389566517) (lf 8389566517))) (node (node (lf 15101075617) (lf 864777999202385950) (lf 15101075617) (lf 15101075617)) (node (lf 581699) (lf 8265006121918684200988) (lf 581699) (lf 581699)) (node (lf 59930162520101) (lf 8707908115977032499214) (lf 59930162520101) (lf 59930162520101)) (lf 2089087)))) (node (node (node (node (lf 155655) (lf 17114734817) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 1026927928699289640) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736550504854511682) (lf 9298167906335885885470) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 134705812644005) (lf 1343524) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1155211) (lf 3162411) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 109964048228416) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 1008916280579457088) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925227) (lf 129752707727386) (lf 1925227) (lf 1925227))) (node (node (lf 101165808427158) (lf 3342687) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120705081) (lf 1117018061242564708) (lf 8120705081) (lf 8120705081)) (node (lf 1549304248956272724) (lf 8560280116893024223240) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9372026984762366017742) (lf 120959567364166) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014166282395) (lf 963877532842246168) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971885) (lf 8265105198911463276568) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245099679) (lf 84671925010446) (lf 122610245099679) (lf 122610245099679)) (lf 2056315))) (node (node (node (lf 1335435) (lf 1144052859925168320) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1008913530458210348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614601) (lf 8265105207707556298792) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777123) (lf 1949806) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9961593105864873598982) (lf 3359035) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 129754989961380) (lf 116561655914580) (lf 129754989961380) (lf 129754989961380)) (node (lf 6107619411) (lf 9150548947436481200212) (lf 6107619411) (lf 6107619411)) (node (lf 68727060930661) (lf 107762877497376) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 120407060603027) (lf 3211631) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228358203) (lf 5829873772398985314328) (lf 4228358203) (lf 4228358203)) (node (lf 16846135515) (lf 120955675049996) (lf 16846135515) (lf 16846135515)) (node (lf 132507192107241) (lf 130856782774366) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140077751713934) (lf 756690508633669660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 7084261378811794538524) (lf 8523341871) (lf 8523341871)) (node (lf 6510321697) (lf 87970459942926) (lf 6510321697) (lf 6510321697)) (lf 9372081034554964132026))) (node (node (node (lf 11074117765) (lf 3244301) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 1026916381881040942) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1486246157188972610) (lf 9297996777246626889772) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 66528037642343) (lf 127556637229126) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 114358739894408) (lf 3227975) (lf 114358739894408) (lf 114358739894408)) (node (lf 130853629116558) (lf 1008922877850550356) (lf 130853629116558) (lf 130853629116558)) (node (lf 7852499029) (lf 90169080578056) (lf 7852499029) (lf 7852499029)) (node (lf 132507057823917) (lf 8707800039481580060704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 51129505521677) (lf 3408249) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026781) (lf 8264898033328603856920) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839366271999406669852) (lf 8117288045344570212364) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2007251) (lf 8191291226307494019142) (lf 2007251) (lf 2007251))) (node (node (lf 10625756967207516209176) (lf 1026927927893983260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1441187619047702560) (lf 8264916049926136627228) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181492323) (lf 8117450176030667472910) (lf 7181492323) (lf 7181492323)) (lf 139105067049149))) (node (node (node (lf 13355835527) (lf 3277083) (lf 13355835527) (lf 13355835527)) (node (lf 128104447385737) (lf 1144021519816441908) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 8855274923874838855732) (lf 6375989319) (lf 6375989319)) (node (lf 136904835915945) (lf 87971265249306) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268893319) (lf 3162451) (lf 10268893319) (lf 10268893319)) (node (lf 466983) (lf 1117010368419266646) (lf 466983) (lf 466983)) (node (lf 122609976533143) (lf 8117288043145546956808) (lf 122609976533143) (lf 122609976533143)) (node (lf 61030076833839) (lf 8117414159328276348964) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 8117414157133615939724) (lf 3539327) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 8264952076524132401176) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232471708) (lf 7231970430594467725324) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16712114405) (lf 8707863122861712195676) (lf 16712114405) (lf 16712114405))) (node (node (lf 6644080675) (lf 963857191004717086) (lf 6644080675) (lf 6644080675)) (node (lf 1630403) (lf 1026930676673052700) (lf 1630403) (lf 1630403)) (node (lf 64328477483045) (lf 1261594) (lf 64328477483045) (lf 64328477483045)) (lf 1720444884026638398)))) (node (node (node (node (lf 548883) (lf 16980582625) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 1135014319756378152) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 900822191330246696) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497435301) (lf 122056797306916) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 147336437276676) (lf 3440943) (lf 147336437276676) (lf 147336437276676)) (node (lf 4094009357) (lf 963877535526600768) (lf 4094009357) (lf 4094009357)) (node (lf 184724396580942) (lf 1080980472224153684) (lf 184724396580942) (lf 184724396580942)) (node (lf 909419) (lf 7305793443383040573466) (lf 909419) (lf 909419))) (node (node (lf 1269787) (lf 3457381) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1144039659006836836) (lf 12953526453) (lf 12953526453)) (node (lf 1549304248956256280) (lf 78074720927756) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 9372026984762097385646) (lf 130855172161606) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122606352326799) (lf 1026904287253135384) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697964) (lf 8486511163792654336024) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161194654) (lf 103363622961166) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8523833451))) (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 1080958477897957420) (lf 3154452519) (lf 3154452519)) (node (lf 128106595131529) (lf 8855464068462118993960) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608413863) (lf 122058407919676) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9597722761) (lf 3408193) (lf 9597722761) (lf 9597722761)) (node (lf 1062952877763625100) (lf 125357748478052) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 9298240000213807661152) (lf 14430150867) (lf 14430150867)) (node (lf 13429788193594314408036) (lf 122056528871456) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 8043492070650799079562) (lf 3408241) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104751533025091610) (lf 8264843990133075312664) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967070875) (lf 130851279847436) (lf 14967070875) (lf 14967070875)) (node (lf 132507192074449) (lf 8117450201319434911804) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 53328528793629) (lf 837755301926486044) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 9150296715071022415900) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212113) (lf 7674584203072756809742) (lf 123710025212113) (lf 123710025212113)) (lf 68727329366109))) (node (node (node (lf 1006706695) (lf 3162383) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 837768496066019380) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695883) (lf 1008916279237279788) (lf 1695883) (lf 1695883)) (node (lf 62129454227497) (lf 129756331606096) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 1387141674337476644) (lf 1080980471888609364) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 134705007206597) (lf 114358336749576) (lf 134705007206597) (lf 134705007206597)) (node (lf 1080994218402152620) (lf 8707863089876363362336) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 103914654638235) (lf 3539321) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 9150341748868272947224) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890978005) (lf 6936714439023520940044) (lf 123709890978005) (lf 123709890978005)) (node (lf 137455329886418) (lf 8707854103567829532742) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 12953329823) (lf 1116978478823964700) (lf 12953329823) (lf 12953329823)) (node (lf 12953575585) (lf 6862999529118679597084) (lf 12953575585) (lf 12953575585)) (node (lf 15772475619) (lf 8707754993589701623822) (lf 15772475619) (lf 15772475619)) (lf 16980484317))) (node (node (node (lf 9740061028098481635332) (lf 3211553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044928033423917192) (lf 954870335869190202) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989263) (lf 9298023803242437673012) (lf 6375989263) (lf 6375989263)) (node (lf 136904835899561) (lf 8117288053041151606810) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429708439) (lf 3490139) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 1026943869671735392) (lf 1515687) (lf 1515687)) (node (lf 122060220711062) (lf 108860778528776) (lf 122060220711062) (lf 122060220711062)) (node (lf 110621361578709332567638062) (lf 8707863092075386617892) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18144022454287) (lf 756688309610414104) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665309) (lf 8264979098121896673304) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825498701855) (lf 8191237151226128269324) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549845) (lf 8781713156148537688168) (lf 16980549845) (lf 16980549845))) (node (node (lf 15235080355) (lf 1116979578335592478) (lf 15235080355) (lf 15235080355)) (node (lf 1459221260487139394) (lf 9371909845535072895004) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 107598678076773038304280612) (lf 122056126218266) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 17114718399)))) (node (node (node (node (lf 1204357) (lf 16980385985) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 878300894926897196) (lf 125905424130181) (lf 125905424130181)) (node (lf 7896134315035445444742) (lf 1026930677478359080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 1540156) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10537246853) (lf 3391797) (lf 10537246853) (lf 10537246853)) (node (lf 59927477723173) (lf 1026927930309902400) (lf 59927477723173) (lf 59927477723173)) (node (lf 184725470445649) (lf 1117015866312949856) (lf 184725470445649) (lf 184725470445649)) (node (lf 16040943843) (lf 8117504225823265783834) (lf 16040943843) (lf 16040943843))) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526441) (lf 1135033563021803622) (lf 12953526441) (lf 12953526441)) (node (lf 8255152219) (lf 84671790792716) (lf 8255152219) (lf 8255152219)) (node (lf 62129856946257) (lf 129756331606096) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122606218076303) (lf 1080971123154092056) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592315) (lf 8486529178191163850776) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 127552879132686) (lf 1843297) (lf 1843297)) (lf 16980599019))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 11745435815) (lf 1135014320024813612) (lf 11745435815) (lf 11745435815)) (node (lf 8560226109437932765320) (lf 9150666016837537234984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071984270166999206) (lf 114362363281476) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14026924169) (lf 3178821) (lf 14026924169) (lf 14026924169)) (node (lf 7449468943) (lf 131954818023491) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 9150666050922397696102) (lf 14430134419) (lf 14430134419)) (node (lf 13429788193594314358828) (lf 7231970441589584003104) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1286173) (lf 3506545) (lf 1286173) (lf 1286173)) (node (lf 104466222637210) (lf 6346391613663047041048) (lf 104466222637210) (lf 104466222637210)) (node (lf 1810525) (lf 6936669403027247153164) (lf 1810525) (lf 1810525)) (node (lf 16175177937) (lf 8191246189211708604484) (lf 16175177937) (lf 16175177937))) (node (node (lf 35736342732825) (lf 109964250284060) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 8412471988117571960860) (lf 17114325179) (lf 17114325179)) (node (lf 123710025113761) (lf 108861181181966) (lf 123710025113761) (lf 123710025113761)) (lf 14020088513050675216444))) (node (node (node (lf 1543626759) (lf 3293455) (lf 1543626759) (lf 1543626759)) (node (lf 10920940888539839889416) (lf 954870335466537012) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1794187) (lf 1144024268058640428) (lf 1794187) (lf 1794187)) (node (lf 132506789404901) (lf 129757136912476) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 115459056910483) (lf 3293515) (lf 115459056910483) (lf 115459056910483)) (node (lf 134702859493557) (lf 1144030866671910996) (lf 134702859493557) (lf 134702859493557)) (node (lf 134154714497220) (lf 129751499767816) (lf 134154714497220) (lf 134154714497220)) (node (lf 1957999) (lf 108862657576996) (lf 1957999) (lf 1957999))) (node (node (lf 121508719730843) (lf 3416479) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 8264916047727113371672) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 107761535320076) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131093) (lf 8781695123058330501190) (lf 8121131093) (lf 8121131093))) (node (node (lf 15100813469) (lf 1144021518205829148) (lf 15100813469) (lf 15100813469)) (node (lf 12953526433) (lf 9297969746852769595420) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 8560280120191559106574) (lf 1876069) (lf 1876069)) (lf 139104664527037))) (node (node (node (lf 1188972293469052932) (lf 3195173) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3154485283) (lf 1026927929907249210) (lf 3154485283) (lf 3154485283)) (node (lf 16040730831) (lf 9298167918430513791028) (lf 16040730831) (lf 16040730831)) (node (lf 132506789159081) (lf 8707601877799440515098) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 18143619768329) (lf 3277149) (lf 18143619768329) (lf 18143619768329)) (node (lf 1368215) (lf 1080987068958376032) (lf 1368215) (lf 1368215)) (node (lf 5839167513) (lf 127552476479496) (lf 5839167513) (lf 5839167513)) (node (lf 132507192058031) (lf 108864805060676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52228882915351) (lf 878300893584719896) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021021) (lf 1008916277895102488) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664121374) (lf 8560181039900245147660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16443416757)) (node (node (lf 29140078370853) (lf 878300894658461736) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 9150611967044938924060) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425509) (lf 1310752) (lf 128108474425509) (lf 128108474425509)) (lf 1148555359906676926))))) (node (node (node (node (node (lf 155653) (lf 17114800369) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 963877533915988008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 8265006123018195828766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 122056528871456) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13490266249) (lf 3408169) (lf 13490266249) (lf 13490266249)) (node (lf 1342130966965370924) (lf 1135014320964337722) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16040845519) (lf 9298167921729048674362) (lf 16040845519) (lf 16040845519)) (node (lf 9150634525732254580904) (lf 120956614574106) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 88520954929289) (lf 3244383) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639541) (lf 1035953271707844708) (lf 8120639541) (lf 8120639541)) (node (lf 6510256153) (lf 8560172030501967134728) (lf 6510256153) (lf 6510256153)) (node (lf 140203773452495) (lf 129755526299716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86441664369572614550798358) (lf 954846693215076376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472877) (lf 8412670144302153367576) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862863) (lf 8560289126291302236172) (lf 140202833862863) (lf 140202833862863)) (lf 136905641238713))) (node (node (node (lf 1335431) (lf 1144052860462170336) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 954870334929666092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147973) (lf 7896161319033439420456) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029942616135) (lf 1818718) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1216014782356905990) (lf 3408183) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 130303739076749) (lf 1135012668542779456) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 1117019164847833190) (lf 16175079633) (lf 16175079633)) (node (lf 68727060930667) (lf 90170691190816) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 87421711769747) (lf 3309933) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622809) (lf 1135043458626453624) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 107761535320076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1657386792662171728) (lf 130856648556636) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 8191210140627843104918) (lf 1144021517937393688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 9150666008041444212760) (lf 4228341791) (lf 4228341791)) (node (lf 6510338081) (lf 8117261024846317568014) (lf 6510338081) (lf 6510338081)) (lf 17114816699))) (node (node (node (lf 9463472261) (lf 3326217) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 954870335063883822) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 7084360466799689891884) (lf 876623) (lf 876623)) (node (lf 62129454243941) (lf 130855037943876) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027071625) (lf 3342661) (lf 14027071625) (lf 14027071625)) (node (lf 131404458745999) (lf 139651400097918) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933445) (lf 6051171642093026263048) (lf 5704933445) (lf 5704933445)) (node (lf 130307900350637) (lf 8191237162221244547104) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 51129237069837) (lf 3506547) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 900812294651707416) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 6051252709085342334988) (lf 68725987057693) (lf 68725987057693)) (node (lf 1666398940121808978) (lf 8560289157077627813956) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10625756950164884652056) (lf 1008892087766876188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222010401) (lf 6862963500321660567580) (lf 35738222010401) (lf 35738222010401)) (node (lf 15101206689) (lf 129751902421006) (lf 15101206689) (lf 15101206689)) (lf 16980598973))) (node (node (node (lf 13355786375) (lf 3162395) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 1080971125033140276) (lf 128104447402121) (lf 128104447402121)) (node (lf 6376005711) (lf 8265096203806836424750) (lf 6376005711) (lf 6376005711)) (node (lf 132506789404873) (lf 129757942218856) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5838725143) (lf 3260753) (lf 5838725143) (lf 5838725143)) (node (lf 134152768102564) (lf 1035945575126450262) (lf 134152768102564) (lf 134152768102564)) (node (lf 6376054855) (lf 8191047997842755108872) (lf 6376054855) (lf 6376054855)) (node (lf 62129856897071) (lf 130852890460196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 846764701413228684) (lf 3408255) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33538661785629) (lf 9371720692151699734552) (lf 33538661785629) (lf 33538661785629)) (node (lf 1008927827197329564) (lf 127552744914956) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 7852564565) (lf 8781650092559614853200) (lf 7852564565) (lf 7852564565))) (node (node (lf 8265006124671624773784) (lf 109961767116830) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 680003) (lf 9298023790048298139676) (lf 680003) (lf 680003)) (node (lf 64328745951333) (lf 8781713106670514438158) (lf 64328745951333) (lf 64328745951333)) (lf 1720444884832075870)))) (node (node (node (node (lf 286727) (lf 17114734785) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 1035935127954047016) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027664488512300269574) (lf 900814494748737576) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108474179749) (lf 103365099356196) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1171595) (lf 3195179) (lf 1171595) (lf 1171595)) (node (lf 4094009381) (lf 109964250579008) (lf 4094009381) (lf 4094009381)) (node (lf 1712209) (lf 9298167925027583557696) (lf 1712209) (lf 1712209)) (node (lf 7449976939) (lf 130852219371546) (lf 7449976939) (lf 7449976939))) (node (node (lf 101165338640520) (lf 3490145) (lf 101165338640520) (lf 101165338640520)) (node (lf 3825541145) (lf 1117018065000661092) (lf 3825541145) (lf 3825541145)) (node (lf 1549291054145634328) (lf 8707854069482969071624) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9372026984762366017710) (lf 122059079008326) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122606352326811) (lf 1008889888743620632) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971869) (lf 8855401009271242670104) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699579551) (lf 87970459942926) (lf 140202699579551) (lf 140202699579551)) (lf 8523849851))) (node (node (node (lf 1597579) (lf 1144050660901912768) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1026915282369413164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 9150548923247225389096) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608643271) (lf 107764756545596) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10671480967) (lf 3391803) (lf 10671480967) (lf 10671480967)) (node (lf 129753983254668) (lf 117661167542358) (lf 129753983254668) (lf 129753983254668)) (node (lf 5839151123) (lf 9150593983432754987092) (lf 5839151123) (lf 5839151123)) (node (lf 62129722662957) (lf 108862389141536) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094124059) (lf 6346382606463792283672) (lf 4094124059) (lf 4094124059)) (node (lf 14832853147) (lf 122055186694156) (lf 14832853147) (lf 14832853147)) (node (lf 16175194349) (lf 129757942218856) (lf 16175194349) (lf 16175194349))) (node (node (lf 1318945) (lf 878294296783290396) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 7822131141761518780444) (lf 8523341855) (lf 8523341855)) (node (lf 53332555735073) (lf 7231844330904412749838) (lf 53332555735073) (lf 53332555735073)) (lf 2072701))) (node (node (node (lf 13221601413) (lf 3260685) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 1026927929101942830) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 9298023798844391161900) (lf 1695939) (lf 1695939)) (node (lf 62129454243881) (lf 120960238452816) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 114359947870348) (lf 3260743) (lf 114359947870348) (lf 114359947870348)) (node (lf 130854635823246) (lf 1026937272601968724) (lf 130854635823246) (lf 130854635823246)) (node (lf 7852433477) (lf 1114120) (lf 7852433477) (lf 7852433477)) (node (lf 139104396091565) (lf 8191345248612301635616) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 51131384602653) (lf 3424633) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311931) (lf 8412471985918548705304) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861148) (lf 8560009903114404757516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056419) (lf 8707800060372300988486) (lf 2056419) (lf 2056419))) (node (node (lf 10805829789) (lf 1035935127148740636) (lf 10805829789) (lf 10805829789)) (node (lf 1441187619047669792) (lf 8412490002516081475612) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15504023779) (lf 8191237152325639897102) (lf 15504023779) (lf 15504023779)) (lf 16980549869))) (node (node (node (lf 13355901063) (lf 3293467) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 864793392365174842) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449731143) (lf 9297996781644673400884) (lf 7449731143) (lf 7449731143)) (node (lf 132506789388489) (lf 6936696432321592819738) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14429659287) (lf 3211609) (lf 14429659287) (lf 14429659287)) (node (lf 516135) (lf 1135024763170685014) (lf 516135) (lf 516135)) (node (lf 122060220809414) (lf 90169080578056) (lf 122060220809414) (lf 122060220809414)) (node (lf 69826438291503) (lf 8707745998485074772004) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 990895282651873420) (lf 702645114081869848) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187757) (lf 8412526029114077249560) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 8117414146134136815628) (lf 1826911) (lf 1826911)) (node (lf 16712114389) (lf 8707908158857985982556) (lf 16712114389) (lf 16712114389))) (node (node (lf 319523) (lf 1008893187278503966) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1080973872201596956) (lf 1728707) (lf 1728707)) (node (lf 57731139018789) (lf 103364428267546) (lf 57731139018789) (lf 57731139018789)) (lf 17114816751)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980582593) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552453) (lf 1144021519011135528) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 900825489865179176) (lf 127007083520135) (lf 127007083520135)) (node (lf 134705543946405) (lf 127554355527716) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 147337511018500) (lf 3457327) (lf 147337511018500) (lf 147337511018500)) (node (lf 7315365933) (lf 1008911878976176192) (lf 7315365933) (lf 7315365933)) (node (lf 184725470322766) (lf 1117009269243183188) (lf 184725470322766) (lf 184725470322766)) (node (lf 16040960235) (lf 8117450182627737239578) (lf 16040960235) (lf 16040960235))) (node (node (lf 32437673631771) (lf 3359079) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 1144039662764933220) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 6051171644292049518604) (lf 1794139) (lf 1794139)) (node (lf 9372022478413690945710) (lf 120960238452816) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122608365609119) (lf 1026927927625547800) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697948) (lf 8855446045267516456984) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161129118) (lf 107761669537806) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8523833403))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 1080958476085649452) (lf 6912548903) (lf 6912548903)) (node (lf 128107132035209) (lf 9150611973642008690728) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407143526599) (lf 127555966140476) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805698701) (lf 3440961) (lf 10805698701) (lf 10805698701)) (node (lf 1433647) (lf 125357748936804) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 8855473108646722584676) (lf 14698586323) (lf 14698586323)) (node (lf 13429734148749317144620) (lf 127554087092256) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 8043618172539944263818) (lf 3441009) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 8412417942723020161048) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 5903651734897633214476) (lf 14698569883) (lf 14698569883)) (node (lf 16175194321) (lf 8560172059089269456956) (lf 16175194321) (lf 16175194321))) (node (node (lf 35736342749209) (lf 878304192388087836) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 9371657643955939688476) (lf 17114341567) (lf 17114341567)) (node (lf 15101321437) (lf 8191093037137563779086) (lf 15101321437) (lf 15101321437)) (lf 68726792364093))) (node (node (node (lf 1543577607) (lf 3211535) (lf 1543577607) (lf 1543577607)) (node (lf 57727112224777) (lf 878304193998700596) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794243) (lf 1035937877001551916) (lf 1794243) (lf 1794243)) (node (lf 66527500738601) (lf 130855843250256) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1234031379621265427) (lf 3195211) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 11363716799950966136868) (lf 1117009265149542484) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1098999269653364932) (lf 120955406614536) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135039063399415980) (lf 8781650066171335786528) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 121506840682651) (lf 3187075) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064438813) (lf 6641602569237720039448) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766869) (lf 7674584201973245181964) (lf 139103053766869) (lf 139103053766869)) (node (lf 2007157) (lf 8560289158177139441734) (lf 2007157) (lf 2007157))) (node (node (lf 15100813471) (lf 1116999920441557020) (lf 15100813471) (lf 15100813471)) (node (lf 106115557171361) (lf 7084360458003596869660) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 8560226076996030562318) (lf 15504007331) (lf 15504007331)) (lf 16980484285))) (node (node (node (lf 1188963496369373188) (lf 3277089) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118005452542083208) (lf 963877535123947578) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449731087) (lf 954873084245606452) (lf 7449731087) (lf 7449731087)) (node (lf 128108474212521) (lf 8560009910810986151962) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429642887) (lf 3178845) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 1026943873429831776) (lf 1515671) (lf 1515671)) (node (lf 999917328870719638) (lf 114358336749576) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 132507192090855) (lf 120958896275516) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 52229017165851) (lf 878294296514854936) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021045) (lf 8855274908481676066840) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 8560172032700990390284) (lf 69825364418591) (lf 69825364418591)) (lf 16980549813)) (node (node (lf 124255955353763) (lf 1134993976845107230) (lf 124255955353763) (lf 124255955353763)) (node (lf 1459212463387459588) (lf 9298167905236374257692) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 107598678058756990325784612) (lf 127553684439066) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 17114587327)))) (node (node (node (node (lf 1335429) (lf 16712081633) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 878304193461829676) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 1035937876733116456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 1605700) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11610988677) (lf 3424565) (lf 11610988677) (lf 11610988677)) (node (lf 59926403915789) (lf 1035935129564659776) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 1035953272043389028) (lf 14027448521) (lf 14027448521)) (node (lf 16846282987) (lf 8191345245313766752282) (lf 16846282987) (lf 16846282987))) (node (node (lf 10404224882845128286226) (lf 3309929) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526425) (lf 1144040762276560998) (lf 12953526425) (lf 12953526425)) (node (lf 6241869851) (lf 87970325725196) (lf 6241869851) (lf 6241869851)) (node (lf 62129856913489) (lf 130855843250256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 122606218043535) (lf 1116976279800709144) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 8855464059666025971736) (lf 4362592303) (lf 4362592303)) (node (lf 6510338141) (lf 129751902421006) (lf 6510338141) (lf 6510338141)) (lf 16980599003))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 11342766215) (lf 1144021519279570988) (lf 11342766215) (lf 11342766215)) (node (lf 1044945627757707400) (lf 6641611587432091074604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1044962122311188646) (lf 120959433146436) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14027071631) (lf 3195205) (lf 14027071631) (lf 14027071631)) (node (lf 61026049777679) (lf 131954818703472) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698569875) (lf 76974940848136) (lf 14698569875) (lf 14698569875)) (node (lf 132507057873125) (lf 8117414157129253093408) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 18143888236557) (lf 3539313) (lf 18143888236557) (lf 18143888236557)) (node (lf 137451705696443) (lf 7084261376612771282968) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332555816989) (lf 7305604284502109274124) (lf 53332555816989) (lf 53332555816989)) (node (lf 16175145169) (lf 8560226106682844512324) (lf 16175145169) (lf 16175145169))) (node (node (lf 53328528777241) (lf 954848892238331932) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 8486258964412544385052) (lf 12819226783) (lf 12819226783)) (node (lf 15101321377) (lf 114358739402766) (lf 15101321377) (lf 15101321377)) (lf 14020088513050138345532))) (node (node (node (lf 2617368583) (lf 3326223) (lf 2617368583) (lf 2617368583)) (node (lf 10920940896786378440712) (lf 963877534721294388) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1925259) (lf 8855446056262632734764) (lf 1925259) (lf 1925259)) (node (lf 136904835916005) (lf 130856648556636) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 1008923973604081750) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364932) (lf 130851011411976) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856929895) (lf 114360215797796) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 103914654638221) (lf 3441021) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 8412490000317058220056) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 108861046964236) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121131061) (lf 8781713137456840015942) (lf 8121131061) (lf 8121131061))) (node (node (lf 12953329817) (lf 878294296917508126) (lf 12953329817) (lf 12953329817)) (node (lf 869299194305118368) (lf 7084387479601361141788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930430972003) (lf 8707854072781503954958) (lf 59930430972003) (lf 59930430972003)) (lf 139104664395965))) (node (node (node (lf 13490004103) (lf 3227941) (lf 13490004103) (lf 13490004103)) (node (lf 3959808045) (lf 1035935129162006586) (lf 3959808045) (lf 3959808045)) (node (lf 14027448463) (lf 9298239976024551850036) (lf 14027448463) (lf 14027448463)) (node (lf 136904835670185) (lf 103364428267546) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1677910025) (lf 3293533) (lf 1677910025) (lf 1677910025)) (node (lf 104465954029718) (lf 1117015862219309152) (lf 104465954029718) (lf 104465954029718)) (node (lf 8120967255) (lf 129751499767816) (lf 8120967255) (lf 8120967255)) (node (lf 140203907735727) (lf 114362363281476) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52228882915343) (lf 864774700667502616) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 1080973871933161496) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025195735) (lf 8117504218126684389388) (lf 123710025195735) (lf 123710025195735)) (lf 2039929)) (node (node (lf 55528357437477) (lf 878304193193394216) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853765) (lf 8855473069064303984668) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307497681093) (lf 103364830920736) (lf 130307497681093) (lf 130307497681093)) (lf 17114833145))))) (node (node (node (node (node (lf 286725) (lf 17114800353) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 1008898684836642856) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026937276495052932) (lf 1080973872335814686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307766132901) (lf 127554087092256) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342130966965354530) (lf 1144021520219095098) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966972559) (lf 9298239979323086733370) (lf 14966972559) (lf 14966972559)) (node (lf 9150666052579047833768) (lf 122056126218266) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 101715631349897) (lf 3277151) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 1080989264223535204) (lf 4362543145) (lf 4362543145)) (node (lf 8120868889) (lf 8117459179931387346952) (lf 8120868889) (lf 8120868889)) (node (lf 140203773452463) (lf 130855037943876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357615255) (lf 954870333587488792) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472861) (lf 8855392002071987912728) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862815) (lf 8781695091172493295628) (lf 140202833862815) (lf 140202833862815)) (lf 16712016057))) (node (node (node (lf 1597575) (lf 1144052860462170304) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 963877534184423468) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514274869385) (lf 8265096200508301541416) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808365639) (lf 1900648) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1216014783430647814) (lf 3424567) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 130304812884109) (lf 1135014321366990912) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080987069898670280) (lf 1117024662405972080) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 68726792478821) (lf 8707601881097975398432) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 1144050657881211000) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967087323) (lf 108861046964236) (lf 14967087323) (lf 14967087323)) (node (lf 1657386792662138960) (lf 127558247841886) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 8191210140627843104910) (lf 711654512359882780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 9298239960631389061144) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 8559982882616152113166) (lf 53332689952801) (lf 53332689952801)) (lf 16846250171))) (node (node (node (lf 11074084997) (lf 3178765) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 963865987097739310) (lf 15503581351) (lf 15503581351)) (node (lf 745539) (lf 9297969755648862617644) (lf 745539) (lf 745539)) (node (lf 66527500755045) (lf 114362497499206) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 87970460827784) (lf 3162439) (lf 87970460827784) (lf 87970460827784)) (node (lf 104465350049934) (lf 963886881576763476) (lf 104465350049934) (lf 104465350049934)) (node (lf 51132995625029) (lf 78074452492296) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104127639725) (lf 8117459193125526880288) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51131384569883) (lf 3252619) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026805) (lf 7822176175558769311768) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556701) (lf 87970325725196) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056437) (lf 8707863109667572662340) (lf 2056437) (lf 2056437))) (node (node (lf 10625756967207516225564) (lf 1008913529384468508) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1441187619047702584) (lf 7084324429206577840156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714698912) (lf 130851414065166) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 139105067180253))) (node (node (node (lf 10134610055) (lf 3195163) (lf 10134610055) (lf 10134610055)) (node (lf 101716168319113) (lf 1116999922052169780) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747535) (lf 7084387492795500675124) (lf 7449747535) (lf 7449747535)) (node (lf 132506789404841) (lf 130857453863016) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268893331) (lf 3293521) (lf 10268893331) (lf 10268893331)) (node (lf 134153036538020) (lf 1080981571400237142) (lf 134153036538020) (lf 134153036538020)) (node (lf 122609976631495) (lf 8559982879317617229832) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826572574767) (lf 7231970443788607258660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 990879889489084556) (lf 3441023) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810925) (lf 900815593186639896) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520860) (lf 129751768203276) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 7852433461) (lf 8781695128555888640080) (lf 7852433461) (lf 7852433461))) (node (node (lf 1335331) (lf 109964250300446) (lf 1335331) (lf 1335331)) (node (lf 811075) (lf 963880281889751068) (lf 811075) (lf 811075)) (node (lf 59930430971973) (lf 87971265249306) (lf 59930430971973) (lf 59930430971973)) (lf 1720444884832075838)))) (node (node (node (node (lf 548871) (lf 17114603713) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 1080971124227833896) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 8855211866882985787432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134706081079493) (lf 107763145932836) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1269899) (lf 3309867) (lf 1269899) (lf 1269899)) (node (lf 3020201997) (lf 954870336271843392) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 9298239982621621616704) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255283307) (lf 7231970438291049119770) (lf 8255283307) (lf 8255283307))) (node (node (lf 828750302635278472) (lf 3514795) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639529) (lf 1135032459752079460) (lf 8120639529) (lf 8120639529)) (node (lf 12691900407449786155032) (lf 8560289124092278980616) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8855513644349823500462) (lf 127556637229126) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521357582479) (lf 1008889885857701912) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905906333) (lf 9150548914451132366872) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161194702) (lf 90169483231246) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8389615707))) (node (node (node (lf 1335443) (lf 1135043461647171776) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 1026927928967725100) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128107132035269) (lf 9150593959243499175976) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 114361826410556) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11745353871) (lf 3350935) (lf 11745353871) (lf 11745353871)) (node (lf 129754989961356) (lf 123158725222496) (lf 129754989961356) (lf 129754989961356)) (node (lf 6107586579) (lf 9150593984532266614870) (lf 6107586579) (lf 6107586579)) (node (lf 68727060930605) (lf 114359947362336) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 120409073901723) (lf 3309935) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341787) (lf 7084252369413516525592) (lf 4228341787) (lf 4228341787)) (node (lf 14967070931) (lf 127552744914956) (lf 14967070931) (lf 14967070931)) (node (lf 132507192107217) (lf 130857453863016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18144022470681) (lf 878297595318222876) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 7895918118056491204636) (lf 12953575611) (lf 12953575611)) (node (lf 6510223393) (lf 90169483231246) (lf 6510223393) (lf 6510223393)) (lf 68727732019293))) (node (node (node (lf 13221798021) (lf 3293453) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 1116999921649516590) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794255) (lf 954873083708735532) (lf 1794255) (lf 1794255)) (node (lf 66527500754985) (lf 122059750096976) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 114359947870344) (lf 3293511) (lf 114359947870344) (lf 114359947870344)) (node (lf 1071961176664227982) (lf 1026937276360065108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 107761266884616) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104127590573) (lf 8560280130087163756576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51131384569869) (lf 3449251) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 8486258962213521129496) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492372788973043740) (lf 8707583855704349605900) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056403) (lf 8781587036667273412678) (lf 2056403) (lf 2056403))) (node (node (lf 106113677910173) (lf 1080949681804935196) (lf 106113677910173) (lf 106113677910173)) (node (lf 1441187618913452064) (lf 8855211860285916020764) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15772459235) (lf 8560172033800502018062) (lf 15772459235) (lf 15772459235)) (lf 16980549853))) (node (node (node (lf 13356032135) (lf 3440927) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 878307492936286266) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181903) (lf 8265006135112823734324) (lf 5302181903) (lf 5302181903)) (node (lf 132506789388457) (lf 7231844337501482516506) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671546515) (lf 3227993) (lf 10671546515) (lf 10671546515)) (node (lf 1396149973103722518) (lf 1135024766928781398) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122060220809366) (lf 8707601867903835865096) (lf 122060220809366) (lf 122060220809366)) (node (lf 110621361578709332567834702) (lf 8707755005684329529380) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 990895282853224588) (lf 878287699444989976) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557187741) (lf 8855247886883911794712) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701911) (lf 8560136003903971360780) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114357) (lf 8707908159957497610334) (lf 16712114357) (lf 16712114357))) (node (node (lf 11208532131) (lf 1026907585788018718) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 1117002669220626460) (lf 1859779) (lf 1859779)) (node (lf 64328745918533) (lf 108861986488346) (lf 64328745918533) (lf 64328745918533)) (lf 17114816735)))) (node (node (node (node (lf 1106053) (lf 16980517089) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 783720902490964012) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044231) (lf 954873083440300072) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041039229124) (lf 129753378816036) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 147337511141389) (lf 3522863) (lf 147337511141389) (lf 147337511141389)) (node (lf 7315234829) (lf 1008913531800387648) (lf 7315234829) (lf 7315234829)) (node (lf 1513271053890756686) (lf 1144030867007455316) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 15906726115) (lf 8191237158922709663770) (lf 15906726115) (lf 15906726115))) (node (node (lf 50029859676187) (lf 3408231) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622745) (lf 1080990367493259366) (lf 12416622745) (lf 12416622745)) (node (lf 6376104027) (lf 78074720927756) (lf 6376104027) (lf 6376104027)) (node (lf 1974385) (lf 122059750096976) (lf 1974385) (lf 1974385))) (node (node (lf 87421577519247) (lf 1035935126880305176) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401632412) (lf 9150593950447406153752) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918370892693662) (lf 120955809267726) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8255135803))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 1080971124496269356) (lf 6912598055) (lf 6912598055)) (node (lf 1044949476249747652) (lf 8855473075661373751336) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407143297191) (lf 129754989428796) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026924173) (lf 3522881) (lf 14026924173) (lf 14026924173)) (node (lf 3154436111) (lf 126457260564582) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 13429788193594314407980) (lf 129753110380576) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 8043618171440365453450) (lf 3457393) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 8855139800492854706200) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119067) (lf 6051225687487578062860) (lf 16846119067) (lf 16846119067)) (node (lf 16175177961) (lf 8781541995173441486908) (lf 16175177961) (lf 16175177961))) (node (node (lf 53328528793625) (lf 878307490923020316) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 900812294920142876) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 8707601871202370748430) (lf 123710025212065) (lf 123710025212065)) (lf 14020088513050675347548))) (node (node (node (lf 2617319431) (lf 3244303) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 878307492533633076) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925315) (lf 1080973873275338796) (lf 1925315) (lf 1925315)) (node (lf 66528037642281) (lf 122060555403356) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460931514421) (lf 1117009268907638868) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 120960574963908) (lf 122054918258696) (lf 120960574963908) (lf 120960574963908)) (node (lf 1135037413930598572) (lf 103365099356196) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 103914386186381) (lf 3219847) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 900814493674995736) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733455517) (lf 8707601870102859120652) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389599349) (lf 8707863110767084290118) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805813401) (lf 1135014318951071772) (lf 10805813401) (lf 10805813401)) (node (lf 12953559225) (lf 900818891990007836) (lf 12953559225) (lf 12953559225)) (node (lf 15772442787) (lf 8707800029585975410702) (lf 15772442787) (lf 15772442787)) (lf 16980353213))) (node (node (node (lf 1188972292462395396) (lf 3326241) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1044936279962468488) (lf 1008913531397734458) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027448519) (lf 1008916279774150708) (lf 14027448519) (lf 14027448519)) (node (lf 136905372803273) (lf 90170288537626) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7895918115861830975622) (lf 3195229) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 1080987065200279648) (lf 1564839) (lf 1564839)) (node (lf 6510272597) (lf 120955406614536) (lf 6510272597) (lf 6510272597)) (node (lf 132507192090799) (lf 122058407919676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18144022421519) (lf 878296495538143256) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399599773) (lf 8265006119719660945432) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664186958) (lf 8117459182130410602508) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16443547861)) (node (node (lf 1351717) (lf 1144001176099864606) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 9371954881531346681884) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 130307766132963) (lf 129752707727386) (lf 130307766132963) (lf 130307766132963)) (lf 140204578824415)))) (node (node (node (node (lf 1597573) (lf 16712081601) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 878307491996762156) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1080973873006903336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1622086) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11611119757) (lf 3506485) (lf 11611119757) (lf 11611119757)) (node (lf 59927477723149) (lf 1080971125838446656) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101206735) (lf 1080989268317175908) (lf 15101206735) (lf 15101206735)) (node (lf 1126030764565946594) (lf 8560280126788628873242) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10404368998033204142098) (lf 3178861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711688377) (lf 1117024662070427760) (lf 16711688377) (lf 16711688377)) (node (lf 6376087635) (lf 90169349013516) (lf 6376087635) (lf 6376087635)) (node (lf 62129722695761) (lf 122060555403356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 122608365592719) (lf 1116999920173121560) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592287) (lf 9150611964845915668504) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051153) (lf 130851414065166) (lf 53332690051153) (lf 53332690051153)) (lf 16980598971))) (node (node (node (lf 2483134469) (lf 3178761) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 878300895061114926) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747592) (lf 900815594528817196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071984270166769830) (lf 122058944790596) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10805682313) (lf 3227973) (lf 10805682313) (lf 10805682313)) (node (lf 61027123585039) (lf 136352865214584) (lf 61027123585039) (lf 61027123585039)) (node (lf 8043744303020015894674) (lf 76974940848136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104396091627) (lf 8191201133424225517600) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 33537319477275) (lf 3391859) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126004373065261210) (lf 8264852997332330070040) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68725718605853) (lf 8117261023746805940236) (lf 68725718605853) (lf 68725718605853)) (node (lf 1085498367919587536) (lf 8191345268403510935620) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 53330676293661) (lf 954870333855924252) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 8855193845887406506012) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 120955809267726) (lf 15101305041) (lf 15101305041)) (lf 14020088509751603462204))) (node (node (node (lf 4764852231) (lf 3358995) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786378424328) (lf 1026919680415924276) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1053962173398139018) (lf 8855464070661142249516) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 128108608659657) (lf 127558247841886) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2080579607) (lf 3178833) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460773) (lf 1008923977362178134) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184283844) (lf 84671522357256) (lf 134155184283844) (lf 134155184283844)) (node (lf 69826572574827) (lf 120957285662756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 121506840682637) (lf 3539325) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221912093) (lf 8855211858086892765208) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218653) (lf 114358605185036) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389566565) (lf 8560280156475442823248) (lf 8389566565) (lf 8389566565))) (node (node (lf 15100813465) (lf 783713205909569566) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 8264979100320919928860) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 8707863079980758712334) (lf 57731139264549) (lf 57731139264549)) (lf 139104127525053))) (node (node (node (lf 13490004101) (lf 3309861) (lf 13490004101) (lf 13490004101)) (node (lf 7181033517) (lf 1080971125435793466) (lf 7181033517) (lf 7181033517)) (node (lf 14966972615) (lf 8265006138411358617658) (lf 14966972615) (lf 14966972615)) (node (lf 9150666052579048063176) (lf 107762474844186) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 31338296188937) (lf 3342685) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 1117015865977405536) (lf 1515577) (lf 1515577)) (node (lf 6510272537) (lf 130851011411976) (lf 6510272537) (lf 6510272537)) (node (lf 140203773485287) (lf 120959433146436) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 52231030431771) (lf 878307490654584856) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115557138589) (lf 1144024266716463128) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862875) (lf 8560226075896518934540) (lf 140202833862875) (lf 140202833862875)) (lf 1693419988130267192)) (node (node (lf 55528894308389) (lf 878307491728326696) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276696404162) (lf 9150620974244193681436) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307497681061) (lf 108862389141536) (lf 130307497681061) (lf 130307497681061)) (lf 17114833137))))) (node (node (node (node (node (lf 548869) (lf 17114800321) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 1026913083346157608) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 8855446048566051340318) (lf 1630279) (lf 1630279)) (node (lf 134705812644037) (lf 129753110380576) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7379454317793297612932) (lf 3457321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130966965370914) (lf 109964048818240) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040714383) (lf 954873085050912832) (lf 16040714383) (lf 16040714383)) (node (lf 9150666052578913616040) (lf 127553684439066) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 87971199107208) (lf 3318163) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362543129) (lf 1080989267981631588) (lf 4362543129) (lf 4362543129)) (node (lf 8120967193) (lf 8191246156226359771144) (lf 8120967193) (lf 8120967193)) (node (lf 140203773255855) (lf 114362497499206) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88521357615247) (lf 963853892469833752) (lf 88521357615247) (lf 88521357615247)) (node (lf 103915996946589) (lf 9150539907251877609496) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699612375) (lf 8781713105571002810380) (lf 140202699612375) (lf 140202699612375)) (lf 136905574121656))) (node (node (node (lf 1204363) (lf 1144052860462039232) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 1008900883859898412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035271) (lf 9150539916047970631720) (lf 128107132035271) (lf 128107132035271)) (node (lf 13208364209916567371814) (lf 1933420) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1216014783430770703) (lf 3522871) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103365704188044) (lf 1144021520621748288) (lf 103365704188044) (lf 103365704188044)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 68726792478765) (lf 103364830920736) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 120407194837147) (lf 3162479) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 1144052856904466556) (lf 1531963) (lf 1531963)) (node (lf 14832853203) (lf 114358605185036) (lf 14832853203) (lf 14832853203)) (node (lf 1657386792527921232) (lf 129757271130206) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 8191210140627843072142) (lf 878288799225069596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 9372026936926361485336) (lf 4228243487) (lf 4228243487)) (node (lf 6510321745) (lf 8707556835206096961550) (lf 6510321745) (lf 6510321745)) (lf 16846119099))) (node (node (node (lf 13221568645) (lf 3195149) (lf 13221568645) (lf 13221568645)) (node (lf 15503515783) (lf 1008901983371526190) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 7084387488397454164012) (lf 876635) (lf 876635)) (node (lf 57731273498665) (lf 120959567364166) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 936836692953890952) (lf 3211591) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 130854635823270) (lf 1008922874092453972) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241820741) (lf 84671522357256) (lf 6241820741) (lf 6241820741)) (node (lf 139104396091621) (lf 8117504229121800667168) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 33537319477261) (lf 3375481) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026797) (lf 7895963151853741735960) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861204) (lf 6936696424625011425292) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2007267) (lf 8781650085962545086532) (lf 2007267) (lf 2007267))) (node (node (lf 10625756967207516225560) (lf 1026906486276390940) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11806208975238779568160) (lf 900814493943431196) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6913040483) (lf 8560136005003482988558) (lf 6913040483) (lf 6913040483)) (lf 139105067180221))) (node (node (node (lf 11208351879) (lf 3244315) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 1135014320561684532) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465167) (lf 8264979113515059462196) (lf 5436465167) (lf 5436465167)) (node (lf 136904835915977) (lf 130857722298476) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671562903) (lf 3342673) (lf 10671562903) (lf 10671562903)) (node (lf 516153) (lf 1117010364661170262) (lf 516153) (lf 516153)) (node (lf 118211661586583) (lf 6936696422425988169736) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438324327) (lf 7305757420083579682852) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 990895282853224602) (lf 3473791) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570810909) (lf 8264925054926368129048) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763703452) (lf 130851279847436) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980582645) (lf 8560289170271767347292) (lf 16980582645) (lf 16980582645))) (node (node (lf 303139) (lf 954849991749959710) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1008916278163537948) (lf 1614019) (lf 1614019)) (node (lf 59930430971941) (lf 90170288537626) (lf 59930430971941) (lf 59930430971941)) (lf 1720444884831944766)))) (node (node (node (node (lf 286739) (lf 16980582641) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 1116999921246863400) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 900818892795314216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134706081079461) (lf 120957285662756) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1155085) (lf 3326251) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 963875882702389312) (lf 7315234853) (lf 7315234853)) (node (lf 1513271053890756686) (lf 1008922878186094676) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 893035) (lf 8117414153830718210074) (lf 893035) (lf 893035))) (node (node (lf 101165808427144) (lf 3391845) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120639513) (lf 1135032463510175844) (lf 8120639513) (lf 8120639513)) (node (lf 1549304248956272664) (lf 8707908112678497615880) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 9372026984762365821102) (lf 129755660517446) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122606352326807) (lf 1008913529116033048) (lf 122606352326807) (lf 122606352326807)) (node (lf 7084401006900703232156) (lf 8412724187497681911832) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8265145767599913156766) (lf 1163278) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8389615675))) (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1035922481624170540) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 8486529186987256873000) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407277777063) (lf 120958896275516) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574514024582) (lf 3375425) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1062952877763625100) (lf 123158725681248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102157552558725185994768402) (lf 8855473106447699329120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68726792429613) (lf 120957017227296) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6862900449933387776138) (lf 3342703) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8254873627) (lf 900805697581842456) (lf 8254873627) (lf 8254873627)) (node (lf 16846151899) (lf 129751768203276) (lf 16846151899) (lf 16846151899)) (node (lf 16175194345) (lf 130857722298476) (lf 16175194345) (lf 16175194345))) (node (node (lf 35736342749213) (lf 878300893853155356) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 8264852999531353325596) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600452128) (lf 7231862345302922264590) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 68727732019261))) (node (node (node (lf 1105927) (lf 3326221) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 1135014320159031342) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925327) (lf 963880282963492908) (lf 1925327) (lf 1925327)) (node (lf 66528037642341) (lf 127557308317776) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 114359947853960) (lf 3342663) (lf 114359947853960) (lf 114359947853960)) (node (lf 1482805) (lf 1035944475614822484) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 108860778528776) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135039063399416036) (lf 8560289137286418513952) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 88521223397517) (lf 3473785) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504349) (lf 8855193843688383250456) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441811996) (lf 90169349013516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1859795) (lf 8560280150977884684358) (lf 1859795) (lf 1859795))) (node (node (lf 10805829785) (lf 1080971123422527516) (lf 10805829785) (lf 10805829785)) (node (lf 106115691421857) (lf 9297933718055750565916) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789603) (lf 8191246159524894654478) (lf 15369789603) (lf 15369789603)) (lf 16980549821))) (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468516) (lf 109964250529850) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449862223) (lf 8855301945472603127860) (lf 7449862223) (lf 7449862223)) (node (lf 136904835899593) (lf 7674566195271317061658) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429642899) (lf 3277145) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 1144031966183538774) (lf 1564857) (lf 1564857)) (node (lf 118211594469526) (lf 107761266884616) (lf 118211594469526) (lf 118211594469526)) (node (lf 110620845065368920025317422) (lf 8117504231320823922724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302559) (lf 711652313336627224) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 9150395792063801491480) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001951) (lf 7305793435686459179020) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549861) (lf 8781713150650979549278) (lf 16980549861) (lf 16980549861))) (node (node (lf 15235063971) (lf 1026927928028200990) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 8265105201110486532124) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 120956614574106) (lf 59930162274341) (lf 59930162274341)) (lf 17114718431)))) (node (node (node (node (lf 1138821) (lf 16980517057) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 810742500255236140) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 1008916278968844328) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074085041039229092) (lf 130852890460196) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1206988891270258692) (lf 3375413) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 33538124849165) (lf 1026926277485690944) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890756686) (lf 1080987069293920352) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846266603) (lf 8117459189826991996954) (lf 16846266603) (lf 16846266603))) (node (node (lf 50029725442067) (lf 3457383) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622837) (lf 1117019164512288870) (lf 16711622837) (lf 16711622837)) (node (lf 6241869907) (lf 7231763265011608305676) (lf 6241869907) (lf 6241869907)) (node (lf 62129856946281) (lf 127557308317776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 105014032031887) (lf 1080947482781679640) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808193998979228) (lf 9371954879332323426328) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371950412022486253726) (lf 122055320911886) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 17114833147))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 11342766243) (lf 1116999921515298860) (lf 11342766243) (lf 11342766243)) (node (lf 936859236700815496) (lf 9150620980841263448104) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071984270166999238) (lf 130854501072956) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10805698697) (lf 3547567) (lf 10805698697) (lf 10805698697)) (node (lf 4228243471) (lf 131954818244720) (lf 4228243471) (lf 4228243471)) (node (lf 14698602707) (lf 9150666049822886068324) (lf 14698602707) (lf 14698602707)) (node (lf 13429788191944845590572) (lf 130852622024736) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 8043618172539877081226) (lf 3482023) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001528610971) (lf 9297861658262689251352) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675162) (lf 84671790792716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 132507057856721) (lf 8560280145480326545468) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 53330676293663) (lf 109961632899100) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 8264898035527627112476) (lf 12819325087) (lf 12819325087)) (node (lf 15101321425) (lf 107761669537806) (lf 15101321425) (lf 15101321425)) (lf 14020088513050675347516))) (node (node (node (lf 4764803079) (lf 3260687) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786378440740) (lf 109964250480692) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925339) (lf 1117002670294368300) (lf 1925339) (lf 1925339)) (node (lf 13282196226605860044900) (lf 127558113624156) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14161240211) (lf 3260747) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 1135023667417153620) (lf 103916265447589) (lf 103916265447589)) (node (lf 134155184283858) (lf 127552476479496) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135039063399366828) (lf 107763145932836) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 121506572230797) (lf 3391869) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977645) (lf 7895981166252251250712) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 103363488743436) (lf 139103053766813) (lf 139103053766813)) (node (lf 8121131109) (lf 8781650087062056714310) (lf 8121131109) (lf 8121131109))) (node (node (lf 12953329821) (lf 1144000076588236828) (lf 12953329821) (lf 12953329821)) (node (lf 12953559201) (lf 8264952078723155656732) (lf 12953559201) (lf 12953559201)) (node (lf 8634112179769926238370) (lf 8191345238716696985614) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 139104664527069))) (node (node (node (lf 1188972293469052934) (lf 3178789) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1044936279962452104) (lf 1026922978950807610) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14966989007) (lf 8855446060660679245876) (lf 14966989007) (lf 14966989007)) (node (lf 136905372803241) (lf 7674584209669826576410) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1253401) (lf 3244381) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 1080987063388209219) (lf 1564823) (lf 1564823)) (node (lf 8120885333) (lf 122054918258696) (lf 8120885333) (lf 8120885333)) (node (lf 140203907735783) (lf 129754989428796) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 52229017165839) (lf 783709907374686232) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021037) (lf 954873082366558232) (lf 139100906021037) (lf 139100906021037)) (node (lf 105784551419033653416149022) (lf 8191246158425383026700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16443547829)) (node (node (lf 55528088969251) (lf 878296496611885096) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940565910645915652) (lf 8855464061865049227292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108474425541) (lf 130852219371546) (lf 128108474425541) (lf 128108474425541)) (lf 140203773386943)))) (node (node (node (node (lf 1138823) (lf 16711950529) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 109962706640940) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 1117002670025932840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041038983332) (lf 1704016) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774704907278172292) (lf 3522869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915460010125) (lf 1116998270033264704) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 1117018065336205412) (lf 15101206729) (lf 15101206729)) (node (lf 1941613) (lf 8707854079378573721626) (lf 1941613) (lf 1941613))) (node (node (lf 10404369013426501156891) (lf 3195245) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416524441) (lf 1135039060579942512) (lf 12416524441) (lf 12416524441)) (node (lf 8255168603) (lf 1146892) (lf 8255168603) (lf 8255168603)) (node (lf 13577312605488510992464) (lf 127558113624156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7010483411371519295630) (lf 1134990678310223896) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523358271) (lf 8855473066865280729112) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051105) (lf 84671925010446) (lf 53332690051105) (lf 53332690051105)) (lf 17114816747))) (node (node (node (lf 4630618117) (lf 3211529) (lf 4630618117) (lf 4630618117)) (node (lf 11745419427) (lf 109962840268846) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249731208) (lf 9297942734051098345516) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1071983720075411622) (lf 127556503011396) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14026907785) (lf 3260741) (lf 14026907785) (lf 14026907785)) (node (lf 11142328850567594819598) (lf 138551888011388) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 8190984947447971807240) (lf 1744981) (lf 1744981)) (node (lf 132507057873069) (lf 8560136014899087638560) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 51129505521691) (lf 3424627) (lf 51129505521691) (lf 51129505521691)) (node (lf 137451571470490) (lf 8855148807692109463576) (lf 137451571470490) (lf 137451571470490)) (node (lf 68725987057749) (lf 8191048000041778364428) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007733) (lf 8560280149878373056580) (lf 1007733) (lf 1007733))) (node (node (lf 53330676293657) (lf 963856091493089308) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 9150341751067296202780) (lf 17114325151) (lf 17114325151)) (node (lf 123709890896033) (lf 122055320911886) (lf 123709890896033) (lf 123709890896033)) (lf 16980599021))) (node (node (node (lf 9597689991) (lf 3391763) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 1026927929504596020) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 8855473077860397006892) (lf 1695823) (lf 1695823)) (node (lf 128108608659625) (lf 129757271130206) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5838675991) (lf 3211601) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675520925860) (lf 1026938372113596502) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 6936669400828223897608) (lf 1761367) (lf 1761367)) (node (lf 62129856929839) (lf 122056797306916) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 121508719763613) (lf 3359103) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311917) (lf 9150359763266782461976) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053717661) (lf 120955675049996) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566549) (lf 8707854109065387671632) (lf 8389566549) (lf 8389566549))) (node (node (lf 123708011454617) (lf 878300893987373086) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 9297996768450533867548) (lf 565315) (lf 565315)) (node (lf 59930162520133) (lf 8781650056275731136526) (lf 59930162520133) (lf 59930162520133)) (lf 9335178535360133824700))) (node (node (node (lf 11342651529) (lf 3326245) (lf 11342651529) (lf 11342651529)) (node (lf 1342104577880981538) (lf 1116999922454822970) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16040714439) (lf 8855301948771138011194) (lf 16040714439) (lf 16040714439)) (node (lf 9150666052579048063144) (lf 108861986488346) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214797321) (lf 3162463) (lf 2214797321) (lf 2214797321)) (node (lf 4362543157) (lf 1135030260728823904) (lf 4362543157) (lf 4362543157)) (node (lf 8120885273) (lf 8117414143935113560072) (lf 8120885273) (lf 8120885273)) (node (lf 131407411994799) (lf 122058944790596) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52228882882575) (lf 109961364463640) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 7896161310237346398232) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862871) (lf 8191345237617185357836) (lf 140202833862871) (lf 140202833862871)) (lf 16712114409)) (node (node (lf 55528894341157) (lf 109964250382376) (lf 55528894341157) (lf 55528894341157)) (node (lf 954873085387358340) (lf 9150666010240467468316) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 125909316706469) (lf 114359947362336) (lf 125909316706469) (lf 125909316706469)) (lf 17114833121))))))
set_option maxRecDepth 524288 in
private def p34293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd43f983b10b1a209c41487330e7604343c387490e8e13bc31c84290835265e4cb89710356278c4f8c089011627c24cbd06508b21144812859320ca25c48128b89036e416c0d580890116265c54389f1810203124cbc4510636202c0868081094925c682d906503560224228808b20262b9c7f8897b140a201c57a880b059212940628433010627c40da89771336265c839897095eb404c8328ae71fe225ec4038a050fde40944f8c9f112dd2816809906515ce3fc44bd905b035627ac81287ef0112022c062808b0592291c228880b100e129457a8afb0866020c50290738caa370481cc2b91e592b9e832808b207206ac5738adb1316418c82d8089018a41c627f84f9155a2bec8388ac695cf022c81c81ab20c6416c0448ae7130e031427d84f5133625fc4c1907188663f02837c4fb13352b9e80981bf0a0e13f45738807151d40e6832845908a2163c81c5013a0ca06ac22c808d08a2022c809858d034240e681289e913d613f44b75013a026416c83287ab035611640448451011640dc2c9902513d625bc0629039094a208c219906d88520c743c3874909d540e640e89f18a0e27c281bc08d01160ec4078819ea027416c83287ab03561164046802b003e1144045897b0342418c2c680f1033e0bd441388290e661cec3c387490e8e13bc31c84a1083525ee4bd8a93206e262a4bdd013207225ea809c1bf20252e260158029002e007c22880eb171141ae0738108a0cb4194834d05b0b6e409424f89e2a0cf05247415065835641760468089011641740d05063811a022c830c2f305de067a82fc96112bd41762db80caa0b706ac044808b01954096046808b204a3a140b88dbea0b314840bd811ca0af40fc04950558342278a829c51b0286211c432809100060472828c95511752476462891ca09f24841fa504d8ed63f72825c863108941261ef9041807e4104048504781e2411625884eea0870f7c049904187e640fe42788ad118540f6464903b928a215245ac8b5116e257244dc94d113522a64b088a8a07306dc4b75037836606fc4f5503595fe06fc4cf503387760b12818c665205d0dce04683731fad40be11e863aa05b17d43a8502b9fea0b52814c3bd0e19409e12b8f9585da3e544405015829a38ca44fc3b9202920e641c889e9b1702340448d8b204a34ac09d8df0a04b0234045817702e63622811c4a3019540861bf83111ff71dcc1704e03811a02247fd4d8b811a022c6c58e03203f05ec6f2501d92c2251a80dc1ab036640644f94887926e221a80cc08d011616140d050178b0a3fda80ac08d0f460d024a5c94d1295404e0da89e0a00702348015011910e24dc4a7500f86220b82806c13b1bd53fd644c8948834b039c1df819e8343068417b81a49fe702340448ff31fe9402e0e18871908e25544384ff1877e3fc2804cdeb028638ba803c83911693fd60468089200d3fce7f98ff4a00f3fcc6f750059d3a360409d8ecca0070eb419c4ff1811a022c0788ff0922f24dc48b50018b9618ea450c8b11133256444c483b907622841764fff916622164a68884922725844894935926e24d27fec1491bc93fee1c281689ff31e5c3a84ff781ea0bea7facde5029234627f9c8611a3604fc6944861828604ec7004837906e21827f8c58b03513fbe3d18750942f285c0fd81f914b9285e51581fd142d3fb60448029002e08a4113838905593fa60448fe91fd70a341478d649fd302247f3cee1052a353a7f2c91312c22202165c2950d1e1ad2164c2c905ea0b2a7f1c31f1fc303ac0854fdf83da09227eec4b109b13f6e29581309fb306240c282fa9faf1e7419f4fd581d63f4e25884ec9fa31da45c64fcf8ee21f7a7e6c39b1f970f2c7e4c2ed1f2a22ba7e3c2410ba618e230fc7450e9a135a30cc6190e8e187a087c4c71b29041e08782f3020d3f163e8882d0ac23f0e1908fc18ed61e1a7dfc7750c29246e18f8274906b20d448d4c2b9f6a3edc490c921117b251445e48eb91762554475489380961002448c2bf05da22444a688a489bb0fa420d44d589aa1d2426e47e987521fa415f8967126e224a13bc23d0c7909c613882f104ed2e3619087869713039c072858f08b200ca5c3cb89170e2e3427a8b94984f0c8c3c34c25984a30ac61684f5184d30967df8c2909ee30927dfc4fb0a02308a5c4cb7f171213dc5c04b7f89f614045bf4fbd848a3eee2e586389f73254c4444fb787be179401d83f49067024c4248833117a0fd27dac5e50d653ece4258fb1925623e27d7c3df0bde01041fa4fad89661d427d5c03904a601d2446c83511193ea6018802908f23e9e349845c9f4b230443ec90710f93e8e2968750911725544454fa1814a3e2e7c5888a9f3f14c422e487b807a21ec0494f9d80ae01d27cdc32104d93e664ac893c918b254c4624f9790f2255441f489785da225c7cac96111413e4e02e80a49f2321147c7c95310a13e3608182fa90c7254c4314f8b92aa214a7c4c923120e213243dc2031092251443d4f878bce1aca7c2c53f0ebe1ee2485c90d12153e0e11e82fa9f030ee43d1833c9eff121c0574f7d841208640194cb98e0a30e6122863e986f30e465c8651186d30e6321864718713dee11e86389ef3190c2e385f09eef02741584f7581d613b27b9c2ff068a0f12109c5c70c4d0816102821300652dbe17f830716dd) (ReplayFast.packedGroup 6 0xf9c21e84009c07121429285b51c05433e02e83e1107e214c463807300ea028c052840b01be0e9c11890ca906700fc14d85ef1065433634586f0a197407403990278616409a864c7ab218f176435c50c58c46195a861c4830a4a16d42c74fe59fca095a490c9210d65430627c8072a17f00dc85f4843915a210a85fc091109f213c45688e7092542f63d9854aa177015c80e50b980ae34f27ccc2ed0e863e64451422d84ce0bea112c22d0036089283cc76f0fbd3d2629387509d8f3d24234846b1ec523ee47d86b684d709ac17d486b911a21aa453c2ed116e229a74cc82920f220aa432c95510c939be74c8145029639ba74ccec7027a3a6275dc6870d0a172c31f4e8f855a08b21ffc3e707fd39ae7358d471a7204fc6b54e6b9cd604ec0a48e8e9cd73aec0a18e6aa16f20fc423c955108d42d61f5845ca1670f9c026840091f323e449588bea16314942b150af8a061532844c7b30d6922268448888a15b0bbc16350ab8fe20b0c38750a9876e0cf2738c84712aa352641f8d3d81fe01ca699cd33028e04f40a58d3c9a6735240a681451a6535266a481411ce1429e2778590a14b12c43a8493d927a1d0a851c03f0bca20ca850c5a90a91427e07f8076a13b05cc2d180ff0385426e2a4909991ea237a811d0231f69247e48f895511bd01e642788ad11ce2baa03bc079000201da84bc42d210942562639048a1270bdc1ed504f9f6a1794827508f87ce423c2b0509189a2133c83f41c9909621cc0e4508f89a2133c840508d8e621292845c58d01e213ba844c9531171421e11c82c6a10b1cec252508386460bea4f9c52513e521d64568874a103117483fc69b0d321d4283ec19120353d361e882fb0f0a20b27a4cf571e9a11bc7a44f5788ca118c7ab501b8b76406a3fbc7f70b2541ee3f7870ea0f31d9c3ef50778f3a0cea83ac3ed0ea141ce18d83daa0e322b4427506f8e5e1fac3874873925621ca47ac95511e941b60a285a70a9541a62d68498a047247c4aa9022a0cb166424c50638a4a164a82ec05f019d415629287ef20a9416e29290558b66164a829c14b0a9540ee1f3804b0c16100277ac0371de940d642788ad11ce1262812c0370125408e46f84989deb110c77a501d806e01d2434c92b10d1406e3f78592a027011c04347cf8f861f3c3a84ff180c6109426e4ef59dea024a47dc92311f50f461e883d905f53bd67c486b49d97169c2d68eca9de7169c6bf4e7b8c5a108c26e4e698f561ad2701c1910b1d2e2647388fd092211042a44aff804e006404f4af58466084a575c5ab0931248e483892295cf01342014595863e04322c8c595089a164256dc44f08ae163a55fc0ef09d92ab6190827495471e2c37287e4953f0c54170485190a2254c41e4a939a8a050c75749e9811227a468f4a8785e60bbc0d449e993d204e40d28459028638846fc89f58b8215924f9c5b50ac927c602889eb8126211c4aa883f00e5236e46d844893d302346f449e787be00fc24883f313bb414446f49d7807e26c6049899f892225be42788ad11cd106e22c8089083607840eb8565133e26c44b789d7028a050c6ab49d79abe0504779496f811a02244b749b1933e400c20d81d103b6075c0f089c312d626c44eb88070a0e27424ebc9a51386116404684510b26275c2b88ef506563a124cfc3d7083521064a2884092df39ec69b88bb829a3a0a20dc41b0116022406581a51b52023473488bb02f616dc75848bb81160224065841b0b6e022c04480cb0836127c0469054883706940458da9011a39a404480cb0836261c0d08eb102f627ac4fa856d13d222ec39982c91d6e0ae44ee48bb930e022404580c50196114454f84a520da208a20dc0890116031406581a51b5202347348d4508b2114440584a5085210bc7558ea907c211b402e803f0836028c42989551176414c1f98eaf097e158220dc1a5011636a4755805d08da0f840468e6908b211440b7817b1d62163c26f87ef1d6e102c15c88c920763e4a0d2c1a50836206420d81a5102e02340d5808b034a106c4cf81a1204a27ac04480cb132e25bc0dd89a51c06157c28189e6933f20044c3c45908a2164c81b858c8837106c04580890356032c2db89868837106c0d5808d0116068456d498788362bfc04580890356032c0d28987132e267c0da84fd13e640dc575498789422afa0d2c41b03562a4c0d289f115e9257e80e895e92ff255448f41a5834a06ac549808b01122a8c41580cb09422ab4543898708b202340d5808b034206942288a930b1a03c483181bf021225fa551c1ab130e418c549880f0ece1e1c54fc08908a2022c06580c508661292549c1ab20ba261a502c0e720c604224c3c1a503561164228906912f6164c812905b132e12844f148a191420b520d2c41b034a261c4bd87ff15ce2a8a4c3d05b034a106c0d58089011640648318ff1018a2bd43fd8987140a2a4c2838a9e930f262c8378986940b06fc5024af5a06a2a8a573d01b133d06960d580890116032c0d581a52032106c3ff85b715b740944f949f193e22afa0d2c1a50356022404589970195069620d81ab011a022c3fe880915462bfc0db9035034a27ca502d07115b525c6044808b2045106e0d5906512e2106c4f88aac932f11444f884a4883725c482d90650f5606ac22c808d0056007c228808b132e068483180e7033e)) (q (ReplayFast.packedGroup 6 0x468a900c21d05bd46ae07f91aaa3ff1a3c452518d886246328fec47f210147ee3478280a33704d48cd8130a3f30c0c3be51f785723e4a8fac2f9058d222644483f4a3e715942b187710f321d428f8c2b91f4243ea8f7c8f10f6d47b647688caa3d73f241e251e98962135a8f3c5350a6647962fd860d0ea1478e89a91a323c3216c47e51dfa1f63e2c7c951dd89ea102a8d5c0512355428626390a0a3b709042e981f291d703c4278426b87e623ac285426384c609aa8ecc76f0c2d475e237885ea3ab462404b51d3876a0cea8e8c07f045141060a49040a39f0b0416182faa39b13e40e151cb833a0bea8e4c4b909dd44d62cf9134a38f470485c5101a172015c23484e32201471622e81350f4a0cea8e1c5250ac1470641f8847219546fe1078032a37b0bbc0d151bb8d220a028dcc06500ce0bea8dbc04d0a6a14cc8788404a1cb11ac87251b5a30a1172738c0511ce1445e28d8171222e0472820c3e1208146ce0118228a36341fc7cf51af8fde165a8d6cf8b014d463e1f4918ea35705dc2d191a32353070c4398856a34f20f47c791a2a34b01b417d51a388e205dc05151a1876e0cea7c8c05d08da05c409d80a31f2202428cfc6931f3f02347cf519d8ace04d48cdc3b720ed46661298f9ca32f0a544a1519581fe43827ccc03f0bca2dfe8c48090865f11fc5bf432d865a0cbc7cc51938c5a1a028c8c2a30092027a8c7c69321a9463630190dca317138c8c55041898e41028c5c46b0c4610228c4d03f07e9461e4238092a30b1a5c34a8750a2ff08e48bf51838da611742a6c7ab0a2615328c0c77705c945fe11182270c1e0b828bec40d05661884386517b8f56151a8bcc28d21f545de271840aa1f71a440f390faa2eb3d243a8869708b945ce34888a4a2e317641fa516f87ce11728b6c7d10da945ae3a784eca1471a4c23f87292145453e238914ea2d307bc31585d6a2cf00b411351658c2242ca8b1c31705c14586206903d1f2542de81290b72039457e005887aa2bb0a24049515b806e094c89590d9203945660c380aea2af14cc3a85155a16e024a8a9c91511de17c285ac6cf0f8b1f5c3e28f49216a1d428a8c3b520ed453e0bd80a2a29b211c04b514b8f961d428a4c7d10d9d25564268845111a3e3c4aa5147884a184486e514586261de41705143908a025a8a0c04d0c22101289fc1cb015d44f61dc87a30ff140b6300902ca27711cc15c9054a273019417d51378d261ca436851358a2a15227c6c1051f1944ce27480f4a21714548855131918644be8388090a25b0fcc46288b8a25717ac1fa512983f60fd2893c3b5067944962bb9123920a232a890c60d0daa1dc4202511f918a20f249ec72f127a1fbc87f511d911a0a0288dc7ef0b1942a63d390a8a2333e3c051511790d2215c05151158f561ada054c0a91f160a02889c77509b544460f38280a21f1d3c30e510d8c5a105a885c59b0a913e7e2418f9ea2130ffc883c7750c2d441622b893ca20743641fa5101907a231420550ff88ae1c2282cc1ef20b143f632880748a1b1dec07b850ca1f70ae4140440f89be103a87cc4c707e543de0f68032a1eb1ad4879c4470a9543c62ff86130ea143be298893ca1db1da432d85cb0c2d43ae3f78828a1cf218c28d90e7023943a61768964a1cf004442f50e58c461032871c907119943860288072a19700dc04850bf807e0fca855c4e312b1428e316870ca0fb0144051506f88fe106282cc5f90c52175a82ac0510149406e2408069015d3dce3d183b906753d5e0bd90591d8f00240514e7b8b6a1494241859296ff18b426e496180d223524acc05d0815255e02888451f1e02924aac0a500160a024a9c0372195253623090be928b1184249494387be428a419c3df1065250624390aa927f1a6c837493d8906406a49bc48720f91fde24187f692571de426c49278a0e2dfa1f9c3df07e50fde1ef83f687e30f7c1f843f587be0fd2207c3e1081d10261f08408881b0f84206440b87c2102a488c3991ee5243676384611ead235623f8e7a916f120c82a4895916e2252456c94d11a90bb64a682ec911f22b4447487f915a21fa42dc8ad10b522964aa88a480272554009487992aa21e2291c90d0a45243e49b891091ff256449e483192b220c2478c95912ad23be4ac890e9157256445540d392c2034a476c92b11dd23a64a288ec9193251446444af92a612ba42fc95310bd20be4a9882e91b3254c49348d792a623fa3a1c9430e85235649f874291a725043a1452391e2148a257c8e9095d112646b844891a3235422448a591a61122451c8d90891217e468844885db2294176485d91460bb2069c85d01a520c642f80d2802720c4009482f905e004a86fc08d011606827c9c46d1f254376023840095470ea45514abf89722afa573c3e715cd3f6e0468fda82670234099412f811a04ba09ac08d026904de0468136883f0fa420f441787d2105a7bfc08b1efd02be04580ae96df0c245b74131811a04c225ec3eb0979027e044809e883b0fa420e441987d210622ebc3ed0bad0ff61f383fc880b0f9c202440387ce100a200c3e70801435e1f390d69fa319c47e8489387ce224a86dc4bf0ac524164958904a1b3414441f50d7809a13443098404a1ab11fc22e4f498a523d22496c4e30892102c4698955118d241e483892ca1a717dc3038750a1a3) (ReplayFast.packedGroup 6 0x4dde0a492ffa5fe025290bd21705094dd60588d9c8fc71e2c3f151a580d64692948c15725214dce03f8594a6e31c54427536f81020754083536d820e2e1a9b5c1db26d30204083536782823d5a5ebcbdd17c20d145eb5365809610129b1c05510754d8604e82aca6bf1c5424a535d91c612428aec84722b943561f490d4a6b704ec96d535980d2120420c510d88fe44329abc0eb09dd4d5617b82ef021949fe028846724fe01ca8d9c015236527ae028803713d54d4e0b78f7ea34304d48d08130a6a311849a7c5ad09214d360168228a69716942485349808e10129a3c46d12b14d162338490a68705ec83e534182c2027a917c4ef245e13b2030c1ed08a6116402280610065328e8788c43809a1012620c35d06c60d4c6324bc598820d3c5e0834517890d3e6208349069e310a60dcca3183e192460d533f80a2446403a533d852a38d299dc463188f16842484c41978631041ac8c469897312c99cc2950526355a625cef71ac931260af8394988b4ce46258c45068a312299cd339188e0d44621533986960d6c62053378076440c99840e988a61164072c0e901ca00ca99ac3f5266727742485331807601ca997c03f01254cb623380a4a657057c3ea85689eaf218c7c784711ead4ca62f283f4a64f1cac95953258bea3d225bfc03f16fd4c8e07780328c53115c226872f0c521c32990c633083d4c7e3bc82e29dab0a7414d8ed49def3bdc14b8ee0a63b1f343ba85689f9b08c47e6531b88ce029a98cc5a1092f118c24b531788ce124a98ac9dd09252fce4ee83f0979b2f5c5ee835117e52f2e5e68bcb0d522f3a989cb6116ba1aa45ad531188ae1cac36751f98eb647e2987c94b12652fee3268bfa994719543258ca2a08700fc821530d80ba0144678530b80a201d2656c141012932ae03584dc9953199c3c34b87970e249c653cca709fa13e46554ca79952140c65649278a0a249c27f8ca6993f19748004c9da616327c64e86531949327e3288655193d4c2e60e8c1f0c9e3062984c4790e661292983c68b08ca217a982c8df124949869308494a60705bc2c7520ba416212a980cec702394bfe7d98548a40f481c46f52fd8a2a118c45252fb8a3604fc85052f992de4b6a97bc849108e22f446f83f3092212fc2cc8568a5eb017420652f38b4e1242972c8471f1e4b9404852f1807e4a12977c8f30a9509ce18f8272a5db054c7ed52eb8a62062c2c752e987e623e42a452e792de125282ac03700a24154051901d00e60e9c06e823112a54b9600080a2a5c71a3c14252e180ae102a96fc5a7098e124496ec9dd07e54b6e01f8090a5a70c1496952d98cf62e3296bc2450c714b562988132847f00cc11f82faa5a7096c7ffcfff07954b463cc879b08b94b3e1d487e4a59b10ac031832ea59705742b152c99fa23f0c20152c7905620a43b38b8c9f1300f42f38f88a58b1e4c19852c38ebe15143dc52c18f161f9295fc75f060e0d6c16a52bd873e0f1a95dc39d078d4ae61c58a9ea56f1dcc54f4c9b9936307c60d86451831326e95b86530c9a326a95bcca30c8e327a95ac4670926498c05252b38d261b4a958c73709494abe0bd8521244a028a956c52509061172868c04d21a14aae01e829b01254aa6232871b09254a9e9318f92a54b015c951d0e50e364a7a950c83511994a7e9278944a53b05249268924a5370efc3fc41eb83d608d414052998d261b3a441c257110617c28ced19d02614a5e2929248a52b115c368529382a64a462958562910723bc441528f88ae158a946c5b322354a2e9318490a51316b493f8d3ca50f00dc942c149012149ce01b9272a50711842d69281a17249fe92b8490a4fb14ac09a511b8906446a88cd1191079046644588470d1e0a544528095012604640028284a4f711247d88546a4f3180c89b52778fa217042b284570d9d49d63a7869ca4e7024c934c84724d2237c24852718ac249be34b869524db1344935c4cf0ea149a602b884510922314420807309fa102a933d11911b94996233925f0921498e42d88e6a4c3217c46e525f91ba3e3c83e487f851e21fa92ec171014524962d5849090ff1c7434785e70d6648fc43f8924a4b31c7492c525b91ba123a92cc0392332251492bc84311cd495600988319062217291bd2370819494e3e88560a1a318448685251907e20f443c88c50406190c2065247909a211443e88c5081a192c3218202a47f079c101518788c200dc91f9187248d493e46488e0a49b25bc048524780ae20fc4639246a49742642a75249890a163a923c40d0c9642ea922c6b32487247c4a25241924623942494f898d663e24049523f806e48f64a2923b92de024a91cc51b114948de3238f9ca46b0fa42e785cb0066107426e847d157d48ce2d98564a46311f47ea51fd87d247f2917c47d09b948b67c7920ea457008404352298a62069a87cc03b21f1489e349870ea44b216c46d4d4980763522900c7772401488e1fa88c1118621f44218203001601d2910c43d1125487e3ce833c9f2f3e5c101521d8072440290dc04124313e967d28202a433131c85088f907e5485e1d08890a2e711ac8b95215908601d2909c52f0a5a4792908c68f10bd483e02e846d0145483647990a0a4173ec48505209a14223cc47b8863117a047400183f2a40f23d485052058b4605dc238805d09c615dc484920390b6))) (q (q (ReplayFast.packedGroup 6 0x1ffc3fd92b715e250cc58442af8e2a0e6404482ad055e27a41c3891114b90abe04482ab055a0e241578a5d03560bfc1e3479383ea1e4c1c487fb14ba2c2417f942e8f2707d458689e9070e0cc652e82ff0ec20b4a157c0890116031406584511fda1ffc04184a482d31c541cc83c1010a0224228808b16221e4c4b188ab11e20cc40b489c706924b1408980cb018a0aac4f690df0b6e20a425280831fd905a61e08327010a02241578af102d20ab41c39400913f1d8416a4169871a15740b442af87820214044859910520e341578169282e157c95b8acb0a062642198cb110f2625a4803896311561c541e08331138e07645788829071a227a198c1ab07320d24454408588b602340428b050d9e1f4c7eb87d114ee0cc458488130ff6204454b8b1115e20e640b481ab113e271c1a4879312c625a4455900711534b141e38113060e27b40e789908f271e4c1cc808b284e1f9452486d90591227e0d5808d1fae29dc3c9839903aa072c4c889ed060e15c43f38969200e0f2a365ca0704222972198c08d08b6021436787d31fae29dc3e886d1160a1b2c54b81690662271c0ec81d5286d0cc60b481ab07320c241a483c7116622bc44d894b1152227c198873f05aa1df452e865527fa281a44fc11313da074c0e7943682d302340448169138e0d2473546cb811a116c04286cf0fa61f44044808b103220045788b11287205a44c390370196271c4f689971a6615c44c881b51d790216044808b0e721cac06582c9035629240428b092806227c53b86cb152e0784a1cc1db286f2bc4a19c50713211b2e1d0869f28662c34365827b145550ce184875506961e3c1e38adf916a1eda44fcb09011a227c8018339067e3f5c41382f70e9a07742dd899109da13fc56f540381161cac1648a4903561a7c1a187d307ae2c3454b875506120e6c1e388b111e21edc3c7878b14ee227c588408581161cac1648a4901121ce406581ab01921cd434f845b103a206c401880f152e2c4458686d507361e2c04283432866500c53b943586ea27a2a19c7530eda1edc52e895d05fe401c1e35403864e2a5c0d5878728062e3461382fd0726281c4c881cb1f9a03744f64085811200a400b82a7010a500c5c68228810b2bc401480170eda02141145431811a0ce419f82ef0e8a1e1aa17c75b05a550b61888ea58ee60b7a6a1c0890052005c1158d430052005c515822b1d49500653b834314ba02340448b0d07261d843c794009a6b344c0b88d349a9b0a34044828f1a993a9614a8ea4810b2ac404289910a0e140c5848fc3159550ae0458d9aa853057ca0854278dca1e4c96754258f161f9aa11c39328430ed41a0541f9fc62c243b68b8c9fc713ec2838adf132202147f1541d81123fa41558a2aa8370ed4387541981120aac1568029002e08a47f6838713d327a44e35417811200a400b82ad04552a0604683771fad29ae82f87e494a329ac528835b150104867dc8863050609fc223800f024150564b490070789504e2b5940ea35b11cc8d690faa767277424a504b8a364ecc8258094a06f023404581a108b2114481b881910021632a08c7d50ac9503e3c987e6a81b1de47ee540b86f60ab2a04c5d916fd501e3288b7ea29b00dc8a6432f884e0cbaa02c76d280525ee0d590df12f53ffe1828fff04ad500e18b8786a803059429c87b8a7ff0c5c3b682dea2fb11b48be53fd8112084415353fb8ef2403a9fcc88504ad4fde14689b0a7eb1f7436953f387d20fac9ab53f18ed6309a9f7c24505994fb63f981930b254fae02e903d21c94fa617b84eca77b4ef42bb490990b624229f3c14901294f962cc8592a7c705849eb53e182ae027a9efc5a7092905d60ba850a8fb71f6c3a853dd8a4a11dc9ee536380a64d8a9eec5b10b254d0e2389342a7af01249eb53db8ea241fc1f692aca7b316ac24a53d7853e027a9eac84111c241a29e9d25709314f46420909ea773015c9dc53cf85f209b29dcd3b912894f360f98032a797017487253c988aa00ca0bac8e911c1016602c817501454f1e3b68a9ea233446403953c580463f1c26e519980724662497c6ef111e24ba9e1c47508524f0603184dca77f172c31b53bd9212216c05153bb88ce014424993b9a4ae01d285dc94524ae42ea7cec0571f3a447c87253b786560514090418581aa061409853b584be07b411153b3828604727d9cfb301294ec630785fd0ea14ebe0e980aea75b167424b4403808e100a9d5c43f08ea10ea9d4c48700d218cc26e52378076237c46e88e120a22314420923707e94e9e232871909294e960ec919092b311b44ac53a38b5a03fc93f5329a62a4ca289bc605054644da8bec05d1f1e23148be80a49147089c11281ef05ba1d42224c68f05260cac22488a310d22234090800f25c5480e855805d2406233a9d0c51b027e04729cfc14b0b3e145485e539d892a4e6e48f86b2a73300ec1f9539788624372981c42107f925664628f8f00ba256405184df260507ae0f58212a2b701448ad46bd88ae1af42b3539580ae10329c9c10716f54e462fd860d271f3d242b050db8272436a8e3c0370292471a47cc3f311f2151a9c6c4b1271703c427653898c0a1b5a9c3c42107fd4e162a5912fa25e23f29c1c0d709794e062db873909494dfe3b884d6a6fb02c466d537b917a0fc29bcc7d30dad494e29285b324a5) (ReplayFast.packedGroup 6 0x840ab80ab1fb5035607380d51fb5098628d93d9260e2372116c261045924a69ec90e711b91bc634588df12524e9c37887e127c93f7e3178fde8aef05cc2908576a90b055c099c52b0265520e3048750a90347cc22e539b87620f6a7fed39b092d236646c86ee90c321847fe8deea37f08848df51678032459a806c147201951fe28d81430a9551f60cc8f7f28f7008409b547988ae1b4aa3bc18702651af636b86bd0da937ee700814d1bf540fe04b903f07e551d601f923ba476124a503c5eb03ce281a8ddc1e7237544d60a49134a8e71b3c22b8560a8e3118491bc057246d51bea0a8feca8db118ca35c52110bd475e28a869123ad51a602b90e4a8cf14840b9811e9a6b34d42a5546588ca38a2a31c4c72085518603780cea2af14d48ab44978b4a125aa2fc3f313ba1262a2ec46325bd516e22b86d4a8b3237c9d6545788ca41d2447c88f11cd51569738090a8a710fc26e545181261194427544f803a00c4111544d890a02baa25c44f0da951263bb82dea88f1d143a5861aa88b03c417d5443872204941cb437f86fe08929dec5eb277951063ee815f13e5236646c88dca87f05245bf4b05960a2372957c9dd1fe9281e0208a069f9b0c147e6520388e24aba88bc13f222d0b463ae82d0a35b0ae48d6504b8286412a620c46d24050d3e620834ea87b11844924f8985363e2249ec483127950ee01d8d3c8e0f0c0c38353b78a364eda9f6c5bb27d942ae23690aa995b0a74656492781ee249aa1cc041225550de01c912aa26701ac89944af87c612ba198c64306614ed602293b4a81f0e7ca1252f588da4bd29fdc3a5281d4e0623b9380a64311fc9904ca98ed632a2995c5c1265543be0c590ee95eb191c57a492192420fd21bec37d27f550b61bf942ca86b012c1ff531f862a4c7a95cc773257150ce0759044a0b31a6482c542f889e1b4aa13c6910509507ea0a8492a83b0b84112541987d21172a0bc52b21a950564ee83f4a8270ae40bb91aca80714ac0a98564a8030ebc16653fd8b5a4d129e8c7dd06654ef61fa89dd25514d7628a8576a417482c978534b8dca15e2814d0290e11197e2e5865f1ef54cc629285b50ac54ca601f92c588ce4b7a95bc71d26512b9e3058ae6a4e71c74249525fa17e436c96d52158096027a8e8c42521b9469e21790dca2ef015c998515188c24e52199c52b02b2159a0c4c1510666062409750f7831614c40a88130a1bf168c27184690aed430626f858ea1534f644b793e6a11b237c840c46725e541d601f92dea0ab11d420c504f88fa117281bd0c10815406645c88c31f1e210c82a4ff588c616742484ff3897e410a7f6c46326953f8e26f850e9f4b14542a54ebd8292425273cc3eb20e939ae9e888489aaf11e48464d4d80a2469c69e4d4380764b7a69cc2a30da934d6220849090ff00e443f42038016080a699c3e7099e15448404c4b88ca1c642494b11885a2c22586c46124e52c2630590b2960b0f8428a846910bd21fe129887e95e323849a74acb80ae106a558c42d25612a5e216860308012a06462841a94ef15242318a5d9f624d72524c047084a0ffa515c25300724eea50bc46724be2492096c12d2151281e7d283f4940b05dc238859f0a2a4ef24f6c467124927a690a88c2938f12c427549918a2a475a4b8c3df209d22a638e89448f270ddc8a8471188fa120c31b470b8e22113c3854707a85e3fd48fc46cb87d201b487b441b88d245da1e3c0eb02110e3e380870708b90dce3ae878f0d521eda1b8cd331cd50cc611a86e304250b461af86af0f6d0abe3ab865302d30c343be411381e206a2063cde90286347a042c085018e29dc0898a81011250d41564113818e29dc042808d011228ac08990031fae2a5c586835f267a355a089c0c714ee0214014801702260dcc1b889e8818f031c54b8169055e0dfc20d42af810a031c54b816905a228ac0448029002e0abc62542d18112502a0b4c0c7152e021422c8089011605a415683d707060e0406589c71fe616f42b24169810a00a400b811384565072063c327010a023404483c1073205a451583470662297417f82d1018e264436581ab03b2074c1e389c7071e27b408989711a711b2e52e82ff14560d1c1cc8793036627b4a0a86ca818f0b44014801702d20cc41158a2b010a022404581dd140a1e4c4f688a91492285c503807f018e127c5584a49811a02240458d3491530234045828d052a39e40b88db485a305a4515834706622bc4454839914ba0bfc0d583c71166226c16a82d10ea61d6c50b8b09140e4b6455849978ed64b624b8c8b311360a3416848a9866205a40428793036e06fc4f68a0513211e4e5158d4d1a850cc60b48a2b010a0cc47f446cb83a6406486f941316210cc60b4801700520abe11386cb06620aba365c08315610cc6044808b018a170c06442af95e22ac47f1941f0cf62c220b4c399010a02240b48b05055a0aac1a182af11660cc41e382ff060a1b2a198c0890052005c04581ab12e2031457881bd037e271c4c8838723a10abe0448085055607d4156834311360abc5848309285e29741089418855f022404282ab03ea0ab41a1880f161a0abc503821106610abe042824b283105a60428089055a02140b488a9055e22cc44d8792930f1d5432a877c8f2702243c982aa915708c412b48a986860d2c1a28b0d14ba)) (q (ReplayFast.packedGroup 6 0x53de3f8870aa2871a1c34285cb0c39254e06e83a70576254a28ec51d1171048619581410242450aa7ac84720a2497a085c2f1021553ce2de9308a9e301a420c503f807e15842b284bf027240faa77c4c71c0151865bd84a316f1056629581590ac940de02b9036a10b16f484251c38b62470a07ece2701fa0a54a308e1f01fa00fc82194df28a2131c7118e290e863882a30c0fd1c3e0a54a3054d7a0e24f6aa30c08f29ae518401f894328a238a471292cd1995535e6fc94d71c3953b69668ee2a62b1c642329314a9d304ec92654518e325142a4dc5a32935473627a91cc9f4b167c7d254e786560482a3ec53128f9537e23185a113ad535e2d694cd88c2275aa65c153026552e61eb815103c552de1f681ef00652fde3298bf6a9631dbc30e42d785ae0c92834c46520d152be01f92b6a93b22f4a1c46658cca1cf29edc2950125496e2318f6e92e31c744b84c55855a31528e5c5b50a4a1fda86dc485032202ba37dc6fb0e0a19fa834c68b0ddd03f607e80b31a3d3f9638c8e289d4f119496f4e69a9ae3fd2540c4ef0b2d245e38c846524b5224698c8795a49e106a3a1c191116d1bd63d981450a951a9626385a707be4c6446f86a525f917b647093188bbf0aac1cb4523957e107a28fc23904dd03f607e8e1e8a3b231456543298d1611ac42f426b8d1611ac45240fda94e472c07e94651c4e03f413583291d6e3a8c38c949c865352c49a7426b9bf2389c07e826b07be147446e83291c5238848eb8e228a3b3fb424987191e510ca671380fd199609ac02483df11be23744bf9051273212fc71487190d160ca40ab852b013e39a42b343298d16388ca358de884d709ac6fc8ccb0652237c82890f91c410ca649284930e323c8a135cdf919964d3c9f185250a7212142b5803b07be022c46f88e111164144420939907ea17b42ef94e907d211743448d3d0986002c4528e1905260a143ca832b03d7148c3a140fd9bf2389c665826b01fa0ca401d81eb28de17bc70441eba9ca3b7a07ece27199609ac07e80690076121c1f781eb0a3a118c78e85ab299a537a28ec03b07be523c248868f11be147497e8e208a3b4b7c78e41eb84d607ac194c4631c4507ae9f18ccb1c4e09ac07e8069090e1b641f780a129be4d3c26f803b11be2384445884111d2388c2d2832881fb52a407e8eab1d62015c0f58ea31f5e2a0445c41eb8db2311c347803b07be237c46e888b20a247fc97e88c51f6e0fd428e851f1d5e4e542f685df11a64f8c48b8ea7052607aa07ed4a90db21bd49a7803b256e237c8288faf01fa3b6237ad4a90db207d49a794a900764adc07e8e1c891b3fb478e40fd8076237c82883f511c2210446e88c500ae4e548bb807515ea08cc07e8fe484d7332c71386f5112237e4034803b090e0fbca6f84df091a16b483488c1117a223447084990e2a1c7486d80ff04d6131c78f862d0fde1c2c1599496a1b700eca5c8edca0d33ebc9cc8fdf898e3b72246c03b0a4a52bc45f88bd10e623849a79069091a22dc2d9816f01fe09ac86d81c298570acc3854891890e22447558ea308c23ebc45c88bd118a2384970939509be1884230894509221c542cc87ef29cd22464488faf117a2384a76934e91234a0476c47838f821f349ed46f5999600ec2438e2707de53bc03494891122537c26f84e90dea3abc87c84c70b4e22fc4768fb10a121dec2d384c725be517c22087150e3a151c75987ab0f6608b43f788251d4e0f547ef46f58d1e4f8c75382930dea3acc38e8c2a8deb022c1f492ad0d3201a402484e50a4a47f42749489090e08b43048fdf05b61e0c11286f5203602742c091f2912301a401d848707de537c26f88910b5a03fca5b826a91231394274808b291214948fe88910b5a126438a871d2996182471254cb9c4a18b411694ca91234f8c26f803b0db2028446f88e11116210447485ad0653386407f8d3d052601dc287800b00a601548fd92e3061a0ca444854ef999653a46fc54ed88c23872a75d2df1e1153a69408e1ca9cf43fc88d54e595e23ebaa71c7a5067d53862638f20a9bf106420f862d087d4a062d6803b08c24a02a6ec635083d536e09e832b28cd517e26385a728bd53163f794c5116d536646f90512732238442088dd118a118497084f922ed535e46f905121f1535601d94d388c24b7a734c2891cd153463ea9232a99f07bc2eb54cd89be52e607f94b8a9971dfc33f5353809e4d4aa64c5a7093148ce2929232a98f223488854c5815a1c2a87ac14b21e91a96223905111ea0fc43528546a39f1fd43d451538b8e454c313491591fe245457a51cba94e033a7efd1cf1efe3f7c8e5465789ee195aa61c387045153060018863274152fe2788b86a3eb0bdc8fa46f5845200c422e86ff0dea19faa5ec3b107020f6aa5dd3b31f5d52e6263826aa96f131c71054b58fde16cc41554b386b61c1aa58c8df20a252be7d78e08a95b222c8fd54aba0221df2a54c46108c63c2aa53c0b11a3d529602092de95e322f457849dd93ba50e2a51c26504be0beaa50cfaf117a23849a8549f9fda3582a4ed3151f5d526e2718576a9333ebc2309314a92f1a3c1479110a92b27747d75209898e146c09f9208a9271c7438c8f2ca9231c74712548f8b4a3b2aa46c3b5058d522e0168222a9130674a43c2c320354f9655f8032a1cf146c09f854881cf) (q (ReplayFast.packedGroup 6 0x4bb2b00c1990b2543ae2dd90eaabff43e4421c03b00a2210aafec089286a424684895e4abf70a94afcc7d3264d57de2db9308abeb47448838a48abe7050c86555f1806e025aa26c15527ad017e02f944c8ba709042e9863aabdf05c490755ed812a213442589231f6243ce87986b6a24b11c42719125268d2f6e3b591e883bf077c18d83c6922b171c48a4bc58c22469a1a7cbc5069e2f6c5e8834717a52f6e1ab834d17b557ae34a85d682170be408554ada95a214aaf4d1e523a1579e14a9502a08f149488d9047116d57961f392ac8b07381472b81491a5915f62c1857d08b9578e0268226abc31f4499355df82860242aeec4b901de0362aedc03d2a154a7e94f91508233211c9ed80070231576638e803d05363e24221923aabaf01a424084dcabab120c83d55d3a4c647daae8c69325594d8e9b188aea48f491c91e55cf8c06108c20055cd89160322ae5c7d3054d57260268228ab8f122c06555c58142032aae1d18d019d417682e8f7ea5ef00fc5bf809302724bdaabec03b2af9570626390e6ab7f180c36744c1898222b284cc48b019d2cb684c8924836b110497441b18c220a9a0d6c1b1036a06b45f041b196ea06c45964c6986b60d2c63455bd806e1c7491d52e591be4b9446e55b7ab6e23744f655bb91ea119c2d5813f0a364f6445286a30a9556e646e93fcab6f3e3c4318ec6ab6b0a44a81522da45a2112ad9c8dd25e556c627e8490ab5f493c56555ad911a23942485575884655d24cfc5ad133e432aad5c2ff068a22844884be397c60d445ed55a9854a027aad3c09d02d953c61c58224a79b01a424083e9011653c426e8abf0c624f32ad2c60122e93a5e09d8e96ab471e1c5c353e580d212041f4808b27c956861298076a7cb53c49e293e4925304fc494559f801a4c1a88ac5d9222a1582ab8c14b2ae156763e7959b905a20a43c287f305f556662118b089fc718843268fe3083d565e2e88638ab2b1ddc3a8559391be49caac8c84b1f6216a42a753df924623949ef5243a486541aac7c03d25394cd62ec9334a64b1804992427784ee4efc7e38226a48b1a2c922558d85365142922c7192489562e8a886e3093145c68b888ccaa1f0a4ca875459a5fa5162a87c7190b561ecca87848eab1306640575587887a42ca924c53103324922ac2c40721a1560e3d5854eab030a54a28557f8b661352abec05711be23744709051118a21041fa915100ea1764310824b0cfd55ee2ec9472aaf31f4436b5577807a11ac38c829b247555d630183fca8f7079ca4b92e305660c9ca3d80aea84f0a2ca134f9d80723e72a13c32b284d3e761298f9ca2ab00e48aa400f801e0a1a48ed0e5123a1acaab9c30d04ad55c63d9854eaadf1dcc1725155a1720a6c8aa556d8002106a1e1c3c321d14e76147868f0bce1c749ce556b908e237c7f646db88121b6c98c516b9f8e07cc8b5841ea317173434e87450c2d17b638d85ed2315240e4818092aad317649a4492f8d2224bc8dd45ed919217b2ab3ca1903fa28b2ab2c0eb09e1509e0f39426aab70dac09a554b85220a347724903908e552a2bbc91f2a09047627181730aee148409e890112062194464955b023921ae435811aa77b01049de5315a62a3eba444c041111246ea804c4c71a5122ee804814111751af601f884720a202441fa83f302721af2ab1d11108865492a24d4491d4a1b5aa98d53128794b9e0a48e54a2e3241c3764eed909245c43674dfd826e04c40a8833a82b31f740ac4be597ca2fb427d8be68fb71f540ac47c98f921f6a6f6c2951dd932966fe813b1bd932869738092983b1b042b04c1b98363294650864d183955863a7861a823f046c08f800f088e0a12914d2290269497ea8885b1108a22e492f555f88da44629d0c47322313b1e0b88ec727414156031842920a91af62ec84bf0d7955762308490aab7002420d555981ae136211fc23f04860beaaabc8c320e20a340495555829238baaa9c4c71c9555463e885c128e5502636b947928121592aa7c0ff1c0d50661488e34a7574eaca0c843aaa2311dc2d895109fb33f64098526988c249a2aa6c4570acd377e2328ddea3bb00fc8ee55038d22540aaa5c8df269d55267388090aa8f18fc33f554588e24462a04c139281142c62d890b0aa87436487c554188561062776c28d1dd9210e46188431a7934d63d58d348a7714ec42f553f8f7e1d42270c7dd0da907ae27081eaaa7b05dc907553b86460422615c621185554e61d9870eaa6f13d49a3506b864641aaa81c03f2a0554d60b7920eaa6722f447093fcaa6325bc978552f9f261b8c97a552d826a035c3a8552b84a648faa94c42708ea42128b8c8bd22e1549e19592e3001e046aa92c5ad13ad548e29b845ca8e351c44a25521a0d2241ca8fc8e51895147628e90f8aa3b11c442f551b82de4b52a8cc777153d1076031841ca02b405472b55178bde1794709511980a24462a8ac5150a8d464e2139192aa27131c72355118a4a25628eec09308ce017442289d7208623148ee428191160a02a87c8df12fe541aa86c411170d542e233923a92a711cc028884510923e3c42080a3014a254c03955098d1e3ed2a83c68b0e321ad2a82c68b0e321acaa81c4732a030ae44aac955012553fe8ab8136a9fb12fc96ed2dd092553ee42a88c9215553e683b8f731051450e8a1876f0d0d) (ReplayFast.packedGroup 6 0x4fc75c4e6d8296051473656bb9c3205340a28d3682430a4409056b9ad722742a6ec06d08fe5372b5cc9bb0a02270aa80c9bb13a213dc4df541d88a6158a65ac76d283a4ffa45dc8bb196a3482914c4730d16540275fc31503b6042265bc41d083211fc7e34bfd9ce6352c75f832b05222f0a5fdc6cb0c712eee5fe8bfb177619245de4bfb8caa2fea5fecbbf17fe192c5fe4c378b222ecc718419f986e067a619cc43087530be2ec8c33185d32d645d8d19028a34a261bd229025d30ce329864f141930be5078b1d0ca22c2a5facc2f186e32dc6198cb48a8715142a18ac897e30a743d995ec97df0eb419d4bb397662fc45f7857317e92fc62b8856f17e12ece5d78bad0ada2ecab5bc0371361587678287191df508ee20884ee846f08ec11b53cf847202b4b0e5373863e4dcc03f93cead6b2514b59d24f268d5ac64ee933a9ce300dc738512582ee167c28a9124ad5f1a6c22e5617ac2e23f2b56c03d13615aae02092c4a69705dc28a84670b56214c46f8901014e4d2c9ec56a9a58a0004b3356a78b565a960a481b4a8ff16dc84b50af8a3642bca3f56a38df2406a2bbc57718955a862d68b92983b49bc60e9364aa8b1eaca83531782ee5512872c05d21ca1c6c98b569f88da4d1cb2684df08ae446ab4ed5111079497e292925ea31300ec8c49024a2c30174236916083934a1c0a481c8ab77119c0b89117014600444298f8f11ba56ea1e6c467117222f47c788c511c2483c9a3856f0921084610883cc846f08dc01945cf8b9e00cab4dc55909a906d626381b525bd5a0629287d124a6159425f9680ad330f7c8eb56978e5a1292b4ad2cd1b7154fe39a953ead2700149714ca3a1e2328c3a8877904553e9e04584871f4d297652e854ea49716ac9258924a3df47bc4a4553faa7e46143e586010dad54fe36886d30c0217d4a9f552b807201c2a93cedd1e3e094c67a50e390ca222ca93411d88d20472645c2b921c531e62e781f291d731e41a28c8a8b031604475474b8e9e1d2c29b5523863a1e1a879c8f512fe43ca659c0392a55175601881f30e9e1d2c2ea95229867192c6194c3582ee05c47504c2f985e32cc6188645186932ce329864d196522d645a877c985f1954324864f185d5a46334902ead1f1b843924415957e00cc20a80f309e15a3637287258fca1c94b45c93512cd5a260fe8e12ad0f0bd4177826ca36b0f9c90991b4ab6f119cadb5683a4261b0c8b7530fa092211c9879682ad0b483c931955cad07237caae568182724122b3fc693090645bab3ec70f0e12091431d567b82724852b3cc00d251159de00092b6922f4c1c48b5675806e440298bd24f262d4fae9f595eeace715dc9d35671a0fe5792b37c9592cdb115c8be5537851e43eaa59c5b1286f11dc252530faa6e21121f2c3e503d220ba161c2c31efd3f2e29a853321a53a9625a84b3026931ae985883f20a250da45ad30f0e491ef61a583c5116a0dca3ddc65303fa52ca1e6c3131d490f263dd873f0f790da618282331f950d8e18982fa85cf0f3417383c886a70d4c1a6836506c62f7a1a9c35317a20da4635435386aa0d4c5ec4c6586ca0d54632502b83c20f6a7f5c47b0949113e226844f0f511d6e3ad902b23f13f9e7f58fe6acd70d1c1af835718d5043617882f9021959a646e8fecaccf3fb493191a2accb0f9c2fd9174a247011c8915663a346498c24b54bd80d2436c067548f808e10940318086a67b0a4499e51938e62464a0e6c1cd2979505e0469416994f06aca474927924e329a8b9c3e122e5593e2da964eabd717f4af55621816a03f28e5c1932395261e1868986a39303c4b1040ef81de4722867c46d219d471604691c4a3e7115c8f950fd908222f487e83f4acc316a497f54c182e216a4263851b21424ba4a6088f29ce339c4943565fa016432ab2ec7eb0e11596e3ba84d6acb3118c46e8c46acaf05ec29085a12249595601b9653a4d2432ab28cf730b21593e29292caaa6f2314a9b564d80ba1fbc24191618e1e1c24159862122c158562339614ac9711a402b87958b421e52b24c4711f1e217c00691a2a0d31c64834432987c20ca25c4c4bf17114236423908cac8f066402f5645807e48f2b21c60b23a140ee218903a9d8f237c76388dcac8305c45d755a58bea5692b1fc04b2b9d57ae0f786332bd558f63e8947913e958ee4368182ac73124c92b90e0ac6f00dc91d51298076210445e912926153e5e01c8f97261558d63a78616ac6740a4162563180962a5ab17c2b118a158b62e19308ab23113c36752f1898e0524ac892f0ac571d3c3a384d6ac5310b46ab488985722222b13c4271aad27c601b829513e1540614a9500ac4b105cb11ccab1fa558862c08fd2ac3f0bbc16250e3a796438c38b86230d1611ac37754c39cfa3bfc0bd8db69def530c1134ed59daa3bda804d0091a4558761dd82ccac370a6c76b5131807e44c41fb56198dfe0914acb51e3a26a05248f188fd0002585e8389284a24747442128063246a57d23cac7950921437e20d912321bd58562d08491249e42aa4fac7d113e9584e2ec9364ac234d9490a86cd0acd45ee9b286cf097e45eab07c5cd0c2d583607e80c8a09f14c404683e9209d0a1e7c58286ac170a949a04ec790ca3e3c7635609a4de45bab02c853118e237cb025607802a01b47dd8400ac0b54bc98b56038316))))) (q (q (q (ReplayFast.packedGroup 6 0x5dbc0b588bb18365dda381c0450092007400b81f52ee61f4c3e887f110021fecbba870320ee1174299816b11762fb41a78bd5176a1c1abbac1f518365dd41c7853302d63e0445d977797da0d3c3838bd4aeeb1c3424380c8aee711e43ff9696aee3005c00a847f083212dc8c756f78f365bda60fd2130801226e60f8c150a02305a2e7c3ed0b9d1cfe17f83c5116622bc44d905f05aa1cfc3f3576f85ea1fc431c463b80c6091c31d52ed88624bb23f1c42322191d062e388ac859b0bbc17880ad2e3e0b342b586d90fc517c63c592c285a307ec357875d0ca60abc4a78949121e23c42f8874105a158061d7955583b641ca6fdc29f2429346e6fd8d1aa6971e743ef4d6b9d5e169c7564d479a8e55549a58d6a9a8f37ec6a354aba95609729bdc531090a5802468d37b11a15db629f83c8aed70e741e25769813a0a9abb3d1f912a2401c4885765ac56441abb1c2f11f7541e63669078aec3157c7e7575f896a12cc8cd43b7824a0edc1bc421187120842baec64f03fe1c1a1bdc31106f60f6abadd07306861c1abacc23304b55d5e2928564909f213c04a575583ae07445d95753a34a107a8dcd1b9015d5d462b2861e913f0c0444f574f8a8a3882ba6c50312d927264d589af03fa2722ba5c30105a95d2602092dc912f037444b539ba0c24e6aba3c709048a1c3aba2c6110da14d2e0a58d20921300f414b80928dbf174c31d83ed00651b7628a84670b564d2c97e86df0dba029c48485789d8f119c7638494ae871a4c3948708aaf31cd4abc57418e6a1efc367497180821a3c147897097830d445e0573f808e0ffab9ece791e923e9ab9dc2a10dad32862338ca0a8231704a08527793ea1cd493b573983c61e1c05b8a86ae6f292426784d123a2018c212804708b214a491a8750ae6b1bdc413573387ae43aab98c04708624e5c1ff85f70c0e133c7a487c90ac949de9929276ae5f211c46f933aa2e3188c8b89468ae5b133ca40cf4929015cae25f8510ae531cdc23a84270949008e293852921a60ff4268844d08ae3d2431585d700461372b93c8df05121af2b92cf492e47133c83f916eae431f4c39a86d6ae3f0bcc17781a6ae3b1b0422e571b8a4e116422695a4a427484cb3f57198a4a16cc8238560ae2f14cc9d8571586220c641145713851248ea358c455054a1ac436957118d1e0a3c359570f8076507ab86c0012545597622a83ed07d6112c304865d2cba1d423ecc7bf0f9639e23e3c65b0e111ac63e387d91cf1111e22386b0a44700ec911538b85ea0bbc13a45898b124e2aab9c2312ae5084e11a86eb042532261d881a698eb314463a8357191150a62929428ae17119c051926313d9499e23392c525e6000493352618b3a145493056e780724a0ab36c531026129de2ce851514ed514e7d888e31fe9477e15c828f23bd47ee24188b92cda5bf24aac68b08ce0a5415c8955000a0004b6991faa1fb1a2cb734859a27621644838855006e014434882b908e6514c87e86eeae1315e415987e10e1d5c1e031842b010d1e0e84784e50f055c162cc9672a75310fc9d457038fde38c22c3c4b70b0e14da976c04721ba4bb41ff84b521a55c06907926311515bfe30f9364889f14bc3f6844f0b255bf645c88bd12b223842cc955cadf7139420f56f988ee14b422e56f7896e4ec2b40c5b32d0144a6028912910aa4cb2b7ac08900861052881c03b22064c2ab32c4cf2cc95bce036863509b95bc6396870eaddf426c2474555890e1552b76c7712dd712cc26b56e98bb24522072c0e502112c262188b08a1131a3c14990888aab156c2aa855f211d31ae1298c6a923b1a2c38b891c9a67134469955f5a34e172cafa56e78e2e3e22b72c42d08015b8e21f9358adc352dc3a856df8d26171483dc4830e5641ea95dc1af257532d618b8cb4ac2714bc2c65323870e458e0ec95a68edb1db48b153198eda0c5c17140f381e64c8a90fc4b1245d0de61bc921e920b4644308914124de157c69c46e7897e584a214c4750852129236dc4e3088e110c2d086db120a15d436e86e72632493c20446db89c6110c46588e30db55b762ad84d28ab3156426948db8d1611cc46d56d9851a540a97fc2b9007a0a344aa4a07851a281a438c29b25fd070643881c0a1bf145486f492f8c4624baa29c03b2276214c42a905110825b641fa517980d21204a294191890a16d40c890628cc7120403493590cc6107a7c5d1791f1644ea4abc95720495b6e2cf935cadb3191c98556d78b4e59ca3adc3030eb55b562108892ab270464ac956d39f164cb2b68c463247520ee1d380dd107546d630691b4ad9f0fe426a4bb597da2ed432a8bea9d273ac47498eaea0af0a546ac43f7807e415c1fb560f8d76583ab66c7a91cf15b2e1f386d30c395b2609f8df89d8b357c74bc28d1db935d67628e971ae934664308d191a515b1e3d08fa2ac8304fcb204d199a3604fc68c56c581fa032ab61c47d087158e62339638a79303f4781445b88b64f22b60c45908a600ca802c52b0a4e0362739c0432681350680296c11a82052473956c1a00a04fc0a18d4aad7f32f46b182531a9d5af601f945e8ae315c41d59424810b27240428032ad1726dc4dc80329e631b949674ecb8d525a2c3904ec18caa05a275cc2a9013d3a4e2cf859d1d593a362d08eca9cdb3a347368ec1027a3a4a746cf311d1a) (ReplayFast.packedGroup 6 0x1562aa9cf05057236daaa5c3e71c35550e27f8972aa8315fc275530f962e193c5814ec79d8e4c3c58e552f8f2e39e2a65c53f138910e61f383e9010610e2a40d54b1ab14db63b4861aa6d72acc3228abca61f193450652ed957a19544ff51ed941a07f453151d3957a468627d8aaaa30726042838abca033550c85c4f659592127c55449b9938a127c4dc4eed83321c4622987109dab3e3c462952e9d8f19243258a0e9d4f08f431f4e2b94aa0d445364e01960e282432a8b0a9ba7374c1a3834b1471374e50e8355154936166c28a1d069a29526c2c347068a28626b9caa112fa13fc5484d478b563b1a68dc83b1102095a64dd30f25b532661f483e7086932565528a67068a2a0a649caab27e62602616c5030a0a30b2490c68b2a2e2482648cac915aa323e1f583e90a0e13ec4c293571589313601f813908aa0a241c68eed012d306e5f28ae909f226725f2c4f70a0a262210dc485011614bcb57420b8416086c019410181ba06cc0804be380c655025efd1ed0a152ed6023852d21ba596c1ff463d97c60d141ad8bde84e70774081804701862ed423e90dd07fe18f407784d1096a02f406c81530316532c4f985910f463fbc3fd92ed0b961ff403f8c1b04e6358a5dac0270206011c1f390dd07fe18f426884b50a4a45bc06c85cd02a6520231ec04721ba0ffc3ba84b509ad09ce1399433099e4fc42da863d176a37cc0a094291c652ed69f885b503aa2f9231ec08f0b6a054c0c594cb13e616443d187d521e247941588ed518a2313c27d8c5684e7133c26893f12866380c859840121ba005c01a810b04e618f47098bb52ce2335c7248c4d1eca3e2c6e94c4daca649a409c92ab13e61f44731463d8802005c64d96710c792ed64498d2c8fe70234295918e8f37584c39fc18f20891c46017813106ea04da381c1510d8f062c96a46c18fd61ea22bec69308f25bc2110c2212341117e2d1811c8443035c9d8421985e20b849da412d825a204c360845f002e0074388849b08ba5bdc24f87bf276212cc9b58b86825b176436686c10c221f4422f812d002e0074388849b08ba1f4c11080490f3605ac7eb834f2d8635a2096c6050c22011422f873f025a02ec21f412d8c0a1844022845f0e7e1c0c6478c4d0fa61f442be82190092007401a80170bfa1b0436686c718e605b40678091093e212c7d89183097e04b44098bbb176a10449b6412d8fa201243e9816d002e1b0400e86050c22011422f873f0e06117411080150d9a1fcc057812d18eb0d3c70c47f388be012402280cf093e1f443e9816d18e6005c360801d0c0a184439f870308ba1efc2be82210d9a02b48e9834f2dee30da39fc045009203146488c8f0fa6117c02280490c2203243f985c31c56053439f8c751dfd32462ec8b7f0fa21f4c0248019027222ec3cd919a991f1efc3e987d10092006430885d91c764ec46438b7e989b31343e987d10c2218142ec8e3f202a2dfa63ac0170d82007422e87bf0fa61f442be822100921b349d88533096e3f5c0b59755069d313602486051a591cfe00e80170d821cfa3cdc79b2e2d2ed662686368e23117c02286110c0a10fa22fc6c704321c4422f87d1009200643e987bf102231d49d88c8703b22ed2643c139117614cc8cd4c7582da2ed4639cd1b1a8e051c0a58d28989b11e444dd74720021c2239fd6f908ee4b449d847118c0a389222fc045009200d4308860503ea1b1c2ec873f0e22335c6968e4f1fd6129422f8e3f1b3240641fa47118e7e1f4402480350032184430285d911361c4472b8c4d1ae63a9c6c24c4d9cae38fc5bf85830286405487b8df29137395c71f83f5255e3972388c57d0d821b1c38884830e111cfe3e882210c22181436086cd0ede1b1c26a889b0f0e204c17987d30f7e4ec439f8c751c5a3134aa98e38989b31346398357190d31d600e801700321294b7c844d08ea13c425e473f91361f4c2be88130c221f4426a8221008a012401a86cd0bb232441fa88c3117a41c4470873f1c5e334c6948c750b4216b486592a91caa380445d90ef1cb51cfe2638c4d18e6323c64a8c870b3a0e7c1ab873e992338ec71585a718e9226e30887d109aa086430286c718361884b258c9319225b1c44d4711803a005c2fe86050d821c4422e92d10a5a4ec244dc4d51c76226c2d38c970caa3262b63c0450fa200d400b85d907ea22e445e88c511c2131c66992a922a24cec72d8e471caa5dc48c7852f2761324e26a8c931c7132466488c149927226caa98c9199221954649564b894a11d423c93be9adb335cb258e5c8fe7126c064470388f6120421c457d8afa1e5c11080450432012400e80170bfa184430286c10d9a1dbc36385d927621fcc3818d6d0a661f4c3e8880102d63e041a78e2b2d8722ec5bf8d209adb117486a847908711c0e3cb804900321fec94d87f9227a1f4c3e8880129fe5dbc0b588bb069e2eec79987031ad91fceb6396f92d861172381c7d10fa61e5c0248019253644f4a7f88bb16fd15f62be8797044208642fe86050d821b343b786c70e064ec22bec6c1043217f4302876f0d8e1fcc3fd8c1b0af91fce00e80170e225b1c22e457d8fe620043e887d30d82007400b857d0f2e18143638e3329f2088402480190d9a0d3c0b5816d0a62062c6fe47038f2e012400c81f50e061fec94d87f9227a1f4c3e8880129fe)) (q (ReplayFast.packedGroup 6 0xfa416a8a8b03c220644068ac115861d544c3878b128e252482f88f1154629041d78c93091616dc2758aab1c56288481889e5015a0b340d0902b039a556a818c3ab0ae65092715c6ad0e4d324e1d78ac103c2206c55d8031003a00940178c930f6e1a7c35680fd2d8a288404e8e2b2d161dd49618aa89c570fb41f386150d0a0b1431782c899272b040f0881b08aa00c400e8025005e0d0caaa902b010e0c4406680cf14ae03f41b386d3013a5a2a16ac9ff061a206c55d865507da0fac16a8ac10ede1ffc561839f0eb2254480383c50fb21d443e083430ede324c52b9595269628841a38a6e99270d0c3b7834506ae29bc51086cd26951d663be87590ab22aa216ac3c1061a1dec55d83ed07d61eac4c388251292254444c90072efa29bc3d18fef143a1dd452b8aa906b60b5240dce2b13fe40c440d8abd104220544048a8b15822b0c3c5936b0cda324cbc493cf1481324e3aa83ed07ce0fac4b188f119262aa43ba84d31f7e14e434f87b4a79f0e7c3c583eb07d2503c9e787e4a6d70e7c3c583090ef60fac1f48ab326d65ecc4a3891320be084ca0787e514824f3e2b586d909d64f3c555857313c938ae40d8abd061a00c400e8025005e5b1c40a8ac1104220245458ac32f725a2c71596dd87ce0fac3ba96dcaf730e7c3c5875507da0f9c1b083c5116622c44a588f10efa17c43db864115521a7c7df56c790362af455997b92d8e156456056c7861a00c400e8025005e208440482af15162b0c4a887bb073e401c52b83c52d8e0d84b4557b990362af4715caa9192713dc2828c92946b19041f683e90ede28d471557b78ee61d42798c357143529aebcc97171591298654884f5151928f61f683e91e621f9451e86d90dc230e45304911868a24447168e35115e1c6453557b586563a0251dca85068e28eab25c39f07322a129f9c98f19224fcc280964a86e30fb41f587cf06e21d42bd9c7570c8a1df27fcc8bb13790dc6229802f0f3a1f0409a83708ab30f9c1f5855889b70f9c1f5855f09b538ae1f683eb1c5630bcbd8876f1ff15ec61f683e92dee18dabc0d7af2f022c82bd7c6e50dd62c52bd6c2911c315eae78b97a9a9263caabd3c5eb0bde3caa57ac9130dc22bd2bd2cad70d522b42acac21d2b29021604289d4a403115436792010da55e8e07e8dc4af4303f46ac51d58e32359a16ec38105b93b1e01f91d485bb115436982dc9c573b1c5058b150caa2c5a64ace2b19295dee50886a914195bde22a801d00560094225802f07d25d1c36f8708946b40bc51a408580620074012802f010a1aa44e7559587da0f9cb7b4a1d87da0facaca4a19943a0d6c50c4e2baef638aabcfcb1d2ee75dcc572530f9616264c27f8ae0946b28d458a8645160d28d698786430c922c2a338c67114695e2e15c8dba991f0fb41f48ea695bb0bcc17c8274931f32444c785050a062bf24c7c98f191e2672564cac913125e2c4c24ac995ba5e2c27e8ac895bb2b742818ac4af3b2074405979baf325e36bcd978d15ba141c574579b931e267427d8988af33114c1f5844b07d213acbcbc4ef01e2164abcac3eb07d203c4279579387d60fa42755791861e0c1c550578f8ec21d54532578d89fe13f457e578b89f213d44c757898dd64b3a9b6c02f08a604d4018801d004a3464b454a3588aa0fb41f3936d0ed208543698614945b2c7c51c8a2d14692c7e58f86ad0d562c3abc3c3990f795e161f683e70ea61d743aa861d16155e0e55e8a6f14ae0d443ad577f861a5dfabc0c6e316355dee1ad834b14a50bae182977b11665df41758a7f2eff096c8088986aefb0c14ba042eb860a0bac11983c5069629eabbdc94b110a261c12d8233162d3b2e32083ed07d230e432d86d915663b2c3f2574187320d2c1e2536d87da0f9c9b6568d87525a321d6c3b30759323e2808c8eadf31a5cba0541182be504216ac76505a955ce1f596f8a9371954ab954298b6650a265bc063196d31961af8c64a8ff11a4a4d516988ee51fa7f0c03f07e917e62fc916886470c8c7f0569788f25a5ab9fc42f2e7d162625b8588ade711fcb7950cf806e433a378c7190de1254e01b8952ac9b11b4b26547b851e51ea130c71904c1530609f94c0a08f16cc823558d807a5632135c3e104d55a461f683e92d215de61b581351a312936040843684f729fc51b827b14995dce27f899893ef03f406641f983f228244fc81ff13ed5b1e1f383eb0ab65dca95fce471a5259147254a5f87ce0facb6349c583c2075c4e24a4b8a0a26821d6c45508a60eb4b66492b87ce0fac49549ef9fde2a0a44bc3e707d6559a1cdcacd149627bc5818a5f13260e6c11a82ff112e4afabbbc3e707d6156cb63503187da0fa455a903113fd5d3eba78ad4aeeb0f9c1f597738ef2136abb8d31927ae1db2bb7c3e707d61362baac31305c55c5e3b883e707d6134a4bec50512f955061f583e92a815bde3bb861cade30a3c76b56c78ed6134ab61c3ed07ce1da430e56af89f22702ab3c76b09b154e60f085649c030ebca9c4a2d8d5228b212cc01d04b12c7e58386af163d30be6178e0085bb0fb41f38031003a186430a82dd0445415e82b8e4085d31dc426c425d93321414568425983ae027a0fdc25d05d209620fcd56703f207ec52f565388aa0fb41f386d30d9e0a849b6564b89ee2b72b09c031003a181411445598ee2) (q (ReplayFast.packedGroup 6 0xb3e1f683eb2f6d0b361f383eb22250abe58e86ad146d084e1678365143108463aa830923de1df20fec38726c1073610881fd039a084c40181cd055e2aba109ca8b155e2b0c10982af957a460c55783e90a022aa4a1991a08427203c560821306860d6c3b68a568427203c560821312d2401c4b188f10f163e1455482af257a06ac0db81bf13ca41ac4c042af860a0c1c4ff89810cee4fc2109d40f0ae215ac2b689e52f2a2aaa108c1cd03fa2a2c55d8211105220ac3b38ac3073e112c25283ed07d61f643e787510f121e743e08a6f1222295c9e38a6a842307f40e68aaf151611541f683eb04222b0441682130d3e1b3c338876913fe3fbc1828a6f06965d0445888f12eda0f24554853914bd084e0fe81cd151608444168ac107da0f9c1f582130ce21da430a96c313fe3fbc320865b03ea0c145378ab52e8208cc9fc88b2842708440fe81cd157620b4560844b094a2acc35482af13fe194410942af84222b0455d86a903fa0734416844b094a5a4455a864304270fb41f583e901fa3c647958f0f1b861dfc3a896150fda3c9a108c1fd15161fec55e83ed07d654bc3e78773146a295cbb382cc83fb07f440081fd102e07f40e68aaf0422204c1f683eb0f9e58048c1421183fa2b0c0e68abb1026112c252845507da0f9c1f58a410e1e1b9478d87d90f9e03f47978dc5292608441258c8f0cfa17643b791030c3a09a467e4211957a2aec1f383e913fe3aec8a18231061a0bc417a81f507b65554a4d81d11302220441d89e483fb084410983eb07d207f43f784ea83fb073455782130896202c252821103fa290415783d7100e2af455d83e907da32e455a8649076611541f582c705f208e427986850fda5eac3a886cf0da61ac416e931d06d64db2157c80707660aba0fec213100e0ecc0e68aaf03fa0abeaaa918283fb084c40381cd155e0f5c8c182111582084c4038abd10162aec22581cd094a0ecc557845307d203dca1980eb055e2aa42b08ebf13fe4bb429f8a5704623c24bad81fd2efe015c99b42cd9ee629ba108c213100e073410842af88aa01fc0ed9073019a033c07e82a50da5084e0e68aaf08a6112cbcc858d1556084c8e98ab515862abc2b68455089620742528abb0e121b847b184fd0b5a26040ed8ed284272b0c5579799155615b4229844b0b1a2b0422a8211103a129455d97b10cb62acc36786a91ec213f42d6898103b63b42108d1d3155d073640d81cd055e2af4166821106120c3c1818a8b1302295c4958ebf155203ac27b8aaa84232af455d8ac305aa084454581e110320c6456087550f161df44a3894920be23c45518a41075e0f6c1a187b70d5a28841bd836b2f05084655e8abb15860b541f683eb078220943ac894712a2244c80382e7042229bc3ce82132f6e295a109c21114de1e741a18ac308aa00c400e8025089600bc1ac83572d1628842ae879320f21c3c5208ab3191e084c55a4211868a0d1c52b821114410b9e1cf83c4859b206c55d81cd055e2af416a87ff101a2b04545875506121df44a489511132401c17382cd06260c7c52b898106b6227a173c031003a009401781d903a65a2c4f2836125750b561f683e90c8219248178ab4859b206c55d81cd055e2af422a83ed08960fa416a807f059a40bc48d8ab5047219243868a410dc63cb2166c1cd05aa0abc55e881b101a2a2c18487ff15821d541f683eb0c821df44a89007059a0b9c300836e85cf206c55d81cd055e2af43ff8ac1101a2a2c3aa83090c821df44a482cd0a3e254480388f1129e24d403f83e9066228841af82e707923c3c3938cfb2afa50f228fc6ad14420cc610a9372859b2af43aa83090c821df44a78935059a2aea16ac2af157a206c55d81cd101a2a2c18487ff15821d5416a8aa9066219043be894f126a147c166cab30d520b3228fc2af157a1ffc5608755101a2a2c18486410efa254480383ed07d61dd41b7cfef2e8229ba198cac10eaa2aec22a83ed07ce0fa48178ab50c921df44a3894f1226243c1988ab30eea3efc30d82150da50cc61f483ed205e2ad435483311ef229040fa851e85ab26042828abc859b2aec320867d191e1b6439042af855e201456142af855e204456042af90360734b488abb156a1b842cc87ab0f1619c440f8ab315161aa43ae8643073e4b044b1896711de23c449a8f790f6e1ed438f804106c206d20e6c81b157616641f489ff039a2af41578ac1103e20145458ac3060a1e2c1cf82cd2f625bdc55a86e10c9608ccb4792c11eb255744b2896711be221449a905104ae3ebc39042cd839a2af41578ac1103e2a2c4028ac3073e1e2c4ff881b15760c1416683c5115e417c55187e514821b847658ab4859b206c55d89ff055e2b040e68abd103e2a2c4028ac30f160e7c1668a570f0a19042cc845500620074012844b005e0fa41a1835f06c24ffc9008a212d16087404e8ab30d021aa4765870f14821b94b468d87299a3d6a166c3050ec20d6c45083c4855f07344088abc839b27fc40d877b039a1a1c55982cd15822aec3ff82af15865ec44a38af515690b36559881b1576195422a87ab130e1aa43678951200e0b344068a8b0f760b44bbe8a57144229bc1b78f72859b2aec56197b12dee2ad43708f70839b27fc40d8abb05aa073454589331032252c4c38ac0839b206c55d89ff0caa1dec22983eb005e) (ReplayFast.packedGroup 6 0xcc4a00816f09e65e045278545148513ce6ce92671ca510e630283812ed10f7608084530272159c71043a583fa0b3e0e6849f0ae107f60e681fd0a7e0b3a1c2c9d312da14144de42cf8202114c2b081fd059e263a181c2f321250b3e1f383e90ae20b3c181877f08690c0e080881d063a115422983ad07b60e14b6296cd003a0c0a1c2c4552ca619bc36742cf88a600bc05e83d703ae074409888bb1ff25d344e241fd8202114c2b081fd26d25e6456441fd88a600bc06081db07ae075c0e8813111763fe44b685031371040608081fd039a127c167877106190d665798a99159a06fca7741ff92f225d40ff8992861b0fac1f493f31922263c57e84f526ae2ba2167c10103fa073424f84a1059e54bc41542cf820207f40e6849f08aa114c1f3802b10025e6416793ab01025e32167c10103fa073421982cf093e2004bcc978d26aa0c3483942cf820207f40e6849f10025e640ed978c83fb204c0fe427b894207320fec30d0202204440787d90ff609ec74c878903fa3864229802f06b204d43b3844b094a122c22a8a6b184e19043338709059e0e941ee84390dc20e1226dca61152910e6553834915090f7654e834914f90e9654d834914f50e1679181451d150b3e4ec89b3139e0b3c4e541fd8ece0404408844b101e129496c827b08a61f643fd97990b1a0e141ac83a503fa32d21d2c7d90f560f74018801d07d208a434281f90e4238d47738e311dd21a3c23484c70a2a166c93d427b8f8209ea1c4c66f03990c46018801d04520ab40fc87211aa10b3e1d2968e84b3127c0e6419f810609d2080c1cd04b2040418882cf105615c413d87c1033d0e161f683e70cde18521b8ce191eee1c821acc79d04f50c460e683e707d210dc0e681010102203c1ac42cf859e205c18842cf859e075c0e680830fb227da188c2cf070a075c0808259039a11541f68031003a112c1f488130fb25b144fb80fd013a0dc41c483db05e20c4411186b11b5a3b6461791612a8e384a1dbd37b02c50e260fa86b1285a07e21b8c0811056114c1f5844b07d20bdc1d8859309e65e32167c10107ce0fac16782e928390d6612c979a859f07341f383e9149a040412c8a6a83f713fc4e0419f810229aa080c259039a114c1f683e7005e0fa408087730ab220440fd8389102a0edc17082e505e208743ec82cf0f3a1f0409a819f01fa10dc3ac80bd0c7e1d847fc419f805e0edc080881103f60e243b982e1059e1e743e087d905de0bcc12c83592c42067a1acc453005e0edc08081cd102207ec1c487730ab214fc167879d026a1f041b883591ff10ede080881103f61574991438b9c5a275c69041fb839a04040fd802f0a7e00742ac809f08a60c34167879d0f8204d47fc88bb06b325b428289d285bf19e421c41fb82021dcc0e6853f09b62064408871f102204043b984db0aba07641c581cd0a7e09641f383eb07d21f649a587df2c961e2421a84370b8a190403780830ad60d6427782f305be07d470c8a3b0fce25944a5888503f6283c500830909961df21acc56b0c821dcc26d838b076e07d4b258e1914761f9c4b2888503f60d621dbc38b2add0d665078be5140104060e683e707d210dc080855d03b2073429f825908a60fb41f3802f07d201bc04184352e2e1714320881510322044186816702da458ca278359016204dc198879d0fb20be473c86b10ea619fc0fc863f0ec20de64c28ad514025e44a554359839a020c080855d07ce0c348b1944f10320fb41db86770ede1f6430e4101839a14fc1f383e9103219c41bc879d2d3626f44d789b512da1d941ac82ff2e96227441b857100de040427c89a70b0227021bcc67106f21f0c3e087939bd238640a28e208e3f2a344be8aa08cef00c400e82290e4207e4705467184f61c7c40c8259102a19c4b7b8e790fb219043b887cd0cee03f43b0c45508960fa408791612a2519c613d871f039a0fb41f383eb07d21d8417c82f51cf21f643e7876f0f9a10dc40a837904b2073401780fd0ce2067e0cf83310b8919c604180bd0eb222ec9f786708ec30fb41f4863f04f61d843b78e788ec320543ac81cc8e3f0de438f475987ce0fa421a8437010619fa38fc3ed07d61f3c19f4671985e26bc4e789d3135627244d691f92022526a1bcc453005e0fb41f587cf233509ee3b38e7884b31ffc38f801d0ce21e5c1678031070e073413d86730456020c3ec80fd1c3258340669687013e053c12c83790e4336145368f3114a51c7e0e6827b010619c43ec801d01fa5834066815b013d09ee186952f0ee219c41f483ed0ffa1f643fd83870f2e0b3ca2786b10cfe32e47b9827a8d630fb41f394b08d0b0e349b046718fb219c404e960d0ce21f6418687972ec21fec3ff8685039919c618687fb0ffe07341f383e90ce21dc421b86858102263a1acc359068a26ca33bca5915aa29c4bb38a8c8ce31ffc3ec879708a60f9c1f587df09b2158a2b8c3e907ce10da29fc3e707d2293228fd1ed160d0e1e64c81cc86af0b14386421386ae2a941098a5486af0e1c533835714710e1e1af8a1886df39bc716436d82aa56a2181c36b060509ee9f9827a86c328944ba84f914450cc622983eb08960fa4540431f85e20bd481542af855e2c8a187c4530ace2c8cba789d2861b0fb41f587ce86070db404f42e7941e1d6c4fc42ddaef6282216ac2630d0d)))) (q (q (ReplayFast.packedGroup 6 0x1c5401283eb02a6209c2e085b309d6243498781a72ede007401280310ef208a470441a787d25d242f781699d923d847a58c411ba9054e1f384a1097e0404086873505be00942298031003a0fac40485650272412426c87790452054cb62816102ae3e041b84153804a04340af815302ba3e04188402583f2009433581cc804b07e401281690712040408681cd105a2c741d695412ee5009601281f908960b340d380f50cde42120d3c3ed004a1dd41f581691fde0f9c0fc8641020204341f481cd0a7e10dc339866f0cba01bc4169541034e07ec1758367141d07ee0868d72834f04041d2416983f204040868389104900960fc8025071203d6080810d039a127c4164025820204340fc83ed07d60734339866f0cba20b441283ad2a8200943bb8a1d1fde1e2407a838502d22a84507899d15d229fc58b830501be5df41cc82331f9105a6aca869f03f207343398641021a05a44fe89fb069608420b4c7552b2a1a7c10e877703f219040b4894911e21edc1a182e481eb040408681f9039a19bc4128025143a1fb41f683eb0eee3fbc41686730c82176422a96cb03ea03d41ca813903b22dfc08084550da60734086882d104a55041d683e7003a0fa421b85c500de4d0469782af17ca2b5c3aa837881eb0fb4080810d03f20734337882507d600943bb8fef01ea11543698a1d0fda0fa43f5890d105a55041d685990bb238b471a8491055e237c8288be507e103d608681011ba629b4541835f1435009608081cd021a07e4337882d104a19741f683eb03f63fbc3008025034e3dca012c101021a07e40e686730cba19bc4168825075a550419281fb04920fb41f58fef0c020ee4017864107ce00941f485b30b0a10dc07a806f05f65e7c11781fd042607fc12d94e115ae2b54bbf8a0083ff07340ff8e2c83fb1e8c0fe8f7284930ee422a8031004a112c017870d0492405c89e41a787721e8c22a844b0ff21c341be81d3015a069c17c82c486fb040408681fd072e0d040ec81552d89096e1a183ed020204340fc81cd0cde20941f581fb1fde1d4c1dc87a3105a0eb433983252a82197432083e70062009401783e90b0a10dc07a806f05f635cc117824916de07f4157877d129e2544443900704b60f141ce89da83fb1c44a1041fb8202073408681f90cde20b40fe81fb07920df471643c983fa040408681f9039a19bc41681ff06fb0e441c9809d03b25b120ffc101021a07e4337882d0b32209433985d91c6a0df446f905103fe513c144965d2ce638da1bec3e918961244aae84632e063cd20ffcfaf1c1507ee0fe8101039a04340fc866f105a166441286730bb20fac1f4961303f638b481687ed0fd6243424888df20a20fd40208e0a83fb04340808c9483f7040422a86d303f207343399613021a19bc41688250b320a941c981d9189a032c0fd92531a4e07e42ec83eb07d240b43f5890d0922237c82883f5008234720fdc1d902ca3bb42e241f9839a0e1c0fc8101021a115422983e707d600ac1f4849f09424eac41680810ed21e1c17984ef159107e61f5877507ce1362086c10d039a12840fd853f2f39043608081fb03fa114c1f3810d0aca1352086c455020207f41ee87750d9e07ec1be81cd0792208c1d984bf0272412421c8a2d003a00c421c822b03ae13341ea84f31aaa3f9c0fc8a371452020c1368507021a07fa279c3e7003a4d0426a44cd87d2555418190452f1910e61c0936087bb5dbc0fe43c9912e07f21d8c3eb07d2162c275437d88a60df42b2977486cf550c50141fb83fa24ac08081fd103e07341f383e9093e10dc0418821075a0ec4bc7880d03f629a4531897913f229943c58ec109fe251c52d905f239228f41d589de83f704040fe881f039a20841d8880d03f65e3c1d68367163a2c944ce878b113e20e44ae87b70f721aa429c82cd16150d9e1f383e9093e10d4320843701060eb41f591f90e0e252447884d909aa1dd429c85b32f264c3c28f86a9079107ee08081fd103e07341f4882107620eb40f0834306ce0d94181904503f6073424f810108aa274c51b96dd013a1b3cb6241fb87ce13542ad81fb12d90ec61f383e9075a207c1f58b23134213fc576957f09d50e965768b2309fe26821bdc9990d52264a0fec3a503fa0dec1d281cd061a0eb624f853e874b201c0fe438582020c7e18f8b2286f720344c7433184721c3212ec25d15ae27542a08b0084bb150ca6589bc83fb0f9c1f481fd039a127c12e843485cf160c5bf8d2c84bb07f4080881f039a127c29f81e1074a0b9cb62833104ba02741c2425d893e14fc410881f04b90cc61d28e2684bb0abc18f825d0d5a288c2828974863f292c56b430faba64202173c453020204e42b383a503fa073424f81e1003a5b1404f85c505ce0dec17b83b106610b9e08081fd039a0e9424f81e113ee020cb6284530272159c00e803105ce08a49eb86090cba0eb418f8e2085cf07f4080881f039a127c0f084530272159c1d289f70106190418782e72f0a2b5c2668e20861f00740e6849f03c23ae4b6242e783fa040440f813906860b9c18781690eb625245348a6714b223c42f843a583fa040440f81cd093e14fc41081e108aa114c00e802f0d9e1b4c300865d075a0e9421c8567070a0f7418f95a92ef10c7e0fe81e10202073424f85c510421154225870907b60c7c63982f30162) (ReplayFast.packedGroup 6 0x3d43bf83eb07d239e43f684eb03fa2b22017c02f003a07e408080f50efe1dec22a802502a61b3c1f383eb08960fa42cc8805010a12fc26985bd0b6617040e680fd0cce1c2448681690922237c46e88e120a23e3c47483f30a1200040518dd109c637720b4c3e902d10216042810101ea20140be81f9004a054c0bc8999130226844d18993130a199c3c5875f098608444ca41798202043407a88050b3200bc00e81f90c82115401281530d9e112c1f4817915ae2b445468ad90f160e7c0e68f650cce03f43848acf0dc25a3c6f196851eb505e627c817882fb00bc1f489db02fa160450181fd140207341d684f912e505f60808a11004a28243ae802f13b604344fe8153141a07e407a877f07da0f9c1f581cd1052199c7f783b1141627ec50185c70f1e0d2c1b9895b115a129c109402f83f203d43bf83e707d600bc0ff817d0427136450041ff805e04340fe8a8c82fb0c140ff80e307da040408681f901ea1dfc1f5815302fa20a47f781cd0cce007473c8789045e09241a582132e821d7456f4213873a00945798213160509261ce81011632084c580422f873a038c53a8a7b042706dc1b441ff83f2040408680f507d60fa40ff84eb07da1dfc0a9817d10523fbc0128ae515222bb45018ae114e60e7418287bc83ff0434080815302fa20a40fc80f50efe1fb473c417d805e07e408680f50efe19041f383eb07d220140e68667075a127c2b8806f1cf207fc3c483ab02fa13ac2b585b30fce134c4b28a01151a2b3c44283052eb105f608680f5100a07e410981cd0cce0eb424f857100de07fc1d586411522280c571817d1311084e12c810101ea2014229844b02de137c2cb8599003a07e422a802502a61b3c1f481cd0ae203f433383ad00de1c240ff85731eaa3dbc7b08ddd2f5e4a9caae41ff83f219040868aa714262c6c4d1839d02fb08cc0d992d2805f07fc0178179820203d44028599003a115401281530d9e0fac1f484c702f213ac2db85b301fa3d447af8ddb2d6655720bcc4cb0986131c00e80f503f200940808aed15c22bbc3c581cd0f6a199c4ad874115c500be0ff84bf02de00740fc8101021a03d43bf8455004a054c367845307da0fac01783e9039a20a42b086671fde04dc2638e9f1cf21fb42758f691522280c571817902e605f41b441ff898e129c25f816f03f203d43bf802502a607fc40281cd0cce0eb473c878909f2132c4cc8973132a268c4c982118dc224520ffc4df003a040422a802502a61b3c229844b07d215842c78f5109c63da2018c4f515f1007600e81fd07d20fac9ab8031010a00945668ae109ea2bca0fec1f901ea1dfcbb74085875a0732018c0310202054c00e97a5039a15c40808453039a0eb42b080f7004a054c58f83e7020e4dbc05d80c104ba043c80489eb19a500c600e8081039900760128153020228b41f583e903f2043407a808509de0be422a84530efe39e427587ed0f52112c41485b7039a199c384948d07ce03c482d84d30b761b3c018801d2d8a0274bb8822903fa2a641cd8b0e83fb04040a985ef1fbe5e92042c21301ea07e4012821103fa0214119822f0d5207fc581422f81ea07e40a981ff162907f60a98025021a2a743548a98810b084410981f901ea1dfc0a9802507da0fac042839f073207f43548b131fde29e2109c153004a040416e408582a60094108837b03f203d43bf864102a6009422a83e707d6112c1f48e790f1202145838ae109fa13e40e68af3159a0fc4333849f100a134c45e8b030e122c4c2d988e12d1e2434248408581ea07e43208153020217bc3548fff15ca06fc0dc84f915f20214bbb97a484230094080810d03f203d43bf8641154a28444d08b0f15da084410985ef09fa13e47ff8b0115ae06e4bbb89d484270fb41f5839f073227bc59342118202284407a81f904662c640ffc667039907f61f683eb073e0e645908fef14f903d60a98025020204340e6882d104a0eb4aa0930f02a604040868825004a07344169541075a07f407a837b0d522b9427f8b1c81eb054c0fc80250cfe18840e68101021a20b44129541075a16640ff821101ea557446f905118360fca07ac1cd02a60404086882d104a55041d680f508aa009436780fd1baa306c89692f4842307e40ff8153004a19fc3108101021a20b42cc80f508aa1b3c0008e5108c25574927840c83ff054c0808455004a1b3c1f48f0e83fb054c080810d104a07344169541075a0e92042c153004a040404241f9804a054c1f38031003a0fac1c380f5280a08a4ab3802b82a60e1c015845508a60f9c0e693ab0102030c24f802502021b3c0fc95171c4d07e608084530ac2009408683591325054e0fc81530cea07320fcc27b070d054e1f383e9039a128421a81cd09420b7c38a80250202043422983eb07d21cd40a981f903fa0eb427581ff2d8a17142b3809d06c20844987821315ae2a3456a82d11401084e5f284f915d107fe0e683ad03b217040ff8211930a267427b898883ff07fcb5789bc83ff040418f83e7039a0fa421b8025261e02f40ff8ad509fe2b120ffd4e10a8a1abc95f41fd82a60c320fdc03b2c7107e60a9830d0ad6054c32088090b66388426380250202043456b8a8d159a2b5456c875d06121df44af940e834f23744a2415387ce13540e683e9094214fc25f8101021a1cd407e872f05be)) (q (ReplayFast.packedGroup 6 0x47849cf475388c21c861f08515244a54f21dccdf90e4216ac23083e10ea61d6c3af8261274e237c46e8cc9198a222c1f08cdd23ae45cc67b8513090a0ee23b1c5310c3e58ac34e845c8ebf37e42308cc9260a1d7c67e47618f66414a3afc88b08c20f840f3828f0d1e525c971923925fa0acc1938cc119ba51f467b475b9bf233643a9d6e71c110dc602e8c4b0e32237495a8f8f06e2483a3a0c019245519e609c84bf0cf11b76a1e804128291ad624185430cf51ac676a883c8d5f1abc35a86dd0d6242643a98d228d6337e435887411bf202c46e08673988256dc33947418d261184394918d124a23743a08759816236da3a0cc4122fa120c77f46b189161d0421e8f01112650d435887558c1a5baa3a0c0891bf216ac34984610e52249446f88f50e82012c30192792b7e45ec20282a50f56144c28a84bf2cfe492c0a58e308e8337e476b96e719dd1b7635786dd0e433b746fc96e719a51ad63578df90d6a1c8439387410ea746346b147419bf21abc35a87211ab11c9e68e96e719791c862308df90e22386c8c6892511ba3e3c79680b123ee370238fd18d1cc91c466fc8e090dd35b9c66546b59abe1ad436ecefd231a3c7a35acf1f1dfa180c35a82a52e411ad62d68edd1e4633d470c8691051600e485c883f107a210444588c511c2562c88846b18b020332357ce2108c2529470446858162363233dc4831f46117233cc7ab249519deadb8e7c8ceb08d470c46739e4a19c62b98e868c7f052c09f8cde8c3b1f7436746158e2a1782304c03d08c2079c1469247012517c62d089b08bc3120c2308093136221142cc966e8b8f169cb56420ba08e0ffa00ec01d0415086e00e821a8b170074b8e423f803a08fa079c01d01e5039600e80e48b0b0074b7a4237803a08da2c0c01d1f4d105600e84148ae700748cf4571803a57422aec01d2b49156600e91be8aab00748ba438f803a0e3a2a1c01d25a1150600e92ac8a7f00748e2451f803a46c2284c01d1f3d13de00e8f7c88bb007422e4205803a0812019c01d006513ce25f840489df1fbc2e244db803a1b5496882ae89a7438c42944cd8fba130a265c96f2bbd130e23084c30512591482189d725ee1c5425f85992af5130e35e88df128a557438a85992811129e38a84a687e3131c1f844b9851643ea256c2a70da1129e2cc81b286b300743948fa72e360d6222ac71d1f0d114e7dc88c5222230ac97a444b88ce1c6c15c892e88731c741d844358b4e153a20bc15701ae4672206c4d10c0e4d921f6d0470ac50fae8fb926318950fa62308faf0bde01048fd8715283d0f9eb15840487c73d5c46e43d58d260f521eec4c725b90f56395964c879300747d383870a4e14a48f2922087730664a3d43b1a7be42221d6c6e70d710e9628a859d0a950e7e26385a725d10e6e446951e873349bc39a9148872b12ec9d84389803a435c243808b08020ffc2ff85551a665cb21c3c01d0d263e9c394971b22910e1602b8525116e16cc1c2911a86cf060c1b3438582de137c051903d25c10dee1469186846b0a2c16740e3807211841f088df11ba3e3c4628ed51f26483c8a892e127720aec37482bd01c60944452899106f5060e01c805708c20f8446f88dd11c23e3c46288411f26483c8a892e100ea08d41d380e304a20bb4453886d1232189c2e488a525fa146c0c1437d9daa56ca1bdc2ed0a3658ea1bcc03727b50da601b836886e710f4afe4371a53e08d49dc96390616346a1b4d26927b50d9e23092f286c31184a0f92dd128a51c494f93b90b8e1d8c47082331082220c185917686bf14949464359854e4a5218fd5b125c10c46a0f92dd0ec6454a186c1e7051e1a3c90b949686131c548fd4305a6ca12fc90a86d50272560a175d43921b2466216fd2571fe90b760a690bc85a301442338039277658e424992b5049a094446f88dd12fe222c7c780a301ba0e9c42e81e7051e1a3c97186b50d661e3c3ae85e111fe0f8c00984ad23fd0b3e15c96d321f50ade3df914a856b014423388dd11c23e3c42080a501464c2c87082b7056a037481342cd8546459493c843c855f089c11281ef0ef21d4213dcf73105509763bc9754836f0ae498d41b38fa25024144903f25ee115cb7441afa21243720d6c1ad036e06cc0d78b3084b7023429a91fc84b312dc25c918f17f509263ba90a4848f108c120d5d70c564f32117ceff01fa36fa109ce21098e386a001c05d08da445c0018f90842300741208247006507fe1f08515125907f60fe813b20cd07f65498de483f35cd441641cd839a1c5c3458f891db65c34a2841cd9dc23c6401e871b247905f6212935882f311d421084192c0e105a0b4c71d15d5054e79282531dbd0436250873c82030f5c41640f585263862042c2991c3100c60a3829d012900beaa98f928057554c834402582ee1b7200ed54b003a009404181cc804b0b3c00e8153004a040408683e9039a20b44cb80830cf630cc015401d82a60094080810d07da0fac1f481f901ea1dfc0be802f10523fbc042935703fa136c182801d15ca2bb4570978714e50076080810d03f203d43bf8153003a05f401781cd010a020473c878907d20fac9ab81fd0ae2136c24583ed10523fbc32080310e4e24c449d88f1200e05a427a84c709961ed4580416995ae5df4538403180622b42042c10d0202054c017882903f2) (q (ReplayFast.packedGroup 6 0x454403b862104961cd434046e989160fce1f991648ceb4a0466b461d816237e49408cca87d317dc303972486b31a4c39483590b010e1e045857101f90d661ac93250c3902a668f802f815237e401783e90f3a0e1c1e486e90cea3104b738cd518823c949fe88dd1f1e483c0b795ef1882012c34f840d08624e5ca1a85f7099e3a143a893e10ee65212374cc411c210f263dd8df90dd21e746fc86850b5a118424888dd118a33245658e10870f1e741f48df9079219d46208e5f1bf231041c38e5c8ceb310471e43c98f3a0fa46fc86750e221c7c1e48f6d1bc248743c4c0b11a1d0f266cc848b01620f2238fcdf907d21e7433a87112dce0e1c6cd80b119b20e1e2458387231a0332388c7111b9a3d0c90e87888e231c4490e871e8e23372c1c38f448ceb384c38885ad0f861f6433a918d0f2d1f66271804b01fe2b2c46588ed0a1612fc20286031c291f0e77883871b651c463888eea8f3b37e43ce84830a4a4ff446e85b312b11e766fc83e91c12122c3ce87c3019a370421895fc8f8737e470496e70162332a3ced6e70e3d1e3e0588cee87e702c421e43e99bf20fcc1f4875f80ba599c711411f90ca222c08f43e987e61d7c1f48e088ebf02242b88e2687e737e41f9875f1c26545c361475f9bf2528424587d91b190fce6fc878f0f3a0fcc940875e87e7010424587d90f86055c2958d971fda237c82883f3097e159c3e88d9a8f87010424587d91b2e3fb4a3788dd0bb2235c3e186930e5245223ecc38701f91f0ea3f8da68f6b1a4c8a4479d811215c424580fd1b351e3e709878f070e36323c7c3ef09161e3a269c13d09a51e260588d028ebf1f0c66b4711870e36ba33acced070e330a017c0a90cea00bc1f587bb0e210216144934101091c7e3ac8ccc805f37e438f875f1c2e5b9c66d802f0dba1a7c0218f2d1d164e5c21893fd02ae4f84a1a88dd099e3e3c869920f02de04cc3b9c33505511b7636e93fc805f02849fe88dd1f1e00ba3afcdf91c2e5b9c9ba8cda8e3f1c7c1f5875e86e34c5401d83708ebf122c34f80fd0eb74c546c6471fa942385a33ace2708a702a4229875b0e3e1d7c02e87730096582c33a8e13231a33aa3b9c05d1dae33bc021960b0ce91c7e3af8e430e3e336a3afc06f0ef91d6e05484531c1201046fc805d2cce4ff446f905107e612fc9298e228e4f122c06646dda4c657ba229c4530dba1e246e180b119b11b762298e1488bf1184020941e88a73824229845f0f121b7467c87d10e6a33341dc95be88bf114c15287d11bf2010494086c326a2176446f905107e612fc9298ccb08be452439a8e2488bf55340ab80b11b2e362422f8d9088a737e422980b10dba1b0c2ec95791b811b0e020941526a1114e6fc848b0d861d6c666804b2c164f8406684530e4e3434680845f19c9114e044925308a6121426791b524411d6e020935111be41441fa8cd70bb255e2361cdf90d861f4494080390b5a42e4880884111c2126438a86d71dfe180c79247278c0655e2361c107011237e424585b324a61b0c26884cf019a121435786950aa91b0e24584370b5a03fc5bc43b98d860ee236ec0b11b6e46346e046b78f76332a229c4530d5f022429ec525090a1172229c603077349bc9b240a98d5e02a41dc80a12b8d0ee635780a91ac61abc0548d110a7a1adc2188df908a616ac1dc86af015211841f0848b124a237c46e888b0dba1c9c6b38d4f1fce0aac0f3868f292e314414282b30b8a0c9ca3e47279a9e3f9c8eb91bb1ac20accb2346dd88c2249446f83e11a6e146c8ff46b788a60ee435780a91bf21adc68986dd1a2d1ade24586af01525e8229ecdf90d5e02a439344538d5e02a46af43b98d5e3594054c4611bf20ee42298e270eb61f9c3da80a90a7a079c147868f0ea61adc0aa8f250fb24d3a35bc461051e38642d587b30296249492588df097e55a4879453d9bf256dc74340a99bf20ee42298e270eb61f9c3da875f1bf24e5c21894350b56477c0f3828f0d1e1dcc3a98e1902aa1f94711872f0d1e176402e85ab08c20f84298879d0fde05bc90780a910a6215c159897f23fe21cc38586b70a7a071487687ab078220923f2c68f0ea61f94794475fab6e477c147868f1d161d4c742872f0ebd1ed6adb8e1308624e5c73a85d9286a01742d5868f0ea61dcc70581551dbe48547e582892ce61ed477147738d1e0a4c3b947e78f760ee23e1c0b11b811eee0588d8e8eb7389c6fc8453077211843dd8e092d561f0c3f38e1905321fe438a87190eb638f414c868f0ebe390a3fcc7b30b564f6446f88f512fe43d23f3c1552de2079c34787531dfe1f9684087d991be23744458f8f25c6483c193951a8f8737e43dd805d2b7639f23decb2d273d1eee3db80b11b6e1b762f786dc8f6f122c3db8ed68f73131cab847b781fa36323dac79d02de5c2a3cec5f70a12120c34d8249235d1e5e0588db48f1f36d407e8eea88a70ee46fc878f1cae39643cb8edd0f3a1c6472d868f051e1c5462084531e391e769cb85d9051e1a3c359892311ca4ff23cbce591c1e1e5c38a8719051e1a3c791879d08a6310479e44538fde114cadc479d80ba0fa4b338f1c8f2f526477e44d3abde05c4269478f877202c46ca4789adce37e21dcc3b90efb122c3bbc0a101991dce3d9804b286a100425f85d911f655c23afc7ef2102114c46e475baa7a) (ReplayFast.packedGroup 6 0x4e6496e88b92dfa3b542418e28904309ac30590910809206e66d90c319a9205e83f845c902b0df4710480782b637ea3dcc71d0e363cba03ac05708c2219c43488411192238c03a91510c96124a2a4c15b2b510df61be8de90f7656dc05e8df886fb0df43dc846107c2152470d8de91996146c9528e29100e363c3c98814900f152466592a51c5237a428d837d08c20f8440388159c4e22a4407d1ff11bd201e8c8813907c60f547114793862202cc6fc454986fa1ee42308e1b1bd2389428d860b1886169c97984bf11be23d42a4813927ae1e4a1bec08f080e0df44038df9033a1eec230892511c22104704880ba332332a404c0b71b1d201e1be87e78166363a1bec37d0fce37e21bec37d017a201a1f1c3e31fe9201e4038e0924b2332a403c05d254611847048de91996389c714803904a628ac7d58693267e1c5441e817b22fa120c711437d817a0df2401ce1b0ffb4634712437d83560df23fcc1ab0ff10df666584610ff20df424980e31c110df6230837c8ff3118497981831c111ee671087b91bf2118449287e711be23d42d587f9016257046c447f9811e101c3dc819d1bf21184492923711be23d497d8cc68fcf56dc6f447e584264b723ecc69f09161f0e07e8d8e8f733884a6a87af817a332a3cac4610f29069e01d805707c20f349a1920307ea3e3c35081a68f3b15c47924797811e101c0ce80b30ec7111c0d5846107c21e5c666876323ee0ae4348885325fa48e44458ed71dfe39f4888814f03160a2457f966c8ec71d8c7824797a9aa332a3c7c0571f5620fc43c8cb28f1316ac38e84368efb36b466292591b851dcea1c83cd00ba4a8ca1c85eb08be3c741848f2287e317941f847638db21d8c7fa83d51dfd1d8e0c18ed68ec32c147fa475d8a361ecc8364679890619e238fc52f08b918966758cc500ba0b3a2f9c057059d0fce7718f2306cf0d9c6e2426b84d64f8c02481f51bf22414713871f27c20a2466583ef08c20f84714871918964914921929f11be23743ae8e190c4a23142f987af25c2243c1f991fe8ea71214ac4471f999638a462588df111638646f4829306565a4c941426b89160b3413580cc859b18141519578833b02a40ce82cd1a3d1ba6054819d059a4262373c5ad0a210b367108df9059a1b9c712877d210240ec70d88dd1f1e483c0b788df11ea1a3c3a985ab00ba56ec37487b91c311ba61349059053e37a40aa8e2325aa59b419a86e88e231c1441246e981ae520c8b346e79bf2388416686e71c4a118449288df11ea16ac3059365097e439cab88e19289a37a2373c7bb059a19ce34f8e1b091627da269c29309a5187601d93ba87e712a446942cd87e6398c1f98df9059a19cc30e8f6b00ba599c1ea8f668cf314bc34d845c86231a4c8c88611228219e469c42cd859a366489b8d9a859b37e416685ab08c20c441f98e630d261604151919122825d142898139097e1c54b7743f3a26e389a188cdf9059a1b9c0588df908c2249446f88f50b561b640fa83f30d26160415191910a2604e42a587ab0da61c5466b88dd118a45441888e3e8dcf44dc1f9c48b27910b361668ddb226e3762166c0b107e6122c30e82cd1ed5187689b8e5887e7187405883f28c3b58847a043f3a26e0fcc6844437886e1b9cab844479b265354660419d833a38846fc8e29287a23747c791f71b1d0fce9408f3e833b02a41f08df9033a0fcc22385ab0c3a34c49d388dd23ae34aa30ec0a9033a0fcc30e8d630916570c6b2461d9bf2111c054819d07e634ac6ac8461287a2374462956d25bd111e054819d1a520fce6fc8e210b560fcc2238719274e237471185152b3e2242223cdf91c424df4a1e88dd118a2b2c71143f39c420fcc223861d0dd23caa30ed03b0c3a33ea223c3f31bf238841f0848b00de50f446e84470e2243448eb8f6c8e2350f446e88c50c3a2b2c72f461d8c16310c25f9191027229dc71144479bf250f446e88c500de122c22390d11ee1111e2238acb1edd111e3058c43097e464409c8a771cc10fce7108df907e6111c1f9878f016250f446e969919a9111e6fc83e1091650f446e861d088e475c9408f428c3b0f8407e91d71e89111e2308df9287a237c47a83e1054646443028139088e3e943d593891a721c543449260888f4a0471e43f3a6fa0fccad7943c862300ec23093b904660c421f9d2811e8d0676054819d1a3d09ae245826181fa386a0cec19d1bf209ac130826b016233e2130d49308c20f84245806f128a237c47a897f07e6395c2d592210bb210dc7328e3304c251346f944378f66111c3b0426b87e6182c62184610b5a124446f88f5097e1a7c242808b1c42439c30f962b0d3a1174289853104d637da1f9c69f2c42386a0cec48b0c3a067471f843707e61e2221bcdf90c3a067471f848b00de03fc21e91650e7a5ea49c9419d9bf218740ce84610f1e182c81d8c4319b212fc15191910272334c92587ab0e6a4e220cecdf90b5a121404584370c16310c25f819d1cb250f446f88f521ce1d8c6fa419d8c16310c25f85ad0546464438884990e2a1b4436b92950d2e1a543b8860b090a1d44258871f0332066c0ce8167045a53c238fcadb0ffe165a388c0ff0b5a237447088c5108223a48a880770a221884125877b0cff1cd433f44379bf203fc720806f091610dc3028e3b287a237447088c51082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c39787ef127e1c2c0ce8621081e165a175c69320f509ae88295d4815300bc20380a91ac6357cb0a8d61210223747c788c5241e4bd40b786211279067629690d3272d039e245802f01c702840644075a11a4aaa017c19d0f76039c071807502ae023c20382eb016600bc34f919108a638a46658f9d1c1100be17580b31bf2039c0718e271c52332c01792a504d5039e07380b105d706746c740e7833a038c03a852b05d6039c24583b913ee386a1dcc19d0fcd039e0ce80e300ea14ac07382eb8b02363a073c0e300ea055c90a804b033a14ac044848b080e1f9c06682eb01ce121c86b845d07721904910820d0066035c83f43b98112121c02583b88623121c188838887730dcc712437d82ae14ac0ac85650d8a2bfc8cd431186e610f2175c0e300ea14ac044848b02ae0334243845d0d3248540ce840707920aa43209221220e0fca0cec311033a038c03a815705d6464434f8089011e101c1be8df9106e114a1bec0e300ea0bac0ab852b13e90c460ce80e300ea055c17591910d3e0284047848b080e48541888289017a114c704844b1c510676175819d00ea02f46fc85731882388a188c52b02ae012cb05921501120ee4066845d06221222175ce2705d6038c03a81570a56101c1be85b307d90df61be80bd0ebe37e21f9d1d906650e162b287712ab2466a1bece27033a0baa188d6030b6a062c96a80ef2ca1067607180750142122c0668089080e0674b0185410b6a062c0778ada833b585471140e39c42038c188808f08c2101c1be80b107e637e40ce892511ba3e3c4628d8f2a7a4f2c1c240e381c6023c20383f3033a0df423084390be50fce05e83118622023c230840707e637e437485ab0922386c91b8cca87e7038c1be814f23220fcc1888e4129aa33621f9c3110ce60c441be80b307e6111a188c08f080e134c22480bd033a37e407187bb08c216ac24888dd118a4f2c71383111c51115606b81368893134c071844906fa115424580cd199611849528e270f2638a2269c08f080e038c26980bd033a22a446f88f51bf225fc3c4862489a7101c04784d30dd222a446f88f51bf225fc3c480e30c4b0df42f9d44d1c31134e071880708921c7423083b187623862224c08f080e06740598d8f0892038c03a808f080e067422ac14f107511260478407033a01d41f9c2eb0d1e1d848778e2281c7388407187bb1c120fcc23084491bf22494470884110151126704844907e6038c03a80b31b36330495284550ae638a222ad199108223847fa8dbe88930fcc0718461089237e42d5939d07e6038c34284491bf200bc67544498d3e02cc05e877c87e7038c04784070fce06721f5c7731df9060e2b98e5481c7060c0718df900ba01d4b338407011e067402e92a3070b38a471385731c450d9e70b8e150ae638420c1c08f080e038c0ce8e211bf201749518e290b56017438e96b509be5c040b7966700ea11849ce8e11090614c48d740e38306038c45488df12fe115405e838481c71ebc0c183eb1c4206ac704836701c6312a1b3c1ab01420d9a1f5c7af1c421b643fc42eb87d638a20c1c18305d60fcc9528e2887e70bac0c1805d017a4a8c67e42eb830601d40a781ab05d6112490a828901420fcc2f98e0888930bac36e8e2685d7060c03a814f0142112405e92150512189467e418380ea053c0c187af05d648541448e0900ba118401c8fab04a628ac0f3925085d701bc17541838ec6134c713804b0db201d40a781ab0ae6152435b8e571c263c940c18ff48ec7389c26986dd9c4201bc3cb44d380ea053c224804b017a33ec67c86930a92134a35bc69309a71ca402586032b7e10143b8975f09ad112605080bd19a61d8c66c4373a1ae4164305972508090dc60598d9e823b1a642eb40759bd20dc408e81ab00ea205401793e31c3204f426993e31c3201bc34f846109160f842038d8f01fa112470d85211c461adc32092a506e638a235bc04901122084712402f8356023c203802f08ab4964704426b84d638921c2cceb0d1e0a3c22a43718d6e1b7408e41a785a23b8a08ec8151bf202f403a84610fce01740d392a30e3a5c04b5a816f02f6137c40d811d1c51069e02e88151bf2057405e807507c2332c0d38e2906e21a2c6258e1b2406237c90a8e2312fe0a24aa289f2834f37e440a8089034e386cb2b8e23059b4244b2741a7902a02f4665807508c2069c08ec3851c4501d6713807500962054b058e190f1e241416680891c1216b408e8e230ae238a438d849911be222ca1340759c4e01d4166878f016220540448d8f00ba599c951885c90db36b49de8dc490d317aca3748379c36382402093bd0bd638a4a37883680eb389c40a878f059a0bac9f18e19027a022470d8ccb00760cac03a92a528ce217671488378ae2388a175ce1b19960bac70442cd859a1e3c0d58407011e02a440a8675920a389a166c48b106e20e43dd878f0356101c04780a9102a0b3433a8f00906f1b743c7c8151bf2057441b885d1076122c20380bd0c8248842ec815d242a0a243d7878f1c11217640a8df902ba20ec40a88370096217470c960b1c4d21766fc80b31b1e017440a8837009602247128e091c4e103430184052cae133c11a8e232ce238a242bc03b18d520ee8c88e2690734f246e148379bf21f9c40a8df90f5e386c01d84612cae388cb278525097e) (ReplayFast.packedGroup 6 0x12b438a97450512423404a44ad8d2601d40548461109e0a243959744886b1a4c03a91410c22011415084e12e8a1b5489087150f56251446e8f8f241e05bc25f80a909ae12cc25a8435027204c46f481431c4110d64a288df11ea10d4710441b80ea106c30891411c5202a403a802f08c21a4c27088090d26122c6fc84ad0b02032a256c52b0aa6403435b441b9c5201d48a084bf0c2202a423084ad1c32134c6fc80b71b7a106c0a685a70f562972269ce190d26450425f8611028e1adc3d584d31c4112b603a80a908c22024256441b8d2602a423086cf0daa1adc38a8289128a48ec46e8001118a106c6c8814d0282375c2b98da28d6f1b3c36a87150512213a256c6930c220a8436a87ab2282011489084bf1bf2134c6ca84d709661602073c0a10916039a1dcce1b077212b471380a9099a5eb48ee44ad8772122c41c8489891202a21dcc3b91c35114e148884e877312b47138e291c4201d40548c9b029a386415083d50772114c71144ad8d6e37e425680b71b2512b605b80a908c200fc25646b79c3602a4a988e208d0b1f74b9d46738116013418844e185421382338c6930e561c222f0c5e11c31189639587b48c2b435c0268405299e49aa184c72b0611182604583108be717942638bf28bc71674a8a45e18a361bd22edc4cf2281117e2929608889700649a644498d2e1c7a1b1c22b15ba0d8a205c2110dbd0f3625b84ea86f758ac31b43098fa21ed42e0830880eb01d405443098c1a17ec1fc938e8597120c2cb84570e2507ae1448094839b11841f0871d11520a5434788df11ba48ec452897f0232231400082cb0d66102c3c685e30bb607aa03ac0751c11039e0d580ca80eb01d41bd8075039a039c6c78ccb007a118494e83c881cf039c03a8cf5061207346de4309807a00bc05b8df91d8a112a14bc7d10b8251e493886d281cf039c14b8075007a0c241e68df92bc20a2422543cd8c820f3438a87d10f6a170430685fb1e9215841f5c4cf23ca1fac411882907b21e1a184c075079a1c6c71440e780ea576479080e71b86073602e860881cf00f401780e71bf23f9c22540e780ea57640e68f2f007a00bc3a18fe701ce3c9a0e6c075005e122c7f381cc852f01d41e6871b061200f420383eb089250e446190711212386426682968893178477e88df22ba57821f5cf2309123c121e6c46108910c2603a95d909163c0c41c93bd287217ac1e68f2f08be0c24793429787d60a5a2f0cefd1e0a4cec3e897191dfd0d9e1b38de689a705249254453879a103e2ec8fe087731cac9bc429780ea0a34230803d012626c442488bd287233bc77e8db70b560f22105cf8d1fed01d60548e0900ea103c105803f08c212241dc803f08c24b7c5868cf4841701d4207845323ba0a5c70c803f08c24b7c266820a88a7103c03a84d31bf254c42448f1f1bf211842d689d70d860a2414b85d908a5134e2078075007e118424480b70959130e01f94d2895b4b7c6de44898fa2130a207c07510660fbc017848b10723f9c8ee43f38d2612b21dcd2df041700bc7624075805e347c03a8e291c12103c10583b91c4a563401e83f30c06332c5868289052e114eb908e18889300f4229440f9c12082cabb803d07721ff41f9c02f08c23c842d38fe71361082e704820b1bf20a3401e844a8417103cac683b908c2082c22483f319f1112601e844908a70a3491d44498c061c541cc9550881f0ee42078e09007a11246fc828d089711844814449807a112414d82971c32112c79294411e55112e0af918d1e4e16d4b984449812621344238923089202dcb028dc0889346349cb85d92a0a02dcb028dc2881f382401e828d01cd0ee60178d591dae0ee41f98cee877301d4782802f1ab23b5cac683b887db1de426b4075805e11840548075081e3b5c780803d08923bf41ac8f032c360fb422544499dae111e01e8448881f121c0458e09007a103c2298489088e3cac349857122de3c94294852701ce4794144829709c23862223c03d08c20a6c07389b1088e3c92244c04708620fa2229c08b005e112c10583590ae235b2105c02f041633ea225c03d08c20a6c58680e7136233dc223c5ad0e8637e2207ce09007a118420784471e3e11262d393f6888f00f405b918d1bf216b44d884910536237c79088472509103e712803d08c20fcc67a85a713620a2414d927919f50fce1468b0c84173f9c5864075815201d423084071b6e36b46e0803d07e62c3407389b1198a36fc2d380470862082c6de43f385120a6c93c8dc287d3121c04583ff07d210021f6c9b10b5a0f2605b8df881cf11842f840a9805e347a03ace2500ea00bc07383c907da0fcc76b8f032c2a00f434987291dfe02a42f043f380ea039c1e483ed2c36585476b8eff007a1854aed43ed8862011c1ff84cf272e181cb0a83ed1bf20694b388e2287db133c2038e230a4a120c2da90d30fea39ec39f858c8793039c03a802f1ab210c402383ff099e4e5c303918d005e58546b096711fd20aac50f419d805e5732054c28927ea520203ac0751e3e01d405480e71dfa0174230918d1e423b7495588451f1e2314052920f056605bcb0a819d1e3901d6054846100ea384c01e96151e4a169c84089b111be0a6c4238f2b2bbe19c203ac0a901ce118403a8ed7007a169c4d8829b0773200c7814075a31a389c03a8e08833b)) (q (ReplayFast.packedGroup 6 0x1d8e02088688eab11fc3498a4923a21d548b74761a55e44aa39fc27923a11c7e2d5813f03691c4e08980ca8deb0104999912a8d6f0a346ad44db80860db2264c13d1eae5962203d1cd2db5044e05e811286131cac34990d508fe0f5436787bf0243101c29b84b729b9044e70f85c702424b34031830909921f740af94410fe6189439585c107ae4c74414882d0c36309c3f893210226078a264c4db0241063e0c79132888f1da43c341219b1e048437a85c7088e4b349948f1f007e3b7489588bd11c21adc99d8f1c888f1bd41848efd088e0a3476b4447888e3b5a090c6f50b8e4b34184873f0242132438f4121a59a1c4c01f93291d2e4cbc42488bd0ec23cdc74e94df1ece0bac15981208ec300fc8958edc8e275204389473f8b8e1bd438f873f259a13266de84c90dbe384a264c4c9051a3632264cd8d099236423afc14d28a91cfe87793291d2e119c4eb85a11e391c7e37a8309290236dc389cefd211a024c04a803d029a3b922c4c589083d1bd61848d591a9e3454b558d5e8dd30a9c36b46df851a518a2e3c02f1c39111e23385c68613111c023918d06110fae2d08ca08613189439583090b821f4430683eb07fd111e223842500c629248e8906f0c1a47a2361d6f304df3f54a47826f05e613b2265c59d0a2a426c9d64447888e00bc7224447805e3c2401784471db2356c2b9803d1b7239fc2659080888f1b740178ed9005e1b0c22346dd805e356a13ec69322de484c13e46c388c6119c6e745e391be23d42f144c9829a1b0a13ec52d04fa1012260c4c909811b1617287790c1a4d22361c5eb1d8d1ade39587d32e6519ee25b85368c4f14ac2c046098fd6208a2e4c7752ac21362261c177203d017602e84c28a9b1764312453b811e032a270c5810a5218942fe860f2e79136e15395e089a7050c857419383261fda266c6790cf5130ea7d914e895b00f47c844ababbe4a146f244a99ee6489a244c6930e561b4221ac5490199106e0a4966087ab511c1ea44078a6e175425d803287ab1d2c29b87490c350da6800831e86c302045c3431fac661c32187d72b26c90bd629982cb84f24d9413ed37f0d9d09e604691e708b9095e1298ee0822b04549b24233977a2ee43278bbe83cb17540cec033028312ec06c4117a2820456b7686ce81bf1fbc2db859281a758ac9b240a9807627a41fa407585ea4004814402f9c3e004e054830f06d2389c230830f0152004c13c8115204a124c38a8289033a01d48a0974524de01d40ce9141061e02a40098279204a0a243088461022a124c38a86d70ee2432c017814109ae12d4b908c868027389c03a819d063e182c32082cb061e02a400987151c4209f470c82911619004e054830f006e015c03a819d009a07d423083e121762534249929f2476092c46f88dd11c208cc1448227118a21040f292e100e6004c18580df0956095c440891301a6045c42f91730b92189a18fc31f06c10e9e3dc8f2a828306740a080750916561218fc2cb033a050403a848b080e0c7c1658075033a050424595852856013424584071cb20c446cd431f874e013472c86091b350b2e1f0846101520c3c01b82cb063d0d86203819d028201d424590d1061e399c9528e62863f02a41b0814d063e0c3c0ce80751c52389c70c92a50c220a84b908e24863f0f8423080a9061e00dc18f82cb85960a5434793db136214ec422431f861e118418f8279022a4bca1d3c19d061e0e9c054431f863e067418780a91c4e0e9e93c828916190d86165830e863f0c7c38a8360863f01d4054819d061e0e9c29c84611c4e450434984bf2e8a0a241509025230e212c80a8d991f620c7a1d3c6111c4d0d86054830f006e01d40ce804d08c242ec4a6923b0496050c1448de91c4e363c046861122821a4c2c084870a66136a18fc6930b02153435b427d8c221a1213cc0a900ae01d40fa8461108a212442388c51082237c9ca901d0926192c867411581524094865803700ae11841f088df11ba23847c788c510823e4c90792e1203a01cc11880dd074e0c2c13e8279114a20bc25481151061067670d819d061e118418f80a9006e211c9ed419d86c202840a0819c86c30c3c230831f061e02a401b807503ea0d841ea8847265e506418780a920a23f842ec8847265e0a2438a841b252a53d42cc94d92ab90c7e41f88c711be0c7c8bb43d58152106c266848b10710c3e0a08cca8597595405441cd85123fca0c1cf0101fa37020a0c30f0282389438e88a911ba3e3c46281831b1e3e4c90790e52d6a4bd4b0a82b302de38a426f86211c461fbc16541839c4a05041ea80a9030622a446f8847015207349ed80010f290f561ea830f861e2c2403a43d582820f5442388df115238921eac0a907730a5404a430f9c360c3c0a080a9052a4772187ce1b0fb2050671380750772450430883ef061e0504054846110061c6c951926f00025c4c8b643b9861e122470d430f883646341dc8141005e0f542c180b7061d0f5605483b902820f546fc90e51011106e7108e1b098602a21eac1491c410c3e72b830f1b310ee61dc814107aa1ff21dcc3b91c350f5605492a32552000492643b98152084c824414187720504713418382920f2208ec1ef0239050620d8e2900ea18443128435015238641ea814d02823a0cb0a818287ab12b4b0a83d51e3912b634980750152) (q (ReplayFast.packedGroup 6 0x44c0a180c885bf3a1c9a18dc084ff0a342f8414382860b7c2318301065a0a34129827e865b0a342c085270a520d6401c869324761c5419686cf0fba0fca196d1e51e010c06146846328ea129c4eb42df851a050c1ac808b0ae2054c13fc54d22be42da0a1ce090226050c67a8d1f04fe118c0a1803d0b423b144d8427f8286044c16f8f1d0192094c68f8143007a171c23f81130d26022ca5e82b31d8a409485b81e7140e0dbc426884510920024029805510f63bf443e888d108217a42ee916f040209fcad085090a260c04741850309fa12bc19642df82863c740a185c708fe1fbc338862d1e3d050e0898143019107f638a94548287050c2ce84630792347a0a1cd1f0b8e044c16f814319f2258436f8cee8287169c2e38d1f0226050c0fe94bc8287171c68f82df03fa044c80d90a3019e074c0e5818704e2054c7508143176d0b7e68f85c702260b7c2d38cf7297a0acc1b7c28d007a024c426888d2222110c4d842df8b4e094c68f86410b8e11fc0898271019e0b7c0fec2b3007a07f216fc069297a44fc8ac93af176e050c74241fd83ce0a3481289b1109a110c88e418188ce3e3c46b9709263505ee0bd859d24c905fe1ef803900a216747fa926511be23840bf818120a221049cc83f526161314128824d03ee49520dac2df1f55044e70f8113016206d4089802f01163b646a781fd1cea0dbc76b83870ae23b7c05b8ea302764be47f643879dae00fc73a839f1db90dbe243808b099107f62438693016e189c39f8ea31dba1df476b41b5822602c4089848d070e12ac1b78677259a022c01e81fd0bd63a1c09d935b0b5a211c0da88df1e3e3fb43ce41fd83562dfca3781fd027615c4742467789560dbc0898387091a00f4243808b0d8615c435b867705d51b0e2648eff1cfa53a499d439f8a36050c1cf44c98d2645bcb9b875489570e1c966848d0226022c26484ab0dba15c46af8041035616ac3619439117e3ec497d8d368dbb12ac2648387259a34b4a1c88bd11c2527a361cd41036912ae1c38113011612ac35b8d588957044c1c392cd090e022c34984ab1ab11ade023878c8993044c05b8d4489572924212916f02fa5bcc259826e870f1234089802f099212ac36e86b7070e37e40208f0903fa1c7a255c11309921234045802f1a4a00f435b85711bf23be478481fd008e484c2d584ab080a41c45c446b7805e13246fc8d25007a3c2ca5485a50d6e26c2264c0b70225123608980b70c4e0dbc264848d033241741598d1f0e263b14997884d111a558a246c4c900820dbc08986270d8612349668d632d4e3c7a38fc5ab03691236020912b118622f483888e1091a4a14a4f46c38226189c36184c88e2716ac02096a48d8700bc0208f0929524b7a264c6930a12132233bc2b31dfa35640a4803d051a024494e884d0886531a264c36f0226121c34984c90e7e189c77f8efd0ee23562264c02f0c4e3c246ad94a92b1d0f2614696ac86df0f24089c4c91db613242e392cd1e2e1b0c2e384c902261fcc33b87131d02010cb0580890ae238b41b78f148deb05c40bb8df086df536ca4e88668227044c2648e4a82271bd402186c30cee1324089871f06de1dcc73b94c11b610dbe09c95a906dd1dce36180410b8e1a4c37a808921aa144c90c86768ec705c4b20809d18011c7e2648edb0cee132437a84db1c5a052c2e3869301124354289921b0d851bd636184c90b8e4b3437a8eef1af61dcc7ae46f58d8619dc26485c7259a1bd475e8d7c8deb1b0c33b84c90dea1c7c84a8d528deb132437a471f8d8617ac5bf84c91a4d1bd60a48d268d8713242e387130d8638e2203c84b1f6221cc42288d7029205dc2388407226919de26481131bfd13262e392cd02261c4c044867709921c7c2b88da90dea370238fc4c90cee171c34987130112435428992cd022636a438f8e131bb201043b18da5027e0e7a3b1d2cd1c260104349808921aa144c26d8dc702960e7a38fc1130cee13246d487631b5a36f46cf80410e3d1d8e2b986f59b5a1d8c6df44c98b8e1c4c0448043259a1bd4b0585710f121e3c3f98e871e4a132470c478f8f12171c37a87f30e2602242b880432c1619dc34990d50a26119c70c878f1d0a3b7c0b8813d287222e47c7886326011e3e7f688df11ba4144a1c8e75027a3d5a3c4c1130b8e1bd438980890ae219dc3c492cd1d651e2675196b11d611bd633b85c7259a1bd43b0ce1300824b1472b46f58ec219dc3c484670f1e16b437a8edc8f1f56dc4f689dd1ce91e263b086770b8e1a4c389808921aa144c26d85731c321e2478e87631db91e264f6814b240d1d8623386770b8e4b3408987611c26529476647618cee171c34987130112435428981130ec237947578ea300825b241cf47618cee044c2b98eaf1d461d8475846778b8e1c4c33b86c31b2519de2e386930e26022486a81130cee5cdc754869301124354b9b85710086582c3f98eff1c32132473e46778226171c38987890d861e3c33b8efc8f1f1c4c08985c70d861e24349808921aa11fc2b98ca70f1e23747c788d71dfe119c2898177263615e415987e10e56489a3c7d0811df91b0e04480430f1a1b0a3c4c08900861e24754878d884a307a3c4cea90d871a4c04490d5259a018c524842509661b0c837477d807e5a9a3b9c0412aae44aa3b0c0410ec11dc601e84632539) (ReplayFast.packedGroup 6 0x139c1e8834f07910c2613283310ea2139c7c1427587c611fc349801d00da57ac064938b15ba01a483b84c511760c24ba2827506260c641a78321087e0f265ea8beb178e2fa4bae8bec8613022c1e48204803b1cac03683e30956151423f83090eda3fec81082f105de007405b82eb150e0b140f187ff244d007603684ab228e018c022808707c6151445d83090eda08cc7fd82ef05e640843e595eb0f7e1d447eb84d50196022c00e929522ce2ff425e8243035a13940d181e4803b1a4c00e84bb21a90c2603684ab08fe1a4c1f187cb2bd61efc3a880450a8a3f5c45d9147044a08a4144802903da435426684b706121fec40988110f0e1c3c17782c5016e02b461b8bb317ae3a347264309917613541198309170e40242cc85c5012a02dc4238e4f1c7e237c9a2810e8a8b57ac264c47f098b1a4c3e587bf22ae026ca9644ab81920f8c045847f0a861a4c86a806d2bd612ac257c7cb087e3eb48a044ab811611fc2a1869321aa01b403495eb20de12dc8a544a9abba00ca253c8bb04660e7a246c47f026204d4365903309510cc623f8331290d0fce7b9941b06710e2e7168e3108c6124446f8847012a0e2c6b442438d261714b6f87ef015a090a1f1c72b25310f260a08580877f10fc7168e310b422f9a1a5c63d17a22f641a58bd287772b1c57d850513150ebe29791ce8587065c161439f9e3e358ca318f008417018c23f831f0822082a1adc35b11d6320a1adc39f06b60d4463e439f98ce0d2c6364387ae8e0b14387434598d231ec1a28c8486a720b43f5914a861308cc1848d7d20923cea184c30920923d0c53b8f3e8613360c53b8d8085cb0b9470c427595ba0c2413a4331877e0eec38743099f060cc2180c353179e2f045e142f59c62364471783e31bd50bae3f785bb105508ce11982eb0caa2fda175cbff0ca22fe2172cbdd17920d1c5f0427d8d2600a4266424388fe1c24208859683cb2ca45d585051761050e0a18c4518ca31c41a68c8082f72dfc79e4143878259ac6224121a88a4694837406d80da387a089c851014901b60178e1d02860224036847f231e149c089855d0c49044e70481131996050cafd81211c4a050c044869300da505c2b8817b04a600e470c81e5048505ee0a18089231e01b4293852902f5090e6db94c308ce4cfa0f2c2530bd60a2c9114121828602248c7806d0a4e14a4090817ba3ca1892090c14301121a4c0369417007215c431295e10bb20a2471282532446386473e8eff247e21dc43180b329b63aa208ac7a7067501b670481432bf601b2088c5e31fe903a6028966680db00bc70e806d0601026e7b9941b067501b6395809b00da050c23f86930112463c296867905d61fbc38497470c660b143a883af0f9620943b486ce80db1cac0a18111013603a402586930112463c23f81150c1a58fc090806d063e104cb759434824311fc09087a10a865d1c38782c505de0ebc3c3882481d31cac04d8111028602248c7847f0d2605ec0f2847f0d26026c08881430112463c089827107aa1b3c2a18fd70a6e1f2c25b82e529ba0c7c121812100d6104c1e880e91c4a30646098c0f182217a4ad54243802a080e21f906e83cb026c08980cc82f7428c316830904860c7a074d52704a63a1c0a9817b1b81026e0a1808908fe026c02580e90e5609f2074c1430136012c03481110112463c09080e92dfe1b2490a80b302cd03a60a18089231e0444034804b024211fc2a187a10e8a0c2434997470d9e17540f282f301d203cc059935907f21714ad1412188fe048204dc72b028602248c7811100d20c2417a8089231e01a418483d50406026c94a430988fe18b4ba1841f0f42161a17ac1430112463c23f81130d261fbc3388633099a1f2c3678769104615ecb71420380d2022418441118e5604420bfd215029e0332088c14305ea1a4c044918f0a6614d429881110226080c1c385d9205a09c41cf83c90ede1dd4369828902fe12ac77e843f1842151460a43c9873e050c044918f070e455c2e58089231e14c423f86930a660c7c1d2c2f909da53721cfc1430112463c29a86930a660e1c81685d905ea080c29880b3073e1dbc3698289079238ec70c814b1d510e7e0a181130112463c29a8533070e40b417a93a922ad0e1e0a182f504061a4c044918f0d9e123434981430d9e04e404483f3231d0bd623f869301120bd48c7420388fe1a4c0a18089231e14cc29a85310222044c10186d128f21764816876f0f56455c2e5870d05664ea41d2839f02fe44a46de4203828602248c785310222044c1448203094e17641c3817f1c3512ae1298f0082ff488c129922302fe549a253c20302861a4c044918f0d9e12360f887cb22ad05fe6e0817f1e4907c623f86330bae07c418f4203828602248c78693013a080c36683f38f9611fc8ab89410c66175c83b870d005a02b40974203828602248c780b305121a4c29886cf0bb20e1c1e48efd0a6202cc2ec83c900723bfc7fa88df10f238fc129820303690f2601c922304a6054ca378eb2874b1a4c13c853322ae40b42e5870d05660f242338051014a214c42a88f510823eac7a183a51e7d0f266e48dcb28a60e921cfc03907ea22fc7d887ab074a39746358d96870f18042fa836fa2ae463a1acc06922b2033a0a1c1431c3d0cb673a93431b59050e70481430603044c66541439a3e)))) (q (q (ReplayFast.packedGroup 6 0xb9601f945c85b7115c294852727621b3a13ed6c10066400c3d44115822a0ce4046845c84cf538c1f94265a9260e9a12fc28d1c1109662938416848711ac8b842238a4a2ed2110c04d1945085e23286f084171a7c7f3420588ae3072011c423004500beafa93c2803b00bc00e8e1c840708e438541e19c6229dc716419f8632067a0eec3ed0895063e34980890999026e41287470f0d01feb6084bc80db12ec3a8401d80da007403f872908fe1a4c31690292e86181485195eb0ffe1fec40086fb06a6099c11684e72ea501fe00e87290d2601b430286ce803b00743e8801d013615c4045808901960074036809b0ae200a4013807f228e1fccaf586932882472c19c83af0a4a16d42b089f3239601140ea81cb031e430ca5181dd049208a204dc01d0fa20074036809b09c2578415180ca8137026c036801d2bd618943078f49030b075ca9c409b803a1f440c280890116032c00e807f0e5601b431295e1043a1764349847f01361fcc0c283f308b2451c2e089f50ac204e425f8e1914a20d6c04497b503be44c42d08d6083bf168477f41dda81a15820c2c06d003a1a4c86a85290a4e4ec4312409b830a01b203fc01d00fe026c2b841419c020e1a03fc07f003a050403682f703c20a8c0ef8749040501fe036814103c20a8c00e95eb00fe2b740ee85271e92080e27690d7087e4d6406441dd80da0a8c0ee407f80da05040f0801d0d260a8c23f81df0fae435c367843f0406469403f80c92d461372101c74905e60b6c27691b30831077e03682a3003a57ac0ef41e180da007434995eb08fe1b543e2809b8116026a0efcf4903bb1604064414180da183c00e95eb1e9205020e7c1cf1b963b0c0b88e94839f130c6d581731b41067603196f31f1a021a00ec06d003a061615095f882831a4c86a858101370224064408395ba13b2024cca71d250076395806d0d2600741518089231e464404d80b308fe0124041860f0da6150c9d884bb0d9612cc25b81d5274a2e1c3fd870f058a0bbc3c3409b80da020c307801d232257ac0e781668107007403682a309110076395808300da0074307952300da007404d80830d2611fc700955502820784307900f016e07440c288bb03ae0f640ce825f033e26dc13a419d8c22018c0228693010e07740ce93b503be082a0cec20d0d9a18240ce41dd89aa5ae20cec063008a00cc1ca918e830b183caf581ce8283020c349847f1c025554036801d0c1e403c04d8063008a18442ec95eb02da0c0c1ed80cb033a099418e8223010e5b3c0a0833904fa17140d1901b030a2004a868708830b05b4639830110461c145dd82e71e65050603680cb0c1e57ac18491570442090c30440838136018c0368045003a183caf580830eda0b8410b951905e6021cb6781cf02d622ec0a0817b93a226ec282896a828315640a0918e81071cac04d806d003a183c1028083184e02040ee96f310561fc47c6408380da007430795eb0406026c10280b700c601b400e861102f609640c280831fa213dc83782eb157d096626a808d1176084c4dd418580da4ed430884d508fe018c022860f2bd61a4c04381df04460c7c0148411030a1efc35a84c9067e22ec1a782f51c59061623f869328f2123425e83f3030905ee036801d0c1e18442ec95eb08fe1a4c14486cd039e43ac45d83f3069638b40bd838a840b11fc04d806300da011400e860f0d26032c045833105ca4f048378275184e01b4af582050f7e09649d842e580da032c045816d18e6007430795eb0d260c4c36684c91fae1ad41a785c51c5a3a34172431381360074041869301960cc4036816d18e6011430795eb040a1e1c179819d28f2088c12194f905ca050c13e8e8d1c590676022860f2bd608340e7819c84eb018c022808720de082407994a282f716842d3817b1de5081641684ef104906760458069033a160204dc72b003a01b4af5860f0136080e0e7816a83bf0064a4541858d824ec204dc20300da007430880cf0192022c034809b030a077c2ac418580da007410180cf0192026c45d869308fe0fcc034808b2bd60614102858b0a864ec425784b708310816036861128f20c040f08937077d0616036801d0406033c064809b0d2611fc1f98c748137022c23f86930c1e57ac8ab818728ee162c0c281311ee6026c00c802d040a1db48078824840b088c19083191049080e03695eb003a183c30881cf043e0834064808b00d200cc0efd5dd0405073e046836e8137026c3d183372e8e0bea090c34518fe31bc1a88c8c80ff5bcc090401d803a01b4af5847f0d261cac13a81df0f961efc54f81cf008a018c03f808104524f048378751005209620e7c1df0f7e1f2c23f86930e5601b4af580cf019207740e7808b00d2406c3a88c271056435438284b7083d077e23f872b0626018c04093c12de641bc07581df04090c4e23f80cf019207740e78069203620a441687050646107a184c72b0a8a01b213ad55503b625040654205905220b43f8908283bf03ac39581dd03be54ec38896de803b00740b5816d03960f8c036872b0f961efcaf5847f0d26455c3a8809b08a90076395801d07c601b4af5847f0d261f2c3df827500c60994041825f1ff64f0483784c91176577418480cb040a1fec40988110e1e40cc0f142058d2611fc3df806d0136018c837825f0f9657ac4db82050ea2) (ReplayFast.packedGroup 6 0x2cc3d7859d0a2a118c0d583450846566444994350bb212fc1f181110f6638640ad83d7242a0b2434782892ce6371477192f303ce00e446e885f1f2e49fc51f8a8901f63f32257cdc11e5a43ec70943ed9fea237c4bf88f50b3a14542a58111027212fc90a93650512431a1a2ce1f1fea237c47a80b30b3a1454712871d07da38643d983450a961166144967a87db1c7440383ad10fe36b21d6ca2b1c110d164bf88f50f660eb422c42b59c4600c41a28e1b1c3e0fb46658e1f01fa118c623846300764adc1ef88df20a23ebc9cc84bf056a1704965851323fd0ad615a8dbc87db386c1a5c3df0d4a131c7fa811111be1a8c97e4345817a00c2064c0e91a2900c601880c9019d09066de8cf502ee4992064ce231c3e00c406480cb05320d14212804704821094a4885c5091a0b962d08eaf0a2a077c75992cd1d6e098638c857a83bf1c7464b40c984c2032a018cd1f0a0a0b947118e1f08c600c427080c901fa077c1f6834b095d077e67781df0b0913861728e1f1c46118c270854519e913862ce846309c2332a2c2c03720ae26c2282ce1f08060b9471185051c3d15162d084e1806e0a544d842e59c46387c0188d1f05ca11341eb87d5007a04049958299097e057c8268be3280a0e5c14484c9a086386a226d32b02021dac1eb87d502be1704b98940327e25ce218bd5d91db10b9610c82991c42109417292cd1fca14549d688dd1c522ae498342e5884a0fac17281892922046623193ad11be04646f442e5a9261a3c55c945883130234031842520de5bcc55f81891f1a09d48e842199c360b94710403d889a5042018ce23062e00f470f8219019e386400984c9068a00c46ad434589c2032c1b783448063004c755956b006113260098d591d523be4018884711be125cb0e871d259a3c02158c71d23aa25846b14219843200f470f8e190a8a0ac414980131ab617042d084c91ac65664211962e8993170438e84c88563170414a85050b0a566421182b10b4231422c2c29508c616842c2871d2d6e33e22c2c295092a237c42390251995141614a80130a0a33c22a2cd5919de0a5428242199c3e00f470c80131c3608646ad85a12e6e29248e884cf09a2176414980131ab61704b398d6723fa0ab45134219816e0a5470c829923a2176410c92cd0b42096eb398e288433292426884cf23a20fac10c85ff0e3a524c3a8825b0bbd0fae8e88425008e448c0d784510b963fc214cc0131c3900f670c803d0baa118c02482991a8a1ef46af429988c6386414a82990b0a5adc67a42999c32004c2c28f091d5e00c442388df092e4e9c38e8586807b17742f1803d1abe35641f5859d0a2a38640098d5b01922584acc829887d7167428a8e190026356cb2192cd0533353c15891d51ace0a642a2403d8bba00f414a8e190b0a141467a403d8bc6177414a86411c32004c2c28efd1e12161cb2180b70e323b746de803d07d5178e2ee8d1f08c6386414a85851dfa3c7c38e963719ea38642c28f1f0e3a004c7848295084a31522eecd5d052a386478985150b360b722a6c4630e3a153218bce230bba0c5c68f45df9b8215c474345dd9c46583407e8dbb1aba0a5499788450bba250c78b92cd2bce3c6a2eec8c521563c1a2eace191e2635747568515052a167c16e4585852a16122c3cf1f259a3c8a2c2c5150b3a0b7218bc29529bd0a0614088de83534cac3b594110a520f5c3ea85c127c605743f8834107264c7c18b81e30f0e06a431482f9206515ee57b8916870b055c29583852521067602294a3033915c69b3884519590c6ea7e932a81ab4f8c05e815701aa0424177971f0f0a0c6ca42913d20ee20922aec2692e0d09ee5f7827a85ab0ecc16a41818d1206022a6d6772cc5151e2158be32782476c2c243b3905a0ecc41145459466245a282d72f204913be0ab8335290a49f41c980ed1911105e044804b1492109426280bd21ba018c90a820d042a105c019948f157e0394bb1841c89cf505c34c847f0a5602249f190d723fa5c9412c44e19492133c21290dd0eea5cdc065808b23f9105e52491d1084a105a266d365219215a2201c0131a4908662e08047084a0ffc26790dd0bfe435cb2180b700c60d2c15682191462130c7dd841d157e3dd420144c9855a316a262c063096a12c465b803289871d4423f907f0fd6150c0a08828895f0f5c08087d502be50142ef42dd829a3ecc16e41018b821f5408044ab8e9258d2246c5c50b46325a235d59908464f3222cc5150b361ecc2a344558cfa3a9c343425d9fa24e5a043d31f04ba021a218c467295d0a060058280872b01a40258089112650d49ac95d7246a1dd420a8617072a3f1a20bd0f100c61dd4837825b00c63f54aee840389ee523a1a2c425008e022c0be8481068a575a1cac38907290fce7ea840287db008ca0843e3884618b423f96230fc50f662118893286a4d642fb83c98c3e09221dfc4ed05e60bdc0c683afa3ea46e21d3c0131e150e562e28e8d192d0e2e9668f28870f0e04416407980f24f9a1b7c431008e0906b21824086a740d49f3434b8faa435c02683d728224cac2e085290a4e3d2441690f103de50147e18228868b4f1420a433f8fbe3f3c309840486734e44a394337804655d4240960886634dfcaba43238c1a1b3a189c0131df10c2615c80a4860312e470c42f5803a38a2173d2c51e45)) (q (ReplayFast.packedGroup 6 0x387c06a8715062609cc14a883884e700fc38a846706361c54173424185aa0a3478b8dc108ce090415b827284833c5c06a871504823caa16ac2d51c3200fc06a871505ca0ce400e837185220d2ea85923b068b11946e24339a67a0c4e01f950b128620e2172c2d51c3200fc06a87151b820a44a8542d59e2e36ec70c80d50e2a0a44a81932f1e36213400e89232a123c62146c0d50e2a0b5417283391c324cac25f803f011e0a3482192dd1fce119c00e886c851b384c189828d003a5e9c1fb433981aa1c54148803f0672542c4a1886d003a370a19cce130626242400e884d1e565e9c491971085cb035438a82d5007e0b94189886d08ce507c2f58e088627370470996d91e590b9616a80d50e2a007417282e71b5a20cc41c42e7807e119c21894e125b90b960478f2b1c260a6c1cf42d59e2e36ec76d82d52db23c6a16acedb003a3c6414d894283c702040f142b78fa20a84a0885290a4e4ec4a2d403d8b8210ac0af803d26560f5c3ea8be3278212c462483970cc218ac3bc8fef104d098e0098e4684c3537455f86ca8433011c10c4241807e0a54a85418188c252ea06ac0bd01a903a61eb8e1881ab387c12080d503020a6206ace1f0482007407480b704c6098468f80d528821494b4089f51c3236dc7828f010272119c38d845281ab035423282732552237c8288213217e386a139cf0120ea3c7a06ac0d51e09098e0098db91ab63be4233803f2d0204fa130c47d0b760982120ce271c3e03a468f829908fa018c15b8241084a10642748ff104464fb413193c52926011c7148e2521fa2adc1398e08856f02dc6c782b712aa38a215bc299016e4b346c78e1b08623892139c033294609cc3a042638c62098c7c6948e856b062ca5c429787a60f3c17d426f88324f14254426188562f8c13093c0824320a44168f81280a0482130c4e909ca18ac31883d1056e566a12ec60105a9096e88a8404848316ec21282412de63e34111819284834b343f780630b761094a47906f2de64b1c27483d08433097496440e9817a03a20d8ce231c5238942f68e1c830308640f840e981d200c40c085c10fa211340d882968303387c01880e9231a00740f8890d074e060470e85ed1c5106067968f1f1e1a16840c04219ae6e46342e087d113ea06140ea8fc5291d06c619c926f036245220f8c047231a109452491d100c6183426b84b1098a114420c41dfa77e0f9c31b41c585f209ba074c0e91a3d060627186db07c21454a2c92fd118e240420486e10ae904fe00994ea81d302dc07441019c521c6c71240e98062387c0748e1b003a04fc2318100827f17040d984671bbd04062e081b281d3387c018801d04323ca477f94571e39035601f82e71b89016e91680948063389c018805b0096022406a8e1f053201a407480d51c4600c407d805b1c3e0a642408069016237e42d081071c4a1c7424b839511ca238441a884111d2332c07f80771fc62e7c2088b8b02024d945c285d90cad040625f83f90a22194c5cd40e98846224c91a846a81ab00c402d80fb1c4603546c78e1f1bf203340bb85a1053229248e885d9020248540748289259a096a080c157013a156c2af81a11802301c3568c0881d3105c1f540d580b603ec71180d5002601240808eaf1b7a171409f80e919e904fe784842503be161c38c8c96820303ec06680d501f61714711851500920984018805b020204fc0c081a9a59a38a20c0ca4923a21dd4212804b0112018c91a85c5098a130ca49848c827f1714066842505c90446b3984590995040628a80131b7237e434796492cd1035602d80fb0062388c7568f131b76167c28a805902ee38b406a8f070b8a040474081a1027e1d8c7ab8c070d5a4bba080cdbb019a513476d83eb051e4b348d68f1a81ab0f84080405b9c36388c01880fb00b6387c6fc85a10b8e03f40888d8f02ee03549328cca81ab0f7c23181770a9a03540d08181259a10ac9fe9667180a2374000871928de3a2c350946a8303118c7438fed0a42203a06ace25259a035471493151c1104466de81110a9a161c78f8719085612320adc03b1a990356966804301aa1572088c5a50481016e07d80311c46016c07e8efb08c63aa428a80b119de4bcc46e9211000e59e202dce2301f6044429c85c50a2a016c2ce815b035236dc0bb82611e0a11fc0c092cd142e33ba0c0c1770b3a145478090812cce1c7446e800d030251620d4d6a90d4a1c6438e97a303064b347348cc482b70d2c754405b9d5a3bec6dd95ff19e605dc23884c707be145402d8f1b259a3c5c2f2868f11a1044608880fd06263bea088c515022237e40098ef92d5236e2088cead1e0e48146dd405b9b76236c42d978b014d0166238859f0a2a4e7c02c88f30d16592202cc1770a2a4e7c0a588f311fa3e3c46b964910ea468c02c80a70af21a340e2805b259e0ea41e1410182ee11a428a920f23fe214a07dc0311c46387c15a80fb01661ebc0808e210b82118c2d0849111be25fc088815b06e23714290826082b7118c2d0849111ba3e3c9a18de88223057490a828928061eaca838e2882030a643d7808908fe38842e0811107ae1f549958101280620a426881a92e4904460ae9215051211fc23180890552566486b84e70b42124446f88dd12fe3e3c16f871d03be13341fc84cf2e4a41fc0f840fb9c4600c470f82b50b8e) (q (ReplayFast.packedGroup 6 0x12c827810704d6586420f84df09ca035407d82650e7a2e4c2bf80ad02aa027c96a8335291a0ddc1b5869d05e2026a056c0d50a72386416f80ad166a12fcad3936516ba173434e85430f4a2dcc1aa8ba481f703540f09365097e02b206ac539091603ea056cdf928ca05d4492402d891606d42458481056a012c1b68e190a72028c02480690116171416f802d0202049c06a83b5015a065c09595a7048102b6240804b06da01a404585390e2a02b4ad3849911be23d4095845723ce0c12095d16f026e586429140d5a3ea1204034808b058e0bc412280d4824f041c8c88b31176e03fc091ce2504a63a8a016c5390b8a012c1b6848100d2022c80d8197032a0454167802d2b4e048c09380331f8e107c27684b126ca45042c5829128920f6c0a1402d811601a4240901b032e00b409a812b00650b7e0a58df8859f012c1678123024e00cc8b78fc70d76107c7e99364859f012c1b6809f005a1afc019812b22dd0ad6051909884d703fc6fc40a38166028a11fc48b0d3e06d639e80308147028c7128e292552237c4238de92be6347a080d38b210d035620f8abf047d028e240806922b2028c71280d51c321c0ca46810b0b760ad206ace290e36347ca3280d4814714e40da8101014506d6240806922b2061c0a891f5036a4b5c7de8245291a04bc00c83e6836b1204034841f029f2afc2768533026104468658d1e8147386471184630b3a347c01b875e802300446c7848b019a57340a7818908ce0b940da80a30926044446f880712fe422470c40a380a2119c38a908111ba3e3c05280a3056605bc13541b585ca122c00e82d508ce06d440383b0836b119c24988dd1f1e0b3c02882df036a0cb2172c48b05bb0074713414fab9a0624877848b003a389c23382d5029e201c70c82dd08723c9216ece190f660fb2167c2d11dbd053e245801d05aa04461d68e248023122c00880cc81f716ac6b540119b1e0aecae685390022053c16784232b32224ca1a85d90bee181c25f80fb08fa04441448e292dae389a088d21503b2072c30f84d7049214b42c740fb891604447458f2f1e524d0c2ce8f8f11ba125438a80fa8223014408882dd1e4d04462ce82e51d121c6408842e589164d0c7c7803111ba4d7a167c2bb04ca124c46f88f5059e3a2c79782d11dc6169c40385e0859f124c46e817f9f1e04620a7c01100a2573429c848b02fe053c14684232b320b3c7938f2905bb041476f42cf912617641448e290b3a0144b3982cf1dc10a36245873d0179053e0a7904f0d8e1e9434e85cd01a502f6245803080235734025963f0a92386414682dd002202f4714401180223cb216ece8b017a3a1a146d5cd0096152470c963f091605fc0a7828905460b74146847d0a621b1c9f68114851b0a3479442dd9fea014446f88dd11163e3c25781b502323b8a16ac48b0e2a00c215ecf8b1c110aee2338344856f1a4497f429d911e12e2120d1e7252907863068240826b12040458539022a04d48b7801901ae1a5c8c291e5080a12fc3bc937f179a078208ac33b0f4a0452016c02d1f8e162429f429185e60bc48b5428d80a202f411a8e1284fb22ac15d82bd1f2909068c28278833b0a740ce42199092212c420887301fe34f49a981c283f3118c2ce935c83c737b44d841b185a2384a0cec2dd088226c20c4c423112617dca1a80890fc60f8c33c824882d316ac38e816911be23d44bf8436830b1194a8740118a361194348811910a621944528011276d046602882b92659041614782ce82071454b2440d5852258da05ed13b24c64aa205bc72f006100f670f803d02060a6201ec28d1c3e02f406a803d016e1cf40829441030a06c2082c0d5007a02dc39e8e1f03e20a6205bce1f01aa00f405e8715003a078c08285c7016e06740c48e27023236f47418f1f08ce564a08cc1191c4504161eb815f0faa4caca08942908ae14a405b84cf0b82500c08241e3807a00741f58e1f00263c3418b8f0e830b5cdca084105a1e242cc30a81e303f22a1c65440bd816e38642e38103030a02f2081c03d231a4b3408140bd807a171c06a80bd03e21cf205ec0d5007a171c05e8715003a387c10c819d020a09f468f4105884a018c8378abf2de60904a4781051faa07548db8fd884fb386413e8dbd1e423a0c2b88f1c84fb4cf470c96bb012a2134423892311be4eb48448f26820700f406a873d0446523c08182730cb24742139c42500c6107490f8a4884831094031906f157e023427b91d084334b341f54185807a109403180d52e6e437452484d1099e0904139873d0b82451c3e889f50d9217ec362818503aa050c8098fef0432209a139ca49099e109486e806304461964a47841d020648ba120c03d1492133c268973700c6011c06a92cd08fe3fc42e086f30c661bdc8fe8751004e00a43e087a904fa50c441342238cda47420cec42500c641bc23f84e904464fb40ce41cd90b654d201ec0b71c3602f468f82731c3e0adc12080d505324cac0e6803c84e7347c70f80d50e2a09ccb5e8dbc84e700fc70f827301a90ade68f82d5056e007406a803f1c321c541b842d59aba0adc6dd8e19003a56d478d42b79c3e347c06a8715007e0adc6e1933d2a150ade01f8715052a542c6c7424184820a3605e8d1e8483386c16a828d1c3e09046c780d5056e00fc139c71508ce1f92120c2d50482) (ReplayFast.packedGroup 6 0x435c045848b0a4a52f48b79619083e13948c28e26818f008cacc848b0d3e1cf401880c71c52044601b9580818f041409580232b32122ca5e82b32926359c2328c4b11ca241c86687e1015b064406740238256041414c80ad004638a42328d1f006e031c38d825f2c6d031e709827f1e4902b60888e270902022c292916f24de494a011c1110116122c211802302320cdcaeb82d5048e031c79786210036022c240916f0d123c9c24580ad26760acc46c41118026049c0888d5a824f049c11f848b024e091c00d80350846575c3108023015a0acc34f82d52a42359c7718f2905365b42056c48106b2406c067818d03a6072c0568562824f1204045848b0a4a52f48b781192c3209c434f848b0e7a099410582ab2316303462f8c5d2d7e191c01b94511e590466a5e84232bae18c406782c7077a0642082d5cd0256363c2458105003a389c0098e1d0232122c2338105003a049c16a849311ba3e3c711934309ce37a2093c12708ce389493988dd1f1e41f40b788b68233122c082801d0026022408c8ed900724e8c1688df9059a0b5208cc48b020a007408c8457019a057490a941105510466245812708ce007404494172bca0b540d884931456237476f8f8f065904166c7829902320414098823f0ce904c60258119020a122c09b828c820b012cae78e270096573cacc805105aa069c0828e088233122c08c81310cea012c2458135026f10d470c8e2900a208d4704413580a23cbc7958ee11f5605fc41e41318096573c09841198576122c34f813104ca124c46e8f8f023238a2098c08908fa14948b78423112650d42fb80cd0d3a05742da87992ea104ae0038e20824f23542118015003e0ffc84883e282233c44ac68ed882030a2c8d640fb9fba106206dc68f1ff90296a5680a480cf00e4706402182ae48ca008cdf9006e00440cc85311efe008402781311a7a04e48e040118022110c00980db00ce32940b780fb1bf1019e292808b0cf2004c245801d1efe008400a80670ce642446f683ff080a409421e8c9f0cd6434c426870b097a248c2bf825a81b737e400980371aea16b410c90ca802337e401b80db033200447bf40db820237e401b80130916007433980da820337e40098d75133d03ee07f85ad2cbd03c601b829527b63bd442387ab11be419484740db8b5a078a016c71b0059034e56584e317bd031e232925a817b03fc01640ad80d2022c26780d909da00cc1fd935881471c6c9ea95a081072df45b286e516f500b69e995a08023013c944400d8b4216b4768400799960a6470d8011000e2584245801d001a0354016826b010605bc0518e271c4a1c7424c88e111ce210443a95a11c1237ec09c81c31bf1028e0518e1881070034135802d000e020c10d804b01aa2584245801d0902022c29c901b014638647138e250e3a12644708841015a01dc14f824b017a14b4272838f0b2d02f687888a2815b406c1608069020e086c2b5804b12c212040458271015a00cc05e841f0dfe1be4382850921aa508429680d901b62dcc5a78ba7167e0e8c9fd8255049e43a205ed01b0582522427484e52bba0bec28f815505b2027c96a836b0f020c92051cdf91c4e05a47124083801a0354003848b003a1b642408069014214e42e2810704d62634041841f017a1c5437c86f729922d9c5cb88e10752210403b82310fd20afca2c88950f2225a49674083800e258400680d5020e122c29c85c504d62de4016804b003a01a40458abf082200cc5c8808301e213b43a484b126ca12ac104820f041a2d245b4921516b2028c71281a30c9a0bbc3c38b94814751340928e19069a2dc2041c00d020e122c29c85c501aa09ac003896116f210445c8808b00d200b40258abf0066120480d9487167a0b0405680a31c4a031c1a1829f01a62da407d83f90962020c11240fb83ea4d945c082090eca2d2432682550c962e541698b93103a22645ba88b12ed5034ea028559040e2e545c786531691031e29c8e1902ce0b7c59840a3a89a028a056c1f318f2034a051cabf1c320454097813716e2569c2998b5909da0d1c1818b74805b4264006c0b3000e122c00e848100d2003486d82b30b7643bc49b87ef018e00b422b852d02220f5c42388df29921c5441487090c661f3a016ce192d7600b446f80a3006e432c99e8845015a169c0ce40ada9ce3a22051cd6505625322016c8f5108e3864b5d90cb1aca1d7469b400d800e122c00e80fb11be211c68f803727b6389a003c0070a720f6424580cf000e108c9ac84df2bae1884034800d1c52119401690db0566028c979402d9c5200b415980fb0147239448390691c4d00b680d816f01f6237446b81f91c450036016853907b2108caeb86310c564d6424080692aea180c8b2861f0962135c9bf8779001a0efc86d84e9052e508c0ec87352b3900b629c83d90846575c3189359090201a40c39159014602b470c8151005a523438140ad890202b4088884b108e3ec446f80fb09d2169c29894c90e2a16ec9f68d351e9903ee16a94c8815b053468f40a38846061c240806922b20f649ac95cf2aea180c8b2801909620cc4006815121ee00b68fa814e801b1cd43744007814600b406a8e2904d6119424888df11c221040568007001a01ca056c4650d2248e46f4409b829605146f2402d81461204034808b091600b40cc901b019e))))) (q (q (q (ReplayFast.packedGroup 6 0x47c429925d001600244358284801f0cac0b8800e80ab05bc10b400f8d220ae40db885310ca222c007811a80a7014c67f8ce9027a3382029c09b0c7e339a016c47d01f5008e0bb85a513ae3fb414488df01e24b92003cccb0916001c02980fd019a122c003805300aa00ec1f785c10132057401180c700621c5496e970f097e176499592cb251e15a43e68f49005a02dcbd380a30c66533ca8b8ee08147004c78792b71e1900b6245802d0e7a18ac05185d70036027a051c5f90551008e0ae808907de1494b2789f300461f343e0802d08fa117493a84d88133122c00380532c1900b624580fd00263c3c6dc802d1e21014e02980990916001c02a801d015a02f405180990e4d028e3e8848b003a00ec0ae85c1232215a425f939925ba230438a888d24ee58f414484af0e3621b442b8ee28133004c70e848b003a02b405e800700aa014c05187150926237c82887351c4a50e404c91911c1102660038055015a014c0518735091600741f7843f01324f92051c48b003a02f405984bf273222f447080a3092102ce3e880b30fa200ecaa685692292166499a40b3807602cc2ec83f5117a238424885990ac20274a3c40b3813a1b5a029c48b003a02b405e8055000e02cc06780531ac203246a240538fa2122c00e803b00a61c5424997270695033e245801d017a347c067813901d102ce059829881e31af4076c1470fba3862067c03b0b821f4402985690e2a53f2059c48b019e02b402a80070902022c05940e980a64dc496d40b38b821f44a01848b003a02f401d83ef07be02cc25f939925ba22e438a80e900a61a246b0946d1a6d03a622e852709b21d1c3ba90b481671f442e085690272122c00e80bd0076347c71180530b4207f2056c48b003a38a40038055015a11940599253097e2bc49cc40b39bf214940ae89f4815b4264245801d1c52015400380ad2882386405995b51a3d02ceb408d14815b0154009800707de122c7018191015a5a046ad40ad8a4a1214045845d0d2a112400e94bd09ca0ef48c29087058e494c122876b049219fc8bc405580aa001c01d848b015a03f40598eaf274636f2059c48b01fa00ec9628d8e815b3884003803b0916007405640559c4202cc003805500760fbc06392de8167001c02a803b0166350c24580fd07de11042338839021e169ca2f88f90e2a03763d587b301d243aa06dc7ef0e5e1c22059c48b01fa00ec06d405580aa122c00e8007007602cc06dc2bb25bd031e245846708c608ba05ec46508c63ca202ace210916015400e8007007602b6a3292de80ab001c245960c80a71f440d9859909225c9c4eb4023ac9e008c823402d8e32119462588dd1f1e00ec95b931500a218740fd92b520fa0374185827c800f001c66540238112150434c815d0b6a02f48f940079c36122c082808b000e012c011812b005a0c4401680b31bf2004c76c84870116122c2d680531e1a10f41388253286a34cc60b4053816637e407f80131db200e4245801d1e1e1b6405080ad29520b54249928911be238402a805311162104186825100ed02b602583e9011642449b2865d0cd65312016c48b003a389c05693e31c32122c4b080b3003a031c16a826b1c4a37e434782930b5a126446f88e112fe21044748077005a1aca063d0d7011659c405ec4e506bd02b64b080b3090e122c00e808b015a553c7708eb51e5656842d6884111c2126438a803106be16cc2928782815b2584245801d009602cc05682d5017a4d04144826b018e38942d6849911c22104474807702a600b406d40c79d6621fc75140bd8916007405682d5016637e413589610096122c00e85ad09322384473884110ea01dc0a982a91c4a48549f095a10272427473a40ad92c2122c00e84870116149435790910d324d948ec85b3211d00b62ec8653061d008e00381050256004c70e8023120a122cacc81b500462414acc826509161cf4059826b020e37e42d996a080470a6402580b30046091c1358e291c4a382401680a38b42388a011c0ad01661abc01180a30b660812051d54f1e5e3b8475a80a31e5502b6025848b0d3e02b412381b4815b1a7c059802304ca02b475b8ee31e5a16b405e40ad8916008c34f82650e7a09c435780b3189609ac08388e1169e23a48c59365173612fc71282530ca61b9c75140238d5e012c034808b0846224ca1a95d726b217dc26791db049213a4019879900420362008cdfb1c31001e082812b0046001c86b804d015a121c245801d0116004c6ad8f0f06e63c34ac3871d0bfe3d2414a80f12b79001e082812b004602b4245801d018e004c76c8f0f000e576478640078916008c00e80b70916008c00e8105025602b406380131e1e3b64955884d111a0a6c04580070a821a2488882b30e860042063c403015b122c00e8e270916121c0458d1f015a435c06382950916007416a90d7006e409491d884d0886248c35985d901e2115c2948f490c661852056cd1f0916258400e820b204a2134423892311be02b416a84930886118c3598edf0bce3c92056c08b0a4a52f41c780ac818f01a4243808b0a8252f4b3886ff2df5008e0958023018e122c0098d5b1e22044478790d10c220e648a040c7820a04ac01180ed2b32031c08c828c81db120403490d7009a022c8a085db24de15548b794b7200a0bcc17b80ed075d0466acc848100d2) (ReplayFast.packedGroup 6 0x2dc78840f187163c2a058c1050222028e05880a300560b542458007007a041402a800d009208bc078811907be03f40c08dbd1b72145496689171b8902c60158055020a0b5405180b1001a001c245822f0b4a03c407a811901fa0604b4a97a2823300343ac800681eb001c0828043010a122c015800d045e0b5434580790bde3ff2078c00d0f6d02c62458007007a02c46d440a38146028401582d5000e0154009810f02ee125c46f88dd12fe3e3c98d80d501e203d42f7971081eb53b476c40f1801a001caa992cd1df103560bb81b6815b14ac08d40a380560b5405184670926237c8288faf1dbd028e0068efe81330d241ae92e280ab043c01580791c46122c07e8e250a9a363a015c10f09160154056802b01fa16b407880d50532363c23e800717c6137c02180990aba03dc05189ec8133001c24580fd259a0aec04c8e0881e3190400382630b0e36f4031847d08561c6426e86210572548206ac007015a122c01e80552d8a00ae06a802b000e00340588d588057001c2d3800d00263be4031847d259a10ac26e8f050c424e9c4728907005503560068efc815b122c03c80fd00aa035407880ad1c4903c602a8e2081ab122c003803d1d5e03546d48eb307e2119c38e93b2815b16ac38e80ac8147238447484c70a150266a4a892480ab034402a8d1f002601e407893e30132122c07e800d000e36e46d692cd12e2060a04cc0890a82001c739828900261a24233809927c6001c07a92cd1d66028c70940f5a7c637e40518ed881e301e404485410d1203c424580fd002600340038e191b7236a49668293030616b438e902281e3119c03c80890a821a240038e1905324b34712829301331c7404c405581a2041407a93e30916015407880fd1d6e0aec70c80131e221a3c08f85ad05260994796848f123e3ed207ac05501e2122c07e8eb71dc60aeca7240f1801a3c1202ac05500f2122c006811901ea047c07885770bca060a08fc0890a4a11f422e800700c6003421593c10ba21a743a285430b6600b42b0411980aa01e424580fd002636e4088c0f101eb4f8c07a4079801a386a02ac0070112149400681111ce6058414480b100aa0464031847d08ba01e49e084190ba213943e4869d0ace1d140164079800e10ac03c40558a4a0034aa98013001a3b5c77c8db708fa43ec8d6888b00a90446245811101fa1d6c078800700860214704411b82ae159208cc013262a3b62088c0070162003470c8ed71d5236dc2d6829d274d0416068800d1ab2122cb6240f185721c643458c4b05024ad203cd5170aed0036006848b05ba03c40038299001a4b340879491020a0a5403c410f8916001c081c03d1bf103c6245800705320034078801d02063882082c007294e03c2081c425259a011c1c483ea81e3001c14c800d01e2122c01e80cb08fe3fc43198063084a41bc96680470112224ca1a8249098a19e47ea93e904e903ee0098f0b0d1e040a078c00d000e11fc7f88633259a1094245801d008e06ba006c00d1c5103a63e885c10ac1017e52491d1291e17fc06d400d8026003470e8007231a017c023848b084a018c52491d1228e027c26785fb2bd200f406580218042036c072d48f0cbe10740e2827281b7109402380f101b60f1c07582f10c7209ca06dc063083a10647dd845101c9003670e848b000e00f402f8047084a018c52491d1099e003458490f10e7a027c06580310043022423e8543004209ba04fc08b0902036c9f2400d800e017c524848b007a0fac08780cb020a10940318047010e03a471a82a9013e157c2ad811105aa003407d8c5b18ee0d9465840e9800e017c52491d1091600f41f5810f0196133c2fb87c901d20446044973700c61094023847d1fe2106422e91db08b60084aee410fa3a25cdc0318425008e022c240817d2bae0dbc22e84e923b6197c318845b291e577408490ad0ea5041602f8007084a018c8e885d907d62924082810f0162011c04382c90552027c2af8d8f0d16386415c829318760e6c61f83510505043e0038e7302c20a24b829730820b001c8e88a49099e1094031848b007a434c2ec9737008e032c045848102fa575c1b7845d23b6082c3cf845b2ce657742cc937a81e34f149188cb680bf0a64068805f1c4e07c400340e585e20392068c007091600f202fc05f01a21a7c24580cb01d303ec01840d1800e03a4ae3805f8d3e122c02f80f10061017e00380b100be11042328d671e463adc14a80070162359c2d68149084a575c0318047012a106c1a9884d097e524c4468ae701a1017e0828e210e321a2c00384252bae1884058806301aa4e9c46f88e5108e241c37782b300be1d4c0b7810f10c20ee2087cd45125234da082c0070162359c7918eb7052a001c0588d670b5a05f426f84252bae018c02390a927ce1c54a49884d1092223447480d1084a011c134860b15ce157434384bf0a1903460458ee323b6525c01982b301a2017c3a9816f20963a2a07dc007084a50d4449806309161cf4111865920263f5420e40f1800e1094aeb817d00c6122c39e86650cb20fcc80940e9884a018c23e841909ca224cb2d943481b7575c1378fbd0ea5033e30f84d70d3a12cc22e40c98a621172063d3e12bb902f6316847f221a32ac27640b38906036a056c5f30931028ea998fae81370a2ca094099a4823ed2004c32b02e2)) (q (ReplayFast.packedGroup 6 0x9dc01f8c4323864cc42ec85ff0f561f0409c869d2be245bc4268845142a28bc49195110dc61ae4787403f8a4a50a486b804d07f200fa080c0c30b722c4402686d9020242cc1ff85d90bfe040c063c17901b6092429287c10fda031cba84101818611dc2dc8b11009a1084080810321ae1494a1485d927da0ab46218115007f133c01f802903de45bc3a887c10f3e1e6c2274103a61a33e467d8cf1052a2472080cd051a16322c68440e59c8e039c72b403f844e4514115403d807a00fa06dcb11021d035e239810081ab3c949e58f0a8123134c039408581220212056cacb1c39024608180c31bf1021602282bd199501566788cf700ba3372021c0c30079008623c801c8013011468f80210062002402a804302ae06ac0838e09010a00e407f8e1b02b6388c9d084770b625d5c0b79063100206b2042c0431c12055c042816f02ee3f6c66a80d70b6242c41749756810b055c8d6808505120c9c9f0801924f901560188054810b11cc34882b903ce0a1c053404388e60264089803e801306ac02580432c6200249f082a900bf055c2169435099e012cb7285f7081a434c3e48335015a04cc2d8971f05c613ba004c04b2c6200247048e1926820a24239805f19ba01448f8405f82e246b2004c04b1c1237a471384730d16021400440218042363c018802d1c3611cc06d40559c3637a40d58171199600ec13593a0805b38940d586d9005a015403c402d805a010e0d580cc805b389436c81ab008602fc02f89051916026a010cd8f004200c401684730db233e47809039022100b60d58021019a024406a8473005a036e0898cca805b11cc0448cef01fe00e47ce931722323be477f81710b6200b41be8e7c81ab11cc67581131dad0246048861904e211cc06a80db0232044c67d40db8bd606ac083828f19f6553c1298b4a81ab1b646778f0304a61c5c2f38c19021a30c2048cee119d603b476b4031817e003a010c1ab0db200840668055006201e60738e1c8063384c67c8f0d01fe00e490e90e12d3a3c92010c0bf006201e4025808903561b6404881570a56584426780d500c610948e895e9246a008206ac0e700bd0246025808903561b640488063084a474452484c5246a09bc06d847d01c9024602f93eb012100c6704804b07d602fc36c873d00f211cc02f86232796026c46388cd0d161c5c2f3808512fe241c06a86b90dda1dec3d587e1006216cc41141198e2e010449041138572044602881132875043e026817908424e1c272965b216504268c680c4820b11d426e9625002a4e1a080c2b91f4254da07ec475084242cc0268179270e17fc25884ed01f70be431c8caa81eb291452384fd12ed03ce2de87da81e305dc0b88d3e801304f400440ed90863eda075c5b12ead039e9e5903d23ed035686292a127950346060800e818f072c9ee4007800e1c9205bc007116902c600387228147001c2d7409b800e3c6204cc0071c7102460038e8080f3001c78b405f800e3c1a022c0451bf1015623a80892daa012c0bc8421270e1dd49e284cf01e613b42d8802d2966583c2e693e321e247cc3f687c102ae4f74830939b0f0e209a024d3c31492474432f85cb01b6523a022c00f0182347a021c063008602248e8842500be17fc10a84f71ef6031c20e403f800e3342016c47d0a4a1172011d6d502f2012c9c38013ac560f22007c0071c3d003669380078026028c007810f0b5a001c03c84650019003e0878079000e11940114007800e529c0078d8e80573af4791400d801a279a011c03f002616b4a9284910512237c42386bd01da0242007c0b10142043c0d5848b0a76347c0118013001e18140038269054608948c8810f0356011414c855d062a4ae4084944b01d62f8a006c00d0425003e03c800f1c4a4aa446e8f8f0e36119c00682b9265a00043f2400f800e008c0228013013246441518e7327c204e40878e19001e37a2012c7d3070d008e058802d0056043c03c83df00460094b558ede8047008c710402d821e008c2338013000e16b403c802d1c12010409f847d17c61394a9f828908ce56b487d402d804600ac38d876080470154016846700920adc011404980920156009802b0fa200b438d8715021e001c05b80990086582c70c829900aa026c2a39591285e176414488888137026c7924055821e119c76f80550b4a4a2a05bc02d021e004c00680071dae3bfc6ac81770086582c0808e18805b004c015871b0e2a003400392530b661f44712829900c611f42158be3005a13a4826825c805700ac058c0130147122c17a402b821e06ac050848b0a7600ac0518e090082119c1ee8e208057028c015810f08ce004c00680071dfa35646a393d9008639f446f836d11160c02011c10f08ce004c0118ede8147382408780990026001c021960b08ce38642d6829d091d0266073810e80ab043c06a8ede8093119c15b802b801a3832009ce27002601e4068848b011e5b12009c01309161f0c03c4013814600ac16a8007020a01540878099016206a4233802b05aa043c2458007007a0264024849511ba004c07d8f088163119c2458007007a012424a88dd1f1e035478e8d471d0a0614a268e308133043c00980a300560b540038105008601549f18e19016203c42d281772cc6125c00588df11ce222c43a80b70aba03dc0e38099038502de01580550916) (q (ReplayFast.packedGroup 6 0x3dc0df805e80b711e4181939b0e661fbc2db95f70b22164c25b823b21fd000e0a4805b00063ce2033c06701e248246b891251add019e69f8c411a75016e05081cf00b63a4202fcb3d180606e45d74059880e4f9a017c5b10a4a422c9ee402da00a173a008c5b101a900260028e29002200bc01680670012386c007842d2bf900260508011005e00240168067034a150434c84830a4a016470d800f02064d948e180790ede22dc399939b20c21e1ca5a405980be424402c4067805a0024008802f008a019c00785b12c4e03246658de91c3a00ec0b8955e8193055c82390b080cf00246658e2701da389202fc05f019a16c41c2405f82ae03343ea80ea805b0024008802d0142068408380450eee388c2de85a302ee2cf2016c009008a035c017877708f20044050806727c600b402f8e1a80cf055c0d28e1b242a0aa486b852b08ba1a64081825920fd00b69f18067005a0322033ccef1dfe019c98b40d78012332c0ad8e2280f305849f191d90acd01662d99290806303fc65d402d88f20234295845d0d3210840818333270e0ff43e4804d095500467108011001300240188d1e80230044aff8cca80233884007802f017e00bc0088cef01fe00b2008ce27000a035c714811300f2332c71191ab00b204e4008407980f20322089c4790096069421681892dca181ca1a84d7096611743448e1d08da1c8471140d7800a38a404a95f70842387204ac4770e6600ae3f785b7005501e602596d52eca4e1a017c0091a3d00aeb26969f08ae233c0e685928013389c004802b232e3892015c00f001201e40158433014a4b3439894b3019100ae0158ebd232e3c7a015c02b20823882015c02b259a3872015c0050055002670d800f014a11e40048095008e469cb9f842f0eea06946f4802f162217fc08181a509ae388426280031c3900be0078009014a02546f4842f29e65cfc25f802f022616a406b41139dba12b478440d78276000c28d88711db100be966802e812b002404a80d71995025604a8cc681fb544442240e59ce2338a06bc13b006e552206ac4331aad00260078079014a386c8d3973f0eea11e404680090a565c8a004ce21234e5cfc3ba842f011a14e4b159157001257dc06440a5800a38a204ac0ff13e101e6047806381420312022c26b199500e6805809480131094031847f0832292425891fc800b00e40048005014a347a002c04508e6001400692db108a3e3c15c80d5014d003609d8de8800b001402283ef001a01e425f821327a256d470c400d801e003400281471c3238842de8158801b002400680a5814a003a065c1491a3d003602283ef0a72135426382b90db20284164800d019616a4631849f18c103560b88de8800b00140078009014b02fc6654079a0920112024c4332561011670d800f014a02fc02280a1000a00340848078808b02840028045001a042436c80490189001668f80051c4d03267118c411c3902960048cca808b0034ae2403f88ee0322004c009007e0512004c00908e6044a004c0fd0012011201cc00d1bf100260048e1a805b16a4083821309aa008e0528b808013050c06b80392c6202840049165232218448a082a3005a108424d84a1093e04e425f86d7252a1eac07291ab01fe11cc2d481370a9e05bc47988f7118a23a406a90c10a1500260a180d7007258c407e86d9001204fc78f8edd1f3a008c784413fac6201bc13880ff001a1b642d48107004604d409f8e0904a62d24073c49f168500e606b814301fa053401a8039152e353c6b191650842039c6ad414d88e601448ca883d1f1e0c2206bc143028a035c0508b11005a388458880ff00de00342d48107026a053c71240d7828a050c07e800901fe01bc00686d9029a035c2d48107004604d409f814f8e2e389a09fce131e1a00e409f40d780a2035a0a6c05101ae012c21683ff2dca1dd42fb80ff001a01bc08380890db216a45bc849d019d051603780a1001a0312004c0a10011035e79080d71db9050e03780a1001a033207ec06f0142003404780c481ab1b6407e80d4814b127c5bb400588e60ae49148295000a0004052401388424e1c0098400827f1ac485c413d8a6614d49d89294826f46a483e413581322dec24f8b9281331c54250946080872cbc24f8b30801b003404c804321f222e47c7913a8267030c6654085a25e442a006ce21008606ac022808503ea003400781330c821cdc30289530d0a5eb48124133808606ac022809910b23892021c0431995026605081ab008a023c099400d9c4e00340d595e7008900360068098813716fc252409983560284099400d81820344006403f811e0112006c03f0136003201fc1ab014200fc04c409babce026a099c03f1c3504c6026833e8257553c66c410588420412033c03b00cd049e05f801c80430084338411f8042489a08dc0212e8504662999382822b15f400e4111ad2e0072087cfa900390436396801c82071344b92410188d207fa06dc04d0711031e25a81dc807f021468f800f007e1b6458880fd00f100fe58886d9007e14e406d807980f2389201fcb11007e18448b291410e721084072926f229100fe2dc8b11009a1b6401f90b307fe17fc06386d9277e0b247109429099e4cf415690f118a630f43f686eb18b100fe08086d9059211dc2dc8b11009a1084710852528524fb499e82ad022a) (ReplayFast.packedGroup 6 0x230c7db90f91fc23c7c78e85d90e620cbc316847123260a540358957045a0acca7b40798b7e0186b13805b11863edc712405b8076535a02cc42700b202f43a4910e80b3109cb79862d0e62464c7cd867c80a7332c00080c3007b00f403780e2807b00f4000402b88f200aa025cc4f16aa13fc62b4041811a04f42c5402581ee12fc28183ba80230234295845c800300046fc4009821a1a4c244838d0d9d000e1788c9f063d000605280a70012028400080030082004401240418d26007423c808908ba0434292804724264d92012d215024e041c349801d08f2022422e810d004a011c02086cd26c9010600e804b270e56a4b188479021a1a4c367860d00821e1c1788368808f12cc0674041809650d49c3849f105a2e1c18184f0804b007431287d10b7a53cc1fc8568800700240008003014e0284012801d021a1a4cafd93810b6e1fbc059805b0cce20aa018c76f0b96186a012c01d017e11e40868693270216dc3f7843b0e12018c31987cb031d000e0048001014e000c008c0470d26007423c808908ba04340084003814200240008003003a11e405f8107005a135405381a10d26022422e95fb00620094b7c8537096e01045948bad09f22eaa020c0a70de9009600480010006007423c80bf020e00b4afd80310d26022422e8513021a01040128111100a1f1a018c0010012007405f80a70061009605080090002007405f8107005a135405381a100b1000e0048001014e000c0128047abf6059a012c00309aa028405381a100121a4c00e84790002022422e810d232202fc1ea810704e2122436782a5004a00c60298e6d2bfe03aa012c0251022204c024400380121a4c00e84790002022422e810d000600462ab809d2565000e01680088003002405380a10022059468c800302120004062801d0d2603b421789b72ae5000605080a70342000c0088d1902ca002400e84790d26011c0838061134a2ca422e80ff0062144c669800119a9011e00e8479021a1a4c0f880ed008e469c2178bc52e7e1d3444d8075022212cc40687ff08ba4acc1538341003e021c1c94049835a2ca403c8ba88007028400480a70006007423c85b7009200749c085b70fde018c3e987cb0d26043406287ef0b6e11e4214967d00b61d3c415878705e641848534063803a11e4349810d0e121b3c41488230cba0c74223404980920312012c1e5046630d2001c0a1018a002403187bf0f56009400180a1014e068400884d51a32059400e810d01aa10cc40888190ffe047c8938e1900f61a1c134937303ca05c40bb80f1039e4bc474d407b8c0a1b34033d181069d010600486050142029c0d084d50d3e001433781e502e205dc0e780411d35018e0048693021a1b3c00180250c0a0a9c95940258142029c0d0801109aa34640b28009003a11e434980250f56018c033845d137626948048171039e4bc46f740678f7e007423c810d0d261d2c29b84b720aa59f43ff87fb00f9018e05080a7034234640b2810700c207945948bab1022204c281805e80c305c40bb80f101ca3a6a012c0a1014e0044004801d021a1a4c95986cf004a087c2fe8215041a018c03080c480c7028405381a109aa34640b289cd137626944d49009039e501c61a406188f21174031889b00ea1fac29b84bb0066018431d835680c7415420a93c280070284004810d0d2657e43e9828905421b3c2ec80250006031202cc6f503c9000e00892cd1c42029c0338059287e000a012c0a70022002400e84790d260f540d2845c8023018c0048693003a11e408680a701420044217973f022252cc2ad8551034201ea008c009003a029c01280110102007408686930fba4fd48e186cf05421722012c009014e0094040c163005901f61b08110805b007431287d10b7a0332012c009021a1a4c3ee86cf005a009203dc45d136e362c4f1402d8d26007423c81a5264a1172012c693021a4fd4150801d0fba1b3c23c85bd29e601ec040807d019a0e04012897b0ed21e1c22e861b05e600b2066c5650ad24c7425984d8814f029404680090d260074086847908ba14cc29580cd0596029a067d37f0646135a053c0cd019e0024349801d011a11e422e852b0ae603ac06b80a71c7a57fc66a40a7829616a4349801d011a11e422e851302ee46ac053920d1999010690c804106cd03ae07580d7824e0022066c0cf00121a4c00e808d08f21174289811301ae052c0668137027e04ec349801d08f204342b98e711a0e09e48be8489108a07aa09dc693003a023423c845d0a5614cc0f0813a827f00242b98693003a023423c845d0a2614cc295811301ae033c0a580cd026e16a40868cbf04f21b3c3d5813b1aee45f441e88f32172153c01a84f28277043400e86930d9e4dfc9814137801246ac0008cba822700242b98693003a023423c845d0a26033c06b8113029604dc9058e3c826f00246b081138296044c000c1770b52478c20380a7250a21bc00091cd1409044e0a58d5902ee16a485088f3014f11c40868f8f11ae029c2bc82b30fc2047a076d1a72e7e183426b40cf8012033cafd8e1881d733d478e815b1df9033e067806281af0024349801d011a11e422e852b1c41033e0048693003a023423c845d0a5615cc06680cf09b63862067ce210426388c8f18d1e819b1a4c00e847904f2469a01cc14900710326b1580ce80f3)))) (q (q (ReplayFast.packedGroup 6 0x1e2c00340819c0e0a546a2407f800202e4665407d80b637e203dc0bb0001017e0458000809301240d6805f037606f459d4079973219245ce40758ece1e1a038c03700db51a488f90b880cf00dc942884b10e62124420884d10fa052414d8067001601c412883c5116622c417685a90386038403687ad0a324e12036d285108a0f940a4829b00da13049bb406d8536111428b882f03d207dc47f87b12bd9002e005806d04a20bfc100406da6c60f12033c30701f247aa023c7390b7a1f440234065811611ec22e4063883e137c943884911d221042d480ff213e143c7f18655195d00fe045803f2c321d4a030c2531db1016e02d8000800b094c77180051db10176258808b01de411403296e080b702ec007405586c6089a029c03d2b961222028d303096213b4b1580fa808f5024144932f207e212422b88bd081e1b3a020c47b0a62066406f403da6221602009c0db002500c62108069009a027c859402d80de041a015ceb31e4a3c7c86f8f0c805302d4000402789d613c43a482f30f0d0096b0b9134803f1dd4b32401d811614f200bc0b9000300046c740118e761e1434340058d161c5c12140038e9a14bc00197970b19000e297879f08b90006052800100560074060802b0022007423c80050142000400b8ab100621a4c00e847915620444210810d0d9e18340018786802f170c00e4011805600740008479021a1a4c0508011005a00ac3e887d3003a001401e81110842000423c810d0d2600940ea8027021e45bc00f801700a1009e1e68047170d0096016802b0fa21f4c00e8005007a044421084790d2601040468025138e22ec01389c2804b0094ab28028808300b401587d1003a001423c810d0d2645bc023802b000a00b401e8001003a11e4061804109120a2408884210d2645bc1e68ab12282249c1388c252d7e27ac6654041803a0444210869308f245bc3e587bf0fa62ac408686110bf61b3444d80751002455c70c833d00cd00b6002802b021a1a4c00e847900024acc367803d022210841fc802d004a076c416402da2de5a0c1e6802d105900f6015801d0b860002014c08d0052005c00f805111765402002c02b003a00040608004804b0eec0128ad30a0e260a012c0250a02266a013c9d109f626fa002c02b003a04343498001014200142dc9437004e00f433380b2807b043400e94370fde00c403140278056000400280a1003a0434349847900231fbc0a082ea800b00ac00e810d0d260004b168011000a19bc01e86ce800b00ac0028539004e122414482130992347a013c0050a721354015801d0002170c06180112e52009c0508693021a11e4b16865d063d009e17c810b297d0046015810d0d26028401386cf006200ac086801d0d26009c36787cb0fa60004b1680c30876001429c80a100220074b1680c30876043434986cf0f961efc3e984890512170c23c95eb00821c3418f82f103da08e4a6e83a505c208a425b8017231d010621d84d50c6a10445c381d512361d4408c84a6805b076c5c34027800200ac00e962d018610ec2e180050a72135408680a10bb2014c3f580410ff61da43c392b305e60bc414480270c361d3c2769321009e00b4a318e1a805b332cb5f80a91ab1009e0868693003a11e4af5820d043e4ec4016831f004e007c208807e808302840158001003a170cb1680c300a610ec002853909aa015499395f90f960044afc93270fd60434349801d08f204b4020827b02d6016c386831f05e207b48bf405b900210445c3951918e901563f5801d0b8611e408686930d9a20b41eb81d103b6075c5c38abf1ee604bc45d817b0cf61172029c10d0d26007423c8063006205044154005800a3882028c16b011a11740948032807b1fec333811a80631f2c00e8479021a1a4c3fd8787022a5d1cb0f402d88ba098418f841300da00ca008c01d08f2043434982a7091200c430d831f0e9e0e92002c0010056007408684790136030c34980110b7e1a7c0d58005014200b431287d12bc2057c0eb81d50396018c13382a7105a1fac3f886050c1e08743c3843b05e20bf416d93b1058a03a48c784b101ea38640908a5106b602c41d0893b1272401c48583cb01462a3c2b789e0805700ac06880008057389c000805300aa00f402d805d00f2018403d805100021ccc01580371cfe3c2406e95df1092212c4208fb1012101ee01e805500f200040618095199d018602a803d00f202546ad405d80aa00f403c8d1f00ba00dc70e80fd27b50176099800080b716e4241808d031614c49758679032637f403d8019002603ba02ace271c4601e4029800f00aa014402d80611c39016e71080010b8611e402d8e1d00ba37a202ac00f000211c4061805519e201ec1f084e319ea4d1c28a91ff118d01ee23c85bf00b501e60298001001e1084b16406b8c5a0412030c68f0201016e046929300221a6408140598556012a029ce1b007a01640298d1f00c2016c04a8f0e80b70184035805b000216e401d84791186233c7db90f9217e3c7c784873108da59bc41e903680d7497c70e40619c4e00042dc806080b3014c68f80591c4e016c46780ad1c4501660298d1f00de00f403580791dc2456c02c8f2a80f301ac01d83df000220cc76f80791dba131c87c94630b36145445c88f90d4e547203cc5bf2c4e545c7f3918880d7389c000807900b6) (ReplayFast.packedGroup 6 0x10401c8d1e8083020c72d403d800210b423d9085000210b41fe8b110012469cb15803f007a128c0208c39048a4d6402c8bdb05e609b434340418d0219f411c878504d900f6000803f085a0ff45888009234e11ec9588feb007a1dac00c403d800258ac04e86631872027c34140338066471c0128f52806700f478e402b84ae3caa00dc01b1691008628184fd1845006e0318b448033017c0644009800202ec0048041234e332c9848421004200cc00c801b020e09ac0218b448037332c4e3810704d62d1c5a884fb16910066000805f003600cc01080092612108439980292c5201048d38ccb08f609c456e8595188612fc00c811d020609ac03b806f107e01d42c1914c803300049848733205e006434c882d00ca154cb15401b800200ac01080092612108439980292c52469c23d8289003609c49c5804d01120d0c02285d3047a0152022c05f04e201346218add0b2a4e2c665804500aa08e411b808f0e1a12d434c8220808b07d4103826b00de01e200dc02b00523f9c00496290e6600849848421005200ac02285d317ea006c20284bf0082469c0248cca806700ac01080092612108439980292c5201048d38ccb049600cc022801b0ba610145fa84bf0096012602d8075006e3c340409101238e3d9a022c2892bc63f9a019c24b0042002498484210e6600a4b148041234e332c02280570066016c030804a8067015c724805f00ae013c1258bf500c2174c0268c43018e00ca022c001049600ac01080092612108439980292c5201048d38ccb08f60114b5f804d188612fc02d80c7009201ac1d9805300eb36046a58d831af216a407f80d280d7017c2a1813107060dfa024c05f0002092cb5f8c43105a20ac2a1813100921fc49bf84b3020e117416b86fd23722fd40b78d811a96360c86f8d7880b7000402f8c4300421ccc004847b21ae133c02d882d0aa6205a02dc04d005600a402d87d520423a3a02dc05f0002310c267804d005600843998029001211ec41181030fd607bc157940b0451014e5fa85d32e2a017c00082112272102a024c05f04961c141c7870117ea012c6218131299e12cc3e74045999600dc0498849108209ac039403da2023d3a015c02900a6000439986930b02189408b4021800200249848421005258a4a02802b007a1f2c3fd8b8d0042014c2e995c8805701040049309084258a401394050e6600a48d38ccb020e09ac01587670ff62e3402282ab18861d9c5c680750ff6204c013940507f60ab41c687d506ee08a426b85d31d4a02340488d4100922ecc7674045844a3f9c5ac8b4116ae2d8c2b681528057469c66580092c5200a413594050e66016c7e1802b044a0112015c05f00020024399962900b63f0418e88290fd61dac7e1930907f6469c6658029084209ac0838041280a11ec1558229089646cca5b85d302061d4404684b3071e3924057805702de00aa02dd1a719960024b14802904d650143998c430556011613881071fce01145a98b412d122d6a02cc00108424c0c7e993588097332cb5f8153024659d47864019847a067a004c001016a0022008c271199609ac0468e248013000405d804b0012156c02d40098002469c083804b008205b40b287330012021c2168b112dca01ac1fe82ab003200544e382c300b21a1c3408011103e204498c862f28863fda02cc9c7020e026c7f38058810f469c04380a304e101e603c80951e55021e025816d02ca002439991a7020e1b6466580a1280a204440280a5024a0dd41128fe7008a01e404340459fce041c66580452626095c5a040a582da207ca02881107220aac051c49f216502868d3810700961ccc0b6800900b61b6466580a1093e1002050c04d07f60aac7f38c9d1c2601e45a08b5f16b62d7412880a48097016c05086930b7a1ccc2e18041234e028c2168b1100d60aac7f3804b0d0e2f1c40f931910220e5c639404b938e012c04dc09b06422014101826c80971a4c7f382ab020e012a051c0a10d261ccc24f80a2814b1d5c05b40a38b86469c2de90b305563f9c1388bc718e6160c64e881f263220441cb40a1800216f439985c3234e0194259849f2166033c9bf84d70ef21dac05080a304e2327473140a3a34e0284095810721661ccc33e868705563f9c317826d06320e5c6398b2a814342cc39991a7014219f434382ab1fce18bc1368319072e31cc5e540a1820e332c1388c9d0b06028403cc0ff1c09014e029800080df01bc5cf8ba30c8a2e6a037c06f00f102865998b350d522cda02dc49f07f901060509365007e010402d90b123861f540b140a180be424401f409fad0e421a04ed1f51fa5026e11e86691559025604d87070129026e5ce8b5f0d562e8a04acb5316d61aac5b6409185e646f2012c0370049023e00084870fd61a6c387408d811e02345a686511731023e5cf8b4f0c8e2e6a046c6430c962d2a037c6430c9e2e82034c6110c0609c2031c4f5168d010e5a88501169100fe0148d1f00fa023c02d8e21007e059400b8ccb029216a402d806f01fe041c021403f8002388405c8ccb007e471c70e403f8002388405c8ccb011602342428069007e127c25084210822109c0318e3e807f000401f873b0b6e3faa046c07d1d7a3882045c0010b6e492201fc00100d200fcaeb4089a67a4ce46b2404180020104007408796ba2ce45b08b630756)) (q (ReplayFast.packedGroup 5 0x17c22e400b88f60002003c0010052000c588842d00fa005c23d90850e76425c8b485990022388400081ab020e332c13580cb1a3e00dc94281c9109621cc0e1816f073a002c00c84bf07fe0054057801300be00dc942884b1f62211406581ab04d6180c3208fa50f5a006c71482ab1fce2cac5ae8165000e3f2c1c78b62803714541948e1c801700040e48037250a212c43981c3073a05bc7d8884511ae0f042ec8bf10c0e17dc4b095d726b2196c26f8abf001614547d281730f5620943f0913d0aea53fc2378e8a801700dc94288491082213443e8edf0536002c033824d2a5500660128013a38e3c2a008c0030c06389a004c001009a10840099358800b471c0388f228007000400c80bb016a469c0838003097e310c1fe930304e2127c00280090022009c00d802109f230a2008c001007e470c85887fb0faa0eda004cc2d008500160008003097e101401a93031886006405d8009234e332c091800500c2094c0368ee2800b00647124003800202ec8d38107003202d46658011006600740018c4307fa09c4250800504d65afc0918b83170a19447868e1324a64554015400584d62d12001c001003a004401985b108f602ec8d38107003202d40048ccb099e00bc3f08005000609c402f845f1fce0aac1358b408007000402f84d1099e16c423d8003009a0174936808b252e02ac0cd80d9296d001602f84cf0006092c002804d055e117c93682ad03de3bdca68400580be332c22f802b000a389200ec00100be004401985b108f6007405d91a7003202d40048ccb084205e4aeb93030062100425896190ba2565c268926f04e200d43a8901b23e60bc47f382ab0a861fb40b781391f82209c1e08c0b2d7e048c13581c1012d00ce0008019001200cc0bc930300b24e348fa901a8067000405d91a7003202d40048ccb1a3e387401b80331d6238a40388f24806744046fc4011800202d468f8001007e00f405d91a7199600dc00880411bf1004600091a7199600dc01f80bb002200e42d185a91e39004600091a7199600dc01f803d0176041c00c80090022013485981df093e011407f8b91026a2e3c3218032808b00dc01c40118002469c6658037007e00f405d8011007100f60008019001211ec210805102f1004600091a7199603fc00c8271016a00fc05d81070132004424f8135171e2d24328804a8023000400c80bb0012469c1fe837b020e004200cc001017602d400491a708f610b4b7283fd002a00f40579169212e421439d938d0b3258ac9ac84550efe204400c404182924b9c8808e468033187c94d816f003100e675780851d61006608380190dae0a246fc8ccb01fe) (q (ReplayFast.packedGroup 4 0xca948e24800306ac005800f00fe03fc007807f00021354804802d0045002e2d485a31afd001e03f800e800701f40018007001e051c70c800b01e60032005c007001e00a400540038006003a003c00f0052347c0028f991c4e001482483ef000e084a005c0cb1c410026004800f00f600a4002803b0016357c6ad90191a89002e004800f007e0024007807b000a002c0088eaf0a3a3ac2008c00500763af48808f1c80170024007807b000a3c2475584c70031002670e807d000a015c6a4800500fa003c014803b108e414468f92db217e04e425f90b12202388a003c00f008e001670d800f00030004001c0291a3d000603e8017199600dc0d580030016001430985ff0c22001c71380011c3a015c1358073238e01c4b3a883f1c4238a47a48e2312fe006c004400180020012004c00b00221a24002804d0b620a5412d4005800a005c665800704a63822003c0071c49001603e8017199639ac00280131c4d000600380090001004e00b83791995001603e8007002e332c01b80030026389494280690356041c1358015000a2d0c2108f08802b000c30685fb00163d2400e8015003e1582009c07d002e39ac6654005800a59d40098f1c803f005c001806901cd00060188000803b017c00f401b80be040a00ac05f0b15004e02f92128023) (ReplayFast.packedGroup 1 0x1e000c01f807d000a00a400380030001001e03e8ebd1c42000e003800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34293 : (runProg 6 (evenMask 217) (s34293,get4 s34293 0) p34293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h85 h88 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6185 u10 10) u24 24) u74 74) u88 88)
  have u89 := (R (R (R (R Z6186 u10 10) u24 24) u74 74) u88 88)
  have u59 := (R (R (R (R Z6187 u10 10) u24 24) u74 74) u88 88)
  have u123 := (R (R (R (R Z6188 u10 10) u24 24) u74 74) u88 88)
  have u21 := (R (R (R (R (R Z7215 u10 10) u24 24) u74 74) u85 85) u88 88)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3294 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z904,Z4280,Z904,Z904⟩,⟨(R Z1761 u102 102),Z5215,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2578,(R (R Z7196 u10 10) u74 74),Z2578,Z2578⟩⟩,⟨⟨(R u72 Z185 72),Z3508,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4506,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1997 101),Z5661,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2696,(R (R Z7335 u24 24) u88 88),Z2696,Z2696⟩⟩,⟨⟨(R Z586 u10 10),Z3752,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1397 27),Z4668,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2235 44),Z6835,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2847,(R (R Z7648 u24 24) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z744,(R Z4084 u36 36),Z744,Z744⟩,⟨Z1540,Z5022,Z1540,Z1540⟩,⟨Z2415,Z7023,Z2415,Z2415⟩,(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 Z3310 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R Z4332 u36 36),Z929,Z929⟩,⟨Z1845,(R Z5380 u36 36),Z1845,Z1845⟩,⟨Z2594,(R (R (R (R Z7232 u10 10) u24 24) u74 74) u88 88),Z2594,Z2594⟩⟩,⟨⟨Z300,Z3572,Z300,Z300⟩,⟨Z1139,Z4544,Z1139,Z1139⟩,⟨(R u72 Z2056 72),(R Z5779 u36 36),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2754,Z7388,Z2754,Z2754⟩⟩,⟨⟨(R Z643 u5 5),Z3813,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1429 91),Z4720,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2291 37),(R (R Z6906 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z2881 u24 24) u64 64),(R (R Z7675 u24 24) u88 88),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨Z772,Z4116,Z772,Z772⟩,⟨(R u27 Z1564 27),Z5048,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2440 44),Z7058,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z977 91),(R Z4384 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),Z5431,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2647,(R (R Z7254 u10 10) u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u72 Z394 72),Z3639,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1193,(R Z4584 u36 36),Z1193,Z1193⟩,⟨(R u44 Z2118 44),(R (R Z6731 u10 10) u74 74),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2784,Z7447,Z2784,Z2784⟩⟩,⟨⟨Z679,Z3839,Z679,Z679⟩,⟨(R (R Z1499 u85 85) u89 89),Z4937,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2342,Z6928,Z2342,Z2342⟩,⟨(R u57 Z2923 57),Z7756,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4160,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,Z5089,Z1606,Z1606⟩,⟨(R u128 Z2477 128),(R (R Z7114 u24 24) u88 88),(R u128 Z2477 128),(R u128 Z2477 128)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z4452,Z1019,Z1019⟩,⟨(R u37 Z1959 37),(R Z5542 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2678,(R (R Z7285 u10 10) u74 74),Z2678,Z2678⟩⟩,⟨⟨(R u27 Z524 27),Z3691,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4628,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u44 Z2172 44),Z6773,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2811,(R (R Z7509 u24 24) u88 88),Z2811,Z2811⟩⟩,⟨⟨Z717,Z3881,Z717,Z717⟩,⟨Z1516,Z4964,Z1516,Z1516⟩,⟨(R Z2376 u102 102),(R (R Z6977 u24 24) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2953 57),Z7809,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z823 72),Z4210,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5141,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2548,Z7167,Z2548,Z2548⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3298 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,Z4292,Z913,Z913⟩,⟨(R Z1786 u36 36),Z5296,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2582,(R (R (R (R Z7203 u10 10) u24 24) u74 74) u88 88),Z2582,Z2582⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3517,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1095,(R Z4515 u36 36),Z1095,Z1095⟩,⟨Z2009,(R Z5710 u36 36),Z2009,Z2009⟩,⟨Z2700,(R (R Z7340 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3757,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),Z4682,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6870,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2853,(R (R Z7654 u24 24) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z753,Z4092,Z753,Z753⟩,⟨Z1544,Z5029,Z1544,Z1544⟩,⟨Z2421,(R (R Z7037 u10 10) u74 74),Z2421,Z2421⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3314 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,Z4344,Z933,Z933⟩,⟨Z1851,Z5390,Z1851,Z1851⟩,⟨Z2621,(R (R (R (R Z7236 u10 10) u24 24) u74 74) u88 88),Z2621,Z2621⟩⟩,⟨⟨(R Z326 u5 5),Z3589,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4556 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u57 Z2076 57),Z5793,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2764,(R (R Z7424 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z651,Z3820,Z651,Z651⟩,⟨(R u21 Z1449 21),Z4904,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z2310 101),(R (R Z6911 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2886,(R (R Z7680 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z776,Z4126,Z776,Z776⟩,⟨(R u27 Z1571 27),Z5062,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2448 44),(R (R Z7070 u24 24) u88 88),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,Z4398,Z985,Z985⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5452,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2652,(R (R Z7261 u10 10) u74 74),Z2652,Z2652⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3645,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4596,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2129 44),(R (R Z6750 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2792,Z7465,Z2792,Z2792⟩⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,⟨Z1503,Z4945,Z1503,Z1503⟩,⟨(R Z2351 u38 38),Z6940,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2933 121),Z7771,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4168,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5095,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u57 Z2499 57),Z7131,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3446,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,Z4468,Z1031,Z1031⟩,⟨(R u37 Z1969 37),Z5594,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2682,(R (R Z7295 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z546 91),Z3697,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1364 27),Z4640,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2214,Z6787,Z2214,Z2214⟩,⟨Z2819,Z7516,Z2819,Z2819⟩⟩,⟨⟨Z721,Z3886,Z721,Z721⟩,⟨Z1520,Z4984,Z1520,Z1520⟩,⟨(R Z2381 u102 102),Z6982,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2974 121),Z7834,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4222,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5151 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2556,(R (R (R (R Z7176 u10 10) u24 24) u74 74) u88 88),Z2556,Z2556⟩,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3302 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z920,Z4308,Z920,Z920⟩,⟨Z1799,(R Z5353 u36 36),Z1799,Z1799⟩,⟨Z2586,(R (R Z7210 u10 10) u74 74),Z2586,Z2586⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3539,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1103 21),Z4524,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5757 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7353,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z618,Z3780,Z618,Z618⟩,⟨(R u91 Z1421 91),Z4690,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6884 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2857,(R (R Z7658 u24 24) u88 88),Z2857,Z2857⟩⟩,⟨⟨Z759,Z4098,Z759,Z759⟩,⟨Z1548,Z5037,Z1548,Z1548⟩,⟨Z2431,(R (R Z7042 u10 10) u74 74),Z2431,Z2431⟩,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4354,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1860,Z5404,Z1860,Z1860⟩,⟨Z2630,(R (R Z7243 u10 10) u74 74),Z2630,Z2630⟩⟩,⟨⟨(R u72 Z380 72),Z3615,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1147 u88 88),(R Z4566 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2093 121),Z5848,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2774 u38 38),(R (R Z7429 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z666,Z3827,Z666,Z666⟩,⟨(R Z1470 u25 25),Z4914,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2317 101),(R (R Z6915 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2891,Z7691,Z2891,Z2891⟩⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,⟨(R u91 Z1585 91),Z5070,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2463,Z7087,Z2463,Z2463⟩,Z3175⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,Z4422,Z1003,Z1003⟩,⟨(R u101 Z1897 101),(R Z5466 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2660,(R (R Z7269 u10 10) u74 74),Z2660,Z2660⟩⟩,⟨⟨Z406,Z3661,Z406,Z406⟩,⟨(R (R Z1328 u10 10) u25 25),Z4608,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2160,(R (R Z6756 u10 10) u74 74),Z2160,Z2160⟩,⟨(R Z2802 u102 102),Z7480,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z700,Z3864,Z700,Z700⟩,⟨Z1507,Z4949,Z1507,Z1507⟩,⟨Z2356,Z6948,Z2356,Z2356⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7784,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u72 Z811 72),Z4178,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u128 Z1642 128),Z5115,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u121 Z2525 121),Z7142,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3470,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1038 u88 88),Z4480,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1973 37),Z5606,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2688,Z7301,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z557 91),Z3739,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z4650,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6820 u24 24) u88 88),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2830,Z7558,Z2830,Z2830⟩⟩,⟨⟨Z726,Z4058,Z726,Z726⟩,⟨Z1532,Z4995,Z1532,Z1532⟩,⟨Z2392,Z6996,Z2392,Z2392⟩,⟨(R u121 Z2978 121),Z7849,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4242,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5171,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2563,(R (R Z7183 u10 10) u74 74),Z2563,Z2563⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3306 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4320,Z925,Z925⟩,⟨Z1813,(R Z5376 u36 36),Z1813,Z1813⟩,⟨Z2590,(R (R (R (R Z7227 u10 10) u24 24) u74 74) u88 88),Z2590,Z2590⟩⟩,⟨⟨(R u72 Z284 72),Z3564,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1113,Z4532,Z1113,Z1113⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5771 u36 36),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u101 Z2738 101),Z7371,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z628,Z3792,Z628,Z628⟩,⟨(R u91 Z1425 91),Z4704,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2284 37),(R (R Z6901 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2862,(R (R Z7664 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z765,Z4108,Z765,Z765⟩,⟨(R u27 Z1554 27),Z5042,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2435,(R (R Z7049 u10 10) u74 74),Z2435,Z2435⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z967 91),Z4364,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1867,Z5412,Z1867,Z1867⟩,⟨(R Z2642 u123 123),(R (R Z7249 u10 10) u74 74),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u72 Z386 72),Z3632,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u21 Z1164 21),(R Z4575 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2106 121),Z5863,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2779 u38 38),Z7434,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z671,Z3831,Z671,Z671⟩,⟨(R (R Z1494 u85 85) u89 89),Z4922,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2329,Z6921,Z2329,Z2329⟩,⟨(R u128 Z2899 128),Z7736,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z789,(R Z4152 u36 36),Z789,Z789⟩,⟨(R u91 Z1592 91),Z5082,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2470,(R (R Z7109 u24 24) u88 88),Z2470,Z2470⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3388,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1012 u24 24),Z4436,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u101 Z1902 101),(R Z5472 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2674,(R (R Z7280 u10 10) u74 74),Z2674,Z2674⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3668,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1346,Z4620,Z1346,Z1346⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z6761 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨Z2806,(R (R Z7503 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z707,Z3875,Z707,Z707⟩,⟨Z1512,Z4959,Z1512,Z1512⟩,⟨Z2367,(R (R Z6972 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u57 Z2949 57),Z7792,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u72 Z818 72),Z4188,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u128 Z1651 128),Z5125,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2541,Z7159,Z2541,Z2541⟩,Z3202⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3489,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1043 21),Z4492,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1987 101),Z5636,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2692,Z7317,Z2692,Z2692⟩⟩,⟨⟨Z570,Z3746,Z570,Z570⟩,⟨(R u91 Z1390 91),Z4660,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2227 44),(R (R Z6825 u24 24) u88 88),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2839,(R (R Z7643 u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨Z737,Z4072,Z737,Z737⟩,⟨Z1536,(R Z5014 u36 36),Z1536,Z1536⟩,⟨Z2406,Z7005,Z2406,Z2406⟩,(R u121 Z2982 121)⟩,⟨⟨Z894,Z4264,Z894,Z894⟩,⟨Z1752,Z5180,Z1752,Z1752⟩,⟨Z2571,(R (R (R (R Z7190 u10 10) u24 24) u74 74) u88 88),Z2571,Z2571⟩,(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3295 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,Z4284,Z906,Z906⟩,⟨Z1762,Z5261,Z1762,Z1762⟩,⟨Z2579,(R (R Z7197 u10 10) u74 74),Z2579,Z2579⟩⟩,⟨⟨(R u72 Z186 72),Z3509,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4508,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z5691,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2697,(R (R Z7337 u24 24) u88 88),Z2697,Z2697⟩⟩,⟨⟨Z596,Z3753,Z596,Z596⟩,⟨(R u27 Z1398 27),Z4676,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2236 44),Z6844,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2849,(R (R Z7649 u24 24) u88 88),Z2849,Z2849⟩⟩,⟨⟨Z747,Z4086,Z747,Z747⟩,⟨Z1541,Z5023,Z1541,Z1541⟩,⟨Z2416,Z7027,Z2416,Z2416⟩,Z3093⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 Z3311 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,Z4336,Z930,Z930⟩,⟨Z1847,Z5382,Z1847,Z1847⟩,⟨Z2600,(R (R (R (R Z7233 u10 10) u24 24) u74 74) u88 88),Z2600,Z2600⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3574,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1140,Z4546,Z1140,Z1140⟩,⟨(R u72 Z2057 72),(R Z5780 u36 36),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2755,(R (R Z7399 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z645,Z3816,Z645,Z645⟩,⟨(R u91 Z1430 91),Z4724,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2299,(R (R Z6907 u10 10) u74 74),Z2299,Z2299⟩,⟨(R (R Z2883 u24 24) u64 64),(R (R Z7676 u24 24) u88 88),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨Z773,Z4120,Z773,Z773⟩,⟨(R u27 Z1565 27),Z5051,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2442 44),Z7062,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),Z4388,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),Z5432,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2648,(R (R Z7255 u10 10) u74 74),Z2648,Z2648⟩⟩,⟨⟨(R u72 Z397 72),Z3641,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1194,(R Z4588 u36 36),Z1194,Z1194⟩,⟨(R u44 Z2119 44),Z6734,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2786,Z7448,Z2786,Z2786⟩⟩,⟨⟨Z680,Z3840,Z680,Z680⟩,⟨Z1500,(R Z4942 u36 36),Z1500,Z1500⟩,⟨Z2345,Z6932,Z2345,Z2345⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7759,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R Z799 u8 8),Z4162,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1618,Z5090,Z1618,Z1618⟩,⟨(R u128 Z2481 128),(R (R Z7115 u24 24) u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3441,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z4456,Z1025,Z1025⟩,⟨(R u37 Z1960 37),Z5552,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2679,(R (R Z7287 u10 10) u74 74),Z2679,Z2679⟩⟩,⟨⟨(R u27 Z531 27),Z3692,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1357 u74 74) u89 89),Z4632,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u44 Z2175 44),Z6774,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2813,(R (R Z7510 u24 24) u88 88),Z2813,Z2813⟩⟩,⟨⟨(R Z718 u74 74),Z3882,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1517,Z4965,Z1517,Z1517⟩,⟨(R Z2377 u102 102),(R (R Z6978 u24 24) u88 88),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2954 57),Z7810,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z826,(R Z4214 u36 36),Z826,Z826⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5146,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2552,Z7170,Z2552,Z2552⟩,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3299 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z914,Z4296,Z914,Z914⟩,⟨(R Z1787 u36 36),(R Z5317 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2583,(R (R Z7204 u10 10) u74 74),Z2583,Z2583⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3519,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1100 21),(R Z4516 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2011,Z5736,Z2011,Z2011⟩,⟨(R u37 Z2703 37),(R (R Z7341 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3762,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),Z4684,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6871,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2854,(R (R Z7655 u24 24) u88 88),Z2854,Z2854⟩⟩,⟨⟨Z754,Z4094,Z754,Z754⟩,⟨Z1545,Z5032,Z1545,Z1545⟩,⟨Z2427,(R (R Z7038 u10 10) u74 74),Z2427,Z2427⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3315 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,Z4346,Z934,Z934⟩,⟨Z1854,Z5394,Z1854,Z1854⟩,⟨Z2623,(R (R Z7238 u10 10) u74 74),Z2623,Z2623⟩⟩,⟨⟨(R u72 Z331 72),Z3591,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z4560 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u57 Z2080 57),Z5799,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2766,(R (R Z7425 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨Z657,Z3823,Z657,Z657⟩,⟨(R u21 Z1455 21),Z4906,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2311 101),(R (R Z6912 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u128 Z2887 128),(R (R Z7682 u24 24) u88 88),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z777,Z4128,Z777,Z777⟩,⟨(R u27 Z1572 27),Z5064,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2450,Z7072,Z2450,Z2450⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3376,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z4400,Z989,Z989⟩,⟨(R u101 Z1894 101),Z5462,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2654,(R (R Z7266 u10 10) u74 74),Z2654,Z2654⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3647,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4598,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2131 44),(R (R (R (R Z6752 u10 10) u24 24) u74 74) u88 88),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2794,Z7474,Z2794,Z2794⟩⟩,⟨⟨Z687,Z3860,Z687,Z687⟩,⟨Z1504,Z4946,Z1504,Z1504⟩,⟨(R Z2353 u38 38),Z6942,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2939 121),Z7773,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u72 Z805 72),Z4172,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5096,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u121 Z2516 121),Z7132,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3447,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z4470,Z1035,Z1035⟩,⟨(R u37 Z1970 37),Z5596,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2685,Z7296,Z2685,Z2685⟩⟩,⟨⟨(R u91 Z548 91),Z3726,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1371 27),Z4642,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6794 u24 24) u88 88),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2824,Z7528,Z2824,Z2824⟩⟩,⟨⟨(R Z722 u74 74),Z4050,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1528,Z4985,Z1528,Z1528⟩,⟨Z2382,Z6986,Z2382,Z2382⟩,⟨(R u121 Z2975 121),Z7837,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4226,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5153 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2557,(R (R Z7177 u10 10) u74 74),Z2557,Z2557⟩,(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3303 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4312,Z921,Z921⟩,⟨Z1801,(R Z5363 u36 36),Z1801,Z1801⟩,⟨Z2587,(R (R Z7211 u10 10) u74 74),Z2587,Z2587⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3540,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1104 21),Z4526,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5758 u36 36),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u101 Z2729 101),Z7356,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z621,Z3784,Z621,Z621⟩,⟨(R u91 Z1422 91),Z4692,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,Z6887,Z2276,Z2276⟩,⟨Z2858,(R (R Z7661 u24 24) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z760,Z4100,Z760,Z760⟩,⟨Z1549,Z5038,Z1549,Z1549⟩,⟨Z2432,(R (R Z7043 u10 10) u74 74),Z2432,Z2432⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z945 27),Z4355,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1863,Z5405,Z1863,Z1863⟩,⟨Z2632,(R (R Z7244 u10 10) u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z381 72),Z3616,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1148,(R Z4568 u36 36),Z1148,Z1148⟩,⟨(R u121 Z2096 121),Z5853,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2776 u38 38),(R (R Z7430 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z668,Z3828,Z668,Z668⟩,⟨Z1476,Z4915,Z1476,Z1476⟩,⟨(R u101 Z2320 101),Z6917,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u128 Z2893 128),Z7693,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z783,Z4144,Z783,Z783⟩,⟨(R u91 Z1586 91),Z5072,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u128 Z2464 128),Z7090,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3178⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3384,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1005,Z4424,Z1005,Z1005⟩,⟨(R u101 Z1898 101),(R Z5468 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2662,(R (R Z7270 u10 10) u74 74),Z2662,Z2662⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3663,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R Z1329 u25 25),Z4610,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2164 u108 108),(R (R Z6758 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2803 u102 102),Z7481,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z701,Z3866,Z701,Z701⟩,⟨Z1508,Z4953,Z1508,Z1508⟩,⟨Z2361,Z6951,Z2361,Z2361⟩,⟨Z2946,Z7787,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z812 72),Z4180,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1644,Z5116,Z1644,Z1644⟩,⟨(R u121 Z2529 121),Z7148,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3472,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1039,Z4484,Z1039,Z1039⟩,⟨(R u37 Z1974 37),(R Z5608 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2689,Z7303,Z2689,Z2689⟩⟩,⟨⟨(R u91 Z558 91),Z3742,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z4652,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2222 u123 123),(R (R Z6821 u24 24) u88 88),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2833,(R (R Z7637 u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨Z728,Z4060,Z728,Z728⟩,⟨Z1533,Z4998,Z1533,Z1533⟩,⟨Z2401,Z6997,Z2401,Z2401⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4246,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5176,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2565,(R (R Z7184 u10 10) u74 74),Z2565,Z2565⟩,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3307 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4324,Z926,Z926⟩,⟨Z1814,(R Z5377 u36 36),Z1814,Z1814⟩,⟨Z2591,(R (R (R (R Z7228 u10 10) u24 24) u74 74) u88 88),Z2591,Z2591⟩⟩,⟨⟨(R u72 Z285 72),Z3566,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1114,Z4536,Z1114,Z1114⟩,⟨(R u72 Z2044 72),(R Z5774 u36 36),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u101 Z2740 101),Z7383,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z639 u5 5),Z3799,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1426 91),Z4708,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2285 37),(R (R Z6902 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2865,(R (R Z7665 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨Z768,Z4110,Z768,Z768⟩,⟨(R u27 Z1558 27),Z5043,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2436 44),(R (R Z7050 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z970 91),Z4368,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1868 u108 108),Z5418,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2644 u123 123),(R (R Z7251 u10 10) u74 74),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u72 Z388 72),Z3633,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1167,(R Z4576 u36 36),Z1167,Z1167⟩,⟨(R u121 Z2109 121),(R (R Z6714 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2780,Z7438,Z2780,Z2780⟩⟩,⟨⟨Z673,Z3832,Z673,Z673⟩,⟨(R (R Z1495 u85 85) u89 89),Z4926,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2333,Z6923,Z2333,Z2333⟩,⟨(R u128 Z2902 128),Z7744,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z790,Z4154,Z790,Z790⟩,⟨(R u91 Z1596 91),Z5083,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u128 Z2471 128),(R (R Z7110 u24 24) u88 88),(R u128 Z2471 128),(R u128 Z2471 128)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3390,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1014 u24 24),Z4440,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1903 101),Z5490,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2675,(R (R Z7281 u10 10) u74 74),Z2675,Z2675⟩⟩,⟨⟨Z512,Z3670,Z512,Z512⟩,⟨Z1348,Z4622,Z1348,Z1348⟩,⟨(R Z2168 u74 74),(R (R Z6762 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2807,(R (R Z7504 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z711,Z3876,Z711,Z711⟩,⟨Z1513,Z4960,Z1513,Z1513⟩,⟨Z2368,(R (R Z6973 u24 24) u88 88),Z2368,Z2368⟩,⟨(R u57 Z2950 57),Z7794,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z820 72),Z4192,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1653 u88 88),Z5127,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2542,Z7160,Z2542,Z2542⟩,Z3203⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3491,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u21 Z1044 21),Z4496,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1988 101),Z5648,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2693,(R (R Z7332 u24 24) u88 88),Z2693,Z2693⟩⟩,⟨⟨(R u44 Z574 44),Z3747,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4662,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u44 Z2229 44),(R (R Z6826 u24 24) u88 88),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2841,(R (R Z7644 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z739,Z4078,Z739,Z739⟩,⟨Z1537,(R Z5017 u36 36),Z1537,Z1537⟩,⟨Z2409,Z7010,Z2409,Z2409⟩,Z3052⟩,⟨⟨Z896,Z4268,Z896,Z896⟩,⟨Z1753,Z5183,Z1753,Z1753⟩,⟨Z2573,(R (R Z7191 u10 10) u74 74),Z2573,Z2573⟩,(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3296 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,Z4286,Z910,Z910⟩,⟨(R Z1763 u102 102),(R Z5273 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2580,(R (R Z7198 u10 10) u74 74),Z2580,Z2580⟩⟩,⟨⟨Z187,Z3510,Z187,Z187⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4512,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1999 101),Z5703,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2698,(R (R Z7338 u24 24) u88 88),Z2698,Z2698⟩⟩,⟨⟨Z608,Z3754,Z608,Z608⟩,⟨(R u27 Z1399 27),Z4678,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2239 44),Z6850,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2850,(R (R Z7650 u24 24) u88 88),Z2850,Z2850⟩⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,⟨Z1542,Z5025,Z1542,Z1542⟩,⟨Z2418,Z7032,Z2418,Z2418⟩,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3312 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z4340,Z931,Z931⟩,⟨Z1848,Z5383,Z1848,Z1848⟩,⟨Z2606,(R (R (R (R Z7234 u10 10) u24 24) u74 74) u88 88),Z2606,Z2606⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3575,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1141,Z4548,Z1141,Z1141⟩,⟨(R Z2058 u102 102),(R Z5783 u36 36),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2758,Z7408,Z2758,Z2758⟩⟩,⟨⟨Z647,Z3817,Z647,Z647⟩,⟨Z1446,Z4728,Z1446,Z1446⟩,⟨(R u101 Z2304 101),(R (R Z6908 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z2884 u24 24) u64 64),(R (R Z7678 u24 24) u88 88),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨Z774,Z4122,Z774,Z774⟩,⟨(R u27 Z1566 27),Z5052,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2444,Z7064,Z2444,Z2444⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z980 91),Z4390,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1882 37),Z5441,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2649,(R (R Z7257 u10 10) u74 74),Z2649,Z2649⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3642,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4592,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2122,(R (R Z6736 u24 24) u88 88),Z2122,Z2122⟩,⟨Z2788,Z7455,Z2788,Z2788⟩⟩,⟨⟨Z681,Z3854,Z681,Z681⟩,⟨Z1501,Z4943,Z1501,Z1501⟩,⟨Z2348,(R (R Z6934 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u121 Z2931 121),Z7760,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4164,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5091,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2483 u108 108),(R (R Z7116 u24 24) u88 88),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3443,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1029,Z4460,Z1029,Z1029⟩,⟨(R u37 Z1961 37),Z5587,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2680,(R (R Z7288 u10 10) u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u91 Z541 91),Z3694,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1358 u74 74) u89 89),Z4636,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2207,Z6775,Z2207,Z2207⟩,⟨Z2815,Z7512,Z2815,Z2815⟩⟩,⟨⟨(R Z719 u74 74),Z3883,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1518,(R Z4969 u36 36),Z1518,Z1518⟩,⟨(R Z2379 u102 102),(R (R Z6979 u24 24) u88 88),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z2956 57),Z7813,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z830,(R Z4216 u36 36),Z830,Z830⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5149 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2553,(R (R Z7173 u10 10) u74 74),Z2553,Z2553⟩,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3300 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,Z4300,Z916,Z916⟩,⟨(R Z1788 u36 36),Z5323,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2584,(R (R Z7205 u10 10) u74 74),Z2584,Z2584⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3524,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1101 21),Z4520,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2019,Z5748,Z2019,Z2019⟩,⟨(R u37 Z2708 37),Z7343,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z616 u108 108),Z3763,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1403 27),Z4686,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2246 44),Z6874,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2855,(R (R Z7656 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z755,Z4095,Z755,Z755⟩,⟨Z1546,Z5033,Z1546,Z1546⟩,⟨Z2429,(R (R Z7039 u10 10) u74 74),Z2429,Z2429⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3316 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z4348,Z935,Z935⟩,⟨Z1856,Z5400,Z1856,Z1856⟩,⟨Z2626,(R (R Z7240 u10 10) u74 74),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z334 72),Z3613,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z4562 u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u57 Z2083 57),Z5820,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2768,(R (R Z7426 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z660,Z3824,Z660,Z660⟩,⟨(R u21 Z1461 21),Z4910,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2313 101),(R (R Z6913 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2888,(R (R Z7683 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,⟨(R u91 Z1580 91),Z5065,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2453 44),(R (R Z7083 u24 24) u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3166⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,Z4412,Z992,Z992⟩,⟨(R u101 Z1895 101),(R Z5464 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2656,(R (R Z7267 u10 10) u74 74),Z2656,Z2656⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3649,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R Z1199 u88 88),Z4600,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2134,(R (R Z6754 u10 10) u74 74),Z2134,Z2134⟩,⟨Z2797,Z7475,Z2797,Z2797⟩⟩,⟨⟨Z691,Z3861,Z691,Z691⟩,⟨Z1505,Z4947,Z1505,Z1505⟩,⟨(R Z2354 u38 38),Z6943,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2940 121),Z7774,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z806,Z4174,Z806,Z806⟩,⟨(R (R Z1632 u24 24) u64 64),Z5098,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u121 Z2519 121),Z7133,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),Z4472,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1971 37),Z5601,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2686,Z7297,Z2686,Z2686⟩⟩,⟨⟨(R u91 Z550 91),Z3727,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4644,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6803,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2827,Z7536,Z2827,Z2827⟩⟩,⟨⟨(R Z723 u74 74),Z4052,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1529,Z4987,Z1529,Z1529⟩,⟨Z2388,Z6988,Z2388,Z2388⟩,⟨(R u121 Z2976 121),Z7843,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4230,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5154 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2558,(R (R Z7179 u10 10) u74 74),Z2558,Z2558⟩,(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3304 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z4314,Z922,Z922⟩,⟨Z1811,(R Z5373 u36 36),Z1811,Z1811⟩,⟨Z2588,(R (R Z7212 u10 10) u74 74),Z2588,Z2588⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3543,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1105 21),Z4528,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5760 u36 36),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u101 Z2732 101),Z7357,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z622,Z3786,Z622,Z622⟩,⟨(R u91 Z1423 91),Z4696,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2278 37),(R (R Z6889 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2859,(R (R Z7662 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z761,Z4104,Z761,Z761⟩,⟨Z1550,Z5039,Z1550,Z1550⟩,⟨Z2433,(R (R Z7047 u10 10) u74 74),Z2433,Z2433⟩,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z35,Z3326,Z35,Z35⟩,⟨(R u27 Z954 27),Z4356,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1865 u108 108),Z5408,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2639,(R (R Z7245 u10 10) u74 74),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z383 72),Z3619,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u21 Z1160 21),(R Z4572 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2100 121),Z5854,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2777 u38 38),(R (R Z7431 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z669,Z3829,Z669,Z669⟩,⟨Z1483,Z4917,Z1483,Z1483⟩,⟨(R u101 Z2322 101),Z6918,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u128 Z2896 128),Z7703,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z784,Z4148,Z784,Z784⟩,⟨(R u91 Z1590 91),(R Z5078 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2465,Z7092,Z2465,Z2465⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,Z4428,Z1009,Z1009⟩,⟨(R u101 Z1899 101),(R Z5469 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2665,(R (R Z7278 u10 10) u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z443 65),Z3665,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1330 u10 10) u25 25),Z4612,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z6759 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R Z2804 u102 102),(R (R Z7501 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z705,Z3868,Z705,Z705⟩,⟨Z1509,(R Z4956 u36 36),Z1509,Z1509⟩,⟨Z2362,Z6956,Z2362,Z2362⟩,⟨(R u57 Z2947 57),Z7788,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 Z814 72),Z4184,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u128 Z1645 128),(R Z5117 u36 36),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u121 Z2532 121),Z7149,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3475,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1040 u88 88),Z4488,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1985 101),(R Z5610 u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2690,(R (R Z7308 u24 24) u88 88),Z2690,Z2690⟩⟩,⟨⟨Z560,Z3743,Z560,Z560⟩,⟨(R u91 Z1387 91),Z4658,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2224 44),(R (R Z6823 u24 24) u88 88),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2836,(R (R Z7638 u24 24) u88 88),Z2836,Z2836⟩⟩,⟨⟨Z729,Z4064,Z729,Z729⟩,⟨Z1534,Z5005,Z1534,Z1534⟩,⟨Z2403,Z7003,Z2403,Z2403⟩,(R u121 Z2980 121)⟩,⟨⟨Z883,Z4250,Z883,Z883⟩,⟨(R (R Z1735 u36 36) u38 38),Z5177,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2568,(R (R Z7185 u10 10) u74 74),Z2568,Z2568⟩,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3308 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,Z4328,Z927,Z927⟩,⟨Z1815,(R Z5378 u36 36),Z1815,Z1815⟩,⟨Z2592,(R (R (R (R Z7229 u10 10) u24 24) u74 74) u88 88),Z2592,Z2592⟩⟩,⟨⟨(R u72 Z287 72),Z3569,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1115,Z4540,Z1115,Z1115⟩,⟨(R u72 Z2046 72),(R Z5775 u36 36),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R Z2748 u85 85),Z7384,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z640 u5 5),Z3810,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1427 91),Z4712,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2287 37),(R (R Z6903 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2871,(R (R Z7673 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z770,Z4112,Z770,Z770⟩,⟨(R u27 Z1559 27),Z5044,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2437,(R (R Z7051 u10 10) u74 74),Z2437,Z2437⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4372,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1869 u108 108),(R Z5421 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2645 u123 123),(R (R Z7252 u10 10) u74 74),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u72 Z390 72),Z3635,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1168,(R Z4580 u36 36),Z1168,Z1168⟩,⟨Z2112,(R (R Z6719 u24 24) u88 88),Z2112,Z2112⟩,⟨Z2781,Z7439,Z2781,Z2781⟩⟩,⟨⟨Z674,Z3835,Z674,Z674⟩,⟨(R Z1496 u89 89),Z4930,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,⟨(R Z2908 u88 88),Z7754,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z793,Z4156,Z793,Z793⟩,⟨(R u91 Z1597 91),Z5084,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2475 128),(R (R Z7112 u24 24) u88 88),(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3401,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1015 u24 24),Z4446,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5495,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2676,(R (R Z7283 u10 10) u74 74),Z2676,Z2676⟩⟩,⟨⟨(R u27 Z518 27),Z3689,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1351,Z4624,Z1351,Z1351⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z6767 u24 24) u88 88),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2808,(R (R Z7506 u24 24) u88 88),Z2808,Z2808⟩⟩,⟨⟨Z712,Z3879,Z712,Z712⟩,⟨Z1514,Z4962,Z1514,Z1514⟩,⟨Z2371,(R (R Z6974 u24 24) u88 88),Z2371,Z2371⟩,⟨(R u57 Z2951 57),Z7804,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u72 Z821 72),Z4198,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1659,Z5131,Z1659,Z1659⟩,⟨Z2545,Z7164,Z2545,Z2545⟩,Z3204⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3495,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u21 Z1046 21),Z4500,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1995 101),Z5656,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2694,(R (R Z7333 u24 24) u88 88),Z2694,Z2694⟩⟩,⟨⟨Z582,Z3749,Z582,Z582⟩,⟨Z1394,Z4664,Z1394,Z1394⟩,⟨(R u44 Z2230 44),(R (R Z6827 u24 24) u88 88),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2843,(R (R Z7646 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z740,Z4080,Z740,Z740⟩,⟨Z1538,(R Z5020 u36 36),Z1538,Z1538⟩,⟨Z2411,Z7012,Z2411,Z2411⟩,(R (R Z3074 u59 59) u64 64)⟩,⟨⟨Z898,Z4272,Z898,Z898⟩,⟨(R Z1759 u102 102),Z5184,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2574,(R (R Z7193 u10 10) u74 74),Z2574,Z2574⟩,(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3297 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,Z4290,Z911,Z911⟩,⟨Z1765,Z5294,Z1765,Z1765⟩,⟨Z2581,(R (R Z7199 u10 10) u74 74),Z2581,Z2581⟩⟩,⟨⟨Z191,Z3512,Z191,Z191⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4514 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z2000 101),(R Z5708 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2699,(R (R Z7339 u24 24) u88 88),Z2699,Z2699⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3756,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1400 27),Z4680,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2242 44),Z6851,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2852,(R (R Z7652 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z752,Z4090,Z752,Z752⟩,⟨Z1543,Z5026,Z1543,Z1543⟩,⟨Z2420,Z7034,Z2420,Z2420⟩,(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3313 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,Z4342,Z932,Z932⟩,⟨Z1850,Z5387,Z1850,Z1850⟩,⟨(R Z2616 u59 59),(R (R (R (R Z7235 u10 10) u24 24) u74 74) u88 88),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3579,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4552,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z5789,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2762,(R (R Z7423 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z648,Z3818,Z648,Z648⟩,⟨Z1447,Z4732,Z1447,Z1447⟩,⟨(R u101 Z2307 101),(R (R Z6909 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z2885 u24 24) u64 64),(R (R Z7679 u24 24) u88 88),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨Z775,Z4124,Z775,Z775⟩,⟨(R u27 Z1570 27),Z5053,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2446 44),Z7065,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z982 91),Z4394,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z5443,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2651,(R (R Z7259 u10 10) u74 74),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z401 72),Z3644,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4594,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2128 44),(R (R Z6748 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2790,Z7462,Z2790,Z2790⟩⟩,⟨⟨Z685,Z3858,Z685,Z685⟩,⟨Z1502,Z4944,Z1502,Z1502⟩,⟨(R Z2350 u38 38),Z6935,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2932 121),Z7761,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4166,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1629 u64 64),(R Z5092 u36 36),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u57 Z2490 57),Z7124,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3445,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,Z4464,Z1030,Z1030⟩,⟨(R u37 Z1962 37),Z5591,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2681,(R (R Z7290 u10 10) u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z544 91),Z3696,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),Z4638,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2211,Z6782,Z2211,Z2211⟩,⟨Z2817,Z7513,Z2817,Z2817⟩⟩,⟨⟨(R Z720 u74 74),Z3884,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1519,Z4972,Z1519,Z1519⟩,⟨(R Z2380 u102 102),(R (R Z6980 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2973 121),Z7833,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4218,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5150 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2554,(R (R Z7174 u10 10) u74 74),Z2554,Z2554⟩,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3301 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z918,Z4304,Z918,Z918⟩,⟨Z1791,(R Z5342 u36 36),Z1791,Z1791⟩,⟨Z2585,(R (R Z7209 u10 10) u74 74),Z2585,Z2585⟩⟩,⟨⟨Z247,Z3525,Z247,Z247⟩,⟨(R u21 Z1102 21),Z4522,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5754 u36 36),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7347,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3776,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1404 27),Z4688,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6878,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2856,(R (R Z7657 u24 24) u88 88),Z2856,Z2856⟩⟩,⟨⟨Z757,Z4096,Z757,Z757⟩,⟨Z1547,Z5036,Z1547,Z1547⟩,⟨Z2430,(R (R (R (R Z7041 u10 10) u24 24) u74 74) u88 88),Z2430,Z2430⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z4350,Z936,Z936⟩,⟨Z1857,Z5403,Z1857,Z1857⟩,⟨Z2627,(R (R Z7242 u10 10) u74 74),Z2627,Z2627⟩⟩,⟨⟨Z352,Z3614,Z352,Z352⟩,⟨(R Z1146 u85 85),(R Z4564 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2086,Z5843,Z2086,Z2086⟩,⟨Z2771,(R (R Z7428 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z665,Z3825,Z665,Z665⟩,⟨(R u21 Z1467 21),(R Z4911 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2316 101),(R (R Z6914 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u128 Z2890 128),(R (R Z7685 u24 24) u88 88),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z780,Z4140,Z780,Z780⟩,⟨(R u91 Z1584 91),Z5066,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2459 u64 64),Z7085,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3167⟩⟩,⟨⟨⟨Z88,Z3380,Z88,Z88⟩,⟨Z999,Z4416,Z999,Z999⟩,⟨(R u101 Z1896 101),(R Z5465 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2658,(R (R Z7268 u10 10) u74 74),Z2658,Z2658⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z3651,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1307,Z4604,Z1307,Z1307⟩,⟨Z2148,(R (R Z6755 u10 10) u74 74),Z2148,Z2148⟩,⟨(R Z2800 u102 102),Z7479,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z699,Z3862,Z699,Z699⟩,⟨Z1506,Z4948,Z1506,Z1506⟩,⟨(R Z2355 u38 38),(R (R Z6947 u24 24) u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2942 121),Z7783,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4176,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1635,Z5100,Z1635,Z1635⟩,⟨(R u121 Z2523 121),Z7140,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨Z141,Z3469,Z141,Z141⟩,⟨(R Z1037 u88 88),(R Z4476 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1972 37),Z5604,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2687,Z7299,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z554 91),Z3729,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z4648,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6819 u24 24) u88 88),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2829,Z7540,Z2829,Z2829⟩⟩,⟨⟨Z724,Z4054,Z724,Z724⟩,⟨Z1531,Z4988,Z1531,Z1531⟩,⟨Z2389,Z6992,Z2389,Z2389⟩,⟨(R u121 Z2977 121),Z7846,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4232,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,Z5165,Z1712,Z1712⟩,⟨Z2560,(R (R Z7182 u10 10) u74 74),Z2560,Z2560⟩,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3305 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z4318,Z924,Z924⟩,⟨Z1812,(R Z5375 u36 36),Z1812,Z1812⟩,⟨Z2589,(R (R Z7213 u10 10) u74 74),Z2589,Z2589⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3563,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1112,Z4530,Z1112,Z1112⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z5770 u36 36),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u101 Z2734 101),Z7364,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z625,Z3789,Z625,Z625⟩,⟨(R u91 Z1424 91),Z4700,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2281 37),Z6891,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2860,(R (R Z7663 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z764,Z4106,Z764,Z764⟩,⟨Z1552,Z5041,Z1552,Z1552⟩,⟨Z2434,(R (R Z7048 u10 10) u74 74),Z2434,Z2434⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z964 91),Z4360,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1866 u108 108),Z5409,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2641 u123 123),(R (R Z7246 u10 10) u74 74),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u72 Z384 72),Z3620,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u21 Z1162 21),(R Z4574 u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2102 121),Z5857,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2778 u38 38),(R (R Z7432 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z670,Z3830,Z670,Z670⟩,⟨Z1489,Z4919,Z1489,Z1489⟩,⟨Z2325,(R (R Z6920 u24 24) u88 88),Z2325,Z2325⟩,⟨Z2897,Z7719,Z2897,Z2897⟩⟩,⟨⟨Z787,(R Z4150 u36 36),Z787,Z787⟩,⟨(R u91 Z1591 91),Z5081,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u128 Z2469 128),(R (R Z7108 u24 24) u88 88),(R u128 Z2469 128),(R u128 Z2469 128)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3386,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1011 u24 24),(R Z4432 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1901 101),(R Z5470 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2668 u36 36),(R (R Z7279 u10 10) u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z450 65),Z3666,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,Z4616,Z1344,Z1344⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6760 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2805 u102 102),(R (R Z7502 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z706,Z3874,Z706,Z706⟩,⟨Z1511,Z4958,Z1511,Z1511⟩,⟨Z2365,(R (R Z6971 u24 24) u88 88),Z2365,Z2365⟩,⟨(R u57 Z2948 57),Z7789,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u72 Z817 72),Z4186,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u128 Z1648 128),Z5120,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2537,Z7158,Z2537,Z2537⟩,Z3201⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3488,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1041 u88 88),Z4490,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1986 101),Z5634,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2691,Z7312,Z2691,Z2691⟩⟩,⟨⟨Z565,Z3745,Z565,Z565⟩,⟨(R u91 Z1388 91),Z4659,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2226 44),(R (R Z6824 u24 24) u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2837,(R (R Z7640 u24 24) u88 88),Z2837,Z2837⟩⟩,⟨⟨Z733,Z4066,Z733,Z733⟩,⟨Z1535,(R Z5012 u36 36),Z1535,Z1535⟩,⟨Z2404,Z7004,Z2404,Z2404⟩,(R u121 Z2981 121)⟩,⟨⟨Z887,Z4256,Z887,Z887⟩,⟨(R Z1737 u38 38),Z5179,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2570,(R (R Z7186 u10 10) u74 74),Z2570,Z2570⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3309 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,(R Z4330 u36 36),Z928,Z928⟩,⟨Z1817,(R Z5379 u36 36),Z1817,Z1817⟩,⟨Z2593,(R (R (R (R Z7230 u10 10) u24 24) u74 74) u88 88),Z2593,Z2593⟩⟩,⟨⟨(R Z298 u102 102),Z3570,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1138,Z4542,Z1138,Z1138⟩,⟨(R u72 Z2055 72),(R Z5776 u36 36),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2753,Z7385,Z2753,Z2753⟩⟩,⟨⟨(R Z642 u5 5),Z3811,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1428 91),Z4716,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2290 37),(R (R (R (R Z6905 u10 10) u24 24) u74 74) u88 88),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z2880 u64 64),(R (R Z7674 u24 24) u88 88),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z771,Z4114,Z771,Z771⟩,⟨(R u27 Z1560 27),Z5047,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2439,(R (R Z7056 u24 24) u88 88),Z2439,Z2439⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z973 91),(R Z4383 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1870 u108 108),Z5429,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2646 u123 123),(R (R Z7253 u10 10) u74 74),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u72 Z392 72),Z3637,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1173 u24 24),(R Z4582 u36 36),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2117,Z6726,Z2117,Z2117⟩,⟨Z2783,Z7440,Z2783,Z2783⟩⟩,⟨⟨Z675,Z3837,Z675,Z675⟩,⟨(R (R Z1498 u85 85) u89 89),Z4933,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2341,Z6927,Z2341,Z2341⟩,⟨(R u57 Z2915 57),Z7755,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z796,Z4158,Z796,Z796⟩,⟨(R u91 Z1598 91),Z5085,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2476,(R (R Z7113 u24 24) u88 88),Z2476,Z2476⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3403,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z4448,Z1018,Z1018⟩,⟨Z1958,Z5499,Z1958,Z1958⟩,⟨Z2677,(R (R Z7284 u10 10) u74 74),Z2677,Z2677⟩⟩,⟨⟨(R u27 Z522 27),Z3690,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1355 u89 89),Z4626,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2170,Z6768,Z2170,Z2170⟩,⟨Z2810,(R (R Z7507 u24 24) u88 88),Z2810,Z2810⟩⟩,⟨⟨Z713,Z3880,Z713,Z713⟩,⟨Z1515,Z4963,Z1515,Z1515⟩,⟨Z2374,(R (R Z6976 u24 24) u88 88),Z2374,Z2374⟩,⟨(R u57 Z2952 57),Z7805,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z822,Z4204,Z822,Z822⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5136,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2547,Z7165,Z2547,Z2547⟩,Z3209⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3496,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4504,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z5659,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2695,(R (R Z7334 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u44 Z583 44),Z3750,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1395 27),Z4666,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2233 44),Z6833,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2845,(R (R Z7647 u24 24) u88 88),Z2845,Z2845⟩⟩,⟨⟨Z742,(R Z4082 u36 36),Z742,Z742⟩,⟨Z1539,Z5021,Z1539,Z1539⟩,⟨Z2414,Z7022,Z2414,Z2414⟩,(R u128 Z3089 128)⟩,⟨⟨Z901,(R Z4276 u36 36),Z901,Z901⟩,⟨(R Z1760 u102 102),Z5187,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2577,(R (R Z7194 u10 10) u74 74),Z2577,Z2577⟩,(R u128 Z3293 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34293 ok34293)
