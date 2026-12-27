import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s31247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 101716705222821) (lf 125358554284132) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602263833815416992) (lf 8707908112678497615880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16175194345)) (node (node (lf 11544002701) (lf 139649252048936) (lf 11544002701) (lf 11544002701)) (node (lf 61026049777679) (lf 999873892053663752) (lf 61026049777679) (lf 61026049777679)) (node (lf 8389402653) (lf 6936669404126758780942) (lf 8389402653) (lf 8389402653)) (lf 1153058410315186360)) (node (node (lf 85232590957988797898440714) (lf 954857689203441688) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12685058213) (lf 1112479278651703328) (lf 12685058213) (lf 12685058213)) (node (lf 1099005867797004452) (lf 8781650062872800903194) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 70926621089889)) (node (node (lf 53330676293663) (lf 9150620980841263448104) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665325) (lf 1071986465699643500) (lf 103916399665325) (lf 103916399665325)) (node (lf 68727060930661) (lf 9445732861622180626480) (lf 68727060930661) (lf 68727060930661)) (lf 3178801))) (node (node (node (lf 2483101701) (lf 116558701756427) (lf 2483101701) (lf 2483101701)) (node (lf 11745468579) (lf 1080987070099226720) (lf 11745468579) (lf 11745468579)) (node (lf 745551) (lf 5903651734897633214476) (lf 745551) (lf 745551)) (lf 2023669)) (node (node (lf 1728659) (lf 136351119769646) (lf 1728659) (lf 1728659)) (node (lf 16040452239) (lf 720652909616037900) (lf 16040452239) (lf 16040452239)) (node (lf 123710025162911) (lf 8707601871202370748430) (lf 123710025162911) (lf 123710025162911)) (lf 70926889492541)) (node (node (lf 1946378253) (lf 9371810766343270563868) (lf 1946378253) (lf 1946378253)) (node (lf 2023591) (lf 1153057305031344160) (lf 2023591) (lf 2023591)) (node (lf 66528037642343) (lf 8560081971703559094304) (lf 66528037642343) (lf 66528037642343)) (lf 141304224686273)) (node (node (lf 1008894837821505688) (lf 9298023798844391161900) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401697964) (lf 5903597689503081414664) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104396091565) (lf 8707908159957497610334) (lf 139104396091565) (lf 139104396091565)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 13423050780) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 9150621013826612281444) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 9445453618654073847820) (lf 14698586323) (lf 14698586323)) (lf 8121131061)) (node (node (lf 954862087250788484) (lf 136352327729216) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 91882494649641645491191848) (lf 806229005224329230) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1056865) (lf 8781650056275731136526) (lf 1056865) (lf 1056865)) (lf 1139548161054703804)) (node (node (lf 12684861581) (lf 9150359772062875484200) (lf 12684861581) (lf 12684861581)) (node (lf 12416524441) (lf 846775148047990832) (lf 12416524441) (lf 12416524441)) (node (lf 132506789404873) (lf 8781713116566119088160) (lf 132506789404873) (lf 132506789404873)) (lf 3178761)) (node (node (lf 125906229436579) (lf 9371972904725949218860) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 8781343808202534502408) (lf 12819325103) (lf 12819325103)) (lf 110620845065368920025317422) (lf 3227993))) (node (node (node (lf 900812293645844612) (lf 131951999451166) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906349229) (lf 693629117391912968) (lf 15906349229) (lf 15906349229)) (node (lf 189122443132952) (lf 8707709956493916209164) (lf 189122443132952) (lf 189122443132952)) (lf 974951)) (node (node (lf 31338296188937) (lf 126458870415456) (lf 31338296188937) (lf 31338296188937)) (node (lf 1080969475564863656) (lf 1112477079225761818) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7315693667) (lf 8191093043734633545754) (lf 7315693667) (lf 7315693667)) (lf 70927023841401)) (node (node (lf 122606352326799) (lf 1117002670025932840) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311931) (lf 1062952873400696883) (lf 68723839311931) (lf 68723839311931)) (node (lf 9150666052578913616040) (lf 8781650068370359042084) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162395)) (node (node (lf 15503515811) (lf 9298185932829023305780) (lf 15503515811) (lf 15503515811)) (node (lf 106115691323553) (lf 9445471630853560107016) (lf 106115691323553) (lf 106115691323553)) (lf 1974385) (lf 3211625)))) (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 128105521160357) (lf 1035953272043389028) (lf 128105521160357) (lf 128105521160357)) (node (lf 21744091140) (lf 9445795890026731372552) (lf 21744091140) (lf 21744091140)) (lf 16175194289)) (node (node (lf 9961593097067773902854) (lf 14228488236) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819243183) (lf 1062947927477813256) (lf 12819243183) (lf 12819243183)) (node (lf 191323345469468) (lf 9445426598155821203470) (lf 191323345469468) (lf 191323345469468)) (lf 17114833147)) (node (node (lf 120409073885339) (lf 954855490448588828) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515699) (lf 846775146974248992) (lf 1515699) (lf 1515699)) (node (lf 13208400238713586335782) (lf 9445777885523826507802) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 116061638501487749844697152)) (node (node (lf 10625756967207516225564) (lf 9298275998224501112872) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 5239505895649074839560) (lf 139100906021021) (lf 139100906021021)) (node (lf 13429788193594314408036) (lf 8781713125362212110384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375413))) (node (node (node (lf 303109) (lf 92369177608216) (lf 303109) (lf 303109)) (node (lf 15772115117) (lf 1135032464651026532) (lf 15772115117) (lf 15772115117)) (node (lf 1925339) (lf 8191048000041778364428) (lf 1925339) (lf 1925339)) (lf 2007219)) (node (node (lf 12147957907) (lf 13423247412) (lf 12147957907) (lf 12147957907)) (node (lf 1450033) (lf 806234502648332300) (lf 1450033) (lf 1450033)) (node (lf 140202699612319) (lf 8191147080333092323342) (lf 140202699612319) (lf 140202699612319)) (lf 114852675792889672658419772)) (node (node (lf 4093911069) (lf 8486529180390187106332) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 846766893926080548) (lf 3825639449) (lf 3825639449)) (node (lf 62129454227497) (lf 8191201133424225517600) (lf 62129454227497) (lf 62129454227497)) (lf 141303419248833)) (node (node (lf 11208532131) (lf 1117002670294368300) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 8190993954647226564616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1135039063399415980) (lf 9445795942803289505896) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3195205))) (node (node (node (lf 1171591) (lf 136349911810076) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 9372063007504822370404) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 8560027917512914272268) (lf 14698569875) (lf 14698569875)) (lf 16980582645)) (node (node (lf 10268893331) (lf 15034024032) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783085) (lf 806241099852414990) (lf 106114751783085) (lf 106114751783085)) (node (lf 17248821471) (lf 9445777878926756741134) (lf 17248821471) (lf 17248821471)) (lf 115457138711704186634747966)) (node (node (lf 52229017165851) (lf 8855274917277769089064) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751533025091634) (lf 1062947930162167856) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 132506789388457) (lf 8191147092427720228900) (lf 132506789388457) (lf 132506789388457)) (lf 3326217)) (node (node (lf 125906229436549) (lf 9298023799943902789678) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 6936696422425988169736) (lf 17114325167) (lf 17114325167)) (lf 132507192090855) (lf 3244381))) (node (node (node (lf 106507) (lf 95668786282536) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 738665109102297096) (lf 130304007577765) (lf 130304007577765)) (node (lf 745555) (lf 8707863078881247084556) (lf 745555) (lf 745555)) (lf 2023639)) (node (node (lf 10268893321) (lf 139653010145376) (lf 10268893321) (lf 10268893321)) (node (lf 417811) (lf 792718204798894106) (lf 417811) (lf 417811)) (node (lf 7047258149) (lf 6936768489915630878746) (lf 7047258149) (lf 7047258149)) (lf 70927023808625)) (node (node (lf 122608365592731) (lf 1080980470076669992) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860061) (lf 1153024867290284083) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726115) (lf 9445777891021384646692) (lf 15906726115) (lf 15906726115)) (lf 3326235)) (node (node (lf 1384489) (lf 9298185936127558189114) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 8707655911099364409352) (lf 141300197728441) (lf 141300197728441)) (lf 70926084202601) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 1117019164847833190) (lf 128104984289417) (lf 128104984289417)) (node (lf 15436792008) (lf 6051171644292049518604) (lf 15436792008) (lf 15436792008)) (lf 17248952557)) (node (node (lf 96217938911367) (lf 136350985551916) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 1152996279987888136) (lf 131403519221927) (lf 131403519221927)) (node (lf 105785658228184424664186958) (lf 8191075022739054264334) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17114816747)) (node (node (lf 981886983952629915) (lf 8855193845887406506012) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023609) (lf 1044933530578911264) (lf 2023609) (lf 2023609)) (node (lf 15638257831) (lf 6936714450018637217824) (lf 15638257831) (lf 15638257831)) (lf 141304358969569)) (node (node (lf 123705863954589) (lf 6862999537914772619308) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557073053) (lf 6493884492663606050824) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429788193594314358828) (lf 8781650081564498575420) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424567))) (node (node (node (lf 1155205) (lf 123155503644696) (lf 1155205) (lf 1155205)) (node (lf 102266259734690) (lf 9150612004428334268512) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731087) (lf 9445426597056309575692) (lf 7449731087) (lf 7449731087)) (lf 2023603)) (node (node (lf 12147990681) (lf 105565599039546) (lf 12147990681) (lf 12147990681)) (node (lf 35737416622121) (lf 1112492471449255948) (lf 35737416622121) (lf 35737416622121)) (node (lf 1144037465621446814) (lf 9445525677347623534606) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224719085)) (node (node (lf 88521223397517) (lf 9298239962830412316700) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825541145) (lf 999889283538378788) (lf 3825541145) (lf 3825541145)) (node (lf 13282160193960349040680) (lf 9445579730438756728864) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 9482770506746634698944)) (node (node (lf 1859747) (lf 1135023665873649708) (lf 1859747) (lf 1859747)) (node (lf 4228341807) (lf 9445372551661757775880) (lf 4228341807) (lf 4228341807)) (lf 62129856929895) (lf 3342661))) (node (node (node (lf 9740061028098481635332) (lf 94568603549726) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879686309) (lf 9372063014101892137072) (lf 11879686309) (lf 11879686309)) (node (lf 14430134423) (lf 6936768482219049484300) (lf 14430134423) (lf 14430134423)) (lf 16980549861)) (node (node (lf 10671546515) (lf 16913072252) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 1044933529370951694) (lf 132504104607919) (lf 132504104607919)) (node (lf 140752589668512) (lf 6493974574551758274586) (lf 140752589668512) (lf 140752589668512)) (lf 141304358756543)) (node (node (lf 52228882882575) (lf 8412580081105698816040) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845873339) (lf 1153019922709741616) (lf 16845873339) (lf 16845873339)) (node (lf 136905372803273) (lf 9445525689442251440164) (lf 136905372803273) (lf 136905372803273)) (lf 3260685)) (node (node (lf 8412526037914533249156) (lf 1117002670428586030) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222010417) (lf 8781370829800298774536) (lf 35738222010417) (lf 35738222010417)) (lf 140203907735727) (lf 3162463))) (node (node (node (lf 1206980094170578948) (lf 14228455464) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 806241099449761800) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967070931) (lf 8781695091172493295628) (lf 14967070931) (lf 14967070931)) (lf 8121032761)) (node (node (lf 12416393353) (lf 139653412798566) (lf 12416393353) (lf 12416393353)) (node (lf 1466515) (lf 1062947928685772826) (lf 1466515) (lf 1466515)) (node (lf 130307497681061) (lf 8781442897289941483546) (lf 130307497681061) (lf 130307497681061)) (lf 70927023743041)) (node (node (lf 8191075032088930599054) (lf 9298167911833444024360) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311901) (lf 1044957171353976926) (lf 68723839311901) (lf 68723839311901)) (node (lf 1958123) (lf 8191201142220318539824) (lf 1958123) (lf 1958123)) (lf 3211553)) (node (node (lf 57727649128457) (lf 9298167925027583557696) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115288670369) (lf 8560136001704948105224) (lf 106115288670369) (lf 106115288670369)) (lf 62129722695729) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 3309953) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 1135043458961997944) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1908937) (lf 8559928838321111941132) (lf 1908937) (lf 1908937)) (lf 16175145137)) (node (node (lf 95668115988614) (lf 13423198254) (lf 95668115988614) (lf 95668115988614)) (node (lf 11745419407) (lf 806222408020246540) (lf 11745419407) (lf 11745419407)) (node (lf 123710025195735) (lf 6493992582353198022670) (lf 123710025195735) (lf 123710025195735)) (lf 16846119099)) (node (node (lf 18143888236557) (lf 9297996768450533867548) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 1112518861070893088) (lf 1564839) (lf 1564839)) (node (lf 1908841) (lf 8781388857392947822624) (lf 1908841) (lf 1908841)) (lf 141304224751857)) (node (node (lf 123705863938201) (lf 9297969755648862617644) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905971885) (lf 8707493781512778776584) (lf 139100905971885) (lf 139100905971885)) (node (lf 139104127639781) (lf 9445777904215524180028) (lf 139104127639781) (lf 139104127639781)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 86871887822876) (lf 1006706695) (lf 1006706695)) (node (lf 128655344124066) (lf 9298276029010826690656) (lf 128655344124066) (lf 128655344124066)) (node (lf 1966280) (lf 8191075021639542636556) (lf 1966280) (lf 1966280)) (lf 1859795)) (node (node (lf 14295474309) (lf 14228652096) (lf 14295474309) (lf 14295474309)) (node (lf 62125695672361) (lf 1062947927746248716) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510338081) (lf 8781496933888400261134) (lf 6510338081) (lf 6510338081)) (lf 1153060609606975724)) (node (node (lf 103914386186381) (lf 9372080982320913285148) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622837) (lf 1062947929356861476) (lf 16711622837) (lf 16711622837)) (node (lf 132506789404901) (lf 9445732852826087604256) (lf 132506789404901) (lf 132506789404901)) (lf 3227907)) (node (node (lf 55528357437477) (lf 9150593961442522431532) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 6936669400828223897608) (lf 12953575611) (lf 12953575611)) (lf 69826438324271) (lf 3260747))) (node (node (node (lf 1188972293469052934) (lf 105563719991326) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12684992677) (lf 806222407751811080) (lf 12684992677) (lf 12684992677)) (node (lf 6510272537) (lf 8781442889593360089100) (lf 6510272537) (lf 6510272537)) (lf 16443547829)) (node (node (lf 14429642887) (lf 16107864176) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320616) (lf 1071955127135223822) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15772475619) (lf 8781370839695903424538) (lf 15772475619) (lf 15772475619)) (lf 9445881521099733975230)) (node (node (lf 105014166282395) (lf 9371810772940340330536) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 1044938474622779443) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9150666052579048063176) (lf 8781496945983028166692) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211535)) (node (node (lf 6912548903) (lf 8265006135112823734324) (lf 6912548903) (lf 6912548903)) (node (lf 35737953509409) (lf 8191093033839028895752) (lf 35737953509409) (lf 35737953509409)) (lf 140203773452463) (lf 3293535))) (node (node (node (lf 95118293049477) (lf 126455112319016) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 846751504722788360) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16846119067) (lf 9445804899425009385484) (lf 16846119067) (lf 16846119067)) (lf 1153058410315284712)) (node (node (lf 17044376608787) (lf 138555109113976) (lf 17044376608787) (lf 17044376608787)) (node (lf 103916265447589) (lf 1112519960179884058) (lf 103916265447589) (lf 103916265447589)) (node (lf 134706081079461) (lf 8707709964190497603610) (lf 134706081079461) (lf 134706081079461)) (lf 70926889590849)) (node (node (lf 8191210140077751713934) (lf 9150611973642008690728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 1071984266676387944) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68727060930667) (lf 9445579739234849751088) (lf 68727060930667) (lf 68727060930667)) (lf 3309861)) (node (node (lf 128104447402149) (lf 9298239982621621616704) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933595545776) (lf 8560289124092278980616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 141303419363565) (lf 3309935))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 97318121808009) (lf 131955624050800) (lf 97318121808009) (lf 97318121808009)) (node (lf 2654308) (lf 8781695088973470040072) (lf 2654308) (lf 2654308)) (lf 132507192074417)) (node (node (lf 94568470126724) (lf 95669054717996) (lf 94568470126724) (lf 94568470126724)) (node (lf 61027123585039) (lf 1112511162878771208) (lf 61027123585039) (lf 61027123585039)) (node (lf 191323345518682) (lf 8559982882616152113166) (lf 191323345518682) (lf 191323345518682)) (lf 8523849851)) (node (node (lf 85232590957989897410068490) (lf 963886878691082264) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16443154597) (lf 806241101060374560) (lf 16443154597) (lf 16443154597)) (node (lf 1099008066820260004) (lf 9445732849527552720922) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926621089857)) (node (node (lf 35736342732825) (lf 9150666016837537234984) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021045) (lf 1112519965682810988) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129722662957) (lf 8707908134668730171440) (lf 62129722662957) (lf 62129722662957)) (lf 3211569))) (node (node (node (lf 73733) (lf 123159530176523) (lf 73733) (lf 73733)) (node (lf 12550791341) (lf 1117015867118256224) (lf 12550791341) (lf 12550791341)) (node (lf 876623) (lf 6051225687487578062860) (lf 876623) (lf 876623)) (lf 2056437)) (node (node (lf 10403111059) (lf 139649654702126) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 806232303625043980) (lf 131403384938639) (lf 131403384938639)) (node (lf 140202833862815) (lf 8781388847497343172622) (lf 140202833862815) (lf 140202833862815)) (lf 8658067517)) (node (node (lf 4093878299) (lf 1080973872201596956) (lf 4093878299) (lf 4093878299)) (node (lf 2023575) (lf 792723697793630244) (lf 2023575) (lf 2023575)) (node (lf 62129454243881) (lf 8707655924293503942688) (lf 62129454243881) (lf 62129454243881)) (lf 141304224555201)) (node (node (lf 1008911880453079196) (lf 9371810775139363586092) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401697948) (lf 6051171642093026263048) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104127590573) (lf 9445777922907221852254) (lf 139104127590573) (lf 139104127590573)) (lf 3408193))) (node (node (node (lf 1122439) (lf 14228357148) (lf 1122439) (lf 1122439)) (node (lf 33538393350157) (lf 9150666049822886068324) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 6493992581253686394892) (lf 14295916691) (lf 14295916691)) (lf 8389566565)) (node (node (lf 954862087519223940) (lf 138551351017536) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11216124826914795126824) (lf 806232303759261710) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 794657) (lf 9445732842930482954254) (lf 794657) (lf 794657)) (lf 1153060609204256956)) (node (node (lf 846764701413228684) (lf 9371720700947792756776) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622825) (lf 1112492473865175088) (lf 16711622825) (lf 16711622825)) (node (lf 132506789404841) (lf 9445795903220870905888) (lf 132506789404841) (lf 132506789404841)) (lf 3211529)) (node (node (lf 125905692598437) (lf 9150620983040286703660) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 9445426594857286320136) (lf 12819325087) (lf 12819325087)) (lf 110621361578709332567638062) (lf 3277145))) (node (node (node (lf 7379454317793297612932) (lf 138549069316126) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906218125) (lf 1112473779482869768) (lf 15906218125) (lf 15906218125)) (node (lf 189124053827608) (lf 8781496932788888633356) (lf 189124053827608) (lf 189124053827608)) (lf 2040055)) (node (node (lf 2214797321) (lf 131956428636256) (lf 2214797321) (lf 2214797321)) (node (lf 434227) (lf 738675004706947098) (lf 434227) (lf 434227)) (node (lf 6778806309) (lf 8560027925209495666714) (lf 6778806309) (lf 6778806309)) (lf 70927023841393)) (node (node (lf 87421577519247) (lf 1144024267790204968) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 1062952874139287612) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 9445732855025110859812) (lf 1925227) (lf 1925227)) (lf 3195163)) (node (node (lf 11745419399) (lf 8265006138411358617658) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744801) (lf 6936768480020026228744) (lf 141300197744801) (lf 141300197744801)) (lf 62129856946281) (lf 3309929)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 128104447385737) (lf 1117018065336205412) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503909065) (lf 9445804897225986129928) (lf 15503909065) (lf 15503909065)) (lf 141303419347177)) (node (node (lf 9961593105863866925062) (lf 123156845821996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702671) (lf 1112518859460280328) (lf 11879702671) (lf 11879702671)) (node (lf 191323345518620) (lf 6051252710184853962766) (lf 191323345518620) (lf 191323345518620)) (lf 16980599019)) (node (node (lf 120409073901723) (lf 8264898035527627112476) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 846764698862321696) (lf 1564857) (lf 1564857)) (node (lf 131407277777123) (lf 8781713113267584204826) (lf 131407277777123) (lf 131407277777123)) (lf 141304359002353)) (node (node (lf 10625756967207516225560) (lf 9372062974519473537064) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138605) (lf 5682227753418909384712) (lf 106115557138605) (lf 106115557138605)) (node (lf 13429734148749317144620) (lf 9445795912016963928112) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 98966247473176) (lf 9463472261) (lf 9463472261)) (node (lf 12550791331) (lf 1117024663211278448) (lf 12550791331) (lf 12550791331)) (node (lf 1917146) (lf 8559982881516640485388) (lf 1917146) (lf 1917146)) (lf 2056439)) (node (node (lf 14295441555) (lf 123157382692916) (lf 14295441555) (lf 14295441555)) (node (lf 26941189365801) (lf 806241099718197260) (lf 26941189365801) (lf 26941189365801)) (node (lf 140202699579551) (lf 8560081961807954444302) (lf 140202699579551) (lf 140202699579551)) (lf 141304224768237)) (node (node (lf 4093878285) (lf 8855473069064303984668) (lf 4093878285) (lf 4093878285)) (node (lf 8120639541) (lf 846775147242684452) (lf 8120639541) (lf 8120639541)) (node (lf 66527500738601) (lf 8560136014899087638560) (lf 66527500738601) (lf 66527500738601)) (lf 9482770506747171700960)) (node (node (lf 1351843) (lf 1144024268058640428) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 8559928836122088685576) (lf 1564735) (lf 1564735)) (node (lf 1135037413930598572) (lf 9445804950002544263272) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3227973))) (node (node (node (lf 1237127) (lf 138548935098396) (lf 1237127) (lf 1237127)) (node (lf 59927477723173) (lf 9372081021903331885156) (lf 59927477723173) (lf 59927477723173)) (node (lf 16376307922) (lf 8707601870102859120652) (lf 16376307922) (lf 16376307922)) (lf 16712114405)) (node (node (lf 10671562903) (lf 15302459492) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 1112485874513608718) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101321377) (lf 8781713106670514438158) (lf 15101321377) (lf 15101321377)) (lf 115457138711704186634616894)) (node (node (lf 18144022421519) (lf 900825489865179176) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819341499) (lf 1112518862144634928) (lf 12819341499) (lf 12819341499)) (node (lf 136904835899593) (lf 8560081973902582349860) (lf 136904835899593) (lf 136904835899593)) (lf 3178765)) (node (node (lf 6641602578041397330052) (lf 1026930677881012270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 8191075019440519381000) (lf 17114325151) (lf 17114325151)) (lf 140203907735787) (lf 3277149))) (node (node (node (lf 122891) (lf 98967321215016) (lf 122891) (lf 122891)) (node (lf 103915728511117) (lf 806234502379896840) (lf 103915728511117) (lf 103915728511117)) (node (lf 1007707) (lf 8781650055176219508748) (lf 1007707) (lf 1007707)) (lf 2039929)) (node (node (lf 88520954929289) (lf 131956697071716) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 846761396367941658) (lf 1482931) (lf 1482931)) (node (lf 7315693605) (lf 8191147086930162090010) (lf 7315693605) (lf 7315693605)) (lf 70927023808609)) (node (node (lf 122606218043535) (lf 1135023665605214248) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977645) (lf 1153024870713393212) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846266603) (lf 8781713118765142343716) (lf 16846266603) (lf 16846266603)) (lf 3440925)) (node (node (lf 26940786647049) (lf 1080973874617516096) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557105825) (lf 8781442887394336833544) (lf 106115557105825) (lf 106115557105825)) (lf 62129856913457) (lf 3260781)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 1117024662405972080) (lf 128105521160329) (lf 128105521160329)) (node (lf 14362935430) (lf 6493893502061884063756) (lf 14362935430) (lf 14362935430)) (lf 141303419347121)) (node (node (lf 10604372102) (lf 138550008840236) (lf 10604372102) (lf 10604372102)) (node (lf 105015240155279) (lf 1153019920025387016) (lf 105015240155279) (lf 105015240155279)) (node (lf 105784551419033653416149022) (lf 8560009904213916385294) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17114816731)) (node (node (lf 981886983818403986) (lf 9150341751067296202780) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564851) (lf 1044923082466983968) (lf 1564851) (lf 1564851)) (node (lf 16040911075) (lf 8191093047033168429088) (lf 16040911075) (lf 16040911075)) (lf 141304358904033)) (node (node (lf 106113677910169) (lf 7084360466799689891884) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 6936606350433440595976) (lf 139101174472877) (lf 139101174472877)) (node (lf 132507057873125) (lf 9445732868219250393148) (lf 132507057873125) (lf 132507057873125)) (lf 3473719))) (node (node (node (lf 11074117765) (lf 131951596797976) (lf 11074117765) (lf 11074117765)) (node (lf 128654538801314) (lf 9150666047623862812768) (lf 128654538801314) (lf 128654538801314)) (node (lf 16175079625) (lf 6051252709085342334988) (lf 16175079625) (lf 16175079625)) (lf 2056419)) (node (node (lf 14295474329) (lf 123157785346106) (lf 14295474329) (lf 14295474329)) (node (lf 62125695688745) (lf 999897532962947084) (lf 62125695688745) (lf 62125695688745)) (node (lf 1843297) (lf 8191201123528620867598) (lf 1843297) (lf 1843297)) (lf 141304224719037)) (node (node (lf 103914654638235) (lf 9372026939125384740892) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 999889285216452644) (lf 12953526453) (lf 12953526453)) (node (lf 13282196222757368004648) (lf 8560289137286418513952) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 9482770504547611443392)) (node (node (lf 1351717) (lf 8412724198492798189612) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 5903651732698609958920) (lf 8523341883) (lf 8523341883)) (lf 69826572574827) (lf 3162443))) (node (node (node (lf 1188963496369373188) (lf 95668115193886) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12685025453) (lf 9372081028500401651824) (lf 12685025453) (lf 12685025453)) (node (lf 14967038103) (lf 8191147079233580695564) (lf 14967038103) (lf 14967038103)) (lf 16980549845)) (node (node (lf 14429642899) (lf 17047289982) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833321) (lf 1112516660839645198) (lf 132503030833321) (lf 132503030833321)) (node (lf 6913040483) (lf 6936696432321592819738) (lf 6913040483) (lf 6913040483)) (lf 140203773386943)) (node (node (lf 86441664369572614550798358) (lf 8855301938875533361192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 138001394393243) (lf 1153057306105086000) (lf 138001394393243) (lf 138001394393243)) (node (lf 136905372803241) (lf 8191201135623248773156) (lf 136905372803241) (lf 136905372803241)) (lf 3293453)) (node (node (lf 8412526040113556504708) (lf 7084387492795500675124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221944865) (lf 9445453616455050592264) (lf 35738221944865) (lf 35738221944865)) (lf 140203773485287) (lf 3211615))) (node (node (node (lf 1206988890263601156) (lf 117659019165736) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884133) (lf 1112485874110955528) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846151899) (lf 9445777877827245113356) (lf 16846151899) (lf 16846151899)) (lf 113643749955258445950943288)) (node (node (lf 101715631349897) (lf 136355548954736) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 1062934182441615386) (lf 1482805) (lf 1482805)) (node (lf 134706081112293) (lf 9445525683944693301274) (lf 134706081112293) (lf 134706081112293)) (lf 70927023611969)) (node (node (lf 8191210140627843104918) (lf 9371954888128416448552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 1062971569863491678) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925347) (lf 8560136023695180660784) (lf 1925347) (lf 1925347)) (lf 3277089)) (node (node (lf 89464347826477860678582308) (lf 9371954901322555981888) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197695649) (lf 8707709954294892953608) (lf 141300197695649) (lf 141300197695649)) (lf 70926084186161) (lf 3211631)))) (node (node (node (node (lf 89070240841860) (lf 1638411) (lf 89070240841860) (lf 89070240841860)) (node (lf 8560118005452542083208) (lf 1008923978503028822) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646729) (lf 8707502790911056789516) (lf 1646729) (lf 1646729)) (lf 17248952497)) (node (node (lf 1204243) (lf 14228504622) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 1112467182681440268) (lf 16040452263) (lf 16040452263)) (node (lf 140202833862875) (lf 6936714440123032567822) (lf 140202833862875) (lf 140202833862875)) (lf 2072701)) (node (node (lf 33537319477275) (lf 954868684588318748) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 1071955128343183392) (lf 1564823) (lf 1564823)) (node (lf 62129454243941) (lf 9445471644047699640352) (lf 62129454243941) (lf 62129454243941)) (lf 141304224751841)) (node (node (lf 123708011454621) (lf 9371756731943835041836) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905971869) (lf 8781280757807751200776) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307900350637) (lf 8781713131959281877052) (lf 130307900350637) (lf 130307900350637)) (lf 3277117))) (node (node (node (lf 1543626759) (lf 92369446043676) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 9372063005305799114848) (lf 1417261) (lf 1417261)) (node (lf 1966304) (lf 8560009903114404757516) (lf 1966304) (lf 1966304)) (lf 1859763)) (node (node (lf 810733705035399300) (lf 123158187999296) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 62126769446957) (lf 1112518859728715788) (lf 62126769446957) (lf 62126769446957)) (node (lf 8657838175) (lf 9445579720543152078862) (lf 8657838175) (lf 8657838175)) (lf 9445872513900345131196)) (node (node (lf 10805813389) (lf 8264916056523206393896) (lf 10805813389) (lf 10805813389)) (node (lf 12953526441) (lf 1112518861339328548) (lf 12953526441) (lf 12953526441)) (node (lf 136904835916005) (lf 8707908125872637149216) (lf 136904835916005) (lf 136904835916005)) (lf 3252619)) (node (node (lf 55528894308389) (lf 8486529189186280128556) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 8191047997842755108872) (lf 12953575599) (lf 12953575599)) (lf 69826438094895) (lf 3293515))) (node (node (node (lf 1188972293469052932) (lf 13423067166) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11611185293) (lf 1112467182413004808) (lf 11611185293) (lf 11611185293)) (node (lf 8120885273) (lf 9445525676248111906828) (lf 8120885273) (lf 8120885273)) (lf 16443416757)) (node (node (lf 7895918115861830975622) (lf 16644735096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026328744) (lf 1112519959374577678) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15504007331) (lf 9445453626350655242266) (lf 15504007331) (lf 15504007331)) (lf 9445881518900173848766)) (node (node (lf 122606352326811) (lf 116561655693352) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 1044938479656304700) (lf 1548349) (lf 1548349)) (node (lf 9150666052579048063144) (lf 9445579732637779984420) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260687)) (node (node (lf 11745435815) (lf 9298023803242437673012) (lf 11745435815) (lf 11745435815)) (node (lf 70922862469153) (lf 8560027915313891016712) (lf 70922862469153) (lf 70922862469153)) (lf 1144046262788374758) (lf 3318163))) (node (node (node (lf 94568470126724) (lf 131952670539816) (lf 94568470126724) (lf 94568470126724)) (node (lf 1433647) (lf 1112492471180820488) (lf 1433647) (lf 1433647)) (node (lf 1126021967331868826) (lf 5903651735997144842254) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 9445854497302812360888)) (node (node (lf 50029859676187) (lf 139654620758136) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685090997) (lf 738678303241830432) (lf 12685090997) (lf 12685090997)) (node (lf 1099008067021611234) (lf 8781496940485470027802) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70926889525345)) (node (node (lf 1318945) (lf 9298185926231953539112) (lf 1318945) (lf 1318945)) (node (lf 106115557187757) (lf 1153049056546455603) (lf 106115557187757) (lf 106115557187757)) (node (lf 68726792478821) (lf 8560289146082511536176) (lf 68726792478821) (lf 68726792478821)) (lf 3326245)) (node (node (lf 97318121824393) (lf 9372026958916594040896) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545760) (lf 8707863076682223829000) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16175194349) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 128104984289445) (lf 1080987069293920352) (lf 128104984289445) (lf 128104984289445)) (node (lf 2654212) (lf 9445777875628221857800) (lf 2654212) (lf 2654212)) (lf 17248952559)) (node (node (lf 1171471) (lf 105564659515436) (lf 1171471) (lf 1171471)) (node (lf 11142328850567662002214) (lf 1044933528968298504) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 191321466421276) (lf 8707556835206096961550) (lf 191321466421276) (lf 191321466421276)) (lf 8389615675)) (node (node (lf 102815008792731) (lf 1008922874964869144) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 1112485875721568288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1099008067021611172) (lf 8707908122574102265882) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 70926620958785)) (node (node (lf 53330676293657) (lf 9298239969427482083368) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399599773) (lf 1153051258992459884) (lf 103916399599773) (lf 103916399599773)) (node (lf 68727060930605) (lf 8781695110963702595632) (lf 68727060930605) (lf 68727060930605)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 125358553464843) (lf 2483134469) (lf 2483134469)) (node (lf 15772016813) (lf 1135030265627770976) (lf 15772016813) (lf 15772016813)) (node (lf 876635) (lf 6493947545257412608012) (lf 876635) (lf 876635)) (lf 2007267)) (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (node (lf 131404458745999) (lf 720652914179440652) (lf 131404458745999) (lf 131404458745999)) (node (lf 140202699612375) (lf 9445471634152094990350) (lf 140202699612375) (lf 140202699612375)) (lf 8389566573)) (node (node (lf 33537319477261) (lf 1026937273742819356) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653869361316282518) (lf 806241101328810020) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66527500754985) (lf 8781442900588476366880) (lf 66527500754985) (lf 66527500754985)) (lf 141303956250817)) (node (node (lf 1008911880453079192) (lf 1026930677746794540) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401632412) (lf 6493893499862860808200) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1135039063399416036) (lf 8781713150650979549278) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (node (lf 59927477755949) (lf 9298240002412830916708) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 6936714439023520940044) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 954862087519273092) (lf 139650862661696) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11216124835161333678124) (lf 1112477078420455438) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8657838113) (lf 8707908115977032499214) (lf 8657838113) (lf 8657838113)) (lf 2089087)) (node (node (lf 1302559) (lf 8412526037910170271784) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 999897535378866224) (lf 16711622809) (lf 16711622809)) (node (lf 136905372803301) (lf 9445804910420125663264) (lf 136905372803301) (lf 136905372803301)) (lf 3227913)) (node (node (lf 125905424130181) (lf 9371981911925203976236) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325179) (lf 6051252706886319079432) (lf 17114325179) (lf 17114325179)) (lf 110621361578709332299202606) (lf 3178845))) (node (node (node (lf 900812294652502150) (lf 139648580960286) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103915728511141) (lf 806232303356608520) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794139) (lf 9445579719443640451084) (lf 1794139) (lf 1794139)) (lf 2089207)) (node (node (lf 3825410057) (lf 136354475212896) (lf 3825410057) (lf 3825410057)) (node (lf 483379) (lf 738675009270349850) (lf 483379) (lf 483379)) (node (lf 7315726437) (lf 8707601877799440515098) (lf 7315726437) (lf 7315726437)) (lf 70927023841377)) (node (node (lf 105014032031887) (lf 1008922876038610984) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 1071960077420576828) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 8707908128071660404772) (lf 7449976939) (lf 7449976939)) (lf 3277083)) (node (node (lf 15503581351) (lf 9298023806540972556346) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 8191147077034557440008) (lf 106115557171377) (lf 106115557171377)) (lf 70926084202605) (lf 3178861)))) (node (node (node (node (lf 9518673074317735018500) (lf 3441021) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 101716705222793) (lf 1135032463845720164) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794311) (lf 5682236762817187397644) (lf 15503794311) (lf 15503794311)) (lf 16175177961)) (node (node (lf 9961593105864873598986) (lf 125355869110316) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16040468655) (lf 1071955126732570632) (lf 16040468655) (lf 16040468655)) (node (lf 1826911) (lf 6493974567954688507918) (lf 1826911) (lf 1826911)) (lf 16980599003)) (node (node (lf 837756402579759250) (lf 8412471988117571960860) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515687) (lf 1112492472791433248) (lf 1515687) (lf 1515687)) (node (lf 15638257891) (lf 9445804907121590779930) (lf 15638257891) (lf 15638257891)) (lf 141304359002305)) (node (node (lf 10625756967207516209176) (lf 9372080988917983051816) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138589) (lf 5903588682303826657288) (lf 106115557138589) (lf 106115557138589)) (node (lf 13429788193594314407980) (lf 8560289152679581302844) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424565))) (node (node (node (lf 1122437) (lf 105563317338136) (lf 1122437) (lf 1122437)) (node (lf 15772016803) (lf 1135039061720793200) (lf 15772016803) (lf 15772016803)) (node (lf 7449862223) (lf 8707556834106585333772) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 14295474323) (lf 131953475846196) (lf 14295474323) (lf 14295474323)) (node (lf 35737416622125) (lf 1112485874379390988) (lf 35737416622125) (lf 35737416622125)) (node (lf 1144037465621479638) (lf 8707655914397899292686) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304224768189)) (node (node (lf 10478020867438799962124) (lf 9150620974244193681436) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362543145) (lf 846766897885577252) (lf 4362543145) (lf 4362543145)) (node (lf 66528037642281) (lf 8707709967489032486944) (lf 66528037642281) (lf 66528037642281)) (lf 9482770506747171700928)) (node (node (lf 15235063971) (lf 1008922876307046444) (lf 15235063971) (lf 15235063971)) (node (lf 4362592315) (lf 8707502788712033533960) (lf 4362592315) (lf 4362592315)) (node (lf 1135039063399366828) (lf 9445804952201567518828) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3260741))) (node (node (node (lf 1368199) (lf 139648446742556) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 9150666050922397696102) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 8781388846397831544844) (lf 1761367) (lf 1761367)) (lf 16712114389)) (node (node (lf 10268893319) (lf 16107765872) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783081) (lf 846775145766289422) (lf 106114751783081) (lf 106114751783081)) (node (lf 141302345490593) (lf 9445804900524521013262) (lf 141302345490593) (lf 141302345490593)) (lf 115457101795695841518534718)) (node (node (lf 52229017165839) (lf 954868685393625128) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559963) (lf 1071955129416925232) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904835899561) (lf 8707655926492527198244) (lf 136904835899561) (lf 136904835899561)) (lf 3195149)) (node (node (lf 8412526040113757855906) (lf 1035937877135769646) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 8560009900915381501960) (lf 1581121) (lf 1581121)) (lf 132507192090799) (lf 3293533))) (node (node (node (lf 221195) (lf 102265856147496) (lf 221195) (lf 221195)) (node (lf 130304812916909) (lf 738665113665699848) (lf 130304812916909) (lf 130304812916909)) (node (lf 745499) (lf 9445732841830971326476) (lf 745499) (lf 745499)) (lf 8121131113)) (node (node (lf 10805780617) (lf 136354743648356) (lf 10805780617) (lf 10805780617)) (node (lf 1532083) (lf 846761400327438362) (lf 1532083) (lf 1532083)) (node (lf 130307766132963) (lf 8560081968405024210970) (lf 130307766132963) (lf 130307766132963)) (lf 70927023808577)) (node (node (lf 122608365592719) (lf 8412724196293774934056) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311925) (lf 1153024867290767420) (lf 68723839311925) (lf 68723839311925)) (node (lf 1941739) (lf 9445795905419894161444) (lf 1941739) (lf 1941739)) (lf 3440927)) (node (node (lf 57727649128485) (lf 8855446067257749012544) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728433) (lf 9445525674049088651272) (lf 141300197728433) (lf 141300197728433)) (lf 70926084202545) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 1135039060915486832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15436677254) (lf 6936615359831718608908) (lf 15436677254) (lf 15436677254)) (lf 16175177905)) (node (node (lf 11678113926) (lf 139649520484396) (lf 11678113926) (lf 11678113926)) (node (lf 131404458762415) (lf 1152996279988445192) (lf 131404458762415) (lf 131404458762415)) (node (lf 105785658228184424664121374) (lf 8707583856803861233678) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17114816699)) (node (node (lf 981886983952621714) (lf 954857689471877148) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466535) (lf 1112516662047604768) (lf 1466535) (lf 1466535)) (node (lf 16040911015) (lf 8560027928508030550048) (lf 16040911015) (lf 16040911015)) (lf 141304358904001)) (node (node (lf 123705863954585) (lf 8264952087519248678956) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472861) (lf 8190984947447971807240) (lf 139101174472861) (lf 139101174472861)) (node (lf 139104396091627) (lf 8707908141265799938108) (lf 139104396091627) (lf 139104396091627)) (lf 3359035))) (node (node (node (lf 1351813) (lf 136349643374616) (lf 1351813) (lf 1351813)) (node (lf 128655344124076) (lf 9298240000213807661152) (lf 128655344124076) (lf 128655344124076)) (node (lf 16107962568) (lf 6493974566855176880140) (lf 16107962568) (lf 16107962568)) (lf 2056403)) (node (node (lf 14295670937) (lf 138550948364346) (lf 14295670937) (lf 14295670937)) (node (lf 62126769446959) (lf 1112511163147206668) (lf 62126769446959) (lf 62126769446959)) (node (lf 794719) (lf 8560136005003482988558) (lf 794719) (lf 794719)) (lf 141304224653501)) (node (node (lf 10537361549) (lf 9298275991627431346204) (lf 10537361549) (lf 10537361549)) (node (lf 12416622761) (lf 1044933530847346724) (lf 12416622761) (lf 12416622761)) (node (lf 13282196226605860044840) (lf 8707863089876363362336) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 9482761497348356702400)) (node (node (lf 24741763391523) (lf 8486511174787770613804) (lf 24741763391523) (lf 24741763391523)) (node (lf 4228243487) (lf 6051225685288554807304) (lf 4228243487) (lf 4228243487)) (lf 62129856929839) (lf 3195211))) (node (node (node (lf 1188972292462395396) (lf 98966650126366) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11879686285) (lf 806221308240166920) (lf 11879686285) (lf 11879686285)) (node (lf 1108007568553951382) (lf 8560081960708442816524) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549813)) (node (node (lf 10671546503) (lf 14363033686) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 1062947927880466446) (lf 132504104607917) (lf 132504104607917)) (node (lf 15504023779) (lf 8560009910810986151962) (lf 15504023779) (lf 15504023779)) (lf 9445881521099734106334)) (node (node (lf 88521357615255) (lf 9150449844055423057960) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 999902483382517820) (lf 12819325083) (lf 12819325083)) (node (lf 132506789159081) (lf 8560136017098110894116) (lf 132506789159081) (lf 132506789159081)) (lf 3326221)) (node (node (lf 8412526040113757855876) (lf 8264979113515059462196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567473) (lf 6493992579054663139336) (lf 70922862567473) (lf 70922862567473)) (lf 131407411994799) (lf 3244383))) (node (node (node (lf 1206988891270258698) (lf 123156577386536) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130303739076749) (lf 846751500763291656) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967070875) (lf 8781713105571002810380) (lf 14967070875) (lf 14967070875)) (lf 136905641238713)) (node (node (lf 828750302635278472) (lf 138554572243056) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93091568025198314593337380) (lf 1112518860668239898) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130307766132901) (lf 8191201130125690634266) (lf 130307766132901) (lf 130307766132901)) (lf 70926889590897)) (node (node (lf 8191210140627843104910) (lf 8486529186987256873000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810909) (lf 1062977067421630568) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056427) (lf 8707709976285125509168) (lf 2056427) (lf 2056427)) (lf 3326241)) (node (node (lf 97318121824421) (lf 9150611986836148224064) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197630113) (lf 8781496930589865377800) (lf 141300197630113) (lf 141300197630113)) (lf 70926084153393) (lf 3260783)))) (node (node (node (node (lf 1089541) (lf 15033171979) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123400) (lf 1117010369560117334) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15638012041) (lf 8781289767206029213708) (lf 15638012041) (lf 15638012041)) (lf 9445818464107210014896)) (node (node (lf 1237139) (lf 123156980039726) (lf 1237139) (lf 1237139)) (node (lf 12819226767) (lf 806229005090111500) (lf 12819226767) (lf 12819226767)) (node (lf 123710025195679) (lf 8191093037137563779086) (lf 123710025195679) (lf 123710025195679)) (lf 8389615725)) (node (node (lf 2214830107) (lf 9150449837458353291292) (lf 2214830107) (lf 2214830107)) (node (lf 2023615) (lf 1112519960582537248) (lf 2023615) (lf 2023615)) (node (lf 66527500755045) (lf 6936768493214165762080) (lf 66527500755045) (lf 66527500755045)) (lf 141304224751809)) (node (node (lf 123708011454617) (lf 7084387488397454164012) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905906333) (lf 9445363544462503018504) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104396091621) (lf 9445795918614033694780) (lf 139104396091621) (lf 139104396091621)) (lf 3309885))) (node (node (node (lf 9597689991) (lf 94568469331996) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 9372081019704308629600) (lf 33538393350181) (lf 33538393350181)) (node (lf 16107962568) (lf 8707583855704349605900) (lf 16107962568) (lf 16107962568)) (lf 1728691)) (node (node (lf 954848893111255172) (lf 125357211287616) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 62126769446953) (lf 1071955127001006092) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510338081) (lf 8560289127390813863950) (lf 6510338081) (lf 6510338081)) (lf 1153060609606975676)) (node (node (lf 12684894365) (lf 8412490009113151242280) (lf 12684894365) (lf 12684894365)) (node (lf 12953526425) (lf 1071955128611618852) (lf 12953526425) (lf 12953526425)) (node (lf 128108608659625) (lf 8781695102167609573408) (lf 128108608659625) (lf 128108608659625)) (lf 3318163)) (node (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 8559982879317617229832) (lf 12953575583) (lf 12953575583)) (lf 110621361578709332567834702) (lf 3342667))) (node (node (node (lf 756688309476966532) (lf 14228373534) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218149) (lf 693629112828510216) (lf 15906218149) (lf 15906218149)) (node (lf 8120967193) (lf 8191201122429109239820) (lf 8120967193) (lf 8120967193)) (lf 991351)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (node (lf 1080969475564880044) (lf 1153019920428040206) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1053968771944571042) (lf 6493992588950267789338) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9408965512754617893054)) (node (node (lf 88521357582479) (lf 1026930677478359080) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 1044938475629772860) (lf 35738222026805) (lf 35738222026805)) (node (lf 8855486620552901755048) (lf 8560289139485441769508) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293455)) (node (node (lf 15503532199) (lf 1080973873812209716) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241712) (lf 8707601867903835865096) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1080995317913796782) (lf 3342687))) (node (node (node (lf 10470137988) (lf 136350717116456) (lf 10470137988) (lf 10470137988)) (node (lf 34637904994319) (lf 999873890375589896) (lf 34637904994319) (lf 34637904994319)) (node (lf 8389402715) (lf 6051225688587089690638) (lf 8389402715) (lf 8389402715)) (lf 1153058410315284664)) (node (node (lf 85232590831888008332066826) (lf 139654889193596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622757) (lf 806234503990509600) (lf 12416622757) (lf 12416622757)) (node (lf 9003074085041039229092) (lf 9445579727140221845530) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926889525313)) (node (node (lf 35736342749213) (lf 9371972902526925963304) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187741) (lf 1153049059969204328) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930565189677) (lf 8707863098672456384560) (lf 59930565189677) (lf 59930565189677)) (lf 3375401)) (node (node (lf 128104984289447) (lf 9298276011418640646208) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595480224) (lf 8781650052977196253192) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507192107185) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 1135030264822464608) (lf 101716168319113) (lf 101716168319113)) (node (lf 21744091140) (lf 8781713103371979554824) (lf 21744091140) (lf 21744091140)) (lf 141303419363505)) (node (node (lf 9961448981879698046982) (lf 13423181868) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879702695) (lf 1112516660436992008) (lf 11879702695) (lf 11879702695)) (node (lf 1567320846489042972) (lf 8781343811501069385742) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 8523833403)) (node (node (lf 120407194837147) (lf 1117009266021957656) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 846764694902824992) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1892455) (lf 8781695098869074690074) (lf 1892455) (lf 1892455)) (lf 70926084087873)) (node (node (lf 10625756950164884652056) (lf 9372026945722454507560) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 1153052358504087662) (lf 139100906021037) (lf 139100906021037)) (node (lf 68726792429613) (lf 9445777897618454413360) (lf 68726792429613) (lf 68726792429613)) (lf 3326257))) (node (node (node (lf 106501) (lf 131955623329803) (lf 106501) (lf 106501)) (node (lf 12550774947) (lf 1080989269122482276) (lf 12550774947) (lf 12550774947)) (node (lf 1486246157188972554) (lf 6936669403027247153164) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 2007251)) (node (node (lf 10537345171) (lf 105565196386356) (lf 10537345171) (lf 10537345171)) (node (lf 8781505959783715618958) (lf 1112477078286237708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610245099679) (lf 6936768483318561112078) (lf 122610245099679) (lf 122610245099679)) (lf 8389500989)) (node (node (lf 2214830093) (lf 8855446047466539712540) (lf 2214830093) (lf 2214830093)) (node (lf 4362543157) (lf 792723702357032996) (lf 4362543157) (lf 4362543157)) (node (lf 66528037642341) (lf 9445525687243228184608) (lf 66528037642341) (lf 66528037642341)) (lf 141303956119745)) (node (node (lf 1008911880453062808) (lf 1035937877001551916) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298010295745849426076) (lf 6936615357632695353352) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1080994218402152620) (lf 8781713156148537688168) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 9298276031209849946212) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 8191093036038052151308) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 2080579607) (lf 1736904) (lf 2080579607) (lf 2080579607)) (node (lf 11216124835161333661736) (lf 806234502782550030) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8657838113) (lf 8781695092272004923406) (lf 8657838113) (lf 8657838113)) (lf 70927023726687)) (node (node (lf 18144022454287) (lf 8412553059507934543912) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 1044933531652653104) (lf 1531963) (lf 1531963)) (node (lf 132506789388489) (lf 6936768495413189017636) (lf 132506789388489) (lf 132506789388489)) (lf 3260681)) (node (node (lf 125906229502117) (lf 8486313017503677579310) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 6493974564656153624584) (lf 12819226783) (lf 12819226783)) (lf 110621361574202983892762670) (lf 3195229))) (node (node (node (lf 900812294652502148) (lf 94569274638376) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318390243469) (lf 1112477078017802248) (lf 97318390243469) (lf 97318390243469)) (node (lf 778331) (lf 8560289126291302236172) (lf 778331) (lf 778331)) (lf 2023655)) (node (node (lf 10805780631) (lf 138553498501216) (lf 10805780631) (lf 10805780631)) (node (lf 417827) (lf 806241100657721370) (lf 417827) (lf 417827)) (node (lf 59930430971941) (lf 8781388854094412939290) (lf 59930430971941) (lf 59930430971941)) (lf 70927023841345)) (node (node (lf 122606218076303) (lf 1026937274548125736) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 1112519962461585468) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040960235) (lf 8781695104366632828964) (lf 16040960235) (lf 16040960235)) (lf 3293467)) (node (node (lf 8486285992611741450374) (lf 9298167921729048674362) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171361) (lf 8560081958509419560968) (lf 106115557171361) (lf 106115557171361)) (lf 62129856946225) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 128105521225897) (lf 1144039663100477540) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503908999) (lf 5903597691702104670220) (lf 15503908999) (lf 15503908999)) (lf 132507057856689)) (node (node (lf 81605370723245044522893318) (lf 131952938975276) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524477583) (lf 1112519958971924488) (lf 97318524477583) (lf 97318524477583)) (node (lf 69825364418639) (lf 6936696425724523053070) (lf 69825364418639) (lf 69825364418639)) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 8486258964412544385052) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515671) (lf 1044923081459916832) (lf 1515671) (lf 1515671)) (node (lf 16040927463) (lf 6493992592248802672672) (lf 16040927463) (lf 16040927463)) (lf 141304358969585)) (node (node (lf 106113677910173) (lf 900815594528817196) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472885) (lf 6051162634893771505672) (lf 139101174472885) (lf 139101174472885)) (node (lf 13429788191944845590572) (lf 8707863105269526151228) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 14228324376) (lf 11074084997) (lf 11074084997)) (node (lf 15772115119) (lf 8855464099248444571744) (lf 15772115119) (lf 15772115119)) (node (lf 6375989263) (lf 8781343810401557757964) (lf 6375989263) (lf 6375989263)) (lf 2023635)) (node (node (lf 10537345157) (lf 138550545711156) (lf 10537345157) (lf 10537345157)) (node (lf 62125695688749) (lf 846775145632071692) (lf 62125695688749) (lf 62125695688749)) (node (lf 1144037465621479582) (lf 8781442890692871716878) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 139105067180221)) (node (node (lf 10805813403) (lf 9150666010240467468316) (lf 10805813403) (lf 10805813403)) (node (lf 4362543129) (lf 1112492473059868708) (lf 4362543129) (lf 4362543129)) (node (lf 13282196226605860044900) (lf 8781496943784004911136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 9482770506747171569856)) (node (node (lf 1368227) (lf 1117009267364134956) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 8781289765007005958152) (lf 8523358271) (lf 8523358271)) (lf 1957999) (lf 3293509))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 9298276037806919712880) (lf 59927477723149) (lf 59927477723149)) (node (lf 14967038163) (lf 9445471633052583362572) (lf 14967038163) (lf 14967038163)) (lf 16712114357)) (node (node (lf 14429659287) (lf 16644636792) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849705) (lf 1112492471583473678) (lf 132503030849705) (lf 132503030849705)) (node (lf 17248821409) (lf 6051252716781923729434) (lf 17248821409) (lf 17248821409)) (lf 141304358887647)) (node (node (lf 52228882915343) (lf 8265006128515753967656) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 1112519961656279088) (lf 12685107355) (lf 12685107355)) (node (lf 128108474212521) (lf 8781442902787499622436) (lf 128108474212521) (lf 128108474212521)) (lf 3244301)) (node (node (lf 8412490009117514285188) (lf 1080973873409556526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356162593) (lf 8707583853505326350344) (lf 35738356162593) (lf 35738356162593)) (lf 132507192058031) (lf 3342685))) (node (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 1112479277041090568) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376087579) (lf 8707908114877520871436) (lf 6376087579) (lf 6376087579)) (lf 8658034793)) (node (node (lf 12416458905) (lf 139653278580836) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 1062934181702950938) (lf 1466531) (lf 1466531)) (node (lf 128108474425509) (lf 8707655920994969059354) (lf 128108474425509) (lf 128108474425509)) (lf 70927023743073)) (node (node (lf 7010483411371519295630) (lf 9150593959243499175976) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311917) (lf 1153057306910392380) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943843) (lf 9445804912619148918820) (lf 16040943843) (lf 16040943843)) (lf 3178785)) (node (node (lf 57727112224777) (lf 9150593972437638709312) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197728417) (lf 8191201120230085984264) (lf 141300197728417) (lf 141300197728417)) (lf 70926084186217) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 1144046260170244208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15436791942) (lf 8190993956846249820172) (lf 15436791942) (lf 15436791942)) (lf 17248952553)) (node (node (lf 11678236815) (lf 105564793733166) (lf 11678236815) (lf 11678236815)) (node (lf 131403519221903) (lf 1153057303420731400) (lf 131403519221903) (lf 131403519221903)) (node (lf 105785658228184424395685918) (lf 8781370833098833657870) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 16846250171)) (node (node (lf 1286173) (lf 7084387479601361141788) (lf 1286173) (lf 1286173)) (node (lf 1466519) (lf 1062947929088426016) (lf 1466519) (lf 1466519)) (node (lf 9076870068535266394278) (lf 8707601881097975398432) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304358772929)) (node (node (lf 123708011454623) (lf 9150395803058917769260) (lf 123708011454623) (lf 123708011454623)) (node (lf 103915996946589) (lf 8559919828922833928200) (lf 103915996946589) (lf 103915996946589)) (node (lf 132507057873069) (lf 8781695117560772362300) (lf 132507057873069) (lf 132507057873069)) (lf 3391803))) (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (node (lf 128655344107682) (lf 9372026976508780085344) (lf 128655344107682) (lf 128655344107682)) (node (lf 1835208) (lf 6936696424625011425292) (lf 1835208) (lf 1835208)) (lf 2056371)) (node (node (lf 12147990661) (lf 13423345728) (lf 12147990661) (lf 12147990661)) (node (lf 35737416605737) (lf 1044933529236733964) (lf 35737416605737) (lf 35737416605737)) (node (lf 8657838175) (lf 8707709957593427836942) (lf 8657838175) (lf 8657838175)) (lf 139104664527037)) (node (node (lf 12684861595) (lf 9372062967922403770396) (lf 12684861595) (lf 12684861595)) (node (lf 12416622745) (lf 1112516662316040228) (lf 12416622745) (lf 12416622745)) (node (lf 13282196226605860028456) (lf 8781650066171335786528) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162371)) (node (node (lf 55528357404707) (lf 8855446056262632734764) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523341855) (lf 6493947543058389352456) (lf 8523341855) (lf 8523341855)) (lf 69826438324327) (lf 3244363))) (node (node (node (lf 9740061028098481635332) (lf 102265185058846) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906250925) (lf 1112466082901360648) (lf 15906250925) (lf 15906250925)) (node (lf 8120967255) (lf 8707655913298387664908) (lf 8120967255) (lf 8120967255)) (lf 16443547861)) (node (node (lf 14429708439) (lf 15034122336) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912544936) (lf 1112518859862933518) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15772459235) (lf 8707583863400931000346) (lf 15772459235) (lf 15772459235)) (lf 9445881521099734106302)) (node (node (lf 88521357615247) (lf 9298023796645367906344) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 1112511166368432188) (lf 16845856923) (lf 16845856923)) (node (lf 136904835670185) (lf 8707709969688055742500) (lf 136904835670185) (lf 136904835670185)) (lf 3162383)) (node (node (lf 3154452519) (lf 9297996781644673400884) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567457) (lf 6936714436824497684488) (lf 70922862567457) (lf 70922862567457)) (lf 140203773485231) (lf 3277151))) (node (node (node (lf 9887652997285959254020) (lf 125355600674856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812884109) (lf 846775145363636232) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569883) (lf 9445795892225754628108) (lf 14698569883) (lf 14698569883)) (lf 141303956185273)) (node (node (lf 1269787) (lf 139654083887216) (lf 1269787) (lf 1269787)) (node (lf 11363716799950966136882) (lf 1071955127940530202) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705812644005) (lf 8560136011600552755226) (lf 134705812644005) (lf 134705812644005)) (lf 70926889590881)) (node (node (lf 8191210140627843072142) (lf 8855464068462118993960) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899919622172) (lf 1112518865902731368) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1941613) (lf 8781496952580097933360) (lf 1941613) (lf 1941613)) (lf 3227941)) (node (node (lf 92919941079177) (lf 9150666030031676768320) (lf 92919941079177) (lf 92919941079177)) (node (lf 7121298999747529801888) (lf 9445579717244617195528) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132507192107241) (lf 3285391)))) (node (node (node (node (lf 872488965) (lf 16107044875) (lf 872488965) (lf 872488965)) (node (lf 8560118009301034107016) (lf 1026943874570682464) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15638012041) (lf 9445372553860781031436) (lf 15638012041) (lf 15638012041)) (lf 111830139851395718072385586)) (node (node (lf 1269907) (lf 131953073193006) (lf 1269907) (lf 1269907)) (node (lf 16040583343) (lf 1112473779751305228) (lf 16040583343) (lf 16040583343)) (node (lf 140202833862871) (lf 8560027918612425900046) (lf 140202833862871) (lf 140202833862871)) (lf 8658067565)) (node (node (lf 33537051025421) (lf 9298023790048298139676) (lf 33537051025421) (lf 33537051025421)) (node (lf 1368215) (lf 1153019921635999776) (lf 1368215) (lf 1368215)) (node (lf 57731273498665) (lf 8191147090228696973344) (lf 57731273498665) (lf 57731273498665)) (lf 141304224686305)) (node (node (lf 864779649745649816) (lf 9297996777246626889772) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084401006900703232156) (lf 5682236760618164142088) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132507057823917) (lf 9445804925813288452156) (lf 132507057823917) (lf 132507057823917)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 8855473108646722584676) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 8781370831999322030092) (lf 14430150867) (lf 14430150867)) (lf 9224480056518695862450)) (node (node (lf 954862087519273106) (lf 131954281152576) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11215908654132681343016) (lf 1153019920293822476) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 70925010329633) (lf 8707863079980758712334) (lf 70925010329633) (lf 70925010329633)) (lf 1153060609606910140)) (node (node (lf 103914654638221) (lf 8855211866882985787432) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 1153019921904435236) (lf 16711688377) (lf 16711688377)) (node (lf 136905372803303) (lf 9445777888822361391136) (lf 136905372803303) (lf 136905372803303)) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 9298185928430976794668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 8707556831907562078216) (lf 17114341567) (lf 17114341567)) (lf 110621361578709332567834670) (lf 3211609))) (node (node (node (lf 900803497552822404) (lf 123155906297886) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12684992653) (lf 806229004821676040) (lf 12684992653) (lf 12684992653)) (node (lf 189124053827670) (lf 8560136003903971360780) (lf 189124053827670) (lf 189124053827670)) (lf 1040503)) (node (node (lf 1677910025) (lf 125359358771296) (lf 1677910025) (lf 1677910025)) (node (lf 1080969475564880040) (lf 806232304564568090) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1876069) (lf 6936714446720102334490) (lf 1876069) (lf 1876069)) (lf 2105473)) (node (node (lf 105014166282383) (lf 1035937876733116456) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026797) (lf 1112516663926652988) (lf 35738222026797) (lf 35738222026797)) (node (lf 9150666052579047833768) (lf 8707863092075386617892) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3326223)) (node (node (lf 11745419427) (lf 9298167918430513791028) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241696) (lf 8781388844198808289288) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1144046262788374702) (lf 3457383))) (node (node (node (lf 11543879812) (lf 138549740404776) (lf 11543879812) (lf 11543879812)) (node (lf 61026184060943) (lf 999897532694511624) (lf 61026184060943) (lf 61026184060943)) (node (lf 8389353501) (lf 6493947546356924235790) (lf 8389353501) (lf 8389353501)) (lf 1121531563521933496)) (node (node (lf 85232590957989897477251082) (lf 6641530511643681980440) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702591025317) (lf 738678307805233184) (lf 134702591025317) (lf 134702591025317)) (node (lf 1062977070778040484) (lf 8707863086577828479002) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 70926889394241)) (node (node (lf 35736342749209) (lf 8855473075661373751336) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472891) (lf 1153049056546578536) (lf 139101174472891) (lf 139101174472891)) (node (lf 68726792478765) (lf 8781650074967428808752) (lf 68726792478765) (lf 68726792478765)) (lf 3359023)) (node (node (lf 128104447402121) (lf 9372062987713613070400) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933327044768) (lf 9445732839631948070920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141303419363561) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p31247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c0908cd29e9307c402c4f478e863d16404874c9e87070c10c4f4187b63cfe34f88c29e7b3c2c45d498185da26023e5c7cb0fee1eb279dc6930db13a6e353858c9c17007c0f880731c160b1a4c6c01f1d3526264c489710dd6263279cc29d06493cde3a1805286b30bb41e183589e6b08bc2154f3182523cc2799c2a101313cc6095812318413cbe35388c29cfb132473e4f2d918a22ec37588c09e5713142434f2985da0d62793c2a10ae208ca792c3d305893c8e3a688090e863c8607180529e3f08a42154f1d84b63c6e0d582368f0f1e7c3c34f1985fa072a78bc43f0c7d1ff63fe861e9e2b00c409a809f01853c4e00b81ce9d7f005c0e547e78fce202475f4f1189be162a3a3c7f70e8d3c3e01384e51c093c3626184849e1722fc21988b69e1307c4783c0e300b13c1625e8f0381c6061a3a2c1671d51016e400874500b3016c00080589e030c6c1fb4eef80723bba719c0cb1c653bfe3a88ec103193bf630084349df706ac0e84ef98f521dc23b0c761100e1dba77bc2a11d751dd63cf87749deb0f4c0c44ef387c60c9433b87349de313042414eef83e20152776c47502213bae0d882388d6713343594ee98c0a1b3c2ef4ee78c921b02761c0331d853b960d582309dc706ac0e54ee1867a0fda76fc4b7090d3b762678e7c9db703b402f4ed9879a0b1276bc0171d553b5600881129da712f40c44ed184b638ba767c03303563ad2766c47502293b2e264843a9d9300f404a4ec78fd60ddc3cdc7f70f351d563cf87549d8b005c04a4ec384b6020a760c7f70ee53afe3c182c49d7b20243e34ebb8ae2177a75ccdfd090d3ade2b8842a9d6b096c0e54eb385423ac62b886c29d5f04a42434ead807a024a755c57104713aa604f8ea788ea043a752c01f00e512b6334866509593a8e0d5801a9d430c5431d85169d3f008c27481ef0a6314c42034e9d8e7a1eba74dc0710e961d3440388090ec21d0c07e800700a93a6614b80948ceb19d431f4e97803e01523b2c7f70ec91ace36784ae8d5b1ab4359863e9d2b07b47084e93848e3a4674380729d1f1a9c127812b0b1a293403a4e8d8b1a3a2e3f687cc87c70f8c1f983249d130bc4177801a9d0f29342c64e0f803e07c47074e85854202523c2c7db0f093a0e0ae815f06491fb63ed87ec9d030d0407a45cb8b9610aa73fc0d308a9392e33283c51c951b6633286d89cfb181421d4e7b899e1cd23abc757100e1d0273cc12118691ef63de84269c3f198c70f4e77807201cc3a780551ceb20043a246818cc61a02739c8090fcd376e3318dda9ce30d146ed4e6f861e0c2c0b7480f8f4220444074e6d8cc60d0c33d4e6b88de053c07e4e6986360ffa730ce6100e51ea640487a89ccf36d43a54e65804e398c0384e1f8aae387a731c4051cc31d543cf87b08f1b20143c6479590221e5272fc12117653976276863e82eb05d41714e5b8cc6153433d4e238ca2167435c478f8c6a1af23b6c3c90bb90bde0f983070f1e1df20a9c153060e388c3b642e385c60bda72cc6650d121b5272bc5a10d7d200e6a58d55048631223c5c6510d7905d63c5880282e305c418d81749cab1d34729c8090ee13946328859d09f618cc35c4e4f8caa1af23fdc4d509f51f7e3fd87de9c9b198c32783390cf51e2e405878a9c971a5436c430585d60c12724c3b106931a14172c2e50691391e34486d692b315b4361c1ab04651afe36186230d7d241633480cf087e1152282c6630c96241a27fc6530d81136e331890483c3199c0f084db0a2d100627f86250a090ff6200830b07f925564ac894f0dd6255251bc9f3146e1c0c51d4e4586160c6410d4e4393ee293c3738a509c83056c71fc09f021d38f632b84fa9c770d0410e4e39827638d271bc0b31c6b00c403e4e33867a064c07a47e39c0e1394298c7af0a621cf639e87e29c6309d4717c03300fd38b67008e2b9c0e38a63f487ab90021eaa713c31907f1389619f86808f7f1ea440487be9c4720143c84e218cc6387e1a186809c3b13942f78a429c3714dc3f388090fc1099e31186350895087e133807e84330864186821e920f0d0c33f49039206241a70cc3450d0124161a2867e9207241422bc4571205385e0f284d50a2d385632586789c27035c25583cb08aa18d436c4e11804a08fc707c0731c1b0b0c705c74d10121e0a704c28d0bb9381e2728023080d38160398e038e9e1cee39d87ab080d3806272858a9bff1d446fec7f70f9537ee2758029080d37e6220863e9bef00840f780549beb15b42154df38ace10aa6f8c2630b4d37be30a843a9bdb1ebc3bcc7db0ef137ae238863e9bd30d340ac810c9bcf17ec2b385a69bcb09fc0454de388ea10aa6f0c601087101ce03480729bbf004c6e94ddd8c1a169a6edc6490cf937660098dd784c601fa045c06b0115375601481ed09d206fa6e9c25500fd374614580949b9f005c0098dcd842201826e5c34304293726030805f0682085a6e3c33d07fd37162f3858a9b870c1c3c4878f90221e3a6e0c20300c136fe00b8dbd8a1e10526ddc20b00c136e62fd84389b6f201c3ab40eb81d60c926dac8070ec129363f687db0ea51dde4008776815f029c057801a83bb199c0ee832493030f1434a83588a37146c52685291301146e28d851f130536ce0ee851685eb0c9c17181bd06d60bd26d8c0cf08a936be10781fd0649) (ReplayFast.packedGroup 6 0x3f0c81e90658ebe1f3a831c57508554186208844f0c7d417e0a38e64a08b00e4822505d88da3c3282dc4eb1b89413e3aa80769b8b15946e24dd1807a37423dfc4050f7e11827a6c1ff1e993e5e236904f097236d47cb5059885a1e427b7c0931ede02527fac1ab1fe93ce614c8f38a0af05ac0b683249edf0f1c7b74fc389723f0a82ac27b0129414e04f81129d431d0c7a28ea0a0a3070400d504f829211bc07e504d83c2105a7a8c045008e0c920b2c1651ea11d86236814701fa1d840c3504b81e23d7a824c01703a1411e0a28088a08b053425e903d030e410e760875aa0831d046db903ca07f0134192503d885e05340444f3783563cda81dc5671bc540e6071880aa06f009c27290359c0601c2819c5711bc540c6119823703b640be1e082a6a05b12dc241455d8a1e1572815c263010540a63ab8054a04f08fc03950258ac608e2811c1b109b93fee3278ffaa04300b402f465b8176196c05e501f807a3a1280dc027047e406a80ec56b0ad218fa7bac66f1ee9406e7308fbea03302ec05e90178cb60c1280ac5a908561a6c2328488a02703b47b450118f523ef27abcf57201f06c4280500d8cde17a429b500b8e7a14da804c7550f79401e2b5842aa00b0a8411c50038f661f4a800c63908a93ffe23c835702253ff612b85a69ff70ce43234ff98032073a7fbc4311f733ee404540c5803e08fc7318ea4817f031400880be9feb09740e74f47847e07ac7528f471d2d3fce2b6825704653fc611d85a69fdf05647bc4fed803e07bc7df8f771d2d3fae2cc842a9fd311dc31f4fe7854215327f2c1571f1d3f3e2b382691f9d3f8e2b685a69fc307ec02e44a5888a129422a4fdf807201527eec7350e663f6e34486da9fb30f1434a86da9cbb13cc72e4fd78bd6383a3efc4d50a2d0c1e3ef83069fab024c02283249fa710fc22a4fd18ace3f3e2fe85a69f9b183c2804f9388623e4a7e5c5670bee169a7e4c1f100aa3f1e7bb84049f8b0a2c2a64fc388ce1212075c0f301d53e862338fa09f831d540384fbf89d2101a7dec4df080d3eee30784f50b4d3ee613d854c9f6f0f0479445358a6a06e42974fb58ca61af27d9c0230f56101239dc73b0fd13ec6021805e9f5f1a641ac4fad864a034606880d500353eae6db80889f531a7c2f985909f4f18e42814fa584aa3d5a7d1c50f08213e8625a84849f3f010c00d4f9d8d3e17cc2c64f9b804207ac02a4f9989d63d6a7cbc7c509093e567af805c80f700c403d4f93807237927c8c4290bb5142e0d6850a9f1f04bc71f47a3804e101a3cbc3df0f2e1e8a7c6c4670f793e2e0d4801a9f1304bc7bc48178d9a0b943ccc799102d200609788008d6711d43594f878d9e1cc27bcc0351ef13e163fc85c09f0711b43c84f8188ce1eca7b4c02f1ed13dc60f480549ed3080c02e4eb587c23da2750c01f00e139fe01384049ce315c4735c50f0bb9399601c80889033091c752481181ce03bc192450b89de142c26e480b8072014a404c0390115201e0248e84900b012404c4801813e02f2339c14f0ce61ffe00380888ffb159413f85c283f707ec10683248fef012404947f180721d2c6db808a8fb7010c7b842f7803e0bda3d2c0331d691e7e0348e648ce701b4735445788ba115a284c6610a11197632e86728d97197c36546cd8cbe1b32364c65f0d91040e0368102820301b408040ff80da03fa07ec06d01f90236035808c810f01ac043408f80d6023a044c06b011101c6034807080eb01a403a407780d201da3ccc7a50f31187e402861e8e7f201439f400d8f3e00323bdc79f0ef51da63cf87688ebf1e7c3af47b390121eca3e8c80b0ff91e5e40587968eff20443bf47c38fb620623cec7db0f391f063fb87c28e73200439c47bb90021f023c8c8070f211cde40387368f73201c3f847b7900e1f4230fc7ff0c3d109e3dc84268f6b1edc21347b38f6a109a3c9c7bb084d1e463d98426860f1e4c183473f8f220c1a006c73f00191ce639c800c8e6f1cdc0064e5b8cc639c2723c4471cfd38963328e469c330d0c72d4e138cca384a70bc6631c3138563318e149b67198c71249078cc6241a36ec6671c2d1b5633286d48db7199436e46d78cca1b5a33fc6630cfd19ee331867a8cf3198c33c467d8cca1b6a323c6630cf90bd632382f49b63199c6d945178cce145a4acc6691b61115633484548c6318c4750454d84ba2562282c54d0a093dfe1458157012d3df60248dd08feb1fd43ebc7f70fad089e00c822702253dee12886c29ef30c9407782fd01753dde3d487429e6f09440e7474d80e61d344048f369eeb1b1c5284f738cde23ca7b8c02f1d453dbe14783248ff31f6c3fc4f6d84a20a2c0d582310d8615d41ac80969ed71b1c2e14f6987e23d7a7b3c4df03563d9601a81ce9c0b009c12684eb1c093d8e34782369ec301ac3a1875900a6022406e814503413d7e01f804106493d762b285c285ef3a5c029833105ed3d6e2038e290b153d66015807c8e931e7c3a4406784220196032800f00cd3d5e2b8828d04653d563538486831b038c261818c83ab082419241cd83aa004c0e642a3808e0a8c04a4f53888211ea7a8c16306493d3e0138e048f8f1f1c404877103113d3610983249dcf1cc477387328ee700d477d476390121d8a3a3c7470ee53bae2b98eea9ca7394c3e34f4b9e9630dc08e8c269e97)) (q (ReplayFast.packedGroup 6 0x7c814d0291f25474e18081cca3a30c9479c834b0461473e0f5823f058d47367079055809241528e5c34f0219436e09b90daa393012400d51c7826a38d2028c0e300a147167c9827f238544be217912ea387427416151bd806646f28e0c1411c6946fe019827100fd06361e9818ca37b09c4041519587aa46528ddc0490fee104c0a2844d092546e62658436a36f1c840d351b586aa08c28d9c297218d45d612a9174829700ec0a58088a36303b403251af813e3e3c23b91ad8cb6112c05e4f13801e3c4a8d5c01703c210528d4c255232d469e26088e4a34b00bc79b51a38056374a8d0c41b233f010c20a519d886623928cdd17b069e027c2148112a33300ac03f5197806201fa8cac6a306ed021e0a381890ee21dbc3b18db7011a021c2109193800e03f2051c0a302aa043a8c8c1291de9463e18081caa31b0964361518b809236f28c4c1370e89461e09e83ef075146160fb81a90395460e10182e0a30309cc2b6916ca2ff13e4278863e832306443fb517d8d4e159474344d383b2134a284c0350602074400c82ef03523de2269c4d30a1145ee1a78234a2f3183421c517784ba3c6a8bac28b00fe003c04a427784ee02028b9c46d023a03f27aac1290972119c7aa5171805645be12f807ea0ef119c3db8db7097240f40a6803720ed3fb601c8feca2db06ac1a78236a2d7091c039516983de1ec43a48058a2cf10143e58482834b024c0d28045008e0f8a8b2c7af22c71fb42c45161824e422a8afc43f22bb035c22a515b8a721b728acc1570fed455e0939155890e3f067e087cea2a713243088434a2a304843cf416182c21fda8a7c7c9229b1eac201514b80e2399c07f51498d6a16b28a3c3e504020b82142c28500e940fe025903e8ce719cc3a551458032004c06051438356074a8a0c11921b944fe024841287f70cf41fd513d86360c2c07a513b837206ec1bc474d80721d3289cc41b226f010c0305135806a0304899c01903a14126824805ca263155410c405b80b61d3a897c14f1cc9448e1248076a22b194c35c4fab9f56327c2728ca09f5713a42758cc488af115422b49a1835200bc020801a933f09a4862499d80723eac02a4999a24644524c9d11718ad26464c889a113320d744cf4991932226741b2899293230d841b689908e9b007c3a640c9819a032400d512d9ebe006a895c02700e544a6563803914d5449e14d829f064944960f68976a247091c88b46739b6a36dc2178672a24317e4862511f89be40d60139034a23b034c00d511b88aa105a881d10318a14466127824d1a8d445e88b8d750492353288bc243047e355a88ad10b18c2444e11e8c4aa22331242758c6ea21f00e4043510d878e0f0c755510b848e09041228c448cbb190432e492b8a4a24aa730c0271cc21012884c429220f199c33285daa20b10a40418013046d440e1258c42943b012c20a4a1b806a02ea481c09d017511660118fc888af240c22b8a1d08b2288a22bc45708b6286a84bc035017e02f4175909680c73d7c031507b8c0a10d23bfc2470bce16323bed07b0ea10a166ff848483e707cc142877f0ef9440616287830f023d146db80730002021a87fc119048e01d287ec429021608e206ac0d50196017a87dc027216543e66fe848aa1ef1b1c24a50f58682086a743ce8700ed43ce3538488a1e3098c877c56d046d43b63e58488a1d7106c21b50e981de0fc40d35019880a1f2c2424fe181da00b41f083eb07e240647af809d1fc1439e0ab80928557007c01c880901123a5c02983b5018e0aac0eb82f6a1cb03c417d80baa1c7044c870c019046d437e09090dd804e01c286dc09f069e044a2abc557120d43662e790d783ca145a86ac01b1d12077c192468d8d161a3421550d3868a03d2868c00f002e074a152c2a502be025a867c41d008636f2866c7330e62192448350a1804a139c85050cb8ae23dea864c3b91e51431e024809494231a0c3644a098caa1a3c794830b0782153418243df8dce0ebc1ef45cb8b961b5a4b0c10506b1257e504896112be14744ae4a09942214ac2928a089423284428f8a0aa18b159c2d450c38d121b62860c60d08693b7e2338ede9eff119c2484f6d9efe3db285fc3cb0db542f634d85a8a1771e443f2858c843f00cc10f506fa0de38fa85cc4290b4d42de09a8e3ea16b007c859c12700e13eae7d58740a16304842368484a15f109c6fe84829c8304bc72050ad8cc6156a855c20504d20b8239cc7390e9d42a60b08092a0d33e842339068a14f0fd4170477b8ef61fba852ce730b15428e00f90a18b162934039509f8cb618fa84ecdb70f01426e23a8176a133159c2ef50058ae2401284bc09d064942563bb81be9f0b3e143c95093880e1de63d787b10ef21d240df800900a9400e8018492a12317c4716508f8d1e3ca2846c241211937560148dd4a11b159483f905aa117008c844cf0d210f1f2c202508583d20b6a841c74900a905ae0b58092a103135431f506388e6418a83fc7ed0f2541f60118404a0f737f478650799e1a1f143e48db50f5603f40028404a08b038c822507789261134209507584fe0232839d073080937962188de4a0e71f2c7e14ded8d3e1314245465d865619726eacfbf1bda375234ac7b70f890f1634a83c50dad41c60a28e64a0df0f0c089506d84de01fa835c145030d41a66fe8426a0cf) (ReplayFast.packedGroup 6 0x3dba942c6670cd2012420b52838256048467d5281825634ba93fc43f0895398e7318076a4fb11b42338bba841f0fc410782e09ffb15b47fe527b824e3f0a93cc46f0f2149de0e690d1059e0252929c20124a549d6237814901fd49ce17882ed022549c60908ccea4df00d40e681d303d2006450d80dd00b249b67bb907ca4d715b42d25269828a1b1424a526783564972932c7511bfa3e82931c157013e024c69880471faa20441f3819ea4c3027c09b80350602030a92fc4791fd1497611b8fb70465496e01a8ea2a1c315b487052598ada16aa8a1c0350602450a92bc03503a549563378462a4a70be40e643058cb20c12928c6230c6614027eace831fa9493e33480d7064949361d081050751480e35a90c2a15b199c85651ed85b60b7419d821a8e831cdc3a0500f8ada08dc811900e9eaf3d2c7ab4f6b885a3daa228c1272069034e0698450a35f04bc8d7517d849e45f23b0c11d0ec13e0e0368f82a197396486550a1849a42827cbc11d1f2d44660118f208ffb179c3fe4e8f80d23a3a6e6c41f1b9943961239118a15700b4872460f8c1e42aa7dfc0291f7d46160108fbe9b9f107c6e74bf784c22fda341c02f23090ebe1d78682a2db0ecc8f644d38a3e134a869c25922d928261c18a08819f033c86946b382b61aca8bbc38f2405408e2b691768adf15cc811450b8ade142a723c6691c8d38663258e18a49723ec46286f911f949261f582e09b33010c20d8d98a48f10648bc5245819605da921c4cb1bdd490620d8438a47f11946fa523d8ea2437291dc3bb054d48e619983fea46f15b42d44ff780723fda91ac75521b948ce04f91ab0035124e2338492a463106c39f522f88ee1152916c1270efb1df487d50e1869e438408651ad813e34c41f5812f21b60d3c1298429241208dc1cf823502aa005c00982fb21a943de25b90f6a0d700d48354451819e11448d6522b8cb213ea907c28d05b947e6146917a900300b407688008e730ba417380270e7243723b6c76d0bb547d601791f880cf107c0338619042247d421e51e582b20f840d151d589aa14f46d851cb813e472a8c7c035231d41ae1808f8b1022286a82dc6110b513b6e38d8e5a9bd3090482d4d31826637a2632c25306960a241184bf78ada0d2c11a4b6b96d631940968d3121f61d3c3d58b6b1cfe3192096c12d17ee37060218d9d883600b476d4d99805e37026bcc41f0871356e108841f0086479267ec3450c8d2dae0968bf716d6366467e87c90f56100c27284e91ab533f60968bf71eb2045c6bc8cfd1c7241746984d5b9b3a38c46ad4d79826a35e26c9c263233135e60968f5917ed04b68358d31025a483a65dc42f04f62022096d06b1a62008c6bc84cb1b261e7c20281210f4e33f46db812d22b232ea6bcd22b197635e421d4f6d9cc2367e3d387b11b6e1d241554d7980723db430686150bf636646bc91d51b3d48ae8358d310fee055c3cf812119f948a6306843a9edb3674914879f022e38146ad906b1a62008c2028e610f52091c6bc8f4b1eda367c65d84311ec300e47b052299c0a356c8358d310046132c6c984051cc21e9c1238db71af204b47b68cbaa44f3ecc3a75225807240f27b2c4df1ec936be04a809705b60b7402283bd1b5d488e23384869f7709a42b68fbaa443194434786bca43f091c787506ba0d6319483e87b10eaa42d2835d06b0062038c261807d106202cc46b504180724104790506b81c612cc0188023080a1eb43d88ec10e923c8401b8039197601f4049811720d548760f890831c0d486e78f8112a433193433c5217847638ba90ac21910f5421613d90848c0715c43018e08a3e7182421c507789461b627d7c4751c812db6233848896d315b4119476b885e41da39fc61508710cc60858fae825b008c7e3812c82a31ea4202412d88ce10bc01c808b04f602240a883b5028a12348f9802300d62da45b6805500a60cc40eb873f0ed641f43d387ad0f621e446fe87550ac6037467e8d31025e46bc7d08013025a01cc11d8232a427027c08a51f3810a364c8f99211885e0222841d0830f61483e71c8c64a41b186421e505988ce4162905c4651d6d2dbe11f807696d700ac20f8b6b00ca483402f4b6b8056374c5b58b6f00563d6420f80d51bc24664021920aa41b00dc5b58b6f0056107c06a8cbb1bc2367c8cc823b03d208446bc827f1bca1d743c284390bc20b0a905cd9f1af232ec13f8899044202ba06ac03d1d5a035476446c987661a1c17287990d91482604f810ca40f04bc0738155235d3e2e0268f8aa40b133c21d50cb8cfa392c1df83a48baf175c2154f4b851a432a798cf311e950d263ca83488c8b191417145538aa63882901c3332403195418251ff8e3a0cfc6ed51fd8cde31ba8fdc0cb02dd47e610181cea3ef192433c51f5833a0b82365c3c90cf91a0e37386830d9547ce65d814f1b2547c608e8086a3df0f2486151ed8d0e1b2a750c01f00723a8402a499f8bfa267a6dec4191b79193e32783390cfd47ae35a85a8a3d31eac3da40d5878e017c03080d501e2076c19251e78852436a8f2c02d00c1469e33791a689b7193426d51e383ca0a9a8f0c5c50fea1242467c8cf1c2e388403251df8ebe1f728eec3410649476e1c883fca13b023484e82c4a3b3049c03a51d7805e0be410381ca865b0b0c19682c4a04f009481351d583e2))) (q (q (ReplayFast.packedGroup 6 0x1d243d387af0fda04b446f8db705ee4d245fa918301da080c0d3843300c92d66127802703563d2c6cb8565086217945ac84df080e1ebc3f6869f0b112d665ac8b5d047600d40d9806923ea073c5f881e927123a844ce87b3028a03ec2328f8f19ed3afe01a80ed04063afc7b45393a6ba15f41f5823b027a0c041cf928b0d1e15dc95c86510d714e462b285e50b114b36127857d26da4d740138f6109ca101c3d787ed259a04b47a58cb926931a7c90752cd804e4db42be824f1ec2139420387af0fda08ec1f5813d06024a2c1cf869b241e2b6e7a58adaa41f15942f1858895b70bb4180813d26922b6c10081f5069635ba7b0cad115a632d40d592c3027a0c04632820103ea35be40892cd06492cbe2f786a10b21237e08b903685ef00e44058e9701ba07a40cf82f705ad15f69ae936d0afa4e4245ec12b17e115f6730857708020934127857d1aaa04b427285ef004e101c3d887490f522cac5979035119623ac08b84330c12237c6ac8fe108623d845eb457d804e15f420387b10e9204f41f5824d047615dc20088cb117a237c90785e105c20b7470f88ed0e0635a414685e31add483e2bb8401119610cc47548df917a069c46f80dd01da202c70b8be10e0a23b22bec3eb049a08ec272857d166e46b467190090862359c304920ea01301a486f846d20114e469b685771f563d3c9c883eb004e15dc9b68fab080e1ebc3f6840126ba4e4a9c8c57726da3eac9c85393849a327c65285ef119622f447584330c12237c65186ff0aca16229c7c24d271d4e467028f4f271f093c64d538d85f60c92982c30126094e2e00c801301854e263a1875905554e1e10292c2a70b065c8d7538385d60bb41cf538184a20b6a2aec4190ab94dfe20f91b0a6fb027c7bc5305a60a463a9bdc5e522f94de6265843aa6ef132c21e537589d64b746fd537385fa40fa9b8c2511e254dbe2f292eea6db18649b5c41908714da626f8f36a6cf13ac7a75365818e3a929a6c3eb26994d8e33186650e654d8631684faa6bf09948e94eed82b604cc1a78eec818f10c401c874b0e9e36dc73a80890116031c029534b851a4d2a9aec61b24094d6e30d9352a6b315942f18e2ca6af099494653558d8a1cc22c7c0690f5e1e9c3d887ed0f221d542c7847f00ed4d4e267843ca6a3107489b534f804e04ac731534d84ca0b828bec12b22f90ed61da86510ac14d2e12982dca6731ea499c5349a58632e21dac5610abe135428142f7828a09ec88740c7818e0ed414082f68c07143c3014f2b824e198634f8f2a8cbf197c33085bc81ab00b406a5347a50a01240168e8901a94a9618092a4a68b00f46dd53439c0a2f52284c13d0a11016e0f5805b204d4d062328f0ca67f091c7a7533d8232061a911c4b924454cee04e80c2a673101c26f91429c0315942f18e00a5ef027497b53378fde1d548b553358fde1d548134e0d9c1a45aa999ceb317a94cc62ba8232a65f055c98b532d86660c92995c4df1e9d4ca617682ef1d5536ee0178dbaa64f4c6c3d35325a1da37ea991c46d02461a9c990d0ed20f94c7e3e58fa0a63b159498dc42d24f14c66050844aa62f434c1a78133085204427c2c5651f094c560a287f69e9b37ec275824b1e994c4e049801501760ccc0cf531185fa02fa356c6ad074548be12286a70b213d3635392dc8d2b3d3407580648ceb1a5424a40d381a648ba2adc32503aa19d42ad530f8d4e048c243530d8752088c1d1530b880e38a42c75309813a006a983c56520b14abe0a08301255e4c1600c8a1a8ef3008c6fd84eb048207ac3bc5303823a4c06236908aa5ff091435390baa5fb0efc33e52fba1f21eb297cc14908de125297bc09f02e54bd63d4907ca5e71ec43a48f069d8f0f5476352f1828a03fa977c5650b194bb62bd8482a0a704d482952eb9c7602ea974c4df25714b9e0d5825905f2074a972c6c10e59479e8f390d2a5c715942f392d6a58f03c496352e1800a36d48b952df88da047484452dd8f5e1fb42c852db8c7213ea96cc4eb09ca345295fc4eb257d4b5e01484eb04823d6a96ac2eb05de0742969c00522e54b4617582ef0c5218ec27d81d0a59f00b4074809d01794b3604e8a1a83ef081c0fb8324a59704dc08952c981960c92963c2fd14353c961228f24a58706ac96152c58036027479c52c384b2463a960c2591d654afe2b28f5aa0f311b408e9078a57b12ac3974f19805e081c78c52bb8032072a95cc25922854ade08d8ef49d37091474d52b59c8e006a958c46d256142ee2b285e721753b1e12285f30d423b1c2c652b39eaa1642958c11d09094aae0d592aaa55f09c48c741d583f20752956c799075d1dee01484eb1bd21dec0df52ab869e096411851058fda163a7aad2ab058d3a367aa86a71d193b5612f834f0272441476a8082a55739cc3c152a98d8e27ea953c09f026a02f2952c09f026e286a801c4670972400a93cc06d24f1484e23a9212a54713ac120858aa543391c3ed529f877a0fda94ec3db058d4a6e09484b91eaa394c77a47b98f721f92828c03d005e3a22149c293012e0ef416e41c9839241427fcc0111ff14a6617582ef03a54a5e10082fd03993dc601b8f711e254a562538416a527106428b52919bfe01da0b5c04502d54a3e2368121090d4a36180813d25170fac1d45289885216a27b7c0471edd4a1e02487f702ba) (ReplayFast.packedGroup 6 0xed40f94dc38cce198c2af41f39e9e07cc4664d6187da0b82632c2eb05de072a1f2c1670125052e070814b07ca14642bb840101c213944ee4a158ae238224eec41b11951616032843d0b0a0ed676d83b487cb0f84070823b049a0f94491c1270f3d1616466858511a10f96016814b1a2a2c0457e86190422373c6e682e118ca0f947af4583852a0c920a5c203258503860708f0f1efa248a070c14b01c215dc2c1828b04a206ac3618097012a08c42b9800f008e01141e18a1513ba4b740e586192455285610082051179277614593809247248c013858309ca101c3d8875521f5248e12780e107c22f241f080e10296299453387388b07160c730465f9ff607322c1c14b01c2093c2c1865f150a2a1c39c8bf08cbf08ec0a58205049e03841f08923024e2f249558e5e8b07197c13d814b01c23d2c143828913ba2eac60181270aca10c412780e117e22a1c542814b004e01c481a87530e96137c2c187f91b6e39dc2e0808d117a141c0a6857d17f12776093814b040a08ec491cf672069197e07083e1179a0f8407092cd02973df40a542f584a64b920a5c14b05ea40da0a5c14b004e398c17ac0e107c2381432f414b81c20f84013823b049a093c5ed8bc514da29a45eb8ba30c32197c03890350ea61d2c2c185870ff236dc6b08419124628541c482350ae22f7c218814b124628544e7839b072a0a0414189dd13d60bd41938dc29ac309ec1468bdf0aca10c42e0808b0a0e106401b84148cbf049c5e24293a28e0a4c19240e181c23df432f47398356319496181f5035600d49618201064a40fc984465f9c0e1ec43aa90b50e72139470387a7206e3c3c11d824f0cbe1ebc3f683e100d235847918f4b1ef634bc2b1920f086211fc3c84f239c0e1ec43a480391d2e07a4787823b206e045c28c857726b9358664792ab024231ea39cce070f621d5485a84e51c0e1e9c3d88749206e3c3c11d824f0cbe045c6db87af0fda0f8413d85190aee1ce401c88091d2e10c40f4935d1e9634ba39cc5190aee323c9ae83011e960b3464b83a90d36483a32fce051b6e0f8432f8127022e34448cd92708cbf38141f0812704f6322c404828d086234621d8c4d9085507ce2c088d081c3038473041d785d64cb20a8c28d1d5503860a880e08303009c9af8301231e137c00c840714361ec406e8749101505460a8823b004e06041458095024e01c481a874f09be39d47b8418183ae3d2c127823b0552060481a84df03e63a8432f81e92586365a0f9d1431969075e10281ab047606047b290348303049c0a840e19efa0544127823b1c0a0aa401380e11aaa327c39c8d67051a15c4972823519c60d1c75b8119028e11948a540e18c3205441278e050552060439c80e10c063562070c2a902a21ce401c823b1c0a009c0938ea100e21d2c3a78db71b6a39d481e880b01c2075c79192e521b60a3423a8d6083af417c0a3842101fe443c0eb83b103e53c8e3018ce68e73049c32fc5650072381401380690e7201c481a85830cbd06067028027271e049c03890350e961d442c185871b6a37f46d58007083228544918137072a31f44f5928f030245ca6d5c1271e4601c20a8c24f04760f842bb8151267236ac588933b1a5536ae30c82051b554ce60a8824f047638141f0802726e22c4c5878d2b19263d2c69e843126724e229b8c3e11c0a093c0a882051b3d197e3a987f9018e10c432f4daf81ba202a6cfc035004e3d2c79b92c309be323c6978b071616101c2188d9e82a308ec70283e11a2a2bf4580861902a2322c1458dae82a30f847028d1502a2180c68c415187c2381457f8afb004e10c40a89388a6770a2c7bd857326754d963678ebb851a3aea9aec03506024d7c8c78019035a38f4061533b835600d495c83012586137c71e84fb03ea080481a862123a2045c99d53498f563ef2972d0db085245ea96ec25105163c4c04a52cd849e08149618bc8a5171c6c7fd525381ba4a92903c6c51e5a1bb437988e4a3eb1884315866525c93f7617682ef0471241e7ee90cd120e188c36d51a58aca13942f18f5aa3070fd430d82dca02704bc9be4f798ac616227b4c6a126dd39de13292529b570a2c16d4b7f89d64c2a1f0cf7d07c12be627584e51ad12bde57b8af906492dee217879096cf1a7c9b74b5d893e176a213c42716b337f4244456f8c6a1ae2277c4ef0a1a15ba597c2032349237e96e8406917b2a1c54283248afb40fc229841687c315f49b6935d07c2237c7878f4b11792b6e1018f13202522f67a78adb03660aa401384df117a36ac5bd8b7f26ca30141019371202522f626f869f006a06ac1288027039e47d40f488bd1cee300a45ec0270aca4dbc2f287ef1d0e1d5475288bc95b74cac132914291bf0f842be935d004e237c56d84e5080e1ebc3f68e011e9632e45978ccc95b7237c2be936d26ba332465a8adb1e96331a56dc02726f5237e1f0857d26da009c1ad83eb04ca04f4180928b073e1a6c7b084e52616159456d43e18afa4db49ae823b049e4b349c9812d16b23d2c1f043f19d6a3da21f0c12d16ba237c1f883e1004e139420387af0fda00d47bc934916ca2d9c5fa80ed04063e527bcc3e1004e139420387b10e921ebc3f680350aee00e474b81e926922d945b381ab0396073c18184fb0c66135c92e8f7b013e481c1438f7896bb009c27284070f62)) (q (ReplayFast.packedGroup 6 0x137c181903509f6045c316820d07e21ce200cc00d047601640f980190f3e03841cf812b17e50e7e01a80e1025600e4013907d02421e9c3d88cf91b6e1d247d7880b1b1e03742179047235d006628c813d07d64a34180935d27060e7c0fa868f006a1d0400c80a103a6194427d86b9089618b4267918308a202fa3a0c0bb0186194c22586b90c5e133c8c1845190220f1c0d141f381c2003402c81f308a21464200874109d227723a0c0e1001a01640f984510a32210407081f3024e345a228c7411fda13a42288bce8e83009c5ee81811a2d0bde98f8e7e83e7016400681f31b82038417b8b771aad0bde7f6824917e507ce6e083eb027a016411d800d01c2009c0f9903500e213a43a5874f17ba36dc73a82f683e7016400680e102421d0409080e11fda2cec8d68ce480b3038402c892319290166070823b03e601645d68adb1d7e137c1809035025632da02cc1f301c208ec6fc80e1001a146409e830126ba07a473b8027080e40d43d881210e92321492980589bf32ddc65b41f3801a14640708ca11f56092481a81f3196d36ae101935c9b4311b42444d9f80ce169a6b7c0430836104a662d0d503c60c925bbc12b0f3d019e2b6806696bf3d8c92e4b15813e04bc089438384ae16a2006c3830c2a0032588c1270256323a585c34724252c1e013812b25222a1256bc13d07d6069a542c6a31dbd0036013800d00e61d3c3d58e448b0b09b48a44383801a0e0c016841b2272221c169843887e303b41f88fe087070034070936d1802489c75242d98d1e45fc92e821188ee10aa107c6151ff9083601680ed1d690036006879e83fb1a8c245400d825600320fdd11f165d06d630a910e830300e46d540c79c660ea2033c34f0b521adc807400d924608ec0708181001a019c6958b0d1612084430c841f05b60b841dd858480cf00b411d80ed00ce36545af8b5b0c2a3ad4101820d0ada3ff42d492510ca2140418281b124ba027c09780ba801b06040708027001a07a40638bc9191e34ac69680390c32404402a40c783d2009c0638bf11b4e32d2063c23b03f607f41028619041e15b47fe85a909e6153c182935b0d7a18ac31b82670d1e08d411b828910224512006c1810476038401382a907062f246478d2d160e2c2c0068117206a3a8403884df0372031c7e88d2e801b06046478d2b001a06cc6cf400d81c234b430c803916122c3411d802700d234442b68ffd0b52137c27684f3080e40d43d387b11b6e1d247ef880b036a037439b809b150a34a42178809001a022413d8cd3028a0b645b48fff1c7e45dc6fc9144950b106483191530d790e0e11d80e1004e01a49b68bf1196a365430a924305b6363413d842f08ce202456b8759080e1ecc26f85630b4d07ee30c80e1004e32dc5f9907d0f3e048456b8cf9085e3ebc6c7418181c206046ad8a85040607ec09e838283f72a1410682031ab600b411d8b11162a34ec30a856d1ffa16a43288501201e06c41a58f5f261207ea1c1c23b01da0fac0d384cb16ee18542b68ffd0b521944280900f0c720e0c22580be96ef03840138b771b4210148d687ad1a0a37f40908fa0950b00b489c47398866069a0dbc21126a106069b68181022e04f45e68c931d4240d40f484df03724d7c68a4181a6da08ec0db86151ec21ce40c081e91d422f345438a8507d6331416e8301040207d41cf83c11add060611d9249179a060475090350372345239cc61526da08ec013912d03d21ce45e690111fbd391620384df1ff91ce630a83eb270633140138ffd09be101c3d887491b9e2a1c39c4cc58c2a0fac16e81db1c8a086c187831106823312896c615047649242b68ffd0b5219448078121069e33527b0c6150476324c1f5924905ba076c7b083eb15a62b44722821b10220c3c662c19f034e46b42658178836f4db411d80e1180233140db8ea1206a07a40dc935d1ac906de0708d3b004e06dc0f48da7a4da3f7a0dbc0e116ee08ec013806926ba49246b286091b4e10c48d6800d1a09052e0908cd681f306c4065909e801b00e40a584070f4e1ec46db874901123f7c07c81b50019052e0dc81b70295443e88f8ffca0231d0c8088ffca0970a245fb4f9588ea436a7bdc0e91f293ad602e8eb505c13dc6719924c9ecf1d247904f65a1b6027c7ff90b908ee3972791c6ab0c7d2b5e3d387b11b6e1d2456b4e7789be49ba6e7c027030207a47ef4ad79fbe4214404499d8c5e112a3a0ca8b235a2efa0f9cad7235a0484642414b8072267402a80f90e8103866e78f0f01c2052c0f98f22829739dc0f9814b1eca04940f980e1108300b4021841b2342017c8f9884103c202ba7b2ce051aa939de6e781f302960f8473b81f301c23c8e0a585771db7094476d4e779a56009c96c84070f621d5409580769b9f03840a581f31b9e39dc11d85771db7080c0178c65165e06ac0e58f190cb213ec316863309ae4974119809f051244b273bc4e50aee10044ee4dcf81c2052c0f9824d049e36646aa4585805a018482580648b070efc2ef41f38b0603840f9802f04224da47a7458381c207cc01782110476319430c841f1b9e373416d82e11b863c641dd8f5e83e7038420f86190b0a0384108857703e50a4614885828b0b038410885770c32107c2c24e1d826e38fa704c66f1c39052e070814b04a6106c44343b5899210f20f9c43d00ca) (ReplayFast.packedGroup 6 0x1d3c3d58e7e90073a6c0068d4b004e01bc59b8b3521f6437c86e807322d6345467181170476200c6b2809f11ba15b4972834f21b634c411b84770026077c0d88811213d400689f8049082a10e43fb809501ae400486c4e9b9d36045c59b8b350256049c0908d551a2a498c6714f838126025c00781e310224c4c7ea4e9b84aa0bdc6ae4d698baa07948914d67a4f6049c83387cf0002327e3aa90b291bb11e48a1483d883610d23e3c11707f700c4815425584aa31241fd8475272d0fee1fd8ce304aa31243e3842b0ac640221fdd0db1aaa10ac12a8c491f5e345409290dd0ea61fb41fd8d670ac615b46b2912d1ad2132421d85e11d1d15ce2b984fc84ab47041fd8d671aaa38e40188e35026a345403f8ce3107a327c0a38254907b0124018807f1c6a04d46718e391a2a35541fd8d67012a09ec11d87c722ea098c6a58d6507a615942f38f830f020b1241bc1672022088c04b45f98aca179c74d425584761f1c12a82631a96359413f83d30bce42721fdc3fb0af6312409393931a2915ee08b8e3487f715ec6a585f9189239f43048d690876132c68a883d1aca41b434f8d550d7e0f5c47a88c31b6623e437488fd0da6127c1fd88dd08b620da836c26b0282020241ec03120d917e62fc883d1ac93d5e0b384ae907b15ec0708d4a8bf315ec6a585670bfa0e0c2bd8d4b04ae1a6c7ab857b1a9617f42b38b37166a3f4441e888f0ca210ac6f1868d0bf2338c35e8d6926f60e5438388849eaf15ec6a585fd04763f4486286511ead4e4e0908faf19c515ee9cc8c4900d24e4c68a87c7004e3ebc671846d0242437c3a5874f0ea21e443d58dfd0ac6102424484df0d3615ec6b285fb0b494e669c98e391a29420603f801324b93e1e2668f868bf311c423984290d9e17e489085a70bb61ac484053959c7231229c9c2a91cfa35a41ed9393124631229c9cd6902f64b146b2869f1c6a0504795526da0fa3d9e01180391ece1ec28f9c6b522413cae35f83fd11852f6e12391d90ea61d443f68dfd1f3a109479547c797b64e4c64f842f1aba1f1c8dc8d148f8f4e4c64f84311ace2f6c8f98d4b085e35747908d6907b61314819857119c6051c08e87c7010e359413d85fb086a4ca42ef4f21899241ea3e3c421098a0f6c3e3866097b74e4c64f841b17b600e40119395189238e468a926d1e414e569c98c9f085e35749ca8d151f5e4e5e8a88ce2a72b106c5ed842122c14e4e9c98d5d085a201c6b35393809210840b083e51a2a338c9c4841b17b64e3e08e908aa7131fdc21b84a1227d4e0e24e843aa6fb17ec21d537b82424a3c91ad2350f9d4dc626f82610b594da61fe8884a58b098c8cb4139827246f2392c1ab2589151639285450cf5145e29f86790d0218941868516a58f151470a4ea3813e4b1c4ce935f005e3d7c04f8ea2933b18844ce535f8c7a18a422549ffa6be27fc4f786f1147527fe377870713fd4d7e38187010dd227ca9aec0350602074a066c0cb019a024a9a8c6e1118515a690388e889bb15a426e533b8d3e3a4299cc095078e024a996c68705c94ca624d842a80e3048403852118072484298fc64d0c8d21a643d886f056a21a2984c04908294b7617682f102ae04bc08652cd8c5218f417582f10896030a0e8c2ef05d600d40e852cb83de07b453852b5827e09da948c2ef05e24722946c1ed10ed49ce0909034a4a70c541899252a4df13a4592481584f609fc40a4fdd8ada3f7292ac27b2651494e2b682a71fb9493617782ed2009205617782ed1d562e023c6c78d102948ae13983a0a36b041c0a151af847643ba8d6c26121df0bbc17690eea2ef096c8b9c31506260bbc1768231046e15c4153514b85da0bac453c8a711620d9446150f1951a07ac59e509b85de0bb48784ecd85da0bc45788ecd16e5277e01589de82a30bbc17681509f3f0c4c18b82ed05e2043484d92729bf30bbc176825721dd279e13d8eaa93c7080c6fc49df85de0bc47cf49d98086452a48bc91f06ca245a415c0e31055275617682eb13b227544f3835d13bd275617682eb06c20db44ea49d985da0bac4ec89e306ca27c28a5c02d1d11452605e8337018520161988804a28b012489f91ab2569373e6e78c469e0b3b0478247098cde1c228a1c09f06a64b2a7b1c1291ec544b61278f68a247136428b42ff85fe13dc0e6511b9bfe122a887c09f0285435619e80f4a09f059c04c50479412030a808c16724253ffe04f92ca9fe711b408e86609fc3413c3f74fc78d3e4e427b1c6a709153d862648c409d7f009489147698ed21f7275acf830f8926ce27389ba932b265449d81bb136539de2f185309cbf2a7c54e83249c8b0a2c7f94df9805e31926e7c6c7189d26ee4dd893d0a4a26f26d5c12724e12e0e5c08b8306491e3e313878e9ac318f4318911a96772c5c58c832495b7111422a484184da21024eec68f14123ca41c480ba9083184c6b047ff894211523a0c1271cbd1ce632b844b0c72140200cc0191cc11146095812119f10fc684d81128403186c9bc41fb898249520f9c20103ea0c9200cc1f3001a146400c81fb0476045c6d58eda803300643cf420d851246d202cc1470ffe45ca00cc23b00b207cc00c820d01c20e7e09581271a5908363cf80e1004e045c1068fc71b9d08360938bce803307cc01a823b001a146400c80ed04062b6c75f8c6500ca)))) (q (q (q (ReplayFast.packedGroup 6 0x123402c8d2709a243ac5f69161211615ec62d4059896a01646c5846702911d6e3aa8070829337045f68e3918b6007c5a88b53203204840958cf316d6027c6988c611c0a354202cc46716a22d4c02c8cb122222fb40a48cf3096a1d6c6938e3918b6007c09090188eb7119c9c7414980b232c402490e71a4e2d4c5a8911117da471c0498c5b028a049c85a8f050ea10166923842f02922fb40168043083637042098d27089a12e40a684930fa61f743b1875f00b233cc04f801b1b7246aa0a4c42f08ce361c62d8e391a4e12e40a68e650eb21d6c75e87631d821f5c8a38cf3023a052491151479c72349c09a827716d604a48224d87a48e361c2338b5116a63fb48b0879f1aa2349c090812b19e62dac870c09f0f4334c463043dd883210da197d1c1228505260a49275092a061c0c483b306c20cbc1ee87a10f2a35d2756c1451d5a32c27edc24d189136a62b692668887110c220811295f33f7c3a187a92309275e09a8ec293a72be46d4465d8bb21b72320c2eb066a0c921b9c3c91fb50dae1b9836713a505d632081750cb90d7e1af836f06d6275a86cc30d063e03d2840c45122163554628507f84c64202837c6111d953cae795906b83d607c412a4f2b97e207b45eb4ea389d60952529c6c514a5338e3768ce28abb18042ae4e1188364d1a6f0c26121c136ee13291469b3707949494d95a50a4a1a3fec4310ff906b627881ac8a8b0cfc2a24d79813e41ba6bac3b326590bfe10482fe8b0b184c2c24d2d883e4d12694c57121b132de326927e98c304f4835498d80da26325f9c42d23c12d8e348842a96c3130c1424459a34200ac6bc854322711146228845918c20e7c22c879f18c111662288d2d08b22fcc7ac811716c632dc5b08cf9828e233a5b1cf59022e34b47568145119e2d868e38cf8919f130c2368f0d20324b843e2445988a234b48e38e3519f2045c980445188a232dc4678bf3007236ec6ba802316c62d8483e84590f4e1ec46db87550e9238e47ef8c6103d6398469482ab085e04b26abc09f20de3a8a467c41b1aae365421b84cf16d619bc4674d57883e46c420f91b9025a119c6dd8d7508a232dc6f08d9b04fe427c5b584bb0bda07a41058d57005238446308f59022e4062228c45102c204b2228cdc117e641f43d68dfd1f421fdc0ab84511c7231826ddcdbb17e6008c83e87b10e923cac6308e391a5a038c4058f7d196d3cae7be80189b77374400c91a318c134a669490dc9b1f10649064d8d899204b26b8c467216a12e43a587b72375354e0b48355242534a61cf8faf08a113760218dba890f101c3e58486835b06b428984dc98bb2d7c2d54bef8aca41fc6e2412d825a31746c7915b1a5236342728d710be2363c11d812d18ba354c5f78f59022e100c3d787ad0fda37f4795858b096610942424f2b9aa643ac5f74d53825a31746b887791da2354a6c7c12d232e3172694c12d18ba38e49b586170c1a2dac6c7869f1ae20aa469483db1e5547262ed876d1e753e26300936a9b23185c21c4cb39f264bd43ac4b5784b646625aac01f16ad04b65aa8d8d083204b48bc8d8e825b04b45f7801f1ae22d5e913916a96ab04b45f78d7116ae2d540f8901b1aa600d490f8d8f1cc208ec2b6854d0356408c1e08d91085634a434c812724ba3a8404f91c9196536460d5803508561a6492e809f1f16006c0258f8899eb0f6c5b5412d9ae204b494e8d8d19ea36442f5937b1b1e091c8fc537b883635c494e8d8d19ea36442f5812d119a2344463861126a7099c7da4cf5a53a36340968d7119ea34a476e8b6b0bea4d4c2fd88f50d1a3ed446c53539b1e35c4123929d1e1e363294ec41f26a6363c94e8db91b214a769a98d8f0c1a04b494e90b11a514a7620f8d71213e4a745b55353883e04b46b8824719ea34a484f8b6b1bc217cc6c891f98aca009c7484cf5825a42c23bfc5650efd20062f5827f1d2904b66b8812d1b1a39843cf901b048e045c09381211aa6363c6948cf520460d547518800825b35c420f91f91a52427c0968b6b1bc2363c6c8860d253b17b446651f9883e05ec8fc8b6b09a21a7c8608d8ea3f3185c9b5511b8bea4a72858c12721f6130c88d4d719ae242c48d48c5ca16342c44918d28a16342c471c8c5ca16347e46e88bef07c241f46c787ad1bde37f425987f702ae42c467a5263849a17942b2933aa3f332cc01383e11b1e18546f784b3099e2dac0068e7f0cde1eb43d887c10eaa1d2423180dd1b822fbc7f68ea51fbe437c6a9823b03d233d401a938505c1470e1a39022a2b7098c6c751439d0a15c415080170856025c1988eaaa22f106477e5075886241d2888c41b01a943962e7915aa1b3094c8fc509f883e427630b9352825b1a7c353812c9e37096478d506d857a219a2c0c88f1126160444650678cde17d4509502b82563afa74dc02500e5398e22e85369c8738f432b86390895374e0138e629acb17446aec3c90dad355687291169a970f0411b4d15a496294e6a58e4314a634526a5c6e90de21b8c4fe4a538e061bb45294d158dd21b844fc4a538df2294a671c6e10dd627c231ec3170c7a1152624c02718912cde59b91109893380c03b4b3789ca13a46254803a386022a12acb371a2a200c6248255238e338a12ac2551aba05244018c4900624b148e08d651aaa4a6c6e98d4a966f4e54401c803166b) (ReplayFast.packedGroup 6 0x27227ffc7e71e4615242aa86170c1a3cd410582eb082a43447ff8a71004609645a4856500b217845a086a11d2245dc5554fff8bc21f9c79185490aaa185c3068f3505d61054868803703d23fa418986370c520c2412c83f91ae31aec6b84fe984fe10c44014f35862a0c248d082149e47150c3184d9d9bd22b1a5adc02f25a90cae2758b2482eb0cac0ba47e78fce426c79187e70c0218ec314831506120bbc1768b5b1b3a2dd430486051692087433d81f11e6a13f475585cf1e092d6e0a88b5a9e6b0bac7674b5b9e4618043f3860516b60c2418a821d0c7618a479a8fe1237e13f459292cb09ce21da7f0c0590c6e18a4189830905da0bac1fc86bb16821a84457914a9e6b0c24314867b062a087431b831305d63f848df83f90d763cd40f8887d10d621bc43f836d0df22daa7f0c63b0c52364427e84e510ed2d6e3f3860506120c547918601043a18ec3148b4716b646fc6c884fd04aa3f6e275887696b718dc31486bb16b53cd65498d4714ed3c8e4ef87e696b70aa4184831307f22df46a38b5a8fcf0bbc17687e72342173c7554ecd85e21f6a756c02722d5279e01792d0916b20541ed9101028a051c0a68ecc8fcf18142fd8609249a18042f088b50fce2ae45ba8d9d15aa205470747e786120c5410e8313062e3cd44f388bd14aa2a4c92a8e950fce29ac53b82591d59279e17782ed13ce2b447918a9893cf0bbc17689e7156e20643a9874b0fda36dc7ed858a93cf00e417782ed03e2279c40182c3084642943c14f359f9a3cd47b7c31506260c2418b84e511793cd617782ed1e6a2adc40c87530e961fb46db8f6f1fb7108c4f388089f9b13945684f6f9e6a3e745be4f3589be139c0e882ef05da2aa4791c9e71c1d22d630486010bf62d245a38aab116a3a943a787ab1c0d3c1643e88790a3a21da75ed3750cde1a6c1f84eada49a45ca6cec5fb15113646835831506260c2418b88bd03da29aa6bbc6a107aa255a6b9c03325a922d63048a708fcf1a841ea87e70b2122be457835d116935c656e8acd1a8f0f548a54d1d91ca239c37088e88ae7164c2b94c5b8dc22202514cfcd0a0524de371893693630eec16883fe92d70efc36c491598b61a7c62b4909922a06e4484414b824e052a492ca291249245648a89b1090226b2484c96b12ca12044844ce99ffe23747f44c5198a230ac0938cd4994f0c847b74c51823a048461d4929972231540f78c42921f130425a8c6c921b067439483fe8a4b1494486851d121d1496292852b12512f8e02780f49093212c42686e110912d0e4a1852b138128a650f84811451292e06a812b02463092524c68d1c9d24ce48986f50dc224ca49cc61b087524d6615812318bd06a60d481ce92630474640492d84a23b92495c6630cca1caa489c931126a1ba449c45238a46244c48785211221244e296892a8a47244c49785231259291e37586f714952906086816e9373038422847d38dc225ca3b0c93b0a5626e21f8ca49148e1b94518410d87e2043228dc7610a36290c3e98a40919f011c04a46618252092c35388ce860b0c14553812915610c16093812b161907260e483048af7435c20b40d58cc204b4233857b17c6008c83e84b50f4e1eb43d887ab203236dc6fe8755022e120c5a18d4701aa329c035842f0f6a3b0c6288ea5101215fc13d8eac81ab15ec5f18661025a119c01184b52032035468e804921ce33a40908e3918a12d0e2bd8be30cc204b42338023096a406406a8d1d1c7231440908ce9168645646534b4398a206cc2bd8be320fa1ec43aa8fed1d4a35cc92390808cc3035468e8e3918a23ebc8a88ce88af7010c06a8d9d1a39035606a892318a103562bd80d5194e3d648e3811719f233a22bdc0d5194e49b45f14181803e060206acebd025a119c2bd8f0518a2049c06a8be3216a1d446fe8b4308a219845b58d711b2235ca6b8c51920012d0e75e857b1e0a314406a8be3025a36e46bb842d1ae1035675e857b16862d0406a457b825a15ec20d8be29e0b465c7688d47005210e42f091431aee08ec13192bf08a13bfe2f4866f14a1327e64f87ce9d7b3af4628922d08ca11b4674816720223cd404b4ebd9da2450c6a38d770052465c11d826308a213ac20385650f5e1fb4700858b1ae617849b5457b8046248c839857b18a13ae6308845085b315b412e90230356169c16c85a89d5b15342284e038046380c7524d8b8cf2385432485a49b0f42d40938efe9b03053483a46918d221b526a8c4c12031349e180868299e713ac7ed4b538c162d4a658c1db054d2fb60138fe11c012dfe1ca86be96b315b411a4b5396a6407435884f30b592d4e2d385a909e613b47914b518d32497251fc2671ea525fe31c863308f525e65ac87ea8e8f4b643a38d3a852f453c245428fa18e0a3c02487f7052e25d6250849d082e448c21548cf9bf61f743d684251d711f760148b7e8e4f1c9c26847d78c72189422547d38a4625e23b0c7610fa625dc28e897e8fa714ac2928a3e8ec314b4290852712e91d1e27284e91a2d103e723840f003506ee0dd825484ef050413b4187804648720a4c11d0ec2051c00281870e8e40e202cc0591c72349c0a48117026a33cc3e98bed19f23ab446747d380b2052409a8cf308da045c71c908b1a4d052671a805998b62cd462d90dd00b236040938d2702423ebc679405988ce)) (q (ReplayFast.packedGroup 6 0x17843188b7523424734544432b80f20f7419543f1804e46921eec7e70c2e18c413883dd157a2adc2b291a1212229521eec7e70c2e09c41ee873b04e21f9c30b8631006617843148309062e15949488049082e007404a80931ac219fc255916b1d2209ec3a9869b0f0a0fc239dd21f16f10fc676c872e87bb185c01984c908664002195c27100661f9c2f0863706260c2436b861d07e20f741ff873b170e2c7c195875323b10cae2b287ed065634b49518b3e86571fb43bf869b0f0a1594034831506120bb41758a93003e20643a5917d16d60e8412c832b042a21b444082c720b24ab46ba473b97b62c6c39d87530f5e3a945328d2d1bf62bf239dc56506120c4c1ff82ed05d61fb43bf912d0d362c241d0825925462bf22dec4b90925155620f843687bb00cc1ee8433099618f489f43dd8fce0f7430e43f18fce187403c82710066178455e8abf0aca0fc413d85bd0e7615545598f6b0fe639cc7ce4555a152003c2aa84368e7715942658ab31ed61ee45b345bd80f20c4c138830907fe2a8c55f83db0c6e18a435c8f3e8aab178417585470aaa3bec96b8aa887e3431c0194079a32e01e471a432b86562a4a03cc03300f24a42195c1eb167d09c63f3832b04e22aac4ef87e7065609c4555909b0fce0cac1388aab07e229c42f08b491da22c940108f5a87e30fc45a484eb08473b4459243f18c1a38c49378b4686572d3431b8629062a0c4c18482ed0aca2d243068611204643bc8d68631168e1b5c02c867b042e2c942cf85a116820fe44af843313aa13a452383f084e31f9c2f0863b0c6e18a418a831306120bb4138832b0b162d243068611204643bc3188b470dae016433d82170a0216844af84330cde0fc2195c0270e7509c61768271169218345a384e920462c92138c27109be108c0e8832a88471f9c0198f230aaa4c22138c4e5168d00ce3f385e10c6e0c5418982ef05da0bc41538d4700662d34564843104e22d242b289d914e200e421187a515563a9400f87530e961d3c3fc8db71cea02240a2823908520454573905f225e2c0c5a284cb095e1b1436b85bd0c2e2d1c28f8fde8f4b137c5a48d730655108e01985e104e22d243f38b4d0aca276453890a3155645cc12f84230c2e3f82211ca71169238b45a342c38c624682138c7e724a500ce01991a1062a0c4c3f382a704e20b0c7ee8ad4858709c40198423062a0c4c3f382a70bc20c2418b82c303e200e47f48fdd17050b0e13880330846146418a83130fce0a9c31b862906122a34544827f0c221b5c33d8a93131e10cc44e88a10dd6228a138c033084614643f385e104e20b0c3c08a8d1ede29542b2858b0fca1fbc6db87551bca000403947818072061a161cad914b23f3454c8ea5149a3712138c0330846351c8bb85190fce17846c882710586139c59e91291fd10b0e2bb85190c5218ec27e8d9110ed09c656c8a590aca4242019cd4706261f9c2f086370c6214fc29c86170c1a1b5c0198ad915ba2b541388a59102a2b642b28a99003e3a9474887530f0a22640f591cf0dce1be44c5427193be2d6c54c8ac7266a3672019c7e7062a18c430686170a7215042838d4706260a9c2f08309062e00cc4ef804316b6104c1388b85157222d459d91b90c7909c63f385e105de0bb41388abd167a3ab427587530fda40942c5427184fe10c42b285c10fe63d147398ead1bd22aa2019c7e70c62183430b85390a0e351c18a8313054e17840198a8d15262a2413f84310aca1e042e082710fe629547398d731bd229aa019c3130c6e1f9c31886170dae18346a38315054e178418482ef062e0bb40198b83170e1e9455e917304720b0c2b18b6507aa29da161cea50ea61e1418a8313054e0bbc1769173047209642b190f114ee274416147a58c620c4c3068317062a0c245c185391ae643c47ed8b3c88471f9c2f0831506260c2418b91a10846185c5bc8ad1117a09fc2188f930072200c3ac8d911e8a3a948bb8ab688471f9c92987a50fce106430e4033807209fc7f48423058a07ac019489983a22b1a40acad515ba18dc3148313061245cc8bb825f158e0fe435d8acd03d635da138c565203a2722019cf930eb21d747a28e730ff23a940198b3f16ce2ce2019c0330aca1ff41388abf1e2235ca138c6e726dd00ce5c28ab907aa00cc228827118c91e9618987e723420c5415387a516f22b4413f88988f4b0c4c31b87e70dae351c18a82a70bc218a418482ef05da0bac30689cb22e608e42b189cd04fe20545468b8713a229dc55e87a504be43c41fc86bb16ca1a844ab4a77951a007c74880730d421d4c5b2878504b243c416349d185620f545b2825f157a007c74886e71101273618a83130fce0a9c44c49c994d600947488e9b0ea61e143fc82c50dce1ff23c0ca89152618dc3148313061229dc1fc86bb1391108e01c8313062a0c2418b87830f0239cc6db8f9301162e0c5c384231f39272e30683130fce17841848ad915aa2b7452c856513960fe48b9825f1532007c99d49cb8fce18342f08ad90c6e18a48b989cb158e09646b849cba2e629640108ad50c6e18a44e58a9904be35c24e5c56526762b724c7c9cd131e27442cf851d1395351e3f38d4706120c5410e8f232341351e3f38f230c6e18a418983090c2e183479a8fff169a2e1c80e83f90d76351c5b2501d84b245ca4e4c3d50d42) (ReplayFast.packedGroup 6 0xb0c53841bb83762c9417682cf20462d22167c1bb164a00d40dd8b25009e15dc13583150612087496842c383763b3459241bb93b206ea138c41f26ed06ee0dd8b4704d700cc9b541bb836618ec31485190a0213a49658519062a06cc184821500660c4c17682eb128e25140dd8b490ada46b42d28b4106ba25441fc87230e3a146c9be863083770c540d98309042a4b2c2bb803312ee06ec2f18b4d0bde0bb44a385190c520bbc75586c912fa176413541bb85d625141768947037606cc189830906b60d7413c8e3907ee2542135c67f0a3506ee87781ba8463133c02c41bba32e2aac5a49367049a092c118413fa3820352019c033037609c41358b4705862d241678b25049a092c555813f01a90b3e019823b05de0bac92b81bb04d609c45a3803304760bbc1758549059700d40e5426b806608ec87782cb04d609c401982cf048209145548255165604fe0dd8033047618dc314831306120bb41758617027d0b3e165826b04e206ec019823b0c6e18a4189830905da0bac5ba8b391572185c11e8451027f020409f86b907fe0e82165c26b0066091c11f91af167109ae019823b21de0b2c135803304760bbc17582cf0a92495a168c407141e282c3d786e122c50b3e165826b037600cc11d82eb039a151c29c930922e509ae0dd803304760c54184821d04d50b2e0d98271006608ec0178c6504160b0c5ba824705a22ada138c033047643bc1388519037600cc11d863b0c520c5418482cb16920934592826b043a00bc27d9298859709c428c81bb006608ec18a8309048e08fc16a8b3884e314640dd803304760c54184827105860b2c16782d115520b568b9826b20a20872168c033048a06ec11d83150612466410e826b23822caa167c1bb08462aaa165c1bb006608ec18a830916722ae4135919904390b0e8d7803284e300cc11d90ef037600cc1388b49157208f48e0845084e306ec019824b048208c606a91c1155506ee019823b0c6e18a417782ed05d6185430d91a9037606cc1388ab900f208c416882c284e300cc30c8615235206ec13886290c7606cc27e83090c3619ec18986370c121b5c318823b05de0bb41268b8504620b3c168895f0866481c78288f10a3e23ba138cab7049a2dd20ddc6190c2a00cc11d82ef05da06ec1388b388377186c30a86370c521ae430a8619006608ec17782ed037609c6138826b8c7618a417584fb039906ee8d4803304760bbc17682eb00f20e84168823080f301e4126824f165501e6554824b155d00ce03c826b00661f9c31d86370c520c4c18482eb0c32185430d863116ea2e1436b867b218e0b3c16584fb05aa07340dd851d13750b564d389c5138610cc37589b485871ae41d041d1809244fc2a0841680f300cc30c803304d601e416590c680f300cc1358dd103a215dc31d862909f60c2431480330c3619ec13587e70c62374418a82eb24ee086c0dd807916fa26cc59f41bb937a25044cb89c30a3e06ea03cc03304d6374418a830905d649dc10d83130c6e1f9c30d86d700f227044cd8943168606ea03cc03304d6374418a830905d649dc10d86290c3619ec3f3863100f215942bb85e10d8e1b8437582c31ede0b544af84330ec10b5617682eb04aa2adc5b88021132a3a1c80884cb18a10b0e31486370d7226fa135c0330fce09ac30c82c285a71fc47524271859e08c2135c0330c2a09ac1388019157109c6019861904d609c40708ab684e301e42b285e11c5a00cc30a826b00322952135c0330c320746019863b0c520b4c0d98a290c2a0c5418482d30366086c014862904e219ec18986370fce1b5c3188079006617841ee84e912be26ec8d2843305aa09ac1958b850d7607bc0e843dd80524afc5ba42d3806618541ee82d3043e09521eec21f16710cae30a8a8885a701e401985e10aca38b410f8a6a84e3186c019407980661f9c2f086370c520c4c18486190c2a186c36b867b170e01e413882d3065609441898317062a0c245c18b790c7618a427e8b3d09ce3af2195c313062e0c541848b8316f218c431d862913c613f44d98b3c85a71f9c01980791ba21854169919900322af2138c07900661864184862906260c5c18a87e70c2a2e0c5bc863b086609c4169820309fa2cf427389a484e31f9c01986150c3618642198079061218a433d8b790c6218ec4af89e709f901e63f380330c36186418486290cf618545bc86310c7601e4219827109f6257a138c03305de0bb413840798fce2a3401982ef05da01e4138c2cf05a608c203cc7e700660c4c18b8315061218545c1861916f201e40f78b3d043e038455e40798fce00cc30d8b870c320c24314867b062618dc36b861500f20b5449d89430dd6250203ccb87062618dc36b862912aa074435d825312761c144a040338fce01e43068631006646849848433218e0c2418a80790c1a087431486110cf60c4c31b87e70dae09c42f082ed04f6426c81190ef235a36442d083f903a22afc5be8e0f152507464aa89890dce1be437f8a3a80f300cc3f385e106562e0403c83dd0c2e2e140248161218e10648738b7304f64c2489f8af108de1b1c283844d096e2fca03cc27100f20cac55c8313062e0c541848b3b00661784948801d07ba185c20c8b8526120f6c29c854300e61d4c3c282c504f63b2454491cf03a22ce21eec07906562ae413880330fce))) (q (q (ReplayFast.packedGroup 6 0x90c22886270c7213ec31b86390362189c27d823f048e345c12184510e4a106431c862709f64c2429e92c28e4b091c0d88bcf0c72189c27d8c950362091c26f84190072009c20387a70f6236dc3a48de51fbe350415c8601119907de961809d03ed0d462ba83511e350d5e9428ac4842311c421541b1847643bc2b68725048606c481187f121a60d5c586821122fd1fc626f90350e77048413741b18e4a137c11d82a9047e090c81a81170ada34440d8873b0ca2196432b905b07520e9c1dc83ff067a02fa39dc4df206a403c1a7927083632c0411d90ef0ada13cc0d892708a8f183427985470b511c9611d856d0b561cec11f823b04861c9435a8d1b0d6e1a6c58090ef0ada06c4137927108da1304013915483630d3c11b81b119d11cee11d823f04864ae4392c56d1a2216ac0d592570ada169c811868f0c22393a137c7f10e763354392823b04de3344610823f048e090c6678cd719a606ac27a935c8e771c9411d826f19a220545d9873b19ae091c8cc8c208e771c9411d873b199e20ec610826f19a2090c66981ab102a2ecc8eb90230a9a0f040178ae115be46846b781e501b20c9241dc725047620548cc8bb28e7709bc6688725047e30841208cd7047a1cea0efc1df054d20561378cd1009e1464392823b15c22b7c3f88c21243e08fc1218cd7199e334c81183510356153495c918f0602137c8bf81db206a028471d811714351fc6392826f19a21fc46698245047a205466b47f184de334439287f1199e090413b8cd68fe3485c392473b84ee334a392c73b19aa20ec66b84e50fe22ecc7018c211da21c9466747f18fe2384463d47f19076335c39d8cd509ca3d3c61088990052008c3f8489984de334439d8cd51076335c2728f4f184217c420387af0f621fb43a4859111323bbc5d948999076335c8b886a719a520ee44c8c7b0e7633541378cd1116a20ec66c88bd1766106c8cf8d6f2356391c49d8c2120361f6c667493b8056103a41dc89918f620ec39d8cd504de33446f388f1176607c40118fdf0e863d147528263184123c62fd9240916b1cec66a826f19a222d42fd856711e22ecc20d915319b6362c83348f1913231ec39d8cd504de3344477c1f10046369a45ac89918f61cec66a826f19a2336445e8bb3083609bc668873b19aa226463d8cd9117a2ecc13f85eb22a6336c337919f116a145c34089cf0616478a45ac83b0e76335450588b5135122f62f581f1238922d6274825d199d228e4e786cb142d228699c8172913320ec39d8cd515c22b7c44c8c211142097466784e91c0644445d948a18ada20ec39d8cd504de33442d385ab0bc222842a69023035609ec50481d31c1e00bc5d948a1804e20ec39d8cd504de334466781ed09d214c449e85072342086244cc56d04c637642d58081046e09ac1a58b5e90774cac61092c52656308439d8ed1080120d60d5840e902b38c466748039c2a19bc4c147f197662d5c66747e786160a9a20ac04d0a2a10523dec5fb0bbd1ee62338fa106e2120a3d2c6a725f641f239dc7a50e763b4466747a59cc230822fbc5f726d51cee39d924719ad1d8601c90288e7709bc66884eb1bf61ebc3f68dc519b21c948678bb28e4b09bc3bc8cd08e3b19bc350d00b0f5d1a562f190a084df09bc66b80e10d4118ee6ef8fa484df1a841378c7b051739141458ec484df48c45d9826f0d2a333a137c26f1b322eca137c26f1f8a31ea137c21f04de33647fb87590f5218ea35dc00f082509be35d91b30c2a37bc259800d184209bc04090c51fa2045c34d84df052d1aee30a86bb24822eca35dd1b318f63d2c6678fed0d4346a461046959fda491c66a463b9cfe308231bc20b258518c601381210bb311b480c45498d4e45522a3c6af0c7d147e0358b7a89fb4e2480044239076211c15e883e87db00d439243dd878e3eb2147c3c72591036606c911c84d70e2484740eb8d2239642d44061817a030418081428083109425a8482807f0184020803f0d29018602f806103fe03aa10dc69b22a901e6135807903760f7410d426b837600cc135801907da4dac14743ed806610ea16ac23b26550a3e0dd828f05a90b0e28c800c84d737e40dd421b9bf22ae20a8c31506260c2418b811d1cbd01e60dd91a913b206ec019826b00f205440708a551546008c20c82c3080e1ec43a483ed227e086c31e43eda0722a62161c2eb09be13ac2118aa884371fdc89f84a1087905460dd80e10c5215dc31d84fb04d62adc2728151155e15dc31b862905da0bac36086a7137e27841b189e882a32adc31485770c7613ec13581bb00660c2417682eb02a20e841f6867b1c122afa0a8c9d914aa381c3d787ed09ca06ec34d920f058501e61358577037618ec31483e102a213ec55b84e500f200d494c4079956e18a42bb863b09f6276452a81bb00660c54184821b155249240f78079127905460dd83e104d60bac0a8842309f905464ec81bb07c22954019802304d615dc31d862909be140c2038205269a1ebc1708aaf0fda0fd455f81510d424e4455e426b84d608ec0dd851f0046038455b91a50585147e4ec81bb01c2295227ecaa909d610649ad84fc8a3b159421887bc89fb15dc31b86290d722afc34f8a0c884708140e643dda35206ea195c6a7052d0bbe3678ee685ab0c5c0248e991ac10b3e07188348587054455e41bb8376) (ReplayFast.packedGroup 6 0xd40d5857104b23c6c4d7918d0d060d2c89383dd1ebe07dc06480d901b50d4e236930e822304cc1a981109b2f09747f14cd5802244ca2b5c56b19a92c0e0e98b030c8136462b68d9096f7005c5bd4d9184c245ea6bbc12f185d338667092e502590eb61b083ac9aeb3ebc6114d739f5e33726b8c6b10b492a160958a849233008c48c42efa0c60bba6b0c34716b1351e0d58b5c9a5b3b0c5ea4c5d84c615b46ec8c5c8c6f098c2b68dd90c6d346e232842a99f33d2c5d74cf589ca100a66dc81119b34c4484b4cd78146404a66ac4730855334e13991d299a315c48694ccf84064b0c76d4c7ba586318a632c4751be90636094818c92ab1a9c4aa8b8087af2df402c83d701a930861868cc497671b9c47b4b87a1b62e4a5c2c46521b52de68318b7897073b545eb4b818d4e3aba256d109095907f609481fc96ff15b46f84b7d87a633d25bdc2a104652de68838deb0855182e35a860b0b5124c6094893096eb04a408e8bb895f32be478a833724012dce1a5829d04692dc687684028c0f181c9b24b6588e239725a8cb51046d077e11b83c703bd2d7e12f914296bb15b431b470d877e1c348614b5b801a30ea5a6c46d0f692d26313847a8e6f11b413742e9825e4822173c2e705d21cda5a3c0f72255089e32b8f16821f027c018810f1af205dc11380d0968b1b9c37688f8968711346b74b4187923312475cf3b16c61b62295c8eb0a5623ca59fc1271cf209ba59ec4a91e752cee8358d7b03e207bc6a4464584720e041194327864e191259cc5f11c152cae0a08cb4964b0c3c7804b1f8be2179c6cb4b1b848a052a58bc6170c1a1afa586c311063a0fda584cc010d4e2fc2538c4e909d6360a3cbc19d1b8d0eb61d6879714e1264e2288d552226264a322c36d0c892c0e187831f04392c061e0902295fb19642804a718d0a0eb41b082e48afb0c5c2be490d8ada29c20a8c12702a1233e19e890c86df0a64467436b86de0daa1b3c3671c912be601892a68e471c8c5bf44a7888a129a033c26100cd2bc607793128afb0c3c2be4ae7823a33e2570c66323e91dee120877a95bf053c1374add894205ca2a8c55124312b661e5907695ab194c32a80c2959b0e2478d45838776160a564c4a31c952b1e1868e26955707a48c747ff86761ffa554ce5d0b492a262b286af1eb529de32884fa923307bc57c4917861e39a21aec91706ba0db448c4a71869e098487147bd8ace1ef2531d0431de9297e05f93190175291e3089204814b0bc4052917e9393119c4e44a3d88ce459a51dc47322fd28a65b5824300b128360068caa93e741b444740018bce091c7f4827f000238324f4c29f0ae208e4119834b04f1279e9358278851f0d0414749e3879a178415e8868935f06ac12c91d69203240422e89ae93c311d47ab47b5a29a1ed24efc65713ab110422549d1877a0eec04b47ff87760b341ff453d859a14f22a2c0d70ffd041608283c304d50d26325854486530d2419449cda07e105a2e5cb630b950fe67a8809886530ca4322434986921e221c5c33307160fe24e5ce6f253d270e2ed81e50bbd07f626281fc937b18442d347578eae3f7a357c4e51d45152e3a0812b1772009c2a583e113862efc1368def0966274434d92368a971d042a586af1786184430b8bbf177a26f478746af8a9617845db812b17721abc5df860d0bf62ef45e089cb173e09fc74a8bb5006a0c041398ee3036215324e5cbc1004e1d044e5848108fe10140b08bbb0d8e10b43d387b7262a12524e5c741004e058493e8bbb139312dc8b346af8d3e1d044de854b0bc22edc0138e931e1e15945de86011781152e5db874102562ee42a58bc30d5e2efc4de80271392137c27592b917691abe08b812b1772272c35789cc93a34de493e9166939b2edc5da823f0ada098499585a68d5f1abc5318a5f006a0c04139854d25723b8c27a917f03b6028497549cb82562ee44e58273246d272e5db812b17722ed411f93711e9d152e5db874102562ee44e58bbf0a962ef44ca901b1769265635a830104e6461a2a5c3ef099e1ad439a84351cc2152c11d8994939704ac5dc802722d61d3c3d580271bf610249748bb493934cdc7d4428f83b60a3a4e2c68d0d711a863508408938718541f08bbe91bf139446f49c1860209cc1d449bf8d3626ea4dec24707c22eda4ddc30104b2461a4daca33146a1be44f649b391ce239437c88ba93531b1c44049a784b23ac2333c6690cce10424d2c3e108a1266e7bb8f48932f28ec51e86f913e517f62fe90c4932b1ad430585ac931f0c3c185817687430e844c880d493171ad4130912092bf11dc8bf49578ca6112a4aac4250b112516233869f205925060119092927b06bc14c8b68927707ac0108760917b0c64185821c890f16a42d3869b09be121a253c4a722b922d61de8176913304cc6f0483b88ce10b485748158ace17ec6c547f188ce147a3f3cb5d1f451a562b286948e4b091c6e287e50fde36dc3aa8de5000245aa31bcb5f0b510fee09a83fa8a7b0cec0ed82148363076c3f3821c829703dc11d8c3d0296114411e8e2f1a2d052e07b91c1187903de0d882470486114411f8d17257214f412381b10486114411f8d1706a22c5c58c911f01ee195c31f84d721a6052a07bc2470362090c228823f1a2e03dc930826e81ef447c07b814a8a7b091c0d8823f1a2e)) (q (ReplayFast.packedGroup 6 0x3dee5ca83e117f5047e08f854a934b26945c94f778242048c5c94f6f801a2e5a7afcfaf176d2ba606a8dd1024a348a2a0c4170a82104a155cc7f15d20aaa6f8cdf11f0d17fe36785ff0bb53d6e01a854d13220bf41f64d058f3e04846784b419a0a13a467241f58cca2d020d4c1f503512d962b58b7f16ca37d27abc03503ed3c5e0d5835104b23c5c8e84f519fb2432c35a83a495bf2b7c9084f3f824233ba79dc129024609ba79ad0db01a93cb606a8f2b84c21a623b1cf450ec64b4c859490d8d8e2fca44ccf4b171d1a661a7856d121a226411b84a7002e413234bc69b070715b41c141538d2e1a6206fc0df02a53c967d78c829e4707a49824f1785fe18fa34cc6990855182e130856d0c15355e1808d568f0f179c2fc827f0fde1e1c7924f118d4e3c162758dfb264a1ebc212910494c704a425c8a6287730ee41de92129e0307b427392b294c705345318d808b1f163c6fd4ef5898248d4245446f849a3c3a003c46f029e001a779c243048e1142039c247000201ca777ce29245d0f8e1f1872e9dcf196c4ea80bc9db71c7c8db40018ea600043a54ed38ada098481847c38d8e228a384c7c30e1139ae70b8ffb1c4238548244e458cde139c5214e0f89ce3ea26ffc6bf11ba1ae26f8c3ef01a937ae6e883f09bbf11b45b84b6f804a2dba248c45b09212d165a28ff49b3f3b5406a4d4780464102000c7850ff236dc0004cf7804e053412183d3024a01cc3a88ec11da5338e2b292d699af38fc6bc92cf02ed23b66bc88ec994f15c41508e6a8ed3047497c876924e9316e33b855e8a3b14746c044479bf61f2c2694113888a111c08949fb8be227ea5accd7919ad285e8358dea936f09644db465d8cba1cb220ece47083a030a509c225085527fe095828493f7139c8924805829a4a6a3a6c0e30e9913766b4841689a7119c25a86a70905124e07184bd08c10de62338378883b241405d43b7a3be124a183c147256d07661148223100a10aa01dc41d09b9000612385e70aca09fc2188725000237943fe9075065a17040ec84d300760edc18349e5848e39823afd1ab081d14763af851c93c734640938c4c924f04dc49346d5804e455a348c6910daa1a4e349842a8deb09842b686f51b3d26b635189e48d973f643658b58920340ac6ff8a848deb04cc7b246eb8dd61bd244fc901135921a6707842a8dd73964295436393fe0d8c37587050de62942375c36313fe27ec37589f68ddb14a433942b193d6284c3768a1682f321a415889e302f10ac645f82b1113d2ece8bf85a496a315b412e85a8968b153433ecb01196119ee33e86d50616188c33d46ef968a1bbc47986eb11ed2d1647488e50dd2238a59fc2431c8928ee12e8d46946f01bc59f4a33824e4a02460c2ed11811c1e70a870693fb10a44fe4637a56a18da334c4f51bbd089e3348226926710a45a8492b862a24ca2a3c4ed0a8d0d964958ef280c300d4030432986ca0ca228ec06b0a3924ce18f8ca6856719ac49941798566225a068c0d102f12796095915491f30c44190821c91831a64224863e8e070ccc0e646f593ca1bd437e870311f11bd646086f5118523ee2388a3a8e0f393471081cc8df71bec38345699e5a481c2b4870511f51c0696389da8dc323cc47b86e111e91bbe38086ef11f527f634c926693e322fc5d988f493df004495d452b8a5627bc38186f111f527be47986ed11ed279647a88f30df222fa383c7010e0e27f24dac9b513ca28e438189f093cb1bf437d86f513dd276e9258b4526a223024c4c87f18b621f23e9c9890fa625ba4cbc3cb11d523b601a809f1f16404a457c99719c628e437389ee914f00d47fa48a5a40e492a296ce6118a914ae45f88c10dd22312294cdf106db14ac296852911d90d8645388af06c20db44524991835609740e94935926a04ac0908cf68ce731543398caa8bbf0f2c1e385de899b1a343c5436b8d9e1334399436393fe28dc51986ed13d90d7e1af899106d6276c1b189e486bf0f341af89909aaf027c01a8d5701853b662748941847a250276bc049218e1fdc2e792949d9b0f2c8614d71a0fa3ddc7cd41039ae2497a003c103000e023a764c23f10cf07b413088669d8b3ebc2a54ebd889a3e8a4c6c46d1319228645080929d6311b48444eaf80524b7a756c7511bfa49ea737ce6f06493aae01681f690832104282872c9d47476c4234e9b861a0fda74cc243160d19ce6768d7b024219cc86f4d6184f63582748c2491d213a4e7af81f69d2308fc06a4903806a0c0409e80e7120537ae6f58b969d0f04ac9328ebe9cf304ac0908c8096f713a4624498196f60a8477b8e8513023b5a737c02d1ef518de1318637026202025bdc5671d0a09845bd4e698052422256fc14d15bd393e6db8fb89c93055c1744e458256465259acb35204d06261ed84c503112436099890c96c301c4859826e8f7312d43dc4379824e2d82179c2f306f138c6928897f08f6189c2804deb9bd607b45c740a18142027c23d4e279c96408a707c68d16932d2435e4e0d83de3532705cf2b01a9380e01a80c1221e33626f8c87b10ee149c43e44878972121a6f5d06b125137a60119083080d377e1398fca9ba3093c12380d49b8f04842a54da78346069c14782dc87f333141fc4d9da60a03524d7c4df25721142341c11721b907de04f801a81b70dbc19240d98602) (q (ReplayFast.packedGroup 6 0x313c6e785ed1ade271c8d044ed834215541698519086201e42768dc109e6009420c86670a5a119c25a86950c1a43042678059135a03542b68261217a459a34ac4310b1e39340978be920fa39843d3823b1d2236dc65d919a8b1f00942b2824d09d6163a296c79f1cc2381408b812104763a446be8ceb0c1a3d92279cbd5164e2c8c7b6907c89db01ac6298c43155a119c25a80290a5a2e4483e87a72032459c82c869b0ac6159462b860d085616a42d2826109da13cc92f8a4a8a5b427c923805918ae17946b942d3886201ac2d7852d1b821a8434a823f05a624ec4008467096a42341428c010256371c7958bf08d2b16bc3b080270f3e29a4730812b1b8e08ec34c8bd68ce700a463385eb2342141c7ff452d8b5e37044b28a450d2a391423384b51cc614b4339823b0d323a42731c0270b5e3fb43189019176e04ac7964e459af63fb45f24a459a922f5425a907d0f3e18c473087a70256337411d8db701aa32ec97249658432314c4948c5518862e4425a84e920fa1ebc39e8965099e403402c496592da1ce44b245558342132c5228e450aaa398c6598b35004e29bc5348a6b0c1a15b483182111cba3fc47304e6399662e3c97192291731391652284cb034215547228bf31f5e48a4726c79f1c0a3cfa722c4cb086201ac5c88d75a0fa1e9c7d78c2508da1e442b2922918ad155626585549ae7310c48a8c570aca37ec2759164948b06845228dc10d421d844b4cec50f3d1a8610c8d73005224ec9718b97173207b42f586a109d219bc5ce861112d21ce44bb4d7384aa23bc5c74a45834237045228bf31f5e45445db8fed19d933867768bb68d2b39345f3869517d12fce3cf81211ae5291662a8c4312322e42169c23f04fe10c440082d317f1271e2268bf28ec3007c3b041a183424db450f8019001a291401286150b5e13a43d187b10eaa40ac4e3812d041e15b412b8699169b38c42154a458c2a009c20287ad1bfa291423384b50d2e120a522c027080a1e9c6db84311b822f646f78e61101212cc3cf8631047609ec0958ce09487133c6f74a1fa48600624e3c467096a40b2470c69f1c8a139c8fb8a448fc33a2c7e345b18e660dcc39a437591e647dc47a42cd8a2e23820d0c2a900f235d40d08615248637049238def0966133c16681dd88ce0772166cb9518da319c83e84e903de40fa0eec029205906866ba8dc1169a06840ee936d18dd07765a68565086201ac0ee82cd08324d6c83e84eb0f6a1ebc23387ed1f8e31b2166cc67166e40e20eec4eb1c350686218806b0a3210047318c691732119c25a8039004207bc83e8b370f6a40648b387af0f62045c39e874900ae037473781a1099e31dc53685e90cde290a0d0cb9903de146459b907d0f5e1cf4737802100721ec43a4805701ba045c20087e115ae25b450f81a123ca43a40d38a2f08a2405c0aa81dd059a16c42da8375138d39be2f0861b0a6e19bc63b4e638a3210c4035856509d640a43da824b08ca11b4233812d21b630a270dd03917292d36218806b1f5e132c6c787e118de2cdc615856516991f86200843100d6386c5cc8c2d007200840f78b3708da39bc3da87430fc2015c06e8ad708a2048c80c845d0a6e16c42994e1b886201ac2b284eb0bc6412401c802103de386c82d861b145e41343a187e11cc6015a82dcb4d1861386e2f1866f1c35414630c93789cdf1ea483e8e6ea09b1ea4218806b0aca41f4824cb8b09d62d3270dce1b1f8d410634b89c8a07f17a438e503988ce1ed26bacd752486311c25a84670c2a49045c78023205b1a5c8b34d7580d6312c2b28d7504aa186420c8d8f26b64ddc2598c4f205a311a6bacd750aca10c4035902f89ca1ed26bac46d08ce35d2816c69f107535d66ba8c469ac336dc6da808f1ac203fa589d1e91bf52c3e26086308a6b17a433785348e4b1d1c3928025205a2c4c5878d3b00e63482816c7470e4a406c691824d2051393649d8fed1c0a360a536ce4d243202fa392cd0f0e4a345a3b0d06b0ec129a65ea8bdd14da29a40394e9ba4760eec74d4e2d8bd615941228e2ca053178c0148a888ebf106c6b7875f23413dd65ca8b970b5e03ac3838f751739409e2be8324a04b193c2828ee2a03b032407a500b829a051c6144f6784aa2e3c6258f671c0d39be6fd8b9899c72e5c2f18b9885af06ac1288f1905ae0a241438e6e85af06ac12882d68f8717b43e140af978a2f3c6718bc680bf010c20d805f235602ba800c7071ee717a47b94f758bd23dd2350c1ed09d21a827ffc4e903da14c2585c1451615184e30990a69fef00346874da787ea429c9b18da69feb3e846344fe9810a00627f1ccf518cd3f8667a8c549fbb3aac1374d5789ca0a5a316c1371aad140e310862d0a0642b27edd10b22053f3647486c911653f2e08b8d791e613ee60a3933c9f5b4d748ea918e9f4b46ac7554d7f928a35fa7ceceed1b8d3b160908ec49f0f3ebc5c5413b806204ec8a44f8383560dbc12c92e723a13d46154906b24293b4e2878fa3143a11521aac15705d204bc1aa8f8295e3024c0078af097e7141c5f9404d8ada005c0268237205e2da24c8c1ab1da64b0a320c25d204615347fa8991127a0f043204757855e0ae43ab8808925b059c3fb4841823a2e2a2c2c26d1ea21ad430988410b090b5e998892d21920b5a4dcc9b917252dd679d8b751791) (ReplayFast.packedGroup 6 0xfc026843100d61594196815909ea009c0d8906920b204ac3a587a722d641f403c80d514e643846e341b1804e1e4c65981b08f2715942188e61201237448f38cea89eb0cb40ac8565009a10c403583df08ce12d482c8793215e1e9c3fc869b0d3e1a9c67a907d173a2e4c5cb8b91099e185c1f793550ff90f7e5ca8cb318a506c65408a7d00e505661968565010a00fc03583df0c3208149a68159096a416441d87a70d4e41f44d24159810a00fc1ef82050c320f841548079065a1594026843100d63dec55a907d0f4e1e44232846d185200d47c781b1013e05540ac830d198a4e021efc08507c20cb42b2803f009a10c403585af0d2a119c6338fe309ca178c3d787ed1f8e162463686a7025a09941f584cf0c36460c9a68289120d0cb6042803f0aaa021401f802f009a16bc3af415b886201ac2b286a7084d02262b6907e809b38e402640718bf21a9c4bc405384fe15942f387fd0b1a0cb416283df101e0eba026cdc102f60214044804d00a6056c161807105550b9e27a8d9685873e4c3ac87a91cfd0aae2b690631bc6182a0adc053196605ec042804d1b82398477980719f3a1e7a029c053248605ec04280890b5e3ebc0ad4053810a05ec026805305861464013808903663704218806b1cfe1e9c3d88db70eaa1d2449580390f3e398440482e700e204ac13d82ab25560352495c43100d62fa42b2879108da3d7a029c08502f601346e08a1f004e022473f87a70f621d2449580390f3e39840298e97022e04ac11d80dd03d23672495c43100d62fa45f3856507e21e446e8846d19c1243606e8f22914709847b2480180523ffa3e1c04f1ea11d861208f008deb46b437a410f826a043a284c9030a1103966fc80e48e4b00949314355a5ba0d52125c24b1e211a860178e6a800f10bc00346999c2e29b2305c25d1b5115f615489988a8f10a48e4452d8bf6260227bc30d1255118e18d857c8403151c6ee41b1825e2d620adc1ab04010136069815b0b620134265922919662e642f38a550832199c13f843100d613bc7d781b1171613dc23692ff1f0a2e4c283835120c106c65c5846d25722e4c97f8b990c1a28ea026c5b119663e1c52a8a57055210c403585af08da00d40d88b9904ba06ac2b6804d085640c400d88fb1ff108062a6825d20c619f48c78da88363159497f87b509be139495c8c5e82b7034c218806b00f216c40ad90511722132c6ba415b886201ac0ad8b9120fa1e9c7d78aad0b5e309423687910ac6159462b854d04ba418c10881b11b5245fc669415b899616bc12881ab0402056c23a820d0c1612ba100c1ab04a2490c265843100d614b45cc8c2d040241f42368c770e0e1e9c3d691fd09821e443e08a2308c6158c13380dd15ae4972296c5650d2a11b4615820109ca33d42968c308d2b1ed43c884e50f4e41f47b7460ba0c64de430d86d68b63106c8dc455584164dfa296ce291f8d13b66e88ea48777133c1fa861b0b62460a0d0c4cf0c36369a088c4790221034e0d09247056200fc04481a1077610c42768467096a14b42c78e871a46114407b8cb30c620a145e7826f022e436c6b7802d01a514b60d082c3056113b62c78d348777344c23384b50776345c91482c309a2343c07b82850256182c68843bb804e2bec57f851900e63fda169d36b086e185c26842b18342022401f8c331872119c140924718790a06218806b0aca2c4a0d0c089007e068416982810a5a344c5e28467096a009c659879f1cc2459c6878dab025608ec34d86151a224a2486d428185a616bc140841b008648c48d582b11a6612d43188fdc856300944008d1f08ce12d480c8eab146d0a0668984b50c620ac206fc41b00863e92044c03f0112037c140860d087612cc1dd42838ada48a46b7849908550a0621882810586163c2798d2285032bfc57d8d17004e01cc0708d0e81bf022401f8aa718662a8c2768b8d127630d406f8c3d01cb083c2b690630422397206fd07d0f621d243d38db7007200a45508aa5091a10c403585650f2211b4732808b00a60a0414180e501bd13b601f8c33005202242768c3d083e4304259860d15462a9c2b69063042210ac72e84650b4a14d634d916689db107c97184eb1bf630d43d786190fda10f47e38f60811300fc0d0808909da0b4c296c52d0a6a34846598bcc8a6b20047f68bc68a5b003430a80251fda13a420487ad0f6237f43aa902b1792083c12b856d00ce1d0480a44ed807e068404482d3246213b469084f381ee3982276c025100213a420387af0e7a15b420d91a11bc6454c2838a3700b214d45bd43bb8c62319413742b18836010c016923304dd02262188027080a1e9c3d88db70eaa0b4c5a38d0f24622f1401c879f01122d8408b82b085a7006439242b1828a3aa20d0c03f186630ec0d089191719068661d84e90052468428381a1186a17ac7ff41a1a342141c20d8c3b0e7e00b489c8c3d03d239da01fc1a10aaa0b4c276803f1b822cd4659802714de29ac5ec8a69096a18343188bb524521bd42678bd71d322f8201fc27f05a616bc279803f19664b8c5ca8b990c1a48a420c84cf0f862e7201fc27f213e243c971803f08ce35bc8d09247089a141c63b85ed121900fe84f841f0b5e2acc55a8c6d18d217b430688a31406273c362802d007e0c2c1dd931f056113ce13f8c4708ce12d46598b8f213e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3082191c1290f3d08164428e9b110501ce000808b12462e62000c00105021594045843109860134971878700e646647ac81350282096c66f407380e646fc4eb8bb880e72e0c5da4001840a0a042b280070862130c3c3804d25c60c8c000832d18462b8c572807280033cc46138aeb15da000486e432385020c8c9718205005a11fc09b851d0c5a0c0423a867c8a3b3e546238b33166201ca23fc2810f0e4b8c27a8b29188a2cb4039432388ce1472102c5650502022c21884c3009a08145c58a5d14c201ca102c08b05020c8c7ca808b06464b8c8f3808b040a2e3a039c02700e50a06072847f0502022c5f4858d9eb22b9c09a8cee850311fc14080e50f2646647ac823b028203542b284c30d4e3d8c3e687ed1ed2163402c85e11d951e4e23f828100621594072808b0862130c0268bb7026a027c23a921b01050a063c98117011603947ac8be508ce04a414080d5237a2f523c9c06b086203942b28031011616bc34a84590ebd1a568348be48cfb10746b7447f876e0394218892318ae130c2b2804d184a11f462984750cfa310c23f81291e6919f62188565009a309427ac09f0fb511fe1258f3488fb10c4035814d1686400a1dbc08b01ca248c5c843b5886205341db8d80865b16bc0d582591f5a4682191c787172629d453c824700024762101c1472562419483a410d813e04dc1a78f9f19d20c8c18e810c811749b4659820301ca001c196907d0f4e1ec46db8749160a06ec01c8431011609ec1fd854d15be343c68f8df71a4218345b2432da4da039410185af010a04c40694203996649b40728007086201ac69185650406001c93680e5010a034c195cc350f3e398451b91e715d10bd66328c5285630f6c14342898c2e0ed2143c0e30986361a07cc253069e436c09b84291f3e08dc0098253013e436c17a88dd026e0d3c2148477051204349048237064603e2102cd6717b107761078feb07050396072892301ca0814037808501a60774218854d041e09ec26f88090eb21ea43d1420581ca021400680e500de021406982a900f2001c28c81dd1b32299c6cc8615006a06ac16c82051b7640720eecfe901cb039493681dc841b11dc23c917f217107768d4808503ba039401c84310f260ac2102c0350c2a15b410790230a9a0b641c18289085613e42788067118227720eed1a903b9080e83e87a71b6e1e44232846d04de41c485b41dd81ca001c0ee926d18790776072926d000e03942b281dd086201ac83e87af0f4e1fb43c890591872080c1028007086201ac2b280e520fa1e9c3c8846d04de2a9c15480790419080e61d85e309ca483c7e3847d1882186c2648a2f1c8628820eec08501ca49b406940e581ca0cac10181dd043e2b9c5c586150986087c10791810706137c1438b92841b00d412881ab1dc607dc106937286570394196821f040607745cc8205006a130c9c38f371726137c094832a865b039410f8203086202140ee84c3173215940268b8b00d6338c5cb869509ca33d470d87af0f5a1fb46fe8fc712aa16245ce8b9308fe186c26489268407039410f81dd0986001c196861504060aa403c8b2f01024b0c1c184df060a1a6c14b432d81ca080c1548079065a186420f8dc301010cb666780e483bb039410f82a900f2001c5538081171907262758fc681cb46a40e4808501a6130c6ad8b8f00520cb45cc84f51726295c30c82a900f2077442080e489eb07246ad808501a6130c5c7832d173200a409480e594ae03941078b9509be3e843e58408865b10c42b28dfb050201343d68465171637f47b18b8685af36345b542c39b6a464c6b041dd826e228a0e4d1a9010a034c26181c9171e2b9c5c582c30c2a07746328b9485872e64140866108ca2e1a0e4d23103910a1e34d8129052d072659b8401005a16bc20d91a1227228043eb8db08103080c01a825103564b0c16b820d1e323a4a026ceb52561001e040804d010a01bc003403f813e29cc3d080d4800f00fc00385af02610136042808100de00fc003843104d2013401c861520fa1e9c3d88db70e9220248428e96811f3f047d0404d800e0214040806f007e09a40268615065a3eec5218707011e009c30a820f070606c426f80670d3610246e387cb16d9023e5fc8f7317fd020600380850b5e023c0408131806a15b412e90230a9a06ac5a283c10cfa13c427c82a72586072c190830d03c6072407dc8c108550206003817b010a0ac495a856d04c6376431b808116d208dc30681311a963ca49288c5c811f001c026843109ea00e4161821f1486243c011907d0f4e36dc10f86150a9a083c143828916a206c413d84df0d36240c8f38dbb011e459c14b80fb1cbd1e4e83e8e4f0f4d13d6003804d0c2a0b0c10f82691f760cb45218f74865b09a430a82030c2649240d842c3800e18540bd80850c6e0ac20d8c6152046083c9108b508343107c860415997f632cc6be40079c720134042803f02b20cb400381b108ce12d40d08cb30c622efc8f384511de627fa0d0c04d010a00fc0ac832d000e06c425a81a10f3e18c40958cef23ce11420d0cfe9000f0cb40ac8085007e0134218806b15722e646348039004632cc83e8467096a406462b87a722ce045c6db8db520b2158c12881ab046608dc0d0827b068e31dc04780070d460514616931708a106c60428bfb058600646be4159810a) (ReplayFast.packedGroup 6 0x180445f815b0be61a8c228415b82b63022271cf0b0be217d4604447f869a11f687591a11ade490424c85c9085511be1a681bd01a60bbc5be846e85df181426482ee88df40cc235c1431e6220fa1cfc04f05520864200906b0d5e21da1a6d26d069a06f406980af073e04b45fd8bd9048a0f7e35381291e090e7e1a680af037a0e7c5ee8451005204a4839439f869a02bc0de80d3100a2f5c1208dfb0f4e36dc3b5903d083200246ea8bf0869b06f41da81bd073e1144069834d17f633dc5cc43b7829a1dac3b79190873f06f41cf83b584b606ac7618eb7026a24ca1cfc1bd01a60d341c7839f23b23ab417a812c873f2e544028b92871f0aa46e8824517250dfe8ec8ead02590d369508d6e837b470449181bc83ef130c31841bd81a60d341ef83b503ee15c40de86010832143c3f3843c837b034c1a683df076a07dc2b884c3073e232426483b707b61a7c2f988b711a223341c7837f072639444548f1b110e232c0de8f66873f034c1a683df076a07dc2b884c31cfa0edc1ed869f073e10cc83188bb11ce1ae41c7837f072a0e4c3298431a71608da1cfc5f3117e23d41ba88e30e4619bc628839e83ef021426181712016217c268860510c217c40fb841910b50ed61ef8f8907690f7e9368b98876b3e541da43b7a4da2e721cfc845073e13242f885f318e50ed615481f723ce08642008f6709ce4a321cfc8450866211a1a6c34d01a50d4e08e8ff31ca606221a6c04308361054154802d219e372433380d993b20362196c4a7085505260718148864717c43b042f58d4e42c2161c3531ca60c1a142c861109e0af442c42818cb649fa13fc9db159226ca101c4c71e790806123874c83ef2e5c6a38c66836f17bc46f40d39246000406981b718b2471c5738cf0836f248c06981b703ee16342618ae71eb2433c08b8141026a035467686a71aad07de936892301a606dc5f4926d09862b9c5db81351a5a19846cf41b798ae130c5738c2503ee3f843d68dfd1ec6035409b8cd115ce309404f926d172200b426181b708ee11d477381fd92b235ba0fbd26d219e2e420dbcc571886198479a40d3924607dc8d1892303ee0004069802d15ce30bc0db80de81a7248c06981f7a35249b40008b9b09862b9c5c588991732198469489b8815f43ac057924083bf3a2c6f641818bde23820adc6a70d3e0b5a089cd4f08de3612072d1410ea237f482e40d38c124902057c60509a1022e0c08bba80e7106c021902080bf107c77e4053828e1d8c3b88fb88003014c0188dd7000216bc02980079eb200c422c805e8003014c0398001011603940038bcf0bce02bc76191bf022e04d45e4873702b5014e000808501a603942d781310002021406980730116001c218806b00a609bc2369151187a2e342b292ff0f2230dc3d392c319ea082c61d4053835600d404f91e703ee00dc02987db1719014e218806b01ee37943ac875d1e8a39cc3c287f900ea04ac1cf80530aca3e02039c001011603940038bc7005a01cc0898dd71a45044e000800700e6022c0728bc71eb204d4137846d0282035408b815a80e7001c00080e5186a0214069808b178e10c42d7806b0262348c2b284f504de28dc236802702b61e4406a87a71f7a4ae2000c001258a248c03984c30406077c54e808b17162a7c08980010ada09841968c23234235bc6fa8507088a080461585eb1001077e000811301ca16bc0428177826e05662b68261069e36440ef8de08227000408980730986080c0038f31124603942d780850ada04c42158c2308ca39a2089c00100e6248c26180e50b5e02142b681311bc6044c0ac8b4307690566000856d1bc6044c0728007188e19cc5598ab50c1a46846fa92290a1a11e423b84d124be39745a986b113cd044e04580e51726298c1ef4073898600040728431022601cc4918c25023a051c23692b10f8a0984161407389860004072807315ce3092089c15902ee3e5409b809f076e00b40728c5308fa158c6b7842b069e044c4ac8ee682ef43ec09387511bfa2e1478641598002130c1db80e508620354094807302b20bd40a68fa120ca02320acc00109860394218856d1bc6314c0a6846708fa3e842dc867480e7035409490fb206a1d4426f8dfd091607f434d80590c2249aa000c07302b22d5c0ac82810986080c039800104fe0394003820519ca3d648cc8029022e050422883d314c633fc0bb8225085611948444205826a3d620acc0730002022c14084c304062efc76a80730062000404582810986080c5df8135010603942288a6302b202d623a8f1f20a501ce00082810986080c05a8073185a049c81a8323135d01ce05a80730002001c042809f040a1144180862d026e498446e92a5215611d423b89a11f3e26743eb863f01d2194c192834d241222d41d14205898600b4000828104fe039400385af010a0d6c1e98a63064631a455c8abb08fe05de44e889709920ff205ac2810986080c039800104fe10c410280b5185a2bbc5798ce5216243ec0939035047e1d4c142864309c646843fc842508d611a430f8507101a171c2e086e30d5102d60008073040a1144261828104fe001c04281371f3e027c01690db069e11d423b8ee7241203a445a8177063a0f1c44e889b1dd6134405a86ac840b0a0413f80e5000e16bc042835b07a609e42be820488ff027c6a982a7063e)) (q (ReplayFast.packedGroup 6 0x6450a8c330e8e1b1467a8b8d0a0e00a43d787a70f6200e40f78e9f0e7a1edc3a480570a6617bc22d845d1882181c61c842f1efd05262798c3a8233275c1378f3b1b4102be23e80ae81a711b4009811902424c840694147841a3faa069c02717a613044e4863101a62f2a08ccb8d1882008c26089c922ce30e423680d3a07609ba059c0191879021e34f85ef0b11020e33785f511e501ce5e7921f178d004e039808300262b9c05940138026364c04180730002021c3cf80d2821f18c468340d380022b9c617408b805a1d7a039c01326fa022c00984c9096601cc2fd85670106021406982772352418c99482ef0bb6143c5bf88150bf6426413d83d70f16431468a82751e86016439c894d20d647c45e140d38116004c2fd856701a611cc24d85db0a26051c2d2810f011613240418118821f1adc08741199f6a04620a3c0130116159c2fd80d30936176c287851308e611c488380831b72277c2068119028e1adc05a863f006a3a220a3c5fb04c2431208cc1431e62210a069cdf30025022e00992c51f12034c042808302e201cc0458f31028620e2069c01326fa134404180130bf6159c35a80d323e5043e2fd8567235a2de2086c273260903a62b3849d0855034e2d28273169902ce00080b2816b194426a85008117051c0a6808b2015023e16e82e1052a07ca046cd6f081e4682041c01307f6020c009808d18ca023c93680011ace2ff2047c0011736351c635408d802631940418013011a023c058c125015348fc3be408f8002130c635923108360edc62c408d8106004c0468083002600040429231011e045c0ac8a32811f004c0419231010a05dc013808f02590236000808518c648c40bb408381060fec00940838106004c2b3842b08ca40ec094808d01621df405440b1802640ec2b3842b08ca020c09484770efa004c046812909860d6c2fd8f0d0f921eac3dd923118a60f4c8678d6f0836319c22684550806117c592852713d5023609484c3029a3c343e2842f0bf636dc3db808d092a09ec36290988107004c1fd8013207601cc041812d26fa13448f9823b1cc202a69368b94810701cc009903b01064df44c584d08107359c9368b9280e723c4009405389a24df2009c00101a602c4009805300e6020c05484c3016a342c0a48c06816b130c00082c3016749b45e040a98162001c0294083800233ec261800702922fd2039c053006204d404180b500a600c409a80830152034c05983d30162000404284c3021e11940748c0700e63692074c001100a2e045fe87cf0eea0632059c01301620004054926d17e902a6102805280e7038c25e814d244a410c0c54053802602c4069800100a601cc05480b31a16130c0a387630ee20c1a059c0d3000202c4009805300e60bd4054c1f719f501ce0008c75185e318c26182c280a7004c05880d300a600044918c7518c6130c35382450252122c09483d30f9a1f3c3ce877506ee2c2c8c84053802602c4069800100a63bcc519837f00e60de46d24073898601d43a88dfd1ec5014e63a8c63100a31aa009d1c100a602c40098001010e034c03984c3015218c426180011a162f045ed80e3208a343441884c91a0102a6261800118ea30bc5cd814701c641141a980a9106101ce0298072815331ac2648c78810f04740938c2e80a702a400980b101a60214043913d23f6130c00080b300a6342c6178201178102ce0a88118810f02a400980b101a60004074815b021a05bc2618053828e045c24680dd0552217c02984c9079a0df41c887230f2e021c42b885110c60eac1df868506ce02cc432416f924630ba029c85f10b213241ed8c7900a63432086c0a901d204320adc0130162034c000810d02a2130c08c4151828e047441c41199a1630bc0938bdb108a1324686410d80260d6c0698001010a05bc1d583cb077a0f0c261848d021a0f6c0de8fcc821b22c44628687102d02ce3cc86cc8153004c1ad80b101a60aa4000808502e2056c26180a9227a436442f82a709a2214c36f827d056a2194364885703fa214415682af10b2233c43040a9815202cc00080b10026056c042817110b902a607880e9000202c4261801302b602140b880d3055220e442f81510232134408680a90696088c1158cb110a2463c12089e281531b7c07880e9005a0d6c42b86c910ca0dcc0fa871701520e8a086c08502e2056c36f811906b6214c13e810d13c6090442881fd10ae1b2443282b58e2e1c4c42c82b510c107f67ec8381070e0dec432885510c62164193878d1421043612c8ee51a4e0d2c08e8af6802704dc04f80b101a60aa404281fd21b60d3c2149209063e3bac11c810d0026196a18fc3c714820c7c15341fd9f2a02140fe913d026e49148e541fd83fa3e544828d6e83fb3e5409b808519ae11dc0fe41bd894235ba08ccc750232342a0adc147029a3402058c0d3055202140de834d01620bbc15483fd09921b3c3028b0d07723b841fb830d06660cfc395815b20c613fa0adc2a91e2a380c2be8279113d02c606981bd02b60d3473e846f2066418c35f8b7d01c6013c71a882d016244f4794836108a22dac26385f31e79056e1a681bd01a60aa4042903302b60bbe1fe89cb0c0a1b3c2648f21096212bc2058f9082b711fc1a681bd091a034c177815a893f4ca424f85d30821056e5be86bf1186130c45d84e31612) (ReplayFast.packedGroup 6 0x15c06e806b09963ebc56b8c2d08a2181c23681231aa231da035cc6f002631a47fa842f096a119c08b91670d3605c463b869923fa1a8c29b84510dfa0fac4fa4063808200fc027801300c60aa43c0877902b60952031c041007e00e400980630996445c03540d98982281a035c023166e101c3d8874901b201aa031c041007e013c0318603029310640a4814d1da5018e020803f0046013c0098b370802101c3d68dfd00c608644948c53096a2514118896c80c7008c20387ad1bfa013c009860902de319c03184cf036d05be3048023080e1eb46fe804f02de06dc623818118d906de2698945142a0a345b5851504a647b20b7c0130046101c3d887490072133c1fa8063188e07bc02b80dd034e2b5c08b824b0259018e20380630f4d01ae6218df718a9010601f801300d605bc011803918de01047e48c568083004c304937920fa1eb46fe87a70f6e004c6348ff5085e12d423387f10082045c34d817118ee1a8c9ab845082e3133c1fa873124d2068a035c01300d605be300841926ee10647d18ed3087e231a035c03f0046004c035878120fa1e9c3d687b11b6e37f43a48fdf03d205bc6338faf185611b49618c5f126a43ca0b7d12f09a630ac6688c5e80d700fc009806b09963d2c62a8e070f5a37f40b8823b02de016438391a682df132c30286b30d9e05bc612846d091200d408b8a4b07de0c041b590cd13de030c26d930482e33154011817100b224540db417198aa381c3d68dfd09ca008c30286b30d9e3094236816f261612242b18a4b0bb626ec95c86510ff505be34d86a71be10366304937880d7008c009806b1e9631546298e07096a119c21787a70f22459c35389150afe15e406a84cf0c0a26da031c4b508ce1fc48b38579145d00fe031803f0166021406c8bdd00322fa411f901b1e9e300426f814881b3018c01f80b300260f8406c815b883205240a68ed30996445a0a6c6271f4d052620c84150a1e18042ae8dcb0ab10366031803f01661abc0a4933f01b1052601f806300260f84059810d2685018e01f80b317322e3c2758a55002637ec3d787a70f5a1fb46fe80630c02180c20c8dbd0a1e2e4420a8dbf009609047d48b9d0ae227a426785ff06ca2e5434d811980821fc2031c03f01662e645c78dfb0f5e1fb42758b970802018c5c8821904823ea44fd86051739018e01f80b317322e3c6fd87ad1bfa004c3048063084a02bc5ce83f50c0e4d2c5ca8447134902ce6e08012815f1a7c778403f816602bc01f8f4b17d239843cf8ef319a2371a01fc0af016600fc4f280d980260f8401380d91cfe37443d8875b19c100fe4f2803e821b009c8b587511bfa1d2c1238f0f17f212d423387f125da4cfa01fc01307c22f9425a846700f20f84013863122ce2edc353803e81b33b146e940d38c0209c2059c0b3015e2e62059c0af0026034c285860114ae29542b880b30832143c13384151f4628743b6843f044e156a069cf4b1722295c5cb84e50be233d43d787ed245e2e4c09e89a725724b0c14d829f1c76390c66c40b38c023d2c5c88a5714aa15c420c8dbd0a1e39c4501804b0eda17cc0ea912718b62e72057c013035600bc20d91b90119018e0098609172e33d43d387f126f23dea009c0010026018c0598085015e2f4401c907d0f621d240698c3f235234947cd81311a31034e009800100c602bc5e8907d0f621d240118039016602140a68e970f3e202c69281e9022e28cc06e800d021a3fb468c40af8166004c0008063015e364c61f40af8026000403180af246202ce009800100c635040598c3f01a62f44011907d0f5a1ec46fe8749235234947ef8779101607a468c80dd255e34bc353811881a700040098063016630fc06984591a79034e06980130002018c6a080d917a223bc8d48d2481b3004c000806319ea1ebc3f684e5234634942f8922f22e234ba069c0130002018c61f80b3802600040318085003202be0a68d2480e7180428784190822176c50e84a480c701cc2fd8eb708ca018c1318b7f218a137c34d87c716e1018e05980631f1202ba031c07300c602cc009851901a60364477814d1719034e0428eb70ae217ec883801304ba06ac5a89173041a2d7434d826f1316034a059c0730bf63d2c059820f0706285428c80b480c701cc0319231219e02be00981491a41018e03980850a3248c40578062829b004c2794063a4623adc2b885fb220e106c6b78415107a111424c895908aa18f4187831b042e00b403140d98bf615c461a8d0f1cfe1eb43d88dfd0eaa40ac06a82611bce40540338a36815f09748b985710bf6441c06c82d880e702bc039863b029a05440b78eb70ae205c401c802320fa1ec46b8874904aa3f7c300815a82e3004c5e68bcf178a13ac6fd82410f5e1fb47d48bd30a1e106450e84110bfe2b6a0b7c57100262f1c6918d211a1e00e430084eb1bd2056e0f4850f0832445c2ed855f093e1c442684151a37e0ed20a6c0731d6e18ec0578571002614640a6821908021d1c20187af0fda05444778bcf178a09044fd8fa90c0a2f4a0a8cbc71232343a0a6c25b1e3a3b0c08491bf13f901ce00980730166054461a8d23029a3814687415180263e240a440b3802602143018b5a80e702bc00980b300e623bc61a814d1fda343a039c07317190536009832a816714640578013010a18247a58ebb0166))) (q (q (ReplayFast.packedGroup 6 0x19bc26084e514610346000803f01a2316463a80550d36004c6e08b9b00e600e4011907d030e1de43d387b118e231343a484191fbe03bc0f48c6b1f5e30bc0c08c7a81a3000401f801300aa1a6c6e08b9b0072008c83e87ad0f621f043a480731b1e31c406880dd15ae1afc63183f5030235dc0d340d180ae07ec0f481ef18f2429c1288c4c80e7132c267807280ab0154068803f0002004c04280191b1237040878c0681a3015400983e1007e00040688faf13ca3412068c055002637044f2801307c23814013803f00022fac6a7907d1cc2039c11d8dd10602461a02ac03f000231d402a80d10026043462c8dc117361e0463884190c2e31e434f80d8821b00fc0008d8f0c3631c463c866f0d3e13045128a390aa2281a02ac0d100aa20f401f8001010a0064097883d021a10d2089c1d50a1104360428001002600fc00c84191cc21e7c1238dd1024201e45a78113060233c4776810c82b72fac90f8c0280ab004c068883d007e000463a805518b22e6c01c8781004641f46b88c710f4e1eb43d88c4d083237f43a4880b01ba03bc6358faf185e11b40578c7902de0fbc09e8301033e1cd2077c4b508ce147c8b385791409015601f800118ea03440098d8f087a31c420d8cf517361e9c3d687b71bfa03bc0ad8c790d3e130402a415b87ea1cd43278faf185e056c0b7d32318c5056e129918681df00fc000801318d601cc21784b508ce3e8408b817081cf00fc00087ad0f6237f43aa916b1afe0162068c0130996000401f801301ce10cc26780d1016601cc01f800101de04be6038d89021f41f4730823f0f62056c6b540ef9cc205bc46840d1807e004c00080851b820342051ca8d17822f7c09780a311d9039e000803f0026132c26784b301ce02cc0398027021e10ac348936b033a119407781b71b4a36b46c48e61085e1d5c37041b7804e459c730816f8d3e091c02c40e78026132c26780e6821f004c26584cf021e05bc0ce419f817e193465b86bb14bd06760099241000200fc2678ffb010a10e49b58e1f2432385470b86811b6601cc186830b054e05e489a81131b1105be21c936b1c3e36cc170822505bd043e0008013007e133c0739241085212cc9b5807301de05bc0ce819f2506043c1b68ea0833f10a42598b151f1e065c13f8dad145208a42c0419d896600fc00090db021e14a495c821882df007c26f84d70f4640d471e84fb0f62045c32c87491b5e02fa086c1ab006a04f412c92c3083a0ea47d688bd06762732077c03f00022fac0868c0681cf490401f8001010a034600c8073973631d46358c79004605ba01fc03f002601cc2fd863680e701cc01f8567002610ac073868d26fa192426584cf19fa4a2c4ea80d1017d039e2b3842b0bf616949be85fb0ace132c2678d8b0a76151a068c12f027a2d22039c03f0ace10ac039803f002603442fd937881a300fc9be803f0bf6159c00984cf01a204bc09e80e710d21692073c01301a204bc01f80e71c6237d2073c03f0026034409785fb027a28ea068c03f0026133c2fd856701a2160c0ce804101ce379c2d2838b0726085a073c5fb0ace160c88380e724a21ce44b580ee808317ec2b380411bce1694164870d0f7901060ce84cf01ce0104928896a829f194c4ea40d1807e17ec2b38085002603442d28de7099e053c130822a829f00fc2fd8567010a004c06885a50402133c0768195033e08640a78e4b21860f24174817904320214376414f802600fc10080ed033e065404280d1002600fc2fd8de70f7a088c17484cf0a56086402c8529050a34240a78da2833f00fc009808501a206da073c5fb006a13e452f8301038e133486240d1899e17ec2b3910701ce067c2ef80d124a21ce456c80ef9386176c28981fc81a317ec2b385df220e00d427c92cd14be071c0e090c5028e0342073c4cf01ce03bc0ca82050462392c17481f4846317ec2b391070f7a176c28985010c52449a102c4cf1c4e00d496685fb0ace441c07780e7224e1ef2100c4cf0bf6159c6e08201033e08146f385a504da08ae5248217a6a602fa102c4cf00822b64766899f24a1080615480790bf6159c88380e701de0a442ee82dd05be145413490f480830aa403c84cf0bf6159c88387bd1386176c14a88110a2607f413386570e7218fc4cf80410f1d07f666c8afd017d07d67188df283e719bc2fa8982837b17ec2b385db0eda480a0dbc25d1bcd00fe0098e39007d06062368123264105be34f89c882931784917408f884a02ba035c6270add018e1208e0e80ab17bc51a404187d60994481808e807f00fc020806b00aa00e400989e500c64bd43a18faf1f364544672405580d600fc02080850032004c02a8faf22a233ba02ac0850032004c702805517e501ae042803f00820064011804f00d6018c97a87431fbe0524835406380c6056e3aa868300461d543a48ea51fbe202c11d890d1de501ae042803f00820064027806b02b635347f681491b05056e03580850032008c7028d4920fa398425a84670f4e459c2bf851e80d7004c03c8085003201545a5879f024204ac67790e108a1015602a80638f6241f202ac02300721d543a48ea509da01540d5823b1555010601f80390082018c625806b1ae2315a035c04100c6312c01f80230072004c304860318de2cdc200907d03de1ebc3d387ad0f621cf43db8dfd0e92) (ReplayFast.packedGroup 6 0x741e5830707c246143d7873d09d207bc523900d078d010600e83cb060e0f848c287ad1bfa13a40f7806300820efc10c80430436250421f40419bde490c1db8fa1022e0102031c01d07960c1c1f083b900c618241468a150a0e145474f91ed0bde094c1e3843f1cfa111c1db406388020ee400e83cb060e0f848c287af0fda0efc10c806313f618141e340438bf60f841e3881503e50076021801d0502126423a8eb701bd00761db8dc11ade113400e40439b8213b418384c3005a010c6b7841b233e0b6c1de8dcd0a1e0efc1fd92e3077206843068283076e391c2688467043637d4046843f088a04a41e9823d12b22d4c2428ee704421f340a1879d04ed0a0e01680431b9a0efc183841b233e143c1fd92e305060ee2140cdc109da3abc1834155813e12d4233848d05b60ef401a8281087e055471f842908f211dc77389591ade0f2c01191670d361a8c35383c7077218445d94155850210fc04f80351f16119c24682db077a0554276898f0252422c1e58d6f094e35e49274155813e05547f74281813e00d47c584b508ce123416d83bd254a0c0420e8d6f0796008c8b3869b239638cc06583a30786404c922401d89da119c25a85510932027c00e87ad0f8237f424984611f860f2c06e81171ade00b414080bc803b123483e840507960074014808d03560c1a2a3d0cf0a8e0f2a2a8c11d1f2e001480c45478046038c75e87be8a7741ec1e3452789ca381c2f88eee83bf077c5b3400180023c9228fc0011cf114760008cf88a270004498450b80022caa284c00114190d5e00083568a03000458844fb80023eaa27ac001159d13b60008c0e89c7000464444db80022eb226ac001175d134e0008cac899b000464a44b180022e92257c001159512960008cb8893f000464044998002303223fc001190d11f60008c7e88e700045cf447180022b02237c00118f911760008c8288b70004655445980022b4a21fc001182910be0008c98884b00045d344158002296a208c001193510360008ba2881700045d04403800232321fdc00118390f860008c18879700045c443c78002307a1dfc00118250ef60008a9a8777000464243b98002306a1dbc001182d0ed60008cc08757000465743a9800233321c0c001192d0dfe0008cb486ef00046474373800232a21b6c00119210dae0008cbc86cf00045d44365800232fa1a9c00119850d360008cca86970004663432b80022eaa193c00119910c7e0008c92860f000460843038002328a17ac00119410bce0008c8a85df000465242e980022ec2170c00119390b7e0008a5885bb000456242db80022a6216ac00115a10b260008ac2858f0bec79c864485870c0c66a42bf845a006a15ac8d511b6116c41742af824a3afa0c6d0b50ea23b040c6429f88ca1df214dc015001e02ea14ac017200901d612380748523169416a85a884ff088400d427d8c2e19dc2b0427788ee11e472e926b0d361ac41bb925f068e3baa13ad2ef1c521012138c7f5092d09ae3f08dec81cf15dc154817b0d7e0ff41eb8f4101cd098e825856d070609ac11b425b8c2e3b2a128c47316c508c671581fc84572e6c7e38b9c8453086403989730cf6396497e896f12e21be44a7421b8c22078a10bc5ed2551078e2b6826123d50296308856d0a9a408c12e8b51160226f435a86ab1e5200d405281e2840b490c12b86150706083c328935b0776155c30941e98aca07a2100c0bd017e02749c641fd89ca483a03ac075149a1dfa0c4ce55031107ee4c882aa83c715340d58b010036078c15341f588ce43da0f4c5e51ed5071e2fc8e8b170107067b18e8b0bf106de3aa80d0833f119410d9288833b01a48f4907c831b130c7814187a09e204c13d85e7058a0ebc7ae4171831a3be483e416f8092058486387f712fe129c2bd41598bf21a9c1e981590fd607a43cd82f31d9d05662f385f907a63d52097c2bf0b6a0b1a08cc0351eb60114320410f848e09345ea410d9bde0106020820081df37cc23b8479013e17ec2b39107006a06b48bf925f15aa1692073cf2f16d503666028bdb17cd034687d8b468167049c39d40859fb6264a039ca17125101563288dfe807f379c05a85fc807309a41064013880a1f2c6f64001816601cc01c8055007e0004042879f022e04840958013026203447a38ce702b23562068c085000200fc02a80b30f3e04ac00981171a0a056406a401380e602cc00f907d0f621d247ef81e90f4e36dc730823b0f3e04ac02a80130c2a490c924812d19760b6a059c073007200fc009800101a202cc71c8c4d1ae23162059c0b301a301cc83e87ad1bfa1e9c02a803f0026000430a92431c7231ac34b81188167015401f8085026101ce01f8013000238e403980b317be2e6c0688b3517d5034601f80131c7200045cd802700aa18549218bfd096a119c7438bf504da0fac09e92490b0a1cfc0758e1f1816459c051c69b1a2901ce02a803f010a04c401f80131c7200040598b9b151e2a340d980550c2a490c1348bfd096a18c45e0820d0145015602a8e390025015602a80b3010a000401f8019025e0214000803f002600644f28e0500f22d3c6828d4f013e39843d08dd080ab004c6e080d1007e000463a805500262e6c0398039004641f43d8874901b231640c387791fbe31c462681e925862c5a06cc61b0c3231e48fb8e5118e2)) (q (ReplayFast.packedGroup 6 0x1fdc13d814502b21f643ea87f90f7604d42838417089a129c21585630b86148422f4159892a125c232844d09ba10aa09ac40b218e09ec07f8bd101122f2c21685c50bd63df45e340af84e207a202acbcf00aa022421b843909a2185c5e680891796119c07f8bd10aca10b4272881b0f6901565e78055086602bc9b58bcc815f02245e5846701fe2f442b2842d0bc6207c817408f8f5633d202acbcf01fe2f44044808f171a10ec5e584670aca10b425a881d0f6604d45e9861b00aa2f1a044c0ff17a202240578b8c811338d48e0840b22ea2f1c8318117125a09bc07f8bd1179202245e7813988da01c207fc57108160a8409c8bcb1dd22f4c7428097001e005c0a2816704723c9c137852d1efa0d1c11d8bcf178e03fc5af8b8c81ff11b4205816b14ce299406380ff0ece1d943f6879d0ea23ea459f8b6f09be2f247c18bc48273102c2468eb705423a1404b8017008a443487e8172815f02bc5e380f70816031c6e940af881602bc06381b4815f2f3c09c8bd3015e0562047c40b14ce29940b68bcd036e2f3c2b2813917a605642f2872502d6023c7478bc5178e2f2427b861904ca0a4a0dfd247179905b60b68bcf036f102c3cf8e61018e03dc5e58bc702d213446f7416d881604e45e98159018e40da010c6d702da00820d0c8e911a610cc47b416982722f3c308843b0966119c01390190256078c5e44139827205a209ac40b0fe641540f44055979610b471a91c1026a2f2493e805482d32f2c0708bc7085a159403481b71f1905665e580e1178e03dc233842d00d21a7c85d4139899213cc49c8bc6818f045c3a280b2815f023c0708bc6811f1594205808f0e8a40448c48117068e3b1c5e4408f8d3e02cc03a408787b60ffc10b4051879223aa01dd0bf0db600861e48096801311f4757842e800f00ec043808f0482001c01081eb09d637143f48e750eee06fc0048050800f001c01d8087011e09048e083df0849023e8d480870076470406a81290495021e01d8007010e02bc04780c7011e001c04380af0076087c981847c811f001c04380af0076023c10f813901aa055609484c30f49023e04391a9085d021e01d8155010e023c4eb8158811f055401d8007011d021e0aa803b000e023c0aa803b010e05660b88410810f00ec28980872602127a043c087007505568df8ed50076001c20680c7a60611ba057c4b1043e1032047c425081a021e122812902b100ee01d8e392352100a040d1c106ed00ee76892e30075017e4cd8e0680ab09bc03692fe809701b483440078b5e001a01dce3905e5007604083b900aa0fec2b2801d00760f842728cf50f5e1eb43f68dfd010e07f470083c70d361a9c11d843f00960edc180918709da130c958849908ea037c09b92a5018e38fa025c08107720f8402a83fb19ea1eb46fe87a70aca007498d81548077012c226841900760f2c02f83b7011e0a241e3403b80760072047d07d0f5a37f401180810772130405787bf08ca11b407184991c8213b2025c41900aa0fec04083b9003a0b6c1de8d6f08260f2c00a804b0046023c1e385e50d3e017c1db907d098209d43d787ad22ce08ec3f68dfd08da4e44245849909be045c7538f1302d20752047cd6f0796096c1db805f88ce008c04083b900aa0fec2b2801d20fa12d43d3916726361a9c24c91e7087d015602f84b3011e13b402a83e10832151a02ac05f00aa13241db84670966023c27680810772007467a87ad0aa237f40aac4991f42045c0aa40559f12068404083b9078e1a7c02f84b3011e13b41f084e50cde0a5c08b811d0d3212645058055143106861e3805f01020ee400e843303421f5c0e4841f0d420f8471e8e088393017c04084b307720f1c34f83cb0046482c8b341a180be02041dc83c70d3e023c2768433003a068451681c90d7e19449308a2709321394236811d07c24c8420f83ca8393271451641a181020ee41e3801d0be6068202fc08f09da02041dc801d00be0f842618cf50f5a37f40f9405f8392017c1e541c9811e13b404083b9003a07241f08e070f5a37f426181f39ec64ac421f8cd109310726011808f09da106429d84c50085023e04083b9011e18040e483c70d3e106486783cb087a008c25984cb147a0eda0e4c4cf222e023e76e83e101020ee41e384e519ea1ebc3d687ed1bfa023c04341c38f9633d2040c08107f6007416d83bd038617ec0d5825d20463adc5a8820d14120b2a0e1c08107f617ec00e82db077a070c12e90231d6e0b643468de7041a28241c486b7038a13c48bf88c10882030a0e1c5670bf643140e185a4810302042d78131003902066f782db077a007430a80810796008c0e484ed0996133c1db9041078d072616d83bd003a185404083cb20fa1eb46fe84b32562126401c81dc83433d2c1df40638c4e4b6a020ce290391007600e83cb008213b40718307003a0f2c03183e122d24612046c137017d018e183801d008213b41e584c308320084021d07d01c61ec43df8749089a446401b84128083010420c917900821064183801d079600841dc8043078e1a7c031920d099627241db40638d3e0efc12085f326e9010e1dc8041083200741e5830726b61de41df4041803a0f2c18383e103de13a48c287af0fda1cf402083fb00860ee497185e31f8e08c41df8537078e1a6c1fa866b0c3639ea021c04107f6) (q (ReplayFast.packedGroup 6 0x14c081808300620ee41de8b948773491c029810301060ee45fc83bd8d8e1a4446291db10990ee608181fd248e014c04180ff04760e8c26291d90ea61e1488d81ed07721b1c34881a0877309745ec4083980a00c45ce823b16f6020a113d26500ed040e1138597006200040448de30206098423543b79176476c4224227844e10ea1d1c3a3180a17ac605435784c22df2113c2270002022492381fd00620d5c5cb8b9d0bea19bc1ed823307720eda119c031003a00041198088876f27dc8ed892e86af014c11380010112491c0fe812706ae0f6c1d183b6877336cc78543b79d463c2a1d1c5ed0bea300a1abc227000202240fe8053248e30141ab8c0a844f00c411382e9173a016c1d180ff0876012425990e7075b119c0d643a380a6089c60581fd248e30141abc5eb020609841eb88be86a715b46c5422780a6491c0fe822701fe0f6c1d18bfd180612f42fa869106a60d5a1d1c1fd044e03fc1ed8053248e17b43488353098e0d5e78589ec86a736cc1fe83930dc1089e11d8053248e089c152c04921ce05bc6fa4227826a10541b384bb08ce2c1c0d686f50849040e0bd826107f903a6029924703fa1354125832b0bd623da041c25d17c1014e2fd924703fa014c83788150106014c9be80e90fed014e2b385fb248e07f40188053020600745cb842b148e10ec1528049102a2e7447580930bea19bc52881971456053c52941ad804e371c80c41038bf6291c40a808308760a9402484b311d61fdc87381970a5618c45e140838656020c174405381fe071c0298df301fe00c45ca84bd0062295423285fb0ace441c2a88b8b08f211dc10d8b93025242240148b8f035a45fc08141c7838e37ca0eac4192612143489f860d04ce089c2b681d4846700c408b811d041b1d145c541fda48e12c40fe80ff0ada10ac024880721ce05ba0fec031172215b421581c788ca48b2018c1c700620d5c106403186a6071c1ab8beb0aca07f48e08031046601fc353823b0fba3b445ea4357a2ea07f2119d17501a907f60e384b10c7607f20e3d2c51c7208cc07f91c1238e07a4261846d06a63b445ee8bd7038e2f7a1a9c03100fe08cc7688b5f081908ce71c802901fe471c96f81e8813311942148233046a005c1a392f101310c1e2fd8ef70542262c1308bf7167a3c9c00b8f3285b707c4166d2f320f90a3613a828d18ca0b2e165841b27110b2e96280010a3203fc2b590c70fee0514165829905050b2e000802304de11b428c843b0c22359416581f1059a045c059869918821304337916712de1a6c3ff88ae859b07c4000898d1882008c2368d50859709bc2368059186a28dc6a8428d851609d2141c04912ea1fda13ac0f9258a0074000827512460a0691880fe84eb4b1400e80011246398407b840281f34b1400e800101f206a691380d081f34b1400e800100f203e4491840281f34b1400e801f000206a40fd91850f621d5485a902b06ee03e45b041fb92460bca0d4c2690c2a4b1400e801f009e00040fd84070f621d5485a8357035223ec81a8b610a0238740a383011ee24a920d4c03504d218540278519035107ee01a82690c2a013c28c84df0353169c94b81a92172448c962801d000207ec1ab8463204e1e7c07a8fcb254a02ca0fdd2c502c3248c00e40d3859a4672000c16101a64b1400e915102c2034c962801d03f640ec26582750002406c2fd84ad0ace11c42378e610476169c47d8eb68003034c0fd903b0b6209d40b092c5003a0a0414181210a3e000433480c508dd07ee0b080d3258a00742d881fb12d10a066e3879e83f70a340b080d304ea0a0426581fb258a00749148297818a0952146c27502c2034c962801d2036058406992c5003a0a047d7879f258a0074090851f132211ba141d2c5050509d60b0828101a64b1400e91511f5e11f2069c28102c2034c2698faf08fa09d413bc46d024233cc21780271ba6101480c8dd10f5a13046fe8059137e1222069cfaf02c20a341dd827708e60a5c22e80d308fe4b8c2aa846e852f05842f884e519ea1ebc3f6922f093e470400e824707e23ea423f8e7d09c509de0b0829708ba149c7038277093d0a5e0b0829713ca007214bc16126f2001c300847e852704846e9428d82c238e400e81211c720a0e3cf801c84ef1ec48e0875504ed0a060b0827502c2287a13bc819003909d671c801c84e325444bd83ad128d09968358e0c84a7192435c41cf9606073a125c2e906ce1b1c26a4245896a406202dc21100b5087e01a8834842f1a6c36a405b86a6012499c87f725ee051469c8e1117fe038c10b805b18da471c83c8d0280b701641a98e1117fe012402d925b1ac5085e7be835284230d4c02490e71a0638e48a88c6c83fb07f400384d4841b4b145f441fda58a136a0f9c0490fee44fc99c80d715b907a60f48bbf03e64b145c541e983d22e2c0f9c54b0f3d07a60bd91c116ea2ee41258ed1176907562d2865324fd072625d86c70bc206820dfc3e7027a20440df84cf034d06fe1f3813d10220bec05f829b04ce025488a930c836f23ec95c41b5a0220f144f0416d88664e220b4c211155104d696283ca81ff01540448bcb01fe2f440b4843b0c2218345e98bcd0d8e12ec09a416980aa02245e580ff17a205b43638bd302d24b145c6416d896601540df813581fe2f440448bcb085a102c28c8049218e) (ReplayFast.packedGroup 6 0x440e74087800202248ec87511bfa0cac063905c810700040448053000a049c8ec87530fda020c03a8dc509ca2c22041c053004a056a029c0010112130c00280311732136c318892d177d00e625a8548804b00c47be801d0032001601280391f8a0014923803900a60094018856d04ba408c215893d21de054c05890b90fbe020c10d860b05b204243318a8711f20c142914083816200e4012854d053a07f402980a90132001407f808306222a5c5478087150502c6012854d03fa014c0548099000a03fc308808306222a5c5478a8313620f6c36388c48107020c04c8031172a001407f8b9d097e07f41ed805317361b1c216802520460d1c2b6842b01521da45c5918102122e4c1fe81291241020e012825d21de00142b6842b013202c402d80e9010613c427c925f0e821e7a074c005098e03fa058c00501fe02c425c80828163009412e90ef20460d1c00280ff0ada10ac27884f924be07a43a090fb1cce49d2041c02504ba15b4041403980a602a40128099000a03fc20a854d20460f0401c81fd014a0a9c174824b01d20c341ed89b1118900e6012902304ba06ac16f84150c2a0e0c7fe80350ca21a3c278917f1bea00e4460844105b2098c8234053804a16bc029811b0a3902a601280991fb2408a012c025000a03fc206811b17be0a2c0fe924704aa17ac04c8bd90152086c3488be10d8e12fc0d040a9804a001407f840d02362f7c14581fd248e09542f58031171e15b42158bd7024a0f4c12180a9037a4da2054c611108e46d43fb4099804a026400280ff0ada00c45c78de30e820a7a04cc0310132295c52a80668133001407f8127000a02a407f4083800a03fc21585ab08ca085a033c56d055606dc2154005804a001420680670b5e14740294067800a0094206841500ce0ba410280a480cf001426a8067084a00041b38025081a04d436f86c704ba153481186cb078206c40fe82a704860f5456389a2800b45640338001004a00c493e8083172a2e3c5c58f771f4209143e280051b6a470c0804083800249f45238dc701062ffc5878bba8107009c1224067800200940188067172a0d9c5ec8a7f1506291c139805b060213043188bbb02ae439c0888fe512be4342033ca47004a019c5f084b708ce00c45c781030819019e1398067010617ec2b380530236441c7e88def026a0b7c0a384b30759020e0338a470d6e000472c808301320aa44c8924705490266523800103fa01e430a934d07d636ec3078e6d1b2a092c1958eff09a9020e52382e9152e2a4c0338273248e020c2ce8feb028e05ba041ca4705d22a5c549811880cf09cc92c8b510bf6000430a89910b2610ac0198273230215341a8893d16e611ec3178fd507ce0be409e930c804b491c0128611016206cc03381fd00a608640418bf117ea382c2f5887a8107086c0124067804a1844058828b03c61092012c0b1036600c40128b93173a019c00080890ad608cc262809903fa086403983db0106047c097890b129e0df41ca856d046a16ac6b283490fa504be018816d0039047e04c800100622e7404481fd07b6020c5cb801d02362e6c2f4891112a60e5410685ac813300c400e811b023e37ba033c031004a00741458031004a2e745ca84b7003a046c5cd86c70d222e5c2f481b3043201cc11489870866258a012c0b1036606b42d7809906561094012824b00ce07f410c823f03da0984365894280cf026401280b1084a06cc30a820f1bea019c718402581320ba40588425004a0004044812f024e131430a826d033e077204cc2af03ea00040d680c70ad602242d782a916de06f43a58db50ada10ac6f181e9047a357404c423d835a07d400080c716de1d2c6da87530f0a16bc1548089037a06cc10c83a3047e11b41628c050ada0f6c11e842a858b08fc03481ed1d2a250c2dc85bb0f2106f607f81bd03f907d614581fd036608640fa823f016204b44338bf883eb06b414581fd04922dbc3a587b70b5e0e8c21687f7218e051413d81f51d2a30120dec357010506b605881b3058a07f41b480ff000206f408d8def17fa119c0d641bd884a135413685fd007e06f21b4c2c503fa00940588369084a0ba426a826d0bfa1a6c64f84c5024e3b7c9478367207607a21b4c2af058b0094154823f00a61354601824900ee1d3c3d584e90f45092609383b701fd08f6162827b013108360188b9d10062e5a097c0b1084a0cac09a81b303fa086476440b181620cac0978249041a0004044812516f5083605883671d0e04be01880b10039046e8d9805281630d6c0d98031005202c45cb84e902363df40fe8053043201cc11e8b9b0bd604bc3088a4712ee24fc07f859b0b4607642158985129211941b49088825f00c45cd8b95173a1a443638943130e167c4be411f89ee0a0a08dc001011200c4058811f022e046c106411f816200c45cb800101123efc3d68df51bfa4d02058c249025e02c40008bf90092439c08f8b7a825f04bc157cf7d03f904be1dc812e816302c407f429f853e10aa097c2a900a603fc1e982af0ea61e743c2874b024a0924034903516f6137c601842d0ada10ac2328791025e44ec34d85a50b56184404143b987721ec43aa902a8773291c7df890118090ede8ac8dc6835b00c45cd84d50966040e8ac81ac8107491c0298103010603fc1dc8bfd097e13441db43b9a48e))))) (q (q (q (ReplayFast.packedGroup 6 0x940028007258a000c8d48e3909a6133483e81710f6211443a491bd1e0e07ac17a40259c72001400392c5099a000c8d484d3028205c42284005800a007400191a91c7247041c083ab02e21292002c005075600640128b770949009600283ab0c2a000c00f826d001a41f428c87b10eaa42d41c0800114860fac92483b501d60ea471080a3139100160018005094a090c73040058552031418189e513220d32001c0030062007400284db004a27942584011813e024c04b9209001e011417683c122920fe2001c04b006200e402a8a5714aa01a408b800300222e3c0188025172200145cc92e3173618040294011835609649618301006a08240fc80bf01924742001c03100aa00145cc8011172a00e40258b9719ea1e9c4038b9b0aca000c98d9261171501a6018800500aa2e640128b9100222e5401c8807173615942f3842d00d22e5c0e18fa080d300440188b95096a012c834806d104e208c4108b8b0c2e04cc2684003806200145cc802517222e3c1208011172a10b42338b9700e6139c6e28bef0fd2002c001909480ab092402a806900e2009c00880770ea237f40448fa117b10226679805480e30094087406980724ae426f824920690156008800517f6119c02a922d01fd01560028a8b06aa371c0138011000a2fec026c467048900e601c8011004a0014018804d1732295c5ca8b9117261594233842d071e179c97f8e8d00da01541aa8b8a809b00e4002806900e2009c044809900ee049c6e3812b009a015204cc011004a1d4c3a587ed260e2f942fc812c8113009c0388011000a2fec228812b044d00e600280392286301a01cc807007101d617e8772807300440188bfd17ea2e6c233812b004e00e2038c025000a3bcc6e88be8809b39241aa834f14f5012e03a809900220014018804b180e2ff45cd8027048e0de402a822709aa2a3c0188b9b06aa371a025c0050062012c5cc84db151602ac008800500962fec01882f71731012e054856501324b8c0088005006202245ca8b8f08ce10b40388b93009a015400e801100622e5452b835500962e2a026c01100622e5421684b9009a02c2044c0a90132179c9718011004e091c044917d18922f64974812c81530044002803101522e541b38a830157049c6e3835500a902a621684670132179c9718005006202a420a82df003a10340348027048e45f40938dc717de109402a809f09be13944818d3102260caa054c42d01321594971803101522e3c05580ff025204745c980b1a3ce2e2a055c03114aa295c08b835517163ddc93c87c5128a2e7426783ef0346069c0af80ab18c102a608b8005024e371c02a8e4921ce055c96e8047008a025c57883c1133a0c9204cc07500220094002803117ca12c45398b9103762fa45f5842d0132163c0448bd5022e049c095803500aa027c06a81571a62240c57883f8813300440128be5085a00145f4856500622e446e38031004a2e4403480110d290226233842d0aca01a40138f8d260e109c3aa87a700ee161c204407580ea398401280050476022426d8be91d6608fc5ee408984760094123824d266612c2043c3c3021605ca03ac031100e0072029c031194e0072008c0010112130c0088233006200945c8801d00a602640548b9d01ce0f6c34f80b1010e1d1403a4087806200940088b9100a60004044801d010e3d041c4901100e9021e029869f006200940088b910be600741be8395202223d45c58601010d02c642288bb072a239a054c25b013300c4008801d02d6000404484c3046600945c88053091a2e5c2f88099173a132447188450152239c35286a71726031c45d83d901622394327870f115623a4171878d075d031e38a83e906fa0e3447480f5116622ac1d98329106102c60188011172e19c43358001011208cc04c8b9d0992130c012801d00a62e442f888e30152239c3538b9323122e2c34e86a5108a05ac52a8a57079a0f3c39786d1016222ac17187890f2a0b94459838511160ab415b889d10ea0a6471d883102fe41e2058c2fb01b502a6422801d0002123438c87210e16239445d89e111d219c433683d302860e241cd88b3115645b43c682e2813300c401280111722014c5cb85f1003a000404480050dbe0f6c34f866f01ce0c8c1ba8b8f25821872043c03100222e6c0128b9100a6000404486df1fe61f343f6822b16ce137c12092b9171d01d601880110002007420c81f280230004044802500a6004412384b11ba246240fb81e8802301d420c80108107049c6e9407580220a2402980010112009403a84b117b60ba203ac01100020224041860100a6009403a808717d6049c0ef4087800202245ed805280eb020c00080890022180460584c300e9020e0008089086a12cc04191d90ea61fb40438c0b00eb014c01280590002022409380750d3a1a948ec87530fda371454a8a910ff21e142468631245a13840f4842108d21f440248186810f014c0008089004a2d9c5ed8bea8107462c008c0111cfa020c78780528107014c0008089004a0362008c011004a2fac02983f117cd004602980111e1e300a008c0010112014c008812717d9004604180010112014c19580110fde1d5487f91891779004602985e70aca162c26f8a870656020c0008089004a2f6c60284c9010e2ef423a816713c21b44357834f255606ac12c81150532) (ReplayFast.packedGroup 6 0x12206fcf390009036e01f83fd16fa11aa06cc005007e0164001800102d6348407184c71062068470b90d5240d034601f906b04ca360a012c03f004903260a98960818f001402381db0129031601f80d5025230d2028c005132e014404b40b1865e0012055cf27000902a601f83a524720e9a052c15302160ec431f40a389fa001204cc2b3122624dc497408f9b3613644bf842a811b07bc43b408b936a1bec04586ff0dee27da045c6fb13f21c14527408985f60232042c6a30d3e1142041c005008a058c049408189a210ea039c479200d01c67f3800480db274c35784e91ad901a600284192711014e419882d057a20a2024cc3503e230ea01fcf7d000900966aa8084803f349461a8d231bd6348200ec807000900360248004800f14b4002c005003e0b540068007258a0074012845d207600fc08b812701de0c7c6e0810d00060a5c22d403f803e0014003800d004a117481d836b258a0bdc00e4025800e4b148a8801c803f001c2fb800d801a00140039247000e15dc00f8007258a007406f8024800b014c28c8007258a007401f800504ea009c06f8dc1076a02cc026403f80e6001c2fd8519258a007473f87b10eaa0204036808300e201a41bb826d007e2852041c007258a007401385670a32000468d80830d364c848b38117096a0434170901b06e5020e00385fb0ace4b14148801c80db001c962801d1cfe1ec43aa80031b8201b2040c007258a071c00e407380e601dc00385671a364b1400e85fb01021a6c14840818002001c962801d004e4c848b3812b096a13040968995042101ce00385fb258a007473f87ad0f6237f43aa807300da130c0938083091608ec34d90c480db001c962801d050201b2039c007258a007473f87b10eaa17ec2b39107216a0b240388fcf133e09a426f869b028e09bc0598dde80e3001c962801d216a01b6068840280ab46140f792f280a716bc28c80070aee007c13a808a801b37040064019917a38ec66c40098836000a003c053000e00240018019003a38e48d480550806149c04040559c0e1ec43a491a902aa3c2409f4053800e00240018019003a38e48d484d305b61332004c019003a38e48e38009099a0eec7578ed105e9002600c801d1da2006400e91990476471c8b880070a3238e48d484fb00aa1a9c02985f10012100a02ac37708223abc24f40538b22023c3f440078032007471c8007099a46a4269805305ea46fc228805502e2000a02ac0070032007403880538032007471c8007099a130c8d484d3005200e40018055238e17641dd403983d60b32003c019003a38e48d4800700a600e4201831f00e60e0201cc0530032007400391a9098601b422d83ab0052433c00180e30f7e113401c406d80a6006400e824100da0f7c3bc850b1eb2000a036c019003a09040368073a19e1de4001406d800e00348b883df0949014e00c801d000e014c1a5815104a9014e0038e3900a6433c00191c100da0544179406d800e014c0a881550821014e029800c8033006449180731cc2091c6e8806d0806479c13b847c80e7248c26984cd00020d9425a8dc1001a39843188ef300e633441dd40779b82000a039c4d3047e0bd2038cb5705e901b6123824d085d015608b81271eb20072029cb57060500e620c8fa2806323ac68a402580de0c7c22e8c5101c9003601c8031003e000c012801d001a381c07087b106e61d5400090b50805003601c8031003e009400e805300020034012816080a703841b9400d801a100a025c127031900e6012801d00062d5400f4031800a10b4233801f0aca009400e819d0005007e0018025003a007c00280310072012c029806d00aa0134090817708f9015602a842d08ce06742b185eb03e210b4233801f096a41f48b38e610f5e1e9c3d8869b04761cf43db87490b563d2426f85310a6e16dc248406d806218540018025003a00e41c1869b08ce007c25a916680ab10b410d8df5064e12dc3638055052e142202ac2610ada0b5422c848d0d86408c8c0835107820d1c22e847b0ed21124630831e80a7012c01c8003004a0074029801f06fe04ac02640538062000c012801d00aa014c0368411230a1ec43aa90b506ee081406280d480db0094018805500a61844902801d000601a43a787ab230a07ea034d0b520560bca029c0550062184401c8003004a0074002825d21de014c27a82d880a7184412e856d0d8609ec877801f0256014c034820505b2119c24382dc80d312bc05240558062009400e8005000601545b5856d00d20bbc12e86c3036209ec029805880d340ac3a787ab2309015601c8025003a001400185e900aa01a420881ef230a13a438e4069896e119c00f89ac80ab00e40188025003a0014001848d003e15b412e81ab0d9606c4818805503e226a202ac0d5150a1f249a488a680a7090c7eb404ba48e00c201cc031248e012c0988025003a000c025805306e60dac80d803880a7009400e8003000203e418f845b20de0a1c1ed83268097009400e8003009600e430a82a90a1203e48c287b10eaa083c12b838303ba40ac3288e31025a0d3c807404b8c2a0aa4012801d000a000c134850901f241f43d88755216a0db45219001042100e617080f904a900c601884d3004a006400e4031804a00740018031018a0bd2018c025003a00c48f39151077500c65bb8450804b)) (q (ReplayFast.packedGroup 6 0x34c2ca80d9043a0044095804f035a0232056c0d3085237d400880d3015e038420c812b021e036402781ad086617840dd800d0046087420387af0f5a1cf43e0813b03de25b44bd8537090214944b380ad01720afa09dc00d082e1134070841902ba038c26184608257164c200410f8002069c00e800d015e105c06b84550c6a42fc00880d301c2106431385730866457c72380d9009e06b40fa81bb038e01e4087821d124a04cc112822f045a037c0c7801b027606fc05b80250419043e30885970cf20a240c789091249036606984291bea00740088103015e038420c8255001a105c0698563034e05140878e070f4e0364086800103d2040483c813c81b31edc2268145085a4c6c09e81fd0b7a0402057c0d30852007400881bb04f6069c0a2800d1ad237d420c86170a8210dc0fb8059089a12cc06c8103021e0434363842d015d03660698575037635a430b8d6500b210640fb82250a8610a46fa812b21ca158c2f0802301b20564275815f0d8e26ac0dc896282b3283c16886c702bd0366069801d0aea06ec6b486171aca016420c84291bea04ac87285630bc2008c0c384eb05a1034e2f081a70216141c06c8e9f003a069c08580d90a32078409581bb03ca141c2f0801104f6071c03c810301a6184408780a30856381c9ac8565086608c43d7823b0d361fe411b85c10b7e0cc421686c5021a0a241f481de81a700440d3810b01b2146402c866f0146034c25d84c702b1034e219801d0a0e034a0acc1010002043206cc1a70216004400680d90346080412a40d9803a06ec28385e104f6069c0a2800d03ea013c9238df50c22028c0a88b3d00b210cc06c815b0d8e10b425d85c50fea05620d1c1a70bc200340d18201865a15020d1c01d0022008c0a8816303462a22095c5e1003a004401185170c2204ac29f815104aa058c2b28f99034708ec126919701d104ae00e85170c2206ec33590e50a0e1784008804f0a32044c095810f01a2087443b412b8a321abc7038e9d0a5d042e0068200818b1cb468a80588063291c0cb803080eb1abc10e810e8033031409580d48023004492381bb034e071c006807900324df403a84a7082e1b7412440759bea004200cc1a7001a07d40e380750216068c75b801909a207f40c88195147e3362085c011248e028c0dd81a7001a37d4811849d094e042c14540758022491c0518433038e01e40f182d88023069c008841903b603840d580750942090a03ac011001a07d40dd813300f2069c20c81db249e0824070843d0a7201d2121c035081d004600e801084030cb420b401980320804121842a840300640e5c1a7270610aa00cc1bb034e00342ea85cd082e128421d4011838e06ec09981a700f209140ef800d03d205ac00081ab1da2013c01a820105fa035479881430032038c00881cb1df608ec26f8c4904f1004617e8e810676004447f826709fe0d641ae4201848a00d40b58001037604cc00681f5038e013c03c825925724b0c7408e43204a080412c81c7037604cc0d3807903be06ac00692b925863eb4031833b082e1514255828904ee2b32144c72f114a0162018c03100b109160d581bb001a0a2401a801b048a391c145c08f082d0a260068f56807700ec2ba8692813b005404e823c84a3094401042878936128c2eb8096850709546fd8162850305bc6fa427981d2059c0779359039f073c001413582f608a408e8134846b08d4001427789ae29da132c36101a900fe0bd8233025a21ba00fc2651d6d006601f801e802300fc00c4005802200120f9c1f3000900ee01d8004836b06d40024021804200120eac1d5000909d6141800484db00fc1658004837f06fc0024269852a0012132c3070009098e41b800484b70b1c002416f82de001208cc119000907660ec800484af24b4002424b9e2e0012124cf5b000909168a2800484873b5c002423d9142001211ad01f000908ce01f83d684574b040024229807e28da113c03f1675087601f8a7084333ccc0024217807e279a10ac03f122d084649e8004841f00fc1c5420d807e0e82102c9d1000907460e8800483fb439c00241fb86de00120d2c1a50009035601f80d480b300fc02c41f9a2860012066c0cd000907de9c4800483eb4ce400241ed87da00120b5c16b000907a61f2800483bf415c00241dda65e00120edd13f0009073e7088004838f4a1400241c39d0a00120decfd5000905960b280048377431c00241b7a3a200120d9c03f23b506c68dd8004835b00fc8984191832200120d3c7f70009068e151800483433bdc002419f8e8a00120c6ce830009061e01f8d8882ef00fc30e416d807e2c12023c04700090116022800482cf00fc62b4163807e360a0b0c03f1a45057e01f8d7c82bb00fc690415b807e35ea0abc03f1a3d054601f8d84828f00fc6764141807e2ab209fc03f19dd04f601f8cdc826b00fc612413385320012048c091000904c61508004825f00fc1fb412d807e0ff2094c03f07fd049601f8278823f0a74002411b807e087208ac03f042900f601e8004822700fc10c4111807e310a087c03f1a99043601f8d48820700fc6a74101807e343a04bc0970009024e0498004812b025400240ff82ce001207cc15d000903d60af800481df00fc62c40eb807e30d2074c03f18a9039e24e810712fd039638f89c481c34c240024049807e) (ReplayFast.packedGroup 6 0x159403a8c3303d64a8c3bd87e500164c1a03acc3f00ea30ec20c80e103b6001c10f4075987a1594006800718724d6470380550f4e06ac98d8f5704dd001e0118011000201e400e8c3f00ea30ec2f5828d000e30f402a8a88800f01e400e80750376069c0088001187e30ec2f58007154e05ac01980df051a30f411880b90d361a7c28392b92586310404485050676132495e407580f20004061826f154e008c01980750ad6183421d84b308da459c34d856d020501d603c8001003a30fc0038aa7002200cc61e92e3186610640ed81fb09de01d2061cf95000d01e60008011244e2d1a019c0dd0186045c9af80330c520c2403c843b258a033c00084cf033218f432382b4819f0c2418b8be3105e038c3cf8aa280f303749af803311b2030c03c831506260c24082843b1da2045443880cf0572066c0978391111104160618117020a1e7c55c410580f24d7c01988d90be6179c06e80c3022e008c3cf8abd157e013473e8ab281bb00f40168e8881874d7c18a830905d6030c96680bf001e00d40168093022a064c067c0790066236409c887081874d7c184831705d60bc405f80c317c600b202bc20507e606f2023c0110aee14642f880b91c0e023428387af008e1cf429b866b00ae1ccc1f7820507e6033c0de4057811a00442f88e070f5e1cf429b866b0f621d243f680b90a0e008c06e805701c1037600885f10172141c0238033011a381c3d7873d0a6e19ac0d280f901ba0f8a023c133018e06bc02340dd9c0e1ebc3f680110be21a6c76d8105046216242c885630476090411b81ab1899015e21980330bc203740668057006e025404981c702660f8c34d8f790215058e063804e827b00bc079813c82bb008c80c40f181e204f609e805c827f3ac409f415b88da41e408e8145211600f40494155868a2f8a0a3c1bb034e173c2e6810a82730af445c400784ae001a074c0fb20c63eda067caaf15722af40678ab6800f03a4003803d0272070c6174139807a024c0a28001038641e461f400781d2000409c8c3704de30fc0c086a7000e30f209cc01100023cc40aa40e98002050c798813901d2051c61e8c370ada10ac837812d18821a8c1ea891f029e246a0aac171211611b46134147898600047988143027203a442284c901b503a600080eb02ce41bc9238059046604b434c80e90cde247209cc0011e6204e403c80eb028203540aa8158827300040a38c37027209ba0a3c14715622abc613846d21160566004814c828f130c0e0412b805e04ac087814681f700f404a401b8356408c2b680fb0035054601e802d04fe02520a6c03d005a024c04a814b828e0a3c00140a38012028a08dc25903563eb2027c04f0235045602781148227013c08940039f62000a0a3d1370005017602e800280cb019400140f381e6000a078c0f1000504f610380028277084c001413583fe000a095c20b0005043e20f800281db03b4001402b8056000a016c02d000500be0178002807b00f4001410d862206fa06dc17b01b5040e306816881ff0bac12d40e58ca60392073c7c3002103663578b4080bf017c008409d813e027206bc2510d21034e2938010819f38b400840c5963e035205cc08d0fc502be2cc8276815b052c0b04047808e079a02ec03d00b9029608f8bf6811f000407f826e811b07c40084089801a105a03ac44f08a6092a025c04b00724c04611405581d630f41208c32809704d408e8039184500c619d812880230034018801103d2023400e804b087610640dd813304e9012e0f9843c8023012c018808d003a004400681f50376069c0e3804f00f2015406b845522be05cc3138635029a42fc03a8419087a037c268827d0cee3a0429e80890d82031203ac0d708aa053431c86350c4e457c22681450226435c03a851b0c9e033c33f833f1e2a022405f80d50d82258410b835e80eb05740b1815102b61abc2b2842d104a400a02ac1bb03b6106400e800d082e435c31286391ad200c404681a7038e01e421d808f0856134405280e700aa193c393871b261a099202ac01d03b610640dd800d082e35a486b81a7011e023421d842b01ce119404184b30c6642fc01180550a6a031202ac1bb03b6106400e800d082e435c3eb804f03ca07d40d381c703ae38cc05f404b811a012c21d92470376069c00684a109ba072a025c0310022012c03a810d00aa055a03ac08d087600c42688023009a4b1410d80188097491c01881a7028a057402592c501d100c6046801d002200340fa81bb034e008c027800103fa01d49238a47087210ec047811302de0d4c259803108561a6c2cc851b147a056a03ac08d001a07f4000801d002201d405681510506058c0ad80af028d02b60d380f9000206ec0e38079083242740ed843d01be0164709845522be06440ca819700d6345419c80be80eb004428c80b900ea02b205cc519001a07f4000801d002203440f7822719ea040c09e80afa63a1e9a056c0110a3210040278113011a069c07c800d03fa000400e81bb0046257420387af0e7a02b4057866b0a66141c20b84550c4e18d433c867f217e133c1f98730815f023c28d40ad811a146400e804f0022044c200800d03fa05bc0dd842b0a3235a4345843b0a361c6c129408d802217840698563015e038420c80d9015a1a6c2ca821d011a0a0c8b28162811b02b405780e10832))) (q (q (ReplayFast.packedGroup 6 0x59c0208dfa803f37d4232801e80d7025c007823b0156000434d806b1bea119404c8029003d02666198c4d098e0f6c2f68483248e1f34384825480d7025c007823b0156000434d80330dbe0094035812900aa255c26380991896313404f848b04d61f2459b87ab20fa04ca04fc117023a308c6ff90db069e19542148430813307ec0078033005200e4120803d0126026408b811d185a00b404f914902c9026626390870915025e04b80990d363bd204cc6df00d6255c000869b001e026485880b88133045c36f8229033e130426888d6812f37d423280270d36007a028cf531be90086010805081170cfc02440858042230a028c9f110fe0af4461402193e21bf437188c4801f000407686df0176003c12f8051012e008472b868d0d7a1924295402180a21b7c04b808b02d6097c04c801113b60554042843913e2387c01082bd0dfa21fa042c08513b5026601e812f0125021621986df258e154c00888d10132183404240998dbe3fec90c88d3226a1b9c835894a8117097c36f808a80a3097c36f84d100a2022e06f8104801f02ec07686df001e026426884c101be022c00880d91175022e36f84d10116039602e88a481bf395c21d40d98dbe08cc032409980661b7c0b5826302863cc407280fb005a017407480d901e6049435f812b01e205dc06f8665013103ce01e80930dbe03cc6fa849d02462292072c6df0022036c003400f817603b40868121001e0394003801107b6080a072c01100420f6c00340218dbe230c37180971189003e36f839d0732003c72d80bf04ce053c6fa8252801f1b7c0868021073a04842b4852b0b42039400780f880430e1c344802082431b7c04b80fb02621b7c02e803d0126048409788a480bb00b4019866300ba04ce087814c824300f4049802d0dbe0e741cc8121024604be24e8a1301f504a6310862b0d71048e36f83630b4205dc08784368243192472d8a5e821b043436f84d10ad204143248e5b1ff6376c1ce8387061e02fc14d823d0886112a086c6df00a1022e01e80fb03ea022a082c105118a230c37288ba820b041447e86ff11d1041637386f311cd03d6426883f0dce212a05dc0ed0dbe06cc102812d042a0124018820f07260cfc19e80f50176041436f84d1017e01d47e9801113121bbc0e8906a820b027450d40bb8dbe03b40d98031025a0e4c024833f067a03d4424819f040a083c8e0829b017e01d4008898903d6043452f80bb0cae0b0c082410d8dbe03b40d9819f006204b41c98049067e0cf407a8849238201d4008898903d60814107829b006a041607c8d1d0166131461940f98126025424e8a1281eb012419e812d06f6081410781b301ea02fc133802181b2008207ac049067a0cfc10a84d112d618d4133845680bb1a041a2834300b9022e36f84d10d2247bc36c85d10c4610f4045810f0cf103b607a80ed112903d636f80d780a2025e06b82870da610ec2e585d10952025a079c0d7050e4df2076c0ed0982222a076c0ed111e10cc44340ed8dc61ba43788893112247fc44240ab8156005c0e140d984d2070a068c0f7001502f61238b38801f0054007804522922f8c05e40cf81c6002a065c24d020102e607b805480f300c4375407781962f8a03ac02d00b901c6004843880cb0004026c01d01ee02e2024c205025100c6102803080030004024924701450126000817b1c720122000ce3902f6000400e8076800300cc03a8071007a03ec04980f9038e000408780cf01e60192000c03d03fa000414980ed01b1000600080f5038e00f40fa8027006607ec03c8121037a04f4026815f047e357a03cc03d03fa041406c407182f600cc00880b91de607ec02381c700e101d607a817b00ea01dc05c80790802044c068887680eb03d4939817b006607ec0238105002202e4779879f00ea077408b8af519b5041602381fb006600f409e81fd15ea06f2079c0f301bd03d607a801100ed03b6017813d007a07d401980ed00ba031c081c1c7037903d60bd8e3900ee037600e82470171033e09d8135031902e6730801c80f3004477981fb008e01d420c88c680eb00cc4ce8071821a06f2024c007148e014402485fb0341018e25381a68093491c6fa800d03fa05ba00ec00b0022001c00e4047823e03d404b401d80e2069c07c800d03fa07d40dd81c7004600cc00e8c69185a013409181fb01be0434228401d80e2069c07c800d03fa00742d780490bce01d405c84e50a0e022422a915f00c6289c023817680eb15946338c2b264e41f2023c4cf038e139401d804680e3012400681fd003a16bc140401d8092008c00e8c6b038e069c07c80330376037c0fd800d03fa30bc0fa816f009a37d4091810d18c50126011804908ce12d48b38071248e3e2420c8c75213a1a7c63c4071809241f43d387b7096a119c2168419036101260069247083207f4634909d1852016c236869f0046007e26091668017001c0088033001637d400f84190c1a03840ed82e70a22111461981eb08aa0754187811512b5007e00f8c3f0016001c61c80490c221a440e48c408093007c005800d0046024c6fa8465094e02240f080490dba10ec93584b30a6901262b68b69047209840ec401f98760124005801100e2007c6198ed9186d002e0068011187a002c7c482190ae230ec2f880b90a0e042a005cc3d000e30e40088c3f0bce) (ReplayFast.packedGroup 6 0xa60e780250042000c00883cf079a060c2118397073a21ac013c32910fd009600882b7057621ea010c9f30021003e0078502802b005c019803504364ae400a803d01f604ac07881ed0c424d8200ad2c32572479c115811b03f6005c10d91c1002a185c2a78438802b141400b800302f60f340278e430682018400a809d0126132404484ab0e5e02bc085401f90d60af4456401b802221f415e88f2802f001400182332382071c00b80590066006c627803902b1006e4918002803300cc0994017800608cc00b8273060200d401983cd0032008491581531bea029408c92c30422007c27884f90142006c060804523b9008600b8003046600cc0bd8df52572167447d80808033005c00c801f8066019a00cc2670032014400b4019802e000c119817b079a3e5409b926109a227040a7842b0b2a10ea00bc0030466479c00b80e1000610640e3800d04660c048e08033012a024c0a2801925724b0c0f684df1c860d0405f81172069006600290791861005e00182330236000c11582328027184421d400b81c6014a004c451073e0042001c0010006004c00491c10015004e009800989e60022009c0030026007a004c003002200240758013805645ba004c00902c23814080879f23ce02ca004c005002201643088070800700140018059001241bc962815701d6006417b400982c2035400480eb049e05b40088016801303540b086a7002200ac768807f00fa040411d81171e09000e0018013001207e402692c50042009c01280051a8a132469b4027800a350c2648d34804b17e47d987e8804312cc233802302ba0dc48b340098012051c21d40098006002400980051a8a41f43d787ad08761fb46fe85f90f72350c02d860d036a09b469f4009879a004c1e880030876004c2f086110c0a185c004800500262c6c0108d3b011a4d3c00e8ed1022610043a3800d04e2024c0648e34801318443468b1b0011008601180d31e9a34f412a917d1da20072004c4ff0d364d3c0c0801d04de3b4457c4003802600f40048b1b0006070c00b8b19163a009c2f3917c802f00b401e806f012603ec019814b021e005c09284010e8e223200bc02d007a03c40f640038066000c58c8158800700f4049814501f6007c0158ed100fe01f400b8151044a045c137809b013a029c215846d01fa000c24e8767021e10ec3f687470291007e0198aa702b1005e01e809301f600ac03f807d044a041c21540098012001401984390c222c840a64013800a2dac00b80131d7201c2009c2351a5e004c61b80f725c60fc4688812b1a55005e0328013a58a114476881f91a224b8c697400f86220c8408a400786320c2c0274005801e08ec8cb800f000a008411d86df000e15b406b85a90b5618340098011022641ac01789888027005c0108007000a003c11d856d0b5637d42d4860d1c621b7c06b8001007a024c963849d00622292003c017001e08ec05580210002001c08b801f004a00fc0148027002604fa01fc00f0042000402a811101de059c275826a804b00f40498145001e008400080b90082056c023401f801e008400b8001002202e4025800f002e008400080110172131411f82470c623392003c017001e08ec055802100021b7c0038691004a004405c801f024e01aa012c00500021b7c01884d101c9001e0078017047602ac01f800f00420094002800104761b7c006809303ea0514054800700ba00c41e289da80630124018833d00e9001e00780210022001c020806b823a011e6168241184500fe36f80d7003f001400086df1092022c07a4017801e08ec002802100021b7c00b802525ca0d3c08f81370151005e00780050042000411d86df0ada16a43068017012607d400f40178476005c01e82370022044c835834f007e034200fc005001e08ec2b685a90c1a16ac12b86df01ae37d40418001010e041c80780a90c9604b400f402f8dbe3852010c02f0042003c11d803303f6011c035866300f206f41a181cc80d71b7c06b800500d6276a017c021001e08ec00286df005e035c4ed804900621c0a017c021001e08ec36f802f03563fec0e9402f8dbe022c0178011000a003c36f80d700e6021415d89f080e70084007823b0dbe154c32f4021800a1b7c06b806b00e600bc0e280110e02008203cc663067206f2039c00f047601cc771806b0dbe035c7fd801e80e701ac36f80d7000a38644ed406b8dbe00d40358001006101ae10286df001e08ec0fd80331dc60ccc0818048803f276c002c06b001e08ec00f8001000a06ac0fd8e2f0066002c5538078800b1b7c019800f047607ec00f81ab00e601ac71780050022050403cc03d01f600bc04980f107b901ce18d831d0616047c0db8b690d7d00161ed800f0476007c71780010dbe01cc03c812d0d7e408c6fa8005021220fa03cc08303f6003c11d80ab003e000401986df23020d447ca812904a61ae419286510caa0bfc0e6817700f101ce007823b01561b7c712801f1c5e036c00f835100021b7c96192b90062388c70c852a800b045c8118df500e646041988fb5060a0012035c00f00d6004400082b101ed01ae013803d0126003c000869b00d603dc26086311392023c0ab406b8d361314093923d024e43e2020c1270312437200fc00f0476465c00f4029819602b200fc00f047602ac34d809700d603bc0888029003e)) (q (ReplayFast.packedGroup 5 0x15a006c003031500160028d3e8017004400081a88013002c3cf8008801700040048e61024e02b2004c00b0012185c9b5800a80130014000800900223b446b680391a85002e0028009002202c4768840120d6044c005806d02ee003c4bb400b800600247688113002241ac000800b001a025413d800f01ce10cc00980ad1a2e0b043c187a9230a34ea009c0091da2044c008906b098621d2007c001001200440588ed1001e17ac6a080391ad5003e000800900223b4469d803904a9002e0018439086e1ca44a5400982ce007400580090072312a005c003003a31a425c80e320fa069c3d681451d82062a004ced1003a030c0ad8c2c800f000c089906b10dd000e0058003002e0f3405186170032491c57040038016000c0bd8009001e008c063811302c6001c717803503560c4419a834103a6380c72189df1be9003e001817b001600441e98009001e00a400b400f8476044c768825d08a239840074009800a000c0bd8017001600441e98009079a05e40128021002a21ec00d8131044603144368451258a004c8378df500760b5c2328063110221cc364848f0bd616cc0ce8c5e80370054001817b002e002c00883d30012009401083cd02f214640158053030a060c0bf887508460a142648091013a006c00f80b704fd006e002800302f6005c005801107a6002400a83cd02f2009401085190056014c111886d030a21d41e7817500361c6c013402b800a000c0bd8017001600441e98009019a2f8c0aa8337003605d400f40158006002c00883d3002a005c0bd802980124daa011c4c300461064021401580220af4046800302f6005c00583d300120f34071892311b2014c71b8c5e8013004430b86111d7200247688b55001f033c02f8c5e8017005c00191c1002a073c008800b022641ac0078611080221dc59b81270f3e2cda007c015039e002c0898011000605ec1e680250042003c015801e801f001400a81cf0016044c1e6801102f2039c835835b002e003c00d81750a4214a443c80b50cb9003e0e780150016044c0128021079a000c008817920d605ec111886d0052014c06681548017005c30b800f03c6002a015c2fb072e108c0be8183050a01dc029401f803e0042007c0050a32000c0e7801506b6005c06381150cee0bec1a0800f02ea20aa007c1cf002a031c08a8341059e000a005c015039e005c30b800f000600441e6800b000a073c008802d057a005c30b83cd000605e40128021044a088428c835b02f6033407f8155005622b2016c005002e185c1e68003039e00440bc80250042089411182210a320d6c0bd886d0052014c06680ff02aa21ac015c1750035) (q (ReplayFast.packedGroup 2 0x89403d4001801a071c00485770002000c76881fb080241ac089800710ee003c3a34003801a0192000c0090aee000400185f1003a3b44058817701cd000600080048017106403482d2801300240058013001b038c261907d0f5a1ec47608749001a44640a280370125004e962801c8007000c05e400f8066) (ReplayFast.packedGroup 0 0x1cf00220024006800101ba10640ed800b0376018c21b842b0322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31247 : (runProg 6 (evenMask 217) (s31247,get4 s31247 0) p31247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h72 h74 h85 h99 h102 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s31247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1026,(R (R Z5755 u36 36) u42 42),Z1026,Z1026⟩,⟨Z1658,Z6878,Z1658,Z1658⟩,(R u104 Z2891 104)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4798 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1167,Z6011,Z1167,Z1167⟩,⟨(R u46 Z2345 46),Z7057,(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R Z3103 u108 108)⟩,⟨⟨Z643,(R Z4957 u42 42),Z643,Z643⟩,⟨(R u74 Z1350 74),Z6296,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2591 u98 98),Z7390,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3281⟩,⟨⟨Z787,Z5409,Z787,Z787⟩,⟨Z1531,Z6702,Z1531,Z1531⟩,⟨Z2764,Z7681,Z2764,Z2764⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4153 u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1069 85),(R Z5798 u42 42),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1879 37),Z6917,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4823 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1190 85),Z6041,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2415,Z7092,Z2415,Z2415⟩,Z3173⟩,⟨⟨(R u46 Z680 46),Z5147,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1391 91),Z6348,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2652,Z7430,Z2652,Z2652⟩,Z3305⟩,⟨⟨(R Z825 u72 72),Z5462,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1548,Z6733,Z1548,Z1548⟩,⟨Z2794,Z7843,Z2794,Z2794⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z5854,Z1108,Z1108⟩,⟨(R u121 Z2096 121),Z6945,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z509 74),(R (R Z4856 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1223,Z6106,Z1223,Z1223⟩,⟨(R u46 (R u44 Z2447 44) 46),Z7165,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u74 Z714 74),Z5324,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1428 91),Z6450,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2679,Z7486,Z2679,Z2679⟩,Z3351⟩,⟨⟨Z918,Z5498,Z918,Z918⟩,⟨(R u91 Z1590 91),Z6777,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2829,Z3727⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4780 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1130 85),Z5967,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 (R (R Z2245 u36 36) u42 42) 44),Z6989,(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u44 (R (R Z2245 u36 36) u42 42) 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z582,(R (R Z4884 u8 8) u72 72),Z582,Z582⟩,⟨(R Z1253 u72 72),Z6236,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u34 Z2547 34),Z7315,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3265⟩,⟨⟨Z759,(R Z5379 u36 36),Z759,Z759⟩,⟨Z1504,Z6521,Z1504,Z1504⟩,⟨Z2699,Z7559,Z2699,Z2699⟩,Z3441⟩,⟨⟨(R u91 Z977 91),Z5641,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1640,Z6805,Z1640,Z1640⟩,Z2859,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1030,(R Z5774 u36 36),Z1030,Z1030⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z6882,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,(R u104 Z2895 104)⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4804 u8 8) u42 42) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1176 85),Z6018,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),Z7067,(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,(R u121 Z3132 121)⟩,⟨⟨Z654,(R Z5079 u42 42),Z654,Z654⟩,⟨(R u91 Z1378 91),Z6306,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2618 u35 35),Z7394,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3290⟩,⟨⟨(R Z801 u8 8),Z5415,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1536,Z6713,Z1536,Z1536⟩,⟨(R Z2774 u38 38),Z7685,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4735 u8 8) u72 72),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u85 Z1077 85),(R Z5805 u42 42),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1901 101),Z6927,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 Z488 74),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1201,Z6046,Z1201,Z1201⟩,⟨Z2424,Z7113,Z2424,Z2424⟩,Z3180⟩,⟨⟨(R u46 Z687 46),Z5178,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1397 27),Z6357,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2660,Z7439,Z2660,Z2660⟩,Z3310⟩,⟨⟨(R u65 Z859 65),(R Z5470 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,Z6743,Z1552,Z1552⟩,⟨(R Z2803 u102 102),Z7850,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3633⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4765 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1112,Z5861,Z1112,Z1112⟩,⟨(R u121 Z2109 121),Z6955,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1229,Z6122,Z1229,Z1229⟩,⟨(R u104 Z2469 104),Z7169,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3233⟩,⟨⟨Z728,Z5359,Z728,Z728⟩,⟨(R Z1469 u21 21),Z6482,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2686,Z7507,Z2686,Z2686⟩,Z3359⟩,⟨⟨Z929,Z5540,Z929,Z929⟩,⟨(R u91 Z1597 91),Z6782,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2833,Z3745⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4785 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1134,Z5973,Z1134,Z1134⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7028,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z593 74),(R (R Z4888 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6247,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u34 Z2557 34),Z7332,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3269⟩,⟨⟨Z766,(R Z5386 u42 42),Z766,Z766⟩,⟨Z1510,Z6529,Z1510,Z1510⟩,⟨(R u101 Z2732 101),Z7563,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3449⟩,⟨⟨Z989,Z5696,Z989,Z989⟩,⟨Z1645,Z6826,Z1645,Z1645⟩,Z2864,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1034,(R Z5780 u36 36),Z1034,Z1034⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6887,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,(R u104 Z2899 104)⟩,⟨⟨Z343,(R (R Z4810 u8 8) u72 72),Z343,Z343⟩,⟨Z1181,Z6025,Z1181,Z1181⟩,⟨Z2403,Z7077,Z2403,Z2403⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z668 u69 69),Z5084,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1382 91),Z6334,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u99 Z2630 99),Z7400,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3296⟩,⟨⟨Z807,Z5431,Z807,Z807⟩,⟨Z1540,Z6719,Z1540,Z1540⟩,⟨(R Z2779 u38 38),Z7725,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4744 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5840,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z6931,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u74 Z497 74),(R (R Z4838 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1206,Z6060,Z1206,Z1206⟩,⟨(R Z2433 u103 103),Z7117,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3195⟩,⟨⟨Z699,Z5188,Z699,Z699⟩,⟨(R u27 Z1402 27),Z6381,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2670 u36 36),Z7443,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3314⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5479 u42 42),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1564 27),Z6747,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2807,Z3641⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4769 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1122 85),Z5870,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u99 Z2211 99),Z6971,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1236,Z6154,Z1236,Z1236⟩,⟨(R (R Z2484 u108 108) u110 110),Z7295,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3247⟩,⟨⟨Z742,Z5367,Z742,Z742⟩,⟨(R u85 Z1482 85),Z6490,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2690,Z7511,Z2690,Z2690⟩,Z3376⟩,⟨⟨Z933,(R Z5548 u36 36),Z933,Z933⟩,⟨Z1617,Z6791,Z1617,Z1617⟩,Z2841,Z3750⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z4790 u8 8) u42 42) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1138,Z5982,Z1138,Z1138⟩,⟨(R u101 Z2313 101),Z7032,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u74 Z605 74),(R (R Z4897 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6282,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2574,Z7341,Z2574,Z2574⟩,Z3273⟩,⟨⟨Z772,Z5401,Z772,Z772⟩,⟨Z1516,Z6674,Z1516,Z1516⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7638,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3470⟩,⟨⟨Z1008,Z5736,Z1008,Z1008⟩,⟨Z1649,Z6835,Z1649,Z1649⟩,Z2872,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5786 u36 36),Z1038,Z1038⟩,⟨(R u104 (R u99 Z1850 99) 104),Z6897,(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,(R u104 Z2904 104)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1186 85),Z6030,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2409,Z7083,Z2409,Z2409⟩,(R u121 Z3150 121)⟩,⟨⟨Z673,Z5136,Z673,Z673⟩,⟨(R u91 Z1387 91),Z6340,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2647,Z7409,Z2647,Z2647⟩,Z3301⟩,⟨⟨Z816,Z5441,Z816,Z816⟩,⟨Z1544,Z6728,Z1544,Z1544⟩,⟨Z2784,Z7729,Z2784,Z2784⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4751 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5850,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z6941,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z503 74),(R (R (R Z4850 u8 8) u42 42) u72 72),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1214,Z6090,Z1214,Z1214⟩,⟨(R u46 Z2439 46),Z7126,(R u46 Z2439 46),(R u46 Z2439 46)⟩,(R Z3205 u110 110)⟩,⟨⟨Z705,Z5192,Z705,Z705⟩,⟨(R u91 Z1424 91),Z6390,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2674,Z7482,Z2674,Z2674⟩,Z3321⟩,⟨⟨Z896,Z5491,Z896,Z896⟩,⟨(R u91 Z1580 91),Z6768,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2821,Z3666⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4773 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1126 85),Z5958,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2230 44),Z6980,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4872 u8 8) u42 42) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1249,Z6162,Z1249,Z1249⟩,⟨(R u121 Z2525 121),Z7305,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3260⟩,⟨⟨Z753,Z5372,Z753,Z753⟩,⟨Z1496,Z6517,Z1496,Z1496⟩,⟨Z2694,Z7520,Z2694,Z2694⟩,Z3384⟩,⟨⟨(R u27 Z945 27),Z5601,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1623,Z6801,Z1623,Z1623⟩,Z2850,Z3755⟩⟩,⟨⟨⟨Z290,(R (R Z4794 u8 8) u72 72),Z290,Z290⟩,⟨Z1147,Z5987,Z1147,Z1147⟩,⟨(R u101 Z2322 101),Z7036,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z619,(R (R Z4901 u8 8) u72 72),Z619,Z619⟩,⟨Z1344,Z6288,Z1344,Z1344⟩,⟨Z2585,Z7350,Z2585,Z2585⟩,Z3277⟩,⟨⟨Z776,Z5405,Z776,Z776⟩,⟨Z1526,Z6694,Z1526,Z1526⟩,⟨Z2755,Z7642,Z2755,Z2755⟩,Z3495⟩,⟨⟨Z1019,Z5748,Z1019,Z1019⟩,⟨Z1654,Z6874,Z1654,Z1654⟩,Z2887,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1027,(R (R Z5757 u36 36) u42 42),Z1027,Z1027⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z6879,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,Z2892⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4799 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1168,Z6012,Z1168,Z1168⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),Z7064,(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,(R u57 Z3106 57)⟩,⟨⟨Z644,(R Z5021 u42 42),Z644,Z644⟩,⟨(R u74 Z1353 74),Z6302,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2592 u98 98),Z7391,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3282⟩,⟨⟨Z789,Z5412,Z789,Z789⟩,⟨Z1533,Z6704,Z1533,Z1533⟩,⟨Z2766,Z7682,Z2766,Z2766⟩,Z3546⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4593 u42 42),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u85 Z1070 85),(R Z5799 u42 42),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1880 37),Z6918,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4825 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,Z6042,Z1193,Z1193⟩,⟨Z2418,Z7093,Z2418,Z2418⟩,(R u46 Z3174 46)⟩,⟨⟨(R u46 Z681 46),(R Z5153 u36 36),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1392 91),Z6353,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2654,Z7431,Z2654,Z2654⟩,Z3306⟩,⟨⟨(R Z827 u72 72),Z5463,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1549,Z6734,Z1549,Z1549⟩,⟨Z2797,Z7845,Z2797,Z2797⟩,Z3615⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1109,Z5857,Z1109,Z1109⟩,⟨(R u121 Z2100 121),Z6947,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z510 74),(R (R Z4857 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1224 u8 8),Z6110,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z7166,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,(R Z3210 u110 110)⟩,⟨⟨(R Z721 u110 110),Z5326,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1429 91),Z6452,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2680,Z7487,Z2680,Z2680⟩,Z3352⟩,⟨⟨Z922,Z5500,Z922,Z922⟩,⟨(R u91 Z1591 91),Z6778,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2830,Z3729⟩⟩,⟨⟨⟨Z191,(R (R Z4782 u8 8) u72 72),Z191,Z191⟩,⟨(R u85 Z1131 85),Z5968,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 (R (R Z2249 u36 36) u42 42) 44),Z6990,(R u44 (R (R Z2249 u36 36) u42 42) 44),(R u44 (R (R Z2249 u36 36) u42 42) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4885 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6237,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u34 Z2551 34),Z7316,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3266⟩,⟨⟨Z761,(R Z5381 u36 36),Z761,Z761⟩,⟨Z1505,Z6523,Z1505,Z1505⟩,⟨Z2700,Z7560,Z2700,Z2700⟩,Z3443⟩,⟨⟨(R u91 Z979 91),Z5656,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1642,Z6818,Z1642,Z1642⟩,Z2860,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1031,(R Z5776 u36 36),Z1031,Z1031⟩,⟨(R u99 Z1799 99),Z6883,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2896⟩,⟨⟨(R Z323 u8 8),(R (R Z4806 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1177 85),Z6020,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),Z7068,(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,(R u121 Z3136 121)⟩,⟨⟨Z660,Z5081,Z660,Z660⟩,⟨(R u91 Z1379 91),Z6307,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2621,Z7395,Z2621,Z2621⟩,Z3292⟩,⟨⟨(R Z802 u8 8),Z5416,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1537,Z6715,Z1537,Z1537⟩,⟨(R Z2776 u38 38),Z7686,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4738 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1079 85),(R Z5811 u42 42),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6928,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 Z489 74),(R (R Z4831 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1202,Z6054,Z1202,Z1202⟩,⟨Z2427,Z7114,Z2427,Z2427⟩,Z3186⟩,⟨⟨(R u46 Z691 46),Z5183,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1398 27),Z6358,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2662,Z7440,Z2662,Z2662⟩,Z3311⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5472 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1553,Z6744,Z1553,Z1553⟩,⟨(R Z2804 u102 102),Z7851,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3635⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4766 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1113,Z5862,Z1113,Z1113⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6956,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1231,Z6124,Z1231,Z1231⟩,⟨(R u104 Z2470 104),Z7170,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3234⟩,⟨⟨Z729,(R Z5363 u36 36),Z729,Z729⟩,⟨(R u85 Z1475 85),Z6484,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2687,Z7508,Z2687,Z2687⟩,Z3372⟩,⟨⟨Z930,(R Z5545 u36 36),Z930,Z930⟩,⟨(R u91 Z1598 91),Z6788,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2834,Z3746⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4786 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1135,Z5974,Z1135,Z1135⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7029,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3052⟩,⟨⟨Z596,(R (R Z4890 u8 8) u72 72),Z596,Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6249,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u34 Z2560 34),Z7338,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3270⟩,⟨⟨Z768,(R Z5388 u42 42),Z768,Z768⟩,⟨Z1511,Z6530,Z1511,Z1511⟩,⟨(R u101 Z2734 101),Z7564,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3454⟩,⟨⟨Z1001,(R Z5713 u36 36),Z1001,Z1001⟩,⟨Z1646,Z6827,Z1646,Z1646⟩,Z2866,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,(R Z5783 u36 36),Z1035,Z1035⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6889,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,Z2900⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4811 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1182,Z6026,Z1182,Z1182⟩,⟨Z2404,Z7078,Z2404,Z2404⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z669 u69 69),Z5085,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1383 91),Z6335,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u99 Z2632 99),Z7406,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3298⟩,⟨⟨Z809,Z5432,Z809,Z809⟩,⟨Z1541,Z6720,Z1541,Z1541⟩,⟨Z2780,Z7726,Z2780,Z2780⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4747 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5847,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z2054 104),Z6932,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z498 74),(R (R Z4842 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1208,Z6082,Z1208,Z1208⟩,⟨Z2435,Z7123,Z2435,Z2435⟩,Z3197⟩,⟨⟨Z700,Z5189,Z700,Z700⟩,⟨(R u91 Z1421 91),Z6383,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2671 u36 36),Z7479,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3315⟩,⟨⟨Z883,Z5488,Z883,Z883⟩,⟨(R u27 Z1566 27),Z6764,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2808,Z3661⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4770 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1123 85),Z5871,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u99 Z2214 99),Z6977,(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1240,Z6156,Z1240,Z1240⟩,⟨(R u57 Z2490 57),Z7296,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3257⟩,⟨⟨Z747,Z5369,Z747,Z747⟩,⟨Z1483,Z6492,Z1483,Z1483⟩,⟨Z2691,Z7517,Z2691,Z2691⟩,Z3378⟩,⟨⟨Z934,Z5587,Z934,Z934⟩,⟨Z1620,Z6792,Z1620,Z1620⟩,Z2843,Z3752⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4791 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1139,Z5984,Z1139,Z1139⟩,⟨(R u101 Z2316 101),Z7033,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3074⟩,⟨⟨Z608,(R (R Z4898 u8 8) u72 72),Z608,Z608⟩,⟨Z1307,Z6283,Z1307,Z1307⟩,⟨Z2578,Z7342,Z2578,Z2578⟩,Z3274⟩,⟨⟨Z773,Z5402,Z773,Z773⟩,⟨Z1518,Z6678,Z1518,Z1518⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7639,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3472⟩,⟨⟨Z1011,Z5737,Z1011,Z1011⟩,⟨Z1651,Z6836,Z1651,Z1651⟩,Z2874,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z4009 u8 8) u36 36) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1039,(R Z5789 u42 42),Z1039,Z1039⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6898,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,(R u104 Z2905 104)⟩,⟨⟨Z406,(R (R (R Z4817 u8 8) u42 42) u72 72),Z406,Z406⟩,⟨(R u85 Z1187 85),Z6032,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2411,Z7084,Z2411,Z2411⟩,Z3158⟩,⟨⟨Z674,(R Z5139 u42 42),Z674,Z674⟩,⟨(R u91 Z1388 91),Z6342,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2648,Z7410,Z2648,Z2648⟩,Z3302⟩,⟨⟨Z819,Z5442,Z819,Z819⟩,⟨Z1545,Z6729,Z1545,Z1545⟩,⟨Z2786,Z7730,Z2786,Z2786⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4752 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z5851,Z1095,Z1095⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z6942,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z506 74),(R (R Z4852 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1216,Z6092,Z1216,Z1216⟩,⟨(R u44 Z2441 44),Z7127,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3206⟩,⟨⟨(R u74 Z708 74),Z5320,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1425 91),Z6392,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2675,Z7483,Z2675,Z2675⟩,Z3322⟩,⟨⟨Z898,Z5494,Z898,Z898⟩,⟨(R u91 Z1584 91),Z6774,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2826,Z3668⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1127 85),Z5960,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2233 44),Z6981,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z560,(R (R (R Z4873 u8 8) u42 42) u72 72),Z560,Z560⟩,⟨(R Z1250 u72 72),Z6164,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2529 121),Z7306,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3262⟩,⟨⟨Z754,(R (R Z5373 u36 36) u42 42),Z754,Z754⟩,⟨Z1500,Z6518,Z1500,Z1500⟩,⟨Z2695,Z7521,Z2695,Z2695⟩,Z3386⟩,⟨⟨(R u91 Z967 91),Z5606,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1626,Z6802,Z1626,Z1626⟩,(R Z2853 u103 103),Z3756⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4795 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1148,Z5988,Z1148,Z1148⟩,⟨(R Z2325 u110 110),Z7053,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3100⟩,⟨⟨Z622,(R (R Z4902 u8 8) u72 72),Z622,Z622⟩,⟨(R u74 Z1345 74),Z6293,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2588 u98 98),Z7351,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3278⟩,⟨⟨Z777,Z5406,Z777,Z777⟩,⟨Z1528,Z6697,Z1528,Z1528⟩,⟨Z2758,Z7678,Z2758,Z2758⟩,Z3496⟩,⟨⟨Z1021,Z5749,Z1021,Z1021⟩,⟨Z1655,Z6875,Z1655,Z1655⟩,(R u104 Z2888 104),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1028,(R Z5770 u36 36),Z1028,Z1028⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z6880,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,(R u104 Z2893 104)⟩,⟨⟨Z300,(R (R Z4802 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1170 u21 21),Z6014,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z7065,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,(R u57 Z3112 57)⟩,⟨⟨Z647,(R Z5022 u42 42),Z647,Z647⟩,⟨Z1355,Z6304,Z1355,Z1355⟩,⟨(R Z2593 u98 98),Z7392,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3283⟩,⟨⟨Z796,Z5413,Z796,Z796⟩,⟨Z1534,Z6706,Z1534,Z1534⟩,⟨Z2768,Z7683,Z2768,Z2768⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4597 u42 42),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1072 85),(R Z5800 u42 42),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1885 37),Z6920,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4826 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1194,Z6043,Z1194,Z1194⟩,⟨Z2420,Z7094,Z2420,Z2420⟩,(R u46 Z3175 46)⟩,⟨⟨Z685,(R Z5159 u42 42),Z685,Z685⟩,⟨(R u91 Z1393 91),Z6354,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2656,Z7432,Z2656,Z2656⟩,Z3308⟩,⟨⟨(R Z828 u72 72),(R Z5467 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1550,Z6736,Z1550,Z1550⟩,⟨(R Z2800 u102 102),Z7846,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4761 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1110,Z5858,Z1110,Z1110⟩,⟨(R u121 Z2102 121),Z6948,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z511 74),(R (R Z4858 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1225 u8 8),Z6112,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 Z2451 46),Z7167,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3211⟩,⟨⟨Z724,Z5346,Z724,Z724⟩,⟨(R u91 Z1430 91),Z6474,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2684,Z7488,Z2684,Z2684⟩,Z3353⟩,⟨⟨Z925,Z5502,Z925,Z925⟩,⟨(R u91 Z1592 91),Z6779,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2831,Z3742⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4783 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1132,Z5970,Z1132,Z1132⟩,⟨Z2276,Z6991,Z2276,Z2276⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u44 Z585 44),(R (R Z4886 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6239,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u34 Z2553 34),Z7317,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3267⟩,⟨⟨Z764,(R Z5383 u42 42),Z764,Z764⟩,⟨Z1507,Z6526,Z1507,Z1507⟩,⟨(R u37 Z2703 37),Z7561,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3446⟩,⟨⟨(R u91 Z980 91),Z5661,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1643,Z6824,Z1643,Z1643⟩,Z2861,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3876,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1032,(R Z5777 u36 36),Z1032,Z1032⟩,⟨(R u99 Z1801 99),Z6885,(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R u104 Z2897 104)⟩,⟨⟨(R Z324 u8 8),(R (R Z4807 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1178 85),Z6022,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2382,Z7070,Z2382,Z2382⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z665 u69 69),Z5082,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1380 91),Z6308,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u99 Z2623 99),Z7397,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3294⟩,⟨⟨(R Z803 u8 8),Z5417,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1538,Z6716,Z1538,Z1538⟩,⟨(R Z2777 u38 38),Z7723,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4740 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1081 85),(R Z5812 u42 42),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1972 37),Z6929,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z492 74),(R (R Z4834 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1203,Z6056,Z1203,Z1203⟩,⟨(R Z2429 u103 103),Z7115,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3188⟩,⟨⟨(R Z692 u10 10),Z5184,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u27 Z1399 27),Z6359,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2665,Z7441,Z2665,Z2665⟩,Z3312⟩,⟨⟨(R u65 Z866 65),(R Z5474 u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1554 27),Z6745,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2805 u102 102),Z7852,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4767 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1114,Z5863,Z1114,Z1114⟩,⟨Z2170,Z6957,Z2170,Z2170⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1232,Z6126,Z1232,Z1232⟩,⟨Z2471,Z7172,Z2471,Z2471⟩,Z3237⟩,⟨⟨Z733,(R Z5364 u42 42),Z733,Z733⟩,⟨Z1476,Z6486,Z1476,Z1476⟩,⟨Z2688,Z7509,Z2688,Z2688⟩,Z3373⟩,⟨⟨Z931,(R Z5546 u36 36),Z931,Z931⟩,⟨Z1606,Z6789,Z1606,Z1606⟩,Z2836,Z3747⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4787 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1136,Z5975,Z1136,Z1136⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7030,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u74 Z602 74),(R (R Z4891 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6251,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2568,Z7339,Z2568,Z2568⟩,Z3271⟩,⟨⟨Z770,Z5397,Z770,Z770⟩,⟨Z1513,Z6531,Z1513,Z1513⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7565,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3463⟩,⟨⟨Z1002,Z5734,Z1002,Z1002⟩,⟨Z1647,Z6828,Z1647,Z1647⟩,Z2868,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,(R Z5784 u36 36),Z1036,Z1036⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6890,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,(R u104 Z2901 104)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4812 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1183,Z6027,Z1183,Z1183⟩,⟨Z2406,Z7079,Z2406,Z2406⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z670 u69 69),(R Z5093 u42 42),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1384 91),Z6336,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u99 Z2639 99),Z7407,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3299⟩,⟨⟨Z810,Z5436,Z810,Z810⟩,⟨Z1542,Z6726,Z1542,Z1542⟩,⟨Z2781,Z7727,Z2781,Z2781⟩,Z3589⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4748 u8 8) u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5848,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z6934,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z501 74),(R (R Z4847 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1210,Z6084,Z1210,Z1210⟩,⟨(R u46 (R u44 Z2436 44) 46),Z7124,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3199⟩,⟨⟨(R u74 Z702 74),Z5190,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1422 91),Z6386,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2672 u36 36),Z7480,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3316⟩,⟨⟨Z884,Z5489,Z884,Z884⟩,⟨(R u27 Z1570 27),Z6765,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2810,Z3663⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4771 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1124 85),Z5954,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2219 u108 108),Z6978,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4868 u8 8) u42 42) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,Z6158,Z1242,Z1242⟩,⟨(R u121 Z2516 121),Z7303,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3258⟩,⟨⟨Z751,Z5370,Z751,Z751⟩,⟨(R u85 Z1487 85),Z6514,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2692,Z7518,Z2692,Z2692⟩,Z3380⟩,⟨⟨Z935,Z5591,Z935,Z935⟩,⟨Z1621,Z6794,Z1621,Z1621⟩,Z2845,Z3753⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4792 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1140,Z5985,Z1140,Z1140⟩,⟨(R u101 Z2317 101),Z7034,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3093⟩,⟨⟨(R Z616 u108 108),(R (R Z4899 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1329,Z6284,Z1329,Z1329⟩,⟨Z2580,Z7348,Z2580,Z2580⟩,Z3275⟩,⟨⟨Z774,Z5403,Z774,Z774⟩,⟨Z1519,Z6690,Z1519,Z1519⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7640,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3475⟩,⟨⟨Z1016,Z5740,Z1016,Z1016⟩,⟨Z1652,Z6837,Z1652,Z1652⟩,Z2877,Z3822⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4021 u8 8) u72 72),Z35,Z35⟩,⟨Z1040,(R Z5793 u42 42),Z1040,Z1040⟩,⟨(R u99 Z1854 99),Z6899,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2907⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4819 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1188 85),Z6038,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2412,Z7090,Z2412,Z2412⟩,(R u46 Z3166 46)⟩,⟨⟨(R u46 Z675 46),Z5145,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1389 91),Z6344,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2649,Z7423,Z2649,Z2649⟩,Z3303⟩,⟨⟨Z822,Z5443,Z822,Z822⟩,⟨Z1546,Z6730,Z1546,Z1546⟩,⟨Z2790,Z7731,Z2790,Z2790⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4753 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,Z5852,Z1106,Z1106⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6943,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z507 74),(R (R Z4853 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1219,Z6094,Z1219,Z1219⟩,⟨(R u44 Z2442 44),Z7163,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u74 Z709 74),Z5321,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1426 91),Z6394,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2677,Z7484,Z2677,Z2677⟩,Z3326⟩,⟨⟨Z901,Z5496,Z901,Z901⟩,⟨(R u91 Z1585 91),Z6775,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2827,Z3670⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4775 u8 8) u42 42) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1128 85),Z5965,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2242 44),Z6987,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z565,(R (R Z4881 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1251 u72 72),Z6166,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2537 u97 97),Z7308,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3263⟩,⟨⟨Z755,(R Z5376 u36 36),Z755,Z755⟩,⟨Z1501,Z6519,Z1501,Z1501⟩,⟨Z2696,Z7557,Z2696,Z2696⟩,Z3388⟩,⟨⟨(R u91 Z971 91),(R Z5613 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1628,Z6803,Z1628,Z1628⟩,(R Z2855 u103 103),Z3757⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4796 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1156,Z6009,Z1156,Z1156⟩,⟨(R u46 Z2332 46),Z7054,(R u46 Z2332 46),(R u46 Z2332 46)⟩,(R Z3101 u108 108)⟩,⟨⟨Z640,(R (R Z4903 u8 8) u72 72),Z640,Z640⟩,⟨(R u74 Z1347 74),Z6294,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2589,Z7352,Z2589,Z2589⟩,Z3279⟩,⟨⟨Z780,Z5407,Z780,Z780⟩,⟨Z1529,Z6698,Z1529,Z1529⟩,⟨Z2760,Z7679,Z2760,Z2760⟩,Z3508⟩,⟨⟨Z1022,Z5750,Z1022,Z1022⟩,⟨Z1656,Z6876,Z1656,Z1656⟩,Z2889,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,(R Z5772 u36 36),Z1029,Z1029⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6881,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,Z2894⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1175 85),Z6016,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7066,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,(R u57 Z3118 57)⟩,⟨⟨Z648,(R Z5026 u42 42),Z648,Z648⟩,⟨(R u27 Z1377 27),Z6305,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2594,Z7393,Z2594,Z2594⟩,Z3284⟩,⟨⟨(R Z799 u8 8),Z5414,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z6710,Z1535,Z1535⟩,⟨Z2771,Z7684,Z2771,Z2771⟩,Z3551⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4605 u42 42),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u85 Z1073 85),(R Z5803 u42 42),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6921,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z486 74),(R (R Z4827 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1199,Z6044,Z1199,Z1199⟩,⟨Z2421,Z7107,Z2421,Z2421⟩,(R u46 Z3178 46)⟩,⟨⟨(R u46 Z686 46),Z5174,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1395 27),Z6355,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2658,Z7433,Z2658,Z2658⟩,Z3309⟩,⟨⟨(R Z829 u72 72),(R Z5468 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1551,Z6737,Z1551,Z1551⟩,⟨(R Z2802 u102 102),Z7849,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4764 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,Z5860,Z1111,Z1111⟩,⟨(R u121 Z2106 121),Z6954,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z518 27),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1227 u8 8),Z6114,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2454 44),Z7168,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3219⟩,⟨⟨Z726,Z5357,Z726,Z726⟩,⟨Z1447,Z6478,Z1447,Z1447⟩,⟨Z2685,Z7501,Z2685,Z2685⟩,Z3355⟩,⟨⟨Z927,Z5516,Z927,Z927⟩,⟨(R u91 Z1596 91),Z6781,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2832,Z3743⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4784 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1133,Z5972,Z1133,Z1133⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7027,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z592 74),(R (R Z4887 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6246,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2554,Z7318,Z2554,Z2554⟩,Z3268⟩,⟨⟨Z765,(R Z5384 u42 42),Z765,Z765⟩,⟨Z1509,Z6528,Z1509,Z1509⟩,⟨(R u101 Z2729 101),Z7562,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3447⟩,⟨⟨Z985,Z5691,Z985,Z985⟩,⟨Z1644,Z6825,Z1644,Z1644⟩,Z2863,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1033,(R Z5778 u36 36),Z1033,Z1033⟩,⟨(R u99 Z1811 99),Z6886,(R u99 Z1811 99),(R u99 Z1811 99)⟩,Z2898⟩,⟨⟨Z326,(R (R Z4809 u8 8) u72 72),Z326,Z326⟩,⟨Z1180,Z6024,Z1180,Z1180⟩,⟨Z2399,Z7071,Z2399,Z2399⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z666 u69 69),Z5083,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1381 91),Z6333,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u99 Z2626 99),Z7399,(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3295⟩,⟨⟨Z806,(R Z5421 u36 36),Z806,Z806⟩,⟨Z1539,Z6717,Z1539,Z1539⟩,⟨(R Z2778 u38 38),Z7724,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4742 u8 8) u42 42) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1083 85),Z5839,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1973 37),Z6930,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u74 Z496 74),(R (R Z4836 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1205,Z6058,Z1205,Z1205⟩,⟨(R Z2432 u103 103),Z7116,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3193⟩,⟨⟨(R u74 Z698 74),Z5187,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1400 27),Z6360,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2668 u36 36),Z7442,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3313⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5478 u42 42),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1560 27),Z6746,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2806,Z3639⟩⟩,⟨⟨⟨Z141,(R (R Z4768 u8 8) u72 72),Z141,Z141⟩,⟨Z1115,Z5869,Z1115,Z1115⟩,⟨(R u99 Z2207 99),Z6958,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1234,Z6128,Z1234,Z1234⟩,⟨(R u104 Z2481 104),Z7293,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3245⟩,⟨⟨Z739,Z5366,Z739,Z739⟩,⟨(R u85 Z1481 85),Z6488,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2689,Z7510,Z2689,Z2689⟩,Z3375⟩,⟨⟨Z932,(R Z5547 u36 36),Z932,Z932⟩,⟨Z1614,Z6790,Z1614,Z1614⟩,Z2839,Z3749⟩⟩,⟨⟨⟨Z247,(R (R Z4788 u8 8) u72 72),Z247,Z247⟩,⟨Z1137,Z5976,Z1137,Z1137⟩,⟨(R u37 Z2291 37),Z7031,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 Z603 74),(R (R Z4893 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6281,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2571,Z7340,Z2571,Z2571⟩,Z3272⟩,⟨⟨Z771,Z5400,Z771,Z771⟩,⟨Z1515,Z6532,Z1515,Z1515⟩,⟨(R u101 Z2738 101),Z7566,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3469⟩,⟨⟨Z1005,Z5735,Z1005,Z1005⟩,⟨Z1648,Z6834,Z1648,Z1648⟩,Z2870,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,(R Z5785 u36 36),Z1037,Z1037⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6896,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,(R u104 Z2902 104)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4815 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1184,Z6028,Z1184,Z1184⟩,⟨Z2407,Z7080,Z2407,Z2407⟩,(R u121 Z3149 121)⟩,⟨⟨Z671,Z5127,Z671,Z671⟩,⟨(R u91 Z1385 91),Z6338,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2642,Z7408,Z2642,Z2642⟩,Z3300⟩,⟨⟨Z813,Z5440,Z813,Z813⟩,⟨Z1543,Z6727,Z1543,Z1543⟩,⟨Z2783,Z7728,Z2783,Z2783⟩,Z3591⟩⟩,⟨⟨⟨Z88,(R (R Z4749 u8 8) u72 72),Z88,Z88⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5849,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z6935,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z502 74),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1212,Z6086,Z1212,Z1212⟩,⟨(R u46 Z2438 46),Z7125,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3202⟩,⟨⟨(R u74 Z703 74),Z5191,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1423 91),Z6388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2673 u36 36),Z7481,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3317⟩,⟨⟨Z890,Z5490,Z890,Z890⟩,⟨(R u27 Z1572 27),Z6767,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2817,Z3665⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4772 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1125 85),Z5956,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u44 Z2229 44),Z6979,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4869 u8 8) u42 42) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1248 u72 72),Z6160,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2519 121),Z7304,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3259⟩,⟨⟨Z752,Z5371,Z752,Z752⟩,⟨(R u85 Z1493 85),Z6516,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2693,Z7519,Z2693,Z2693⟩,Z3382⟩,⟨⟨(R u27 Z941 27),Z5596,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1622,Z6795,Z1622,Z1622⟩,Z2847,Z3754⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4793 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1141,Z5986,Z1141,Z1141⟩,⟨(R u101 Z2320 101),Z7035,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3096⟩,⟨⟨Z618,(R (R Z4900 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1330 u10 10),Z6286,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2582,Z7349,Z2582,Z2582⟩,Z3276⟩,⟨⟨Z775,Z5404,Z775,Z775⟩,⟨Z1524,Z6692,Z1524,Z1524⟩,⟨Z2753,Z7641,Z2753,Z2753⟩,Z3491⟩,⟨⟨Z1018,Z5747,Z1018,Z1018⟩,⟨Z1653,Z6838,Z1653,Z1653⟩,Z2886,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4033 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1041,(R Z5796 u42 42),Z1041,Z1041⟩,⟨(R u104 Z1863 104),Z6900,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4822 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1189 85),Z6040,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2414,Z7091,Z2414,Z2414⟩,(R u46 Z3172 46)⟩,⟨⟨Z679,Z5146,Z679,Z679⟩,⟨(R u91 Z1390 91),Z6346,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2651,Z7429,Z2651,Z2651⟩,Z3304⟩,⟨⟨(R Z824 u72 72),Z5452,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1547,Z6732,Z1547,Z1547⟩,⟨Z2792,Z7732,Z2792,Z2792⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4757 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z5853,Z1107,Z1107⟩,⟨(R u121 Z2093 121),Z6944,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z508 74),(R (R Z4855 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1222 u8 8),Z6098,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2445,Z7164,Z2445,Z2445⟩,(R Z3208 u110 110)⟩,⟨⟨Z711,Z5323,Z711,Z711⟩,⟨(R u91 Z1427 91),Z6398,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2678,Z7485,Z2678,Z2678⟩,Z3327⟩,⟨⟨Z906,Z5497,Z906,Z906⟩,⟨(R u91 Z1586 91),Z6776,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2828,Z3726⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4777 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1129 85),Z5966,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 (R (R Z2244 u36 36) u42 42) 44),Z6988,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u44 (R (R Z2244 u36 36) u42 42) 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u44 Z574 44),(R (R Z4883 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1252 u72 72),Z6234,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2541,Z7309,Z2541,Z2541⟩,Z3264⟩,⟨⟨Z758,(R Z5377 u36 36),Z758,Z758⟩,⟨Z1502,Z6520,Z1502,Z1502⟩,⟨Z2698,Z7558,Z2698,Z2698⟩,Z3390⟩,⟨⟨(R u91 Z973 91),Z5636,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1629,Z6804,Z1629,Z1629⟩,(R Z2856 u103 103),Z3789⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4797 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1158,Z6010,Z1158,Z1158⟩,⟨(R u46 Z2339 46),Z7056,(R u46 Z2339 46),(R u46 Z2339 46)⟩,(R Z3102 u108 108)⟩,⟨⟨Z642,Z4908,Z642,Z642⟩,⟨Z1348,Z6295,Z1348,Z1348⟩,⟨(R Z2590 u98 98),Z7389,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3280⟩,⟨⟨Z783,Z5408,Z783,Z783⟩,⟨Z1530,Z6699,Z1530,Z1530⟩,⟨Z2762,Z7680,Z2762,Z2762⟩,Z3536⟩,⟨⟨Z1025,Z5751,Z1025,Z1025⟩,⟨Z1657,Z6877,Z1657,Z1657⟩,Z2890,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31247 ok31247)
