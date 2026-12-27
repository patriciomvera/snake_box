import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s20193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486466136592473571368) (lf 57349) (lf 57349)) (node (lf 11812577444) (lf 1152999578522468364) (lf 11812577444) (lf 11812577444)) (lf 6376104027) (lf 9482770506747171700928)) (node (node (lf 1216014783430770703) (lf 8265105231896812109908) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564857) (lf 103363622961166) (lf 1564857) (lf 1564857)) (lf 1876069) (lf 3440961)) (node (node (lf 12617752730) (lf 98415820898318) (lf 12617752730) (lf 12617752730)) (node (lf 106115557138605) (lf 103365904662576) (lf 106115557138605) (lf 106115557138605)) (lf 70926084202577) (lf 3506559)) (node (node (lf 99517413499013) (lf 720650709317550088) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 999887085454999584) (lf 127008023060679) (lf 127008023060679)) (lf 8389615707) (lf 136355548954736))) (node (node (node (lf 1335443) (lf 963880282963492908) (lf 1335443) (lf 1335443)) (node (lf 131404458762415) (lf 84667764260876) (lf 131404458762415) (lf 131404458762415)) (lf 12839366271999406669852) (lf 3260685)) (node (node (lf 10268893319) (lf 9150666050922397696102) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 720654012952870926) (lf 8120639541) (lf 8120639541)) (lf 1108016365720846502) (lf 3244369)) (node (node (lf 122606352326799) (lf 16577708126) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341883) (lf 122059079008326) (lf 8523341883) (lf 8523341883)) (lf 111830139851395718072385586) (lf 92369177608216)) (node (node (lf 2751782921) (lf 639585921125171208) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 846773494217146416) (lf 7449747535) (lf 7449747535)) (lf 140754468946164) (lf 8265096191712208519192))) (node (node (node (lf 9597689991) (lf 9150666019036560490540) (lf 9597689991) (lf 9597689991)) (node (lf 132503030849709) (lf 891802890870751244) (lf 132503030849709) (lf 132503030849709)) (lf 139653010940118) (lf 3359007)) (node (node (lf 87971199107208) (lf 974860) (lf 87971199107208) (lf 87971199107208)) (node (lf 94905178124558541550665754) (lf 78071500242958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1621361844068057128) (lf 3514795)) (node (node (lf 53330676293657) (lf 135800424103968) (lf 53330676293657) (lf 53330676293657)) (node (lf 96716463925156082222497824) (lf 720660608948895770) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 9224480056518695862450) (lf 95669054717996)) (node (node (lf 828759099802173576) (lf 693629116653715464) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430150867) (lf 108858899562566) (lf 14430150867) (lf 14430150867)) (lf 9445881521099733975230) (lf 7822194192156302082076))) (node (node (node (lf 110511187370117) (lf 8855473088855513284672) (lf 110511187370117) (lf 110511187370117)) (node (lf 1532083) (lf 1071965570347876364) (lf 1532083) (lf 1532083)) (lf 70925010313297) (lf 3309873)) (node (node (lf 102265185853586) (lf 135802974158860) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570860061) (lf 90170691190816) (lf 68723570860061) (lf 68723570860061)) (lf 110621361578709332299202606) (lf 3309935)) (node (node (lf 811043) (lf 1112511167039520838) (lf 811043) (lf 811043)) (node (lf 141300197630113) (lf 792721500716531744) (lf 141300197630113) (lf 141300197630113)) (lf 991351) (lf 123157382692916)) (node (node (lf 4094009381) (lf 74774039101448) (lf 4094009381) (lf 4094009381)) (node (lf 1108007568553951382) (lf 140746079174736) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926621089889) (lf 9150593952646429409308)))) (node (node (node (node (lf 155655) (lf 9150611973642008690728) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 11811553292) (lf 1433647) (lf 1433647)) (lf 6376087635) (lf 9482761497348356702400)) (node (node (lf 95668115988614) (lf 9150593983432754987092) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564851) (lf 122055320911886) (lf 1564851) (lf 1564851)) (lf 15369789605) (lf 3227975)) (node (node (lf 34636831121423) (lf 78073312411662) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905971885) (lf 122057602613296) (lf 139100905971885) (lf 139100905971885)) (lf 7584194609) (lf 12885450816)) (node (node (lf 8412526037914533249156) (lf 74772159496200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789254) (lf 792723699739787300) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16980598971) (lf 139654620758136))) (node (node (node (lf 2483101701) (lf 1117002670294368300) (lf 2483101701) (lf 2483101701)) (node (lf 855780697969049742) (lf 738678302235164684) (lf 855780697969049742) (lf 855780697969049742)) (lf 1826911) (lf 3211535)) (node (node (lf 10671546503) (lf 806222407751811080) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 738668411462385678) (lf 3825541145) (lf 3825541145)) (lf 8121016421) (lf 3375445)) (node (node (lf 122606218076303) (lf 15973376110) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 14898937936) (lf 12953575583) (lf 12953575583)) (lf 2007251) (lf 94568469331996)) (node (node (lf 3288670217) (lf 90169080578056) (lf 3288670217) (lf 3288670217)) (node (lf 5302181903) (lf 891809490490933296) (lf 5302181903) (lf 5302181903)) (lf 140754468896956) (lf 9150593950447406153752))) (node (node (node (lf 10134610055) (lf 1035937877135769646) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 90167201529868) (lf 132504104607917) (lf 132504104607917)) (lf 1843297) (lf 3277089)) (node (node (lf 101165808427144) (lf 98417028366348) (lf 101165808427144) (lf 101165808427144)) (node (lf 855787295844221082) (lf 78072574083086) (lf 855787295844221082) (lf 855787295844221082)) (lf 893035) (lf 3228009)) (node (node (lf 10625756967207516209176) (lf 1112497970618089508) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 7305757414586021543962) (lf 106115691323553) (lf 106115691323553)) (lf 8389566517) (lf 123156845821996)) (node (node (lf 7181033517) (lf 738665111853760520) (lf 7181033517) (lf 7181033517)) (node (lf 1744981) (lf 1071965570348056646) (lf 1744981) (lf 1744981)) (lf 70927023841345) (lf 9297933718055750565916))) (node (node (node (lf 900812293645844612) (lf 1080981571735781462) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337380) (lf 130849266335756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510223393) (lf 3359031)) (node (node (lf 51129505521691) (lf 135804584968204) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221912093) (lf 10738073632) (lf 35738221912093) (lf 35738221912093)) (lf 140203773452463) (lf 3506547)) (node (node (lf 1351717) (lf 16576774224) (lf 1351717) (lf 1351717)) (node (lf 9445602263833815416992) (lf 891800692518862880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2040055) (lf 15034024032)) (node (node (lf 7315365933) (lf 9529573388) (lf 7315365933) (lf 7315365933)) (node (lf 6510272597) (lf 1153043558988234844) (lf 6510272597) (lf 6510272597)) (lf 116061638510497148659695712) (lf 9298185919634883772444)))) (node (node (node (node (lf 548883) (lf 6862999537914772619308) (lf 548883) (lf 548883)) (node (lf 61026184060943) (lf 753676) (lf 61026184060943) (lf 61026184060943)) (lf 53332555816989) (lf 3383707)) (node (node (lf 14161240211) (lf 8855464099248444571744) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 6493947546356924235790) (lf 1564823) (lf 1564823)) (lf 7449927779) (lf 3162443)) (node (node (lf 52228882882575) (lf 12013928496) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401697948) (lf 108864268189756) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8657969233) (lf 1116991671687995444)) (node (node (lf 11745435815) (lf 1071931485486940168) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 891802891542118436) (lf 745551) (lf 745551)) (lf 68727732019293) (lf 8264916047727113371672))) (node (node (node (lf 1351813) (lf 9150539918246993887276) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715618958) (lf 87966299193356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 105785658228184424664186958) (lf 3391763)) (node (node (lf 1253401) (lf 806234502379896840) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 7305757407988951777294) (lf 12953526425) (lf 12953526425)) (lf 8121016361) (lf 3178845)) (node (node (lf 1318945) (lf 846775146571595802) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 884828) (lf 17114325179) (lf 17114325179)) (lf 2023635) (lf 105563585773596)) (node (node (lf 97318121824393) (lf 9127460872) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192783) (lf 999895880608481328) (lf 62128917192783) (lf 62128917192783)) (lf 115457138711704186634616894) (lf 8412471988117571960860))) (node (node (node (lf 13356032135) (lf 1035937877538422836) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564880040) (lf 999895880608120844) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 53332690051105) (lf 3326245)) (node (node (lf 10404224882845128286226) (lf 96765009592332) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1548349) (lf 87971265249306) (lf 1548349) (lf 1548349)) (lf 13429734148749317144620) (lf 3244397)) (node (node (lf 123705863938201) (lf 98417297424420) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171361) (lf 891797395863027738) (lf 106115557171361) (lf 106115557171361)) (lf 16712114357) (lf 98967723868206)) (node (node (lf 1342130966965370924) (lf 846751502910849032) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16376307922) (lf 9445732873716808532038) (lf 16376307922) (lf 16376307922)) (lf 70927023743073) (lf 8265006121918684200988))) (node (node (node (lf 147336437276676) (lf 1135030264822464608) (lf 147336437276676) (lf 147336437276676)) (node (lf 134702591025317) (lf 130849266434060) (lf 134702591025317) (lf 134702591025317)) (lf 17181712606) (lf 3359035)) (node (node (lf 33537319477261) (lf 12013649934) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570745373) (lf 130852622024736) (lf 68723570745373) (lf 68723570745373)) (lf 1144046262788341934) (lf 3187075)) (node (node (lf 125905424130211) (lf 122057803939932) (lf 125905424130211) (lf 125905424130211)) (node (lf 1876169) (lf 999887084515360800) (lf 1876169) (lf 1876169)) (lf 2039929) (lf 131955757547606)) (node (node (lf 33538393350157) (lf 792711602964119564) (lf 33538393350157) (lf 33538393350157)) (lf 6510272537) (lf 141304358969585) (lf 9372062967922403770396)))) (node (node (node (node (lf 1204357) (lf 8855301941074556616748) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 17180917772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 53332555767837) (lf 3326217)) (node (node (lf 1677910023) (lf 9298276029010826690656) (lf 1677910023) (lf 1677910023)) (node (lf 2023575) (lf 6936696425724523053070) (lf 2023575) (lf 2023575)) (lf 131407143526599) (lf 3293515)) (node (node (lf 105014166282395) (lf 655411) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 12617351228) (lf 4362592287) (lf 4362592287)) (lf 141303419363505) (lf 131954818023491)) (node (node (lf 15503581351) (lf 6051171642093026263048) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 90166128148516) (lf 876635) (lf 876635)) (lf 68726792364093) (lf 1008916277895102488))) (node (node (node (lf 2617319431) (lf 9150593961442522431532) (lf 2617319431) (lf 2617319431)) (node (lf 11216124826914795126824) (lf 1071944679626637324) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 140202833862871) (lf 3277083)) (node (node (lf 10330428900450345598984) (lf 98415418376200) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622809) (lf 8191246159524894654478) (lf 16711622809) (lf 16711622809)) (lf 8121098281) (lf 3342685)) (node (node (lf 53328528793625) (lf 98416626335770) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 130856782774366) (lf 1581121) (lf 1581121)) (lf 2056371) (lf 94569274638376)) (node (node (lf 101716705222793) (lf 130851011411976) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513271053890756686) (lf 8191246184813662093372) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 141304358756543) (lf 6641602571436743295004))) (node (node (node (lf 1188972293469052934) (lf 1035937878343729216) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 483379) (lf 108857020432396) (lf 483379) (lf 483379)) (lf 53332689952801) (lf 3326251)) (node (node (lf 837756402579759250) (lf 103362079457292) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311931) (lf 10335420442) (lf 68723839311931) (lf 68723839311931)) (lf 1957999) (lf 3162479)) (node (node (lf 1008911880453079192) (lf 96765009854512) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728417) (lf 1071941381092147226) (lf 141300197728417) (lf 141300197728417)) (lf 16443547861) (lf 131953073193006)) (node (node (lf 3288703013) (lf 8781541966586139164680) (lf 3288703013) (lf 3288703013)) (node (lf 52232641372183) (lf 130849266434128) (lf 52232641372183) (lf 52232641372183)) (lf 70926889590849) (lf 1117002669220626460))) (node (node (node (lf 1171471) (lf 1080990367828803686) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319140) (lf 84671925010446) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 106993846205060452603936802) (lf 3309885)) (node (node (lf 10478164998020239958042) (lf 806241099852414990) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557187741) (lf 11006607396) (lf 106115557187741) (lf 106115557187741)) (lf 62129856946257) (lf 3359103)) (node (node (lf 95119098552453) (lf 140749501890668) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 999887084515459104) (lf 1630279) (lf 1630279)) (lf 1153058410315284664) (lf 139653010145376)) (node (node (lf 59927477723173) (lf 78071499702284) (lf 59927477723173) (lf 59927477723173)) (lf 8120868889) (lf 141304224686273) (lf 1026930677478359080))))) (node (node (node (node (node (lf 155653) (lf 8855401018067335692328) (lf 155653) (lf 155653)) (node (lf 12617908397) (lf 10334978060) (lf 12617908397) (lf 12617908397)) (lf 6241869907) (lf 9482770506747171569856)) (node (node (lf 10604372102) (lf 8855401042256591503444) (lf 10604372102) (lf 10604372102)) (node (lf 1515687) (lf 108861181181966) (lf 1515687) (lf 1515687)) (lf 7315693667) (lf 3547567)) (node (node (lf 12617777309) (lf 135799216242702) (lf 12617777309) (lf 12617777309)) (node (lf 106115557073053) (lf 108863462883376) (lf 106115557073053) (lf 106115557073053)) (lf 62129856716849) (lf 3277185)) (node (node (lf 6641602578041397330052) (lf 738665108095467528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 8781650066171335786528) (lf 127008023044231) (lf 127008023044231)) (lf 8389615675) (lf 138554572243056))) (node (node (node (lf 89070240841860) (lf 1008916279237279788) (lf 89070240841860) (lf 89070240841860)) (node (lf 131403519221903) (lf 84668569567244) (lf 131403519221903) (lf 131403519221903)) (lf 12839492374438441861148) (lf 3293453)) (node (node (lf 14429659287) (lf 74770213339144) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 6936714440123032567822) (lf 4362543145) (lf 4362543145)) (lf 1108012517094375590) (lf 3260753)) (node (node (lf 122608365609119) (lf 1466476) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228243487) (lf 13288439878) (lf 4228243487) (lf 4228243487)) (lf 2023669) (lf 94568200896536)) (node (node (lf 26940786647049) (lf 9445372551661757775880) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465167) (lf 891809488611885104) (lf 5436465167) (lf 5436465167)) (lf 1153060609606975676) (lf 9150539907251877609496))) (node (node (node (lf 10134560903) (lf 9298276000423524368428) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 90165322481676) (lf 106114751783081) (lf 106114751783081)) (lf 123160269340830) (lf 3440927)) (node (node (lf 101165808427158) (lf 2023436) (lf 101165808427158) (lf 101165808427158)) (node (lf 105016045559963) (lf 78072573984782) (lf 105016045559963) (lf 105016045559963)) (lf 7449976939) (lf 3195235)) (node (node (lf 10625612834976808796184) (lf 98417028988960) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228421268288241712) (lf 738675008532152346) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8121131093) (lf 102266124582956)) (node (node (lf 828759099802157192) (lf 720650713344245768) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14295916691) (lf 1071965570347958342) (lf 14295916691) (lf 14295916691)) (lf 2105473) (lf 7895981168451274506268))) (node (node (node (lf 110512261243017) (lf 9298276011418640646208) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466531) (lf 6174670860) (lf 1466531) (lf 1466531)) (lf 53332555735073) (lf 3375413)) (node (node (lf 1286173) (lf 12013142028) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 96767761055776) (lf 35738221977645) (lf 35738221977645)) (lf 140203907735783) (lf 3359091)) (node (node (lf 11208532131) (lf 12013240400) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 792721501521838112) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1040503) (lf 131953475846196)) (node (node (lf 3020201997) (lf 999873890375925768) (lf 3020201997) (lf 3020201997)) (node (lf 1108003719927611542) (lf 1153052355081388112) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70926621089857) (lf 8486529180390187106332)))) (node (node (node (node (lf 286727) (lf 8855473075661373751336) (lf 286727) (lf 286727)) (node (lf 4228259887) (lf 12616957964) (lf 4228259887) (lf 4228259887)) (lf 8255168603) (lf 3162371)) (node (node (lf 1204243) (lf 9298185950421209350228) (lf 1204243) (lf 1204243)) (node (lf 1466535) (lf 9530343438) (lf 1466535) (lf 1466535)) (lf 16443547813) (lf 3260743)) (node (node (lf 52229017165839) (lf 1153019920428040206) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905906333) (lf 11812044848) (lf 139100905906333) (lf 139100905906333)) (lf 70926084186193) (lf 15033172035)) (node (node (lf 8412526040113556504708) (lf 74772964802568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200121478) (lf 792723701618835492) (lf 126458200121478) (lf 126458200121478)) (lf 17114816699) (lf 6346382606463792283672))) (node (node (node (lf 2483134469) (lf 7896161321232462676012) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731410598) (lf 792721498568917004) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 69825364451415) (lf 3244303)) (node (node (lf 14429708439) (lf 12013600776) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 7305703364793423233038) (lf 12416622761) (lf 12416622761)) (lf 6913040425) (lf 3227993)) (node (node (lf 122606218043535) (lf 15972884590) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 884816) (lf 17114341567) (lf 17114341567)) (lf 2007219) (lf 95667980976156)) (node (node (lf 3825541129) (lf 96766150443016) (lf 3825541129) (lf 3825541129)) (node (lf 7449862223) (lf 96763197915184) (lf 7449862223) (lf 7449862223)) (lf 2089087) (lf 8855464059666025971736))) (node (node (node (lf 11208351879) (lf 1080973873409556526) (lf 11208351879) (lf 11208351879)) (node (lf 864788446912544936) (lf 891809487940616204) (lf 864788446912544936) (lf 864788446912544936)) (lf 6510338141) (lf 3326241)) (node (node (lf 32437673631771) (lf 98417296834572) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 1071934784022478862) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 909419) (lf 3309929)) (node (node (lf 88521357631641) (lf 90165322604580) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744817) (lf 891797393983979546) (lf 141300197744817) (lf 141300197744817)) (lf 16980582645) (lf 126455380754476)) (node (node (lf 7181131821) (lf 738665112927502344) (lf 7181131821) (lf 7181131821)) (node (lf 6241820755) (lf 1153030364848685126) (lf 6241820755) (lf 6241820755)) (lf 70927023808625) (lf 6862999529118679597084))) (node (node (node (lf 7379454317793297612932) (lf 1117010368754810966) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11363716799950966136882) (lf 140746078945292) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 8657838113) (lf 3408183)) (node (node (lf 33537051025421) (lf 12013371404) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311901) (lf 10738171936) (lf 68723839311901) (lf 68723839311901)) (lf 139654084813030) (lf 3539315)) (node (node (lf 88255274378863047984037892) (lf 130853897093200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 891800693324169248) (lf 581699) (lf 581699)) (lf 2089207) (lf 16107765872)) (node (node (lf 7315234829) (lf 693632409685573644) (lf 7315234829) (lf 7315234829)) (node (lf 8120885333) (lf 1071978764487721054) (lf 8120885333) (lf 8120885333)) (lf 116061638510497148122693696) (lf 9150620974244193681436)))) (node (node (node (node (lf 548899) (lf 7084360466799689891884) (lf 548899) (lf 548899)) (node (lf 3154436111) (lf 14898937868) (lf 3154436111) (lf 3154436111)) (lf 68725718605909) (lf 3178761)) (node (node (lf 945853788618670227) (lf 9298185957018279116896) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023615) (lf 693632413309550606) (lf 2023615) (lf 2023615)) (lf 6913024071) (lf 3195211)) (node (node (lf 86440483642843358226989070) (lf 16577331248) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9298010295745849426076) (lf 12617121852) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8657969201) (lf 1116994970222878778)) (node (node (lf 15503532199) (lf 1152996279987568648) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 891802892347424804) (lf 876623) (lf 876623)) (lf 70926889492573) (lf 8855211858086892765208))) (node (node (node (lf 1105927) (lf 8265105209906579554348) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 87967104499724) (lf 1450033) (lf 1450033)) (lf 105784551419033653416149022) (lf 3424537)) (node (node (lf 1677910025) (lf 806241099449761800) (lf 1677910025) (lf 1677910025)) (node (lf 16711688377) (lf 846754801445732366) (lf 16711688377) (lf 16711688377)) (lf 8121098341) (lf 3195229)) (node (node (lf 18144022470681) (lf 1112497969947000858) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 15972810844) (lf 12819226783) (lf 12819226783)) (lf 2023603) (lf 123155772080156)) (node (node (lf 101716705222821) (lf 9127559176) (lf 101716705222821) (lf 101716705222821)) (node (lf 1513271053890756686) (lf 96764271755312) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 141304358985967) (lf 8486258964412544385052))) (node (node (node (lf 1122313) (lf 9298276004821570879540) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863656) (lf 96764271394828) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 6510338129) (lf 3162411)) (node (node (lf 10404368998033204142098) (lf 135801497583628) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026805) (lf 96767358402586) (lf 35738222026805) (lf 35738222026805)) (lf 13429788193594314407980) (lf 3260781)) (node (node (lf 123708011454617) (lf 891811144321777712) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728441) (lf 84668570009626) (lf 141300197728441) (lf 141300197728441)) (lf 16980549861) (lf 102266258800686)) (node (node (lf 1342130966965354530) (lf 891787498379329544) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1761367) (lf 1071965570348187718) (lf 1761367) (lf 1761367)) (lf 70927023743041) (lf 8855301932278463594524))) (node (node (node (lf 147337511018500) (lf 1035953272043389028) (lf 147337511018500) (lf 147337511018500)) (node (lf 134702859460773) (lf 140746079043596) (lf 134702859460773) (lf 134702859460773)) (lf 15101313184) (lf 3506491)) (node (node (lf 51129505521677) (lf 806229005224329230) (lf 51129505521677) (lf 51129505521677)) (node (lf 95509714830349899919622172) (lf 96768029491236) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 139654017630382) (lf 3219847)) (node (node (lf 99517413499043) (lf 122053777408092) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646725) (lf 87968178634784) (lf 1646725) (lf 1646725)) (lf 1056889) (lf 131956428636256)) (node (node (lf 59927477755949) (lf 846754799297871884) (lf 59927477755949) (lf 59927477755949)) (lf 8120885273) (lf 141304358904033) (lf 8855473070163815612446)))) (node (node (node (node (lf 1335429) (lf 9150449846254446313516) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 792718200033984524) (lf 97318524477583) (lf 97318524477583)) (lf 68725987057693) (lf 3178765)) (node (node (lf 5838725143) (lf 8855473108646722584676) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 7305631307199385174030) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 131407143526567) (lf 3342667)) (node (node (lf 122606352326811) (lf 1466448) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 140750105870396) (lf 8523358271) (lf 8523358271)) (lf 17181843694) (lf 1080987063388209219)) (node (node (lf 15503515783) (lf 6936615357632695353352) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 999889283538616356) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 114852675792889672658288700) (lf 1080973871933161496))) (node (node (node (lf 4764803079) (lf 8486529189186280128556) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333678124) (lf 1153009474127265804) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 123710025162911) (lf 3293467)) (node (node (lf 88520954929289) (lf 98415820259340) (lf 88520954929289) (lf 88520954929289)) (node (lf 9150449853405299277976) (lf 891790798793261070) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1621361844068073572) (lf 3162463)) (node (node (lf 53330676293663) (lf 891811143248035872) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221944865) (lf 15972810860) (lf 35738221944865) (lf 35738221944865)) (lf 1859795) (lf 13423149096)) (node (node (lf 828759099802173604) (lf 5903651732698609958920) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1513271053890756686) (lf 891816087560699964) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 140204578824415) (lf 6862963500321660567580))) (node (node (node (lf 1188972293469052932) (lf 8855446067257749012544) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 417827) (lf 108857825738764) (lf 417827) (lf 417827)) (lf 6510321745) (lf 3440943)) (node (node (lf 86871888846994) (lf 108856349188108) (lf 86871888846994) (lf 86871888846994)) (node (lf 33539064504365) (lf 10335518746) (lf 33539064504365) (lf 33539064504365)) (lf 110621361578709332567834702) (lf 3211631)) (node (node (lf 1008911880453062808) (lf 135801497845808) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 1153006175592775706) (lf 106115288670369) (lf 106115288670369)) (lf 16443547829) (lf 136351119769646)) (node (node (lf 4094042157) (lf 9445624753240890982408) (lf 4094042157) (lf 4094042157)) (node (lf 122609976631495) (lf 140746079043664) (lf 122609976631495) (lf 122609976631495)) (lf 70926889525345) (lf 8412670146501176623132))) (node (node (node (lf 1215997190170861574) (lf 1117019164847833190) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1098981675319574692) (lf 87970459942926) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15504023779) (lf 3350935)) (node (node (lf 103914654638235) (lf 891790796242968590) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100906021045) (lf 122056797306916) (lf 139100906021045) (lf 139100906021045)) (lf 62129856946225) (lf 3383707)) (node (node (lf 125905692598437) (lf 639585914816921608) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504854511682) (lf 87968178733088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 136905708437688) (lf 131956697071716)) (node (node (lf 59926403915789) (lf 999877188910170124) (lf 59926403915789) (lf 59926403915789)) (lf 8120967193) (lf 141303956250849) (lf 1035937876733116456))))) (node (node (node (node (node (lf 286725) (lf 8486529186987256873000) (lf 286725) (lf 286725)) (node (lf 12617883812) (lf 10737680396) (lf 12617883812) (lf 12617883812)) (lf 8255152219) (lf 9482770506746634698944)) (node (node (lf 11678113926) (lf 9150548947436481200212) (lf 11678113926) (lf 11678113926)) (node (lf 1515671) (lf 9530114062) (lf 1515671) (lf 1515671)) (lf 7852630117) (lf 3162439)) (node (node (lf 1302559) (lf 78072573747214) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 11811815472) (lf 139101174472877) (lf 139101174472877)) (lf 8657969261) (lf 3309953)) (node (node (lf 8412526040113757855906) (lf 792708304429219848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117661167575174) (lf 9445732852826087604256) (lf 117661167575174) (lf 117661167575174)) (lf 8523833403) (lf 139654083887216))) (node (node (node (lf 1089541) (lf 1035937877001551916) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 999883785980035084) (lf 131403384938639) (lf 131403384938639)) (lf 12839492372788973043740) (lf 3326221)) (node (node (lf 10671546515) (lf 98415417589768) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 7305649321597894688782) (lf 4362543129) (lf 4362543129)) (lf 1108016365720617126) (lf 3293521)) (node (node (lf 87421577519247) (lf 2023532) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 130855172161606) (lf 8523341855) (lf 8523341855)) (lf 2056437) (lf 13423018008)) (node (node (lf 3288670245) (lf 84671522357256) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 891809489417191472) (lf 6375989319) (lf 6375989319)) (lf 140754468946108) (lf 8265105198911463276568))) (node (node (node (lf 11208302727) (lf 9372062976718496792620) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849705) (lf 90166127788044) (lf 132503030849705) (lf 132503030849705)) (lf 139653010940062) (lf 3490079)) (node (node (lf 101165338640520) (lf 98416625664012) (lf 101165338640520) (lf 101165338640520)) (node (lf 138001394393243) (lf 1152999578523009038) (lf 138001394393243) (lf 138001394393243)) (lf 7315742819) (lf 3539303)) (node (node (lf 10625756950164884652056) (lf 806241101328810020) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241696) (lf 792718202986954778) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8121131061) (lf 105564659515436)) (node (node (lf 3154485283) (lf 8191075019440519381000) (lf 3154485283) (lf 3154485283)) (node (lf 14430134419) (lf 999907975236386886) (lf 14430134419) (lf 14430134419)) (lf 70927023841401) (lf 8855211860285916020764))) (node (node (node (lf 756688309476966532) (lf 1008923977697722454) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466515) (lf 122052099571724) (lf 1466515) (lf 1466515)) (lf 70925010313249) (lf 3391797)) (node (node (lf 18143888236557) (lf 12013240332) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977629) (lf 103364830920736) (lf 35738221977629) (lf 35738221977629)) (lf 132507192058031) (lf 3391859)) (node (node (lf 15235063971) (lf 16576643152) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 8191147090228696973344) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 974951) (lf 105565599039546)) (node (node (lf 7315234853) (lf 74774039199752) (lf 7315234853) (lf 7315234853)) (node (lf 1108007568553853078) (lf 122053039210588) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926620958785) (lf 8855464061865049227292)))) (node (node (node (node (lf 548871) (lf 9150620980841263448104) (lf 548871) (lf 548871)) (node (lf 3288719375) (lf 13288128524) (lf 3288719375) (lf 3288719375)) (lf 6376087579) (lf 3318163)) (node (node (lf 10109185075051814371347) (lf 9150593984532266614870) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1466519) (lf 130851414065166) (lf 1466519) (lf 1466519)) (lf 134155788370084) (lf 3293511)) (node (node (lf 17044242358287) (lf 12013797408) (lf 17044242358287) (lf 17044242358287)) (node (lf 7084401006900703232156) (lf 130853695766576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70926084186161) (lf 16107044931)) (node (node (lf 8412526040113757855876) (lf 999873890375270408) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512009) (lf 846766896073637924) (lf 13490512009) (lf 13490512009)) (lf 139654890217658) (lf 7822194189957278826520))) (node (node (node (lf 11074084997) (lf 8265096202707324796972) (lf 11074084997) (lf 11074084997)) (node (lf 1071953480082833550) (lf 846764694902669324) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 52232909938719) (lf 3293455)) (node (node (lf 14429642887) (lf 806229004821676040) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 792711605917188110) (lf 12416622745) (lf 12416622745)) (lf 8121098343) (lf 3277145)) (node (node (lf 122608365592719) (lf 16577839214) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 15972810832) (lf 12819325103) (lf 12819325103)) (lf 2056439) (lf 98966515908636)) (node (node (lf 97318121824421) (lf 103363220307976) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989263) (lf 999895880608383024) (lf 6375989263) (lf 6375989263)) (lf 70927023726687) (lf 8855473066865280729112))) (node (node (node (lf 13355835527) (lf 7084387492795500675124) (lf 13355835527) (lf 13355835527)) (node (lf 8855301943827497320616) (lf 96762392346636) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 53332690051153) (lf 3227941)) (node (node (lf 50029859676187) (lf 96760446189580) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150620029082) (lf 1152999578523107342) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1007723) (lf 3178861)) (node (node (lf 106113677910169) (lf 98417297195044) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 891797394789285914) (lf 141300197744801) (lf 141300197744801)) (lf 16712114405) (lf 131952938975276)) (node (node (lf 1342104577880981538) (lf 792708306576998408) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7852499029) (lf 999907976175927366) (lf 7852499029) (lf 7852499029)) (lf 70927023808609) (lf 7084360458003596869660))) (node (node (node (lf 900812294652502150) (lf 1080987069293920352) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11363716797751741530148) (lf 122052099670028) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 70925010214945) (lf 3424567)) (node (node (lf 51129237069837) (lf 16576774156) (lf 51129237069837) (lf 51129237069837)) (node (lf 33538661785629) (lf 122056528871456) (lf 33538661785629) (lf 33538661785629)) (lf 131957436235950) (lf 3252619)) (node (node (lf 95119098552483) (lf 140749501890640) (lf 95119098552483) (lf 95119098552483)) (node (lf 680003) (lf 891800694397911072) (lf 680003) (lf 680003)) (lf 2023655) (lf 16644636792)) (node (node (lf 26941055082509) (lf 720654007852449804) (lf 26941055082509) (lf 26941055082509)) (lf 5839167513) (lf 116061638501487749844697152) (lf 9150666010240467468316)))) (node (node (node (node (lf 9518817198302440767492) (lf 9297969755648862617644) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4228243471) (lf 884748) (lf 4228243471) (lf 4228243471)) (lf 68725718605853) (lf 3211529)) (node (node (lf 1237015) (lf 9150666047623862812768) (lf 1237015) (lf 1237015)) (node (lf 1368215) (lf 693632414114856974) (lf 1368215) (lf 1368215)) (lf 7449927751) (lf 3244363)) (node (node (lf 86441664369572614550798358) (lf 13289021510) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 12617220156) (lf 4362592315) (lf 4362592315)) (lf 7583965233) (lf 1080969471201927232)) (node (node (lf 11745419427) (lf 78074452492296) (lf 11745419427) (lf 11745419427)) (node (lf 745539) (lf 8191246171619522560036) (lf 745539) (lf 745539)) (lf 70926889492541) (lf 9150359763266782461976))) (node (node (node (lf 1006706695) (lf 8855401020266358947884) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622121) (lf 999887084514967564) (lf 35737416622121) (lf 35737416622121)) (lf 105785658228184424664121374) (lf 3162395)) (node (node (lf 2214797321) (lf 891811141637423112) (lf 2214797321) (lf 2214797321)) (node (lf 12416524441) (lf 891790796914212878) (lf 12416524441) (lf 12416524441)) (lf 7584129065) (lf 3277149)) (node (node (lf 35736342749213) (lf 135800021450778) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325167) (lf 17180917852) (lf 17114325167) (lf 17114325167)) (lf 2056419) (lf 138548935098396)) (node (node (lf 97318121808009) (lf 122054918258696) (lf 97318121808009) (lf 97318121808009)) (node (lf 184724396580942) (lf 999895881548021808) (lf 184724396580942) (lf 184724396580942)) (lf 141304358887647) (lf 8855193845887406506012))) (node (node (node (lf 1188963496369373188) (lf 1035937877941076026) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466419) (lf 891816085010481164) (lf 1466419) (lf 1466419)) (lf 6510338081) (lf 3195179)) (node (node (lf 10404369013426501156891) (lf 103358119960588) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026797) (lf 103364428267546) (lf 35738222026797) (lf 35738222026797)) (lf 13429788191944845590572) (lf 3309933)) (node (node (lf 864779649745649816) (lf 96762392371248) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557105825) (lf 999883785980477466) (lf 106115557105825) (lf 106115557105825)) (lf 16980549845) (lf 105564793733166)) (node (node (lf 1342130966965370914) (lf 8191246156226359771144) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5839151175) (lf 122052099670096) (lf 5839151175) (lf 5839151175)) (lf 70926889590897) (lf 9150449837458353291292))) (node (node (node (lf 147337511141389) (lf 1080989268317175908) (lf 147337511141389) (lf 147337511141389)) (node (lf 846777897163571364) (lf 122053039210508) (lf 846777897163571364) (lf 846777897163571364)) (lf 17181712544) (lf 3522875)) (node (node (lf 51131384602653) (lf 806232303759261710) (lf 51131384602653) (lf 51131384602653)) (node (lf 95509714830349899516968988) (lf 108862657576996) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1974385) (lf 3391869)) (node (node (lf 125905692565667) (lf 135804584968284) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576581) (lf 1071944679627030560) (lf 15369576581) (lf 15369576581)) (lf 141303956283577) (lf 136354475212896)) (node (node (lf 59926672416781) (lf 891790796242665484) (lf 59926672416781) (lf 59926672416781)) (lf 8120967253) (lf 141304358904001) (lf 8412490009113151242280)))) (node (node (node (node (lf 1204359) (lf 9298023798844391161900) (lf 1204359) (lf 1204359)) (node (lf 131403519221927) (lf 846761396367736844) (lf 131403519221927) (lf 131403519221927)) (lf 68725718556701) (lf 3195149)) (node (node (lf 10268893331) (lf 9150621013826612281444) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 720654011879129102) (lf 4362543157) (lf 4362543157)) (lf 131407143297191) (lf 3178833)) (node (node (lf 88521357582479) (lf 974928) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341807) (lf 13288210502) (lf 4228341807) (lf 4228341807)) (lf 16175186096) (lf 1135043453861691459)) (node (node (lf 8486285992611741450374) (lf 639585920051429384) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 90167201890340) (lf 5436465223) (lf 5436465223)) (lf 141304224768189) (lf 1117002668952191000))) (node (node (node (lf 1543626759) (lf 9150611975841031946284) (lf 1543626759) (lf 1543626759)) (node (lf 11216124835161333661736) (lf 792723697592205324) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 140202833862815) (lf 3326235)) (node (node (lf 101715631349897) (lf 135799215603724) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 8781541969884674048014) (lf 1531963) (lf 1531963)) (lf 1621357445350457384) (lf 3277151)) (node (node (lf 53328528777241) (lf 1112497970349654048) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862567473) (lf 17180917868) (lf 70922862567473) (lf 70922862567473)) (lf 1859763) (lf 123156577386536)) (node (node (lf 792726454291169416) (lf 693629115579973640) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 184725470445649) (lf 108857825820742) (lf 184725470445649) (lf 184725470445649)) (lf 140203773386943) (lf 7084324429206577840156))) (node (node (node (lf 92919001325703) (lf 9150593972437638709312) (lf 92919001325703) (lf 92919001325703)) (node (lf 417811) (lf 999907975236206604) (lf 417811) (lf 417811)) (lf 8657838173) (lf 3178801)) (node (node (lf 102265185861787) (lf 108863664209932) (lf 102265185861787) (lf 102265185861787)) (node (lf 33539064504349) (lf 10335649818) (lf 33539064504349) (lf 33539064504349)) (lf 110620845065368920025317422) (lf 3244399)) (node (node (lf 1335331) (lf 108863664291910) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 738678305187987488) (lf 141300197695665) (lf 141300197695665)) (lf 16443416757) (lf 138550143057966)) (node (node (lf 3288702989) (lf 74772965359624) (lf 3288702989) (lf 3288702989)) (node (lf 122609976533143) (lf 122053039210576) (lf 122609976533143) (lf 122609976533143)) (lf 70926889525313) (lf 8412724189696705167388))) (node (node (node (lf 1216014782356905990) (lf 1117024662405972080) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 93696104730989123072213014) (lf 90169483231246) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15504007331) (lf 3375425)) (node (node (lf 10738704538) (lf 891790799531458574) (lf 10738704538) (lf 10738704538)) (node (lf 103916399599773) (lf 11006738468) (lf 103916399599773) (lf 103916399599773)) (lf 7584211025) (lf 3408255)) (node (node (lf 125906229469349) (lf 9126903816) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664488512300269574) (lf 1071944679627128864) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 140754200477880) (lf 131956831289446)) (node (node (lf 59927477723149) (lf 78072573444108) (lf 59927477723149) (lf 59927477723149)) (lf 1549291054145634328) (lf 141303956250817) (lf 1080973873006903336))))) (node (node (node (node (node (lf 548869) (lf 8855464068462118993960) (lf 548869) (lf 548869)) (node (lf 103365905588388) (lf 11006148620) (lf 103365905588388) (lf 103365905588388)) (lf 6241869851) (lf 9482770504547611443392)) (node (node (lf 11678236815) (lf 8412724220483030745172) (lf 11678236815) (lf 11678236815)) (node (lf 2023609) (lf 9530212366) (lf 2023609) (lf 2023609)) (lf 7315693605) (lf 3211591)) (node (node (lf 18144022454287) (lf 98415821029390) (lf 18144022454287) (lf 18144022454287)) (node (lf 103915996946589) (lf 11811913776) (lf 103915996946589) (lf 103915996946589)) (lf 7584194641) (lf 10469531676)) (node (node (lf 8412490009117514285188) (lf 846751500762972168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126457260597382) (lf 7305703376888051138596) (lf 126457260597382) (lf 126457260597382)) (lf 17114833147) (lf 138555109113976))) (node (node (node (lf 872488965) (lf 1080973873275338796) (lf 872488965) (lf 872488965)) (node (lf 131404458745999) (lf 84669643309068) (lf 131404458745999) (lf 131404458745999)) (lf 12839492374438441811996) (lf 3162383)) (node (node (lf 14429642899) (lf 74774776741896) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 738668410388643854) (lf 8120705081) (lf 8120705081)) (lf 7584145509) (lf 3342673)) (node (node (lf 105014032031887) (lf 15972810803) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 753744) (lf 12953575599) (lf 12953575599)) (lf 2007267) (lf 123155503644696)) (node (node (lf 2751766537) (lf 87970057289736) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 8191246178216592326704) (lf 7449731143) (lf 7449731143)) (lf 139105000128700) (lf 9150548914451132366872))) (node (node (node (lf 13355786375) (lf 9372080991117006307372) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833321) (lf 999889283538255884) (lf 132503030833321) (lf 132503030833321)) (lf 139652943757470) (lf 3211553)) (node (node (lf 828750302635278472) (lf 135800021008396) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001528610971) (lf 999877188910809102) (lf 138001528610971) (lf 138001528610971)) (lf 8255283307) (lf 3211625)) (node (node (lf 10625756967207516225560) (lf 891811143516471332) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268019740704) (lf 792718204060696602) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8389566565) (lf 13423181868)) (node (node (lf 3959808045) (lf 738665111048454152) (lf 3959808045) (lf 3959808045)) (node (lf 117661972979858) (lf 108858899660870) (lf 117661972979858) (lf 117661972979858)) (lf 70927023841377) (lf 9150359765465805717532))) (node (node (node (lf 900803497552822404) (lf 1035945575461994582) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482805) (lf 7248412684) (lf 1482805) (lf 1482805)) (lf 8657838161) (lf 3424565)) (node (node (lf 33537319477275) (lf 16576643084) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 108862389141536) (lf 68723839311925) (lf 68723839311925)) (lf 140203907735727) (lf 3424627)) (node (node (lf 1017911383462019235) (lf 135804584968272) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602264933327044768) (lf 846764697050382368) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 974935) (lf 123158187999296)) (node (node (lf 4094009357) (lf 1152996279988224008) (lf 4094009357) (lf 4094009357)) (node (lf 9076798001593970114710) (lf 1071978764487606364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926084087873) (lf 9150611967044938924060)))) (node (node (node (node (lf 286739) (lf 9150666016837537234984) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 655372) (lf 7449485359) (lf 7449485359)) (lf 104576584825608357357961242) (lf 3547567)) (node (node (lf 10403111059) (lf 8855464093750886432854) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 140747018862606) (lf 1564839) (lf 1564839)) (lf 1892455) (lf 3342663)) (node (node (lf 52228882915343) (lf 12013830180) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 140749300564016) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 62129722499121) (lf 864785690951942188)) (node (node (lf 3154452519) (lf 74774038544392) (lf 3154452519) (lf 3154452519)) (node (lf 13490503816) (lf 846766897147379748) (lf 13490503816) (lf 13490503816)) (lf 2072701) (lf 7895981166252251250712))) (node (node (node (lf 1122437) (lf 8855392013067104190508) (lf 1122437) (lf 1122437)) (node (lf 1071961176731410574) (lf 891800691847462924) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 69825364451359) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 806232303356608520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 792711606990929934) (lf 16711622837) (lf 16711622837)) (lf 7584145449) (lf 3490139)) (node (node (lf 8191210140627843072142) (lf 806234503587856410) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 17180917840) (lf 12819325087) (lf 12819325087)) (lf 2023651) (lf 102265050841116)) (node (node (lf 92919941079177) (lf 108860778528776) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731087) (lf 96764271657008) (lf 7449731087) (lf 7449731087)) (lf 115457138711704186634747966) (lf 900812294920142876))) (node (node (node (lf 13355901063) (lf 9298023803242437673012) (lf 13355901063) (lf 13355901063)) (node (lf 1080961229026328744) (lf 96763197653004) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 70925010329693) (lf 3309861)) (node (node (lf 50031738724379) (lf 98418102239244) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 999877189850349582) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13429788193594314408036) (lf 3195245)) (node (node (lf 123705863954585) (lf 90167940087844) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171377) (lf 8191246166121964421146) (lf 106115557171377) (lf 106115557171377)) (lf 16712114389) (lf 138550008840236)) (node (node (lf 1342130966160048162) (lf 792708308456046600) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1531287651155091538) (lf 8781650087062056714310) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 70927023808577) (lf 7084387479601361141788))) (node (node (node (lf 900812294652502148) (lf 1117015866312949856) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103916265447589) (lf 7248510988) (lf 103916265447589) (lf 103916265447589)) (lf 141302345490593) (lf 3522871)) (node (node (lf 51131384569883) (lf 140749501890572) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 10738303008) (lf 68723570810909) (lf 68723570810909)) (lf 139654084812974) (lf 3449251)) (node (node (lf 99517145063587) (lf 122052099670067) (lf 99517145063587) (lf 99517145063587)) (node (lf 811075) (lf 87967104892960) (lf 811075) (lf 811075)) (lf 2023639) (lf 126458199326806)) (node (node (lf 59926672416805) (lf 738668406630367244) (lf 59926672416805) (lf 59926672416805)) (lf 8120967255) (lf 141304359002337) (lf 9298275991627431346204)))) (node (node (node (node (lf 1106053) (lf 7084387488397454164012) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 15972810764) (lf 7449468943) (lf 7449468943)) (lf 68725987057749) (lf 3227913)) (node (node (lf 2080579607) (lf 9298240000213807661152) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 6493974567954688507918) (lf 2023591) (lf 2023591)) (lf 108203214782563297027211302) (lf 3260747)) (node (node (lf 88521357615247) (lf 16577511494) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592303) (lf 122058407919676) (lf 4362592303) (lf 4362592303)) (lf 70926083956785) (lf 123158724870211)) (node (node (lf 15503515811) (lf 5903597689503081414664) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 891802893421166628) (lf 876611) (lf 876611)) (lf 68727329366109) (lf 963880281621315608))) (node (node (node (lf 1543577607) (lf 9150548925446248644652) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688745) (lf 87968178241548) (lf 62125695688745) (lf 62125695688745)) (lf 105785658228184424395685918) (lf 3195163)) (node (node (lf 3825410057) (lf 98415418146824) (lf 3825410057) (lf 3825410057)) (node (lf 16711622825) (lf 891790797719519246) (lf 16711622825) (lf 16711622825)) (lf 8120999977) (lf 3293533)) (node (node (lf 53328528793629) (lf 98416626204698) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325151) (lf 14899052638) (lf 17114325151) (lf 17114325151)) (lf 2056403) (lf 95668115193886)) (node (node (lf 101716168319113) (lf 9127690248) (lf 101716168319113) (lf 101716168319113)) (node (lf 184725470322766) (lf 891816086486958140) (lf 184725470322766) (lf 184725470322766)) (lf 141304358887615) (lf 9150341751067296202780))) (node (node (node (lf 1188972292462395396) (lf 9298276008120105762874) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 434227) (lf 103360267517964) (lf 434227) (lf 434227)) (lf 70925010329681) (lf 3309867)) (node (node (lf 10404369013426366930962) (lf 103366105989132) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026781) (lf 108861986488346) (lf 35738222026781) (lf 35738222026781)) (lf 13429788193594314358828) (lf 3342701)) (node (node (lf 8265006124671624773784) (lf 98418102501424) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728433) (lf 84669643751450) (lf 141300197728433) (lf 141300197728433)) (lf 16980549813) (lf 123156980039726)) (node (node (lf 1417261) (lf 891787500258377736) (lf 1417261) (lf 1417261)) (node (lf 6376054855) (lf 7248511056) (lf 6376054855) (lf 6376054855)) (lf 70926889590881) (lf 1080973872201596956))) (node (node (node (lf 1206988891270258692) (lf 1117018065336205412) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1098981675520925874) (lf 1153043558988234764) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1859683) (lf 3277117)) (node (node (lf 51131384569869) (lf 806234502782550030) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 11006509092) (lf 106115557187765) (lf 106115557187765)) (lf 7584211053) (lf 3416479)) (node (node (lf 99517413531813) (lf 135804585082974) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554284164) (lf 1153009474127659040) (lf 125358554284164) (lf 125358554284164)) (lf 140754200477940) (lf 138553498501216)) (node (node (lf 33538124849165) (lf 78070694395916) (lf 33538124849165) (lf 33538124849165)) (lf 6510256153) (lf 141304224686305) (lf 8855211866882985787432)))) (node (node (node (node (lf 1335431) (lf 9371810775139363586092) (lf 1335431) (lf 1335431)) (node (lf 105015240155279) (lf 891797393312530444) (lf 105015240155279) (lf 105015240155279)) (lf 12839492374438441861204) (lf 3244301)) (node (node (lf 10671562903) (lf 9150666049822886068324) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 8191075022739054264334) (lf 3825639465) (lf 3825639465)) (lf 1108016365720846534) (lf 3211601)) (node (node (lf 105014166282383) (lf 2023504) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 13288308806) (lf 4228341791) (lf 4228341791)) (lf 17181843632) (lf 85772107743256)) (node (node (lf 1384489) (lf 8190993954647226564616) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 90167201988644) (lf 6376005711) (lf 6376005711)) (lf 141304224719037) (lf 7896161310237346398232))) (node (node (node (lf 4764852231) (lf 8855473077860397006892) (lf 4764852231) (lf 4764852231)) (node (lf 97318524526761) (lf 846766893925957644) (lf 97318524526761) (lf 97318524526761)) (lf 140202699579551) (lf 3375389)) (node (node (lf 828750302635278472) (lf 1466380) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124059) (lf 9445624756539425865742) (lf 4094124059) (lf 4094124059)) (lf 1621361844068073512) (lf 3318163)) (node (node (lf 53330676293661) (lf 98417028759584) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862469153) (lf 720660608143589402) (lf 70922862469153) (lf 70922862469153)) (lf 1728691) (lf 131952670539816)) (node (node (lf 828755251310133384) (lf 8191047997842755108872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6107619411) (lf 999907975236288582) (lf 6107619411) (lf 6107619411)) (lf 9445881521099734106302) (lf 900814493943431196))) (node (node (node (lf 110511187370119) (lf 9298167925027583557696) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482931) (lf 108858899480588) (lf 1482931) (lf 1482931)) (lf 6510321697) (lf 3211569)) (node (node (lf 102265051635858) (lf 108859637678092) (lf 102265051635858) (lf 102265051635858)) (node (lf 33539064438813) (lf 130852219371546) (lf 33539064438813) (lf 33539064438813)) (lf 110621361578709332567638062) (lf 3285391)) (node (node (lf 303139) (lf 135802974240838) (lf 303139) (lf 303139)) (node (lf 141300197695649) (lf 738678307067035680) (lf 141300197695649) (lf 141300197695649)) (lf 9298276040562678857908) (lf 139649654702126)) (node (node (lf 7315267629) (lf 999873890375827464) (lf 7315267629) (lf 7315267629)) (node (lf 1108007568553951430) (lf 1071978764487606352) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889394241) (lf 8855446047466539712540))) (node (node (node (lf 1216014783430647814) (lf 1135039060915486832) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1515699) (lf 96766553096206) (lf 1515699) (lf 1515699)) (lf 126459139874978) (lf 3408193)) (node (node (lf 103364831715482) (lf 98415820800014) (lf 103364831715482) (lf 103364831715482)) (node (lf 139100906021021) (lf 130852890460196) (lf 139100906021021) (lf 139100906021021)) (lf 7584210993) (lf 3441023)) (node (node (lf 125905424130181) (lf 693629111150673928) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736546106338197510) (lf 1153009474127757344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8523849851) (lf 136354877866086)) (node (node (lf 103915728511141) (lf 1071934784021839884) (lf 103915728511141) (lf 103915728511141)) (lf 1549304248956272664) (lf 141303419248833) (lf 1117002670025932840))))))
set_option maxRecDepth 524288 in
private def p20193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x275658883a1177631ac1cf89d718ce2ee44ea89d913b631de237866e97732eec1cf8c7918ee2ee436786f30cbe021c10481a9047131e611985a50a3e1e0a63bc3a113ae11bc3378b2487c715bc1f14c758352015a4ebcbbb13ad31ce23483bc98db118c6364c718da6306c2114b41857e07424ebcb410676275c379865f047608240434b4187262d045b54bbb83b6077c5dd4c6f88c20ef2636c0f5084531ae1c98b2309a61b3c379869f18d10bd60138b6684cf0bd41338203030531a623383bc93af275c633c04101053196078807498c7189433d86a707792ee61c98bcd177207cc26949d78c3a1b3c1c984d313ae297c62ec02700e52f2e1de823d16db315c3524b67872625ca31ac56f0ad6111a220c56f0ad611021d8c28b0a7a1282064c0710c36187437886f30c6a1854069800900ad026623483b10746032404c845b16ce0ec4026897508ce2dfa5b3c45b07620e742338bca9203009c02b43b181320ec44804b4196da0d7c517490188b60e741d083a308922f2455b85b5088a04842348b6a8c731b7c31c43b188d2026448083b107420e8c5a08b6708b62b2c62dc04d01052d9e1d083a308b62b2c0908b7c96830e8c22485b5088a2d9c22d8b4101d6316a5a0cc5d153a04a45a04c5d8242046c54a4b6788b62acc0908b6698b70e4422485b5088a04141d1845b18b63172630c51909dd31765bd81211591316e0fe8c5980ea309e30d86f10c6a0afc06a490181320e841d184490c1e116c53884690b6a28cc09084448cdf16d4222460f88b627e21d8c09907620e841d1844908b6183c56585b5088a11042b780ab07b611a454e890115920d640918c270706126424e8381053616743018605056e0ae462c8519133a19bc5564c59805e01aa2cec59d0b3e1502613c4f309d6082428c8aad03ea30944ce8be5808e0e341c3460f8892026422d83b117ca16d42228441024211a430746cb834a309a307c04d16f61b2c1c0860e8d9701341c384f3071a082411189c30d962d8a5f2c04d0742026422d846916fa25d6090808292e71cec039497183fe092a1afc59903fa03dc2698bf500e90d361a6835f053525be132826300451cee5fa84d28d9707d4612466f83521cea307c08509ca1daa04cc39f013212fe22d846916f102661cf849718ba316c630804d010a020c111822518b201341cf845b013225d44b889e318a200bc1c680bd00cd125e22d8a6c8133009c0d4839d073e0ec41d0839308b62f944b7897303ea01cc61286230c3a1afc37986d50cc21b2c30a84d1047a015c02d8483062e026401c80b707f609f425f866f0c1e125a630c39f0746317e22d8ac698bb0e741cf845b1789316e1cf83a108b62f9a62cc45b1761309601381a91849315e35f866098ab22841c34c5380d2019c15a80c298a3047408f829a989f118c1de4c4d8d7e1b52625c2b5018d312605383e08b8315ac2e04c47806a01cc30e86f30c2a015234dc69b073519c603983b50c7f189433d86a681f319c437d863f01f1185e37686168cb715a432d457d8ad215f22fac6f30d9d09ae136826a86570cac2fa83668583096416046f98df61be22bcc569056e15e2622c40d021e034a621c29106cd310634286cc987f2fe430d462b8d121bb43154c3d8d761bc434e46678dde199a4ddc0ed13752b560c984a28dc70c9c0c8824304511a062b48578866b0cd4276426b84ae09aa13dc25f04f5191e0a2861d0de6191a29ac5350b4119fe56a80ed162919960f58aee8cc715a42a882af0af1184630886e30a410a7e23d84a284db19fc37b866483430a7c12b81a70342198c13646698c2219a413e46338c661bbc34046c581e62b42307c60f0d8930ee33e8340987303b40728aea84f3097c13c4c3783c607945294c35971607ac51e4c3383d608be26484d2845b08b4147822e87eb1e541fa878c8b53058c0ce427584be09d22d2c5a90a4a1692618c56f01460f041f04c2f8ad215343d04c2d8a6a1232164c26105911ea62b487a8868f0c5c1a38c0784fa301c33e47a58ad21e92562c56d032e11f425043698a4a14dc1e840c986d22b3422d8ac48183032414280c086d3119c22e8ac086cb0da414083648f530adc2a7857a8f4f0ad40e0435d86ba0d2c14d460d8c1a1b2a32dc2b30af9086610c827d0cb61bbc33647a38ad20adc2be46c78d9e1bcc36341c3832612920dec1bd0506070a3d0c2b70af50fa63d087a30f4e0fa43d44c2b857215f23d2c2b90af51e863cf87a507d61e823cfc3ef07ea1e7a614c54d0aed309e01581ed184b01cc611c23918431874379865e983f020c042806900ce02ac19982b51141194e3788652983b188460dc6df0d69306601481a700ad195e30686568c9f1afc32746558de6195260bc03f182b084403f4bf797ee1952326c02b0c9a01ca609c03b00ad3046265820f039d303e0348067181b0ad40dd46858de21a12605c4fb09a1302626484d08cc709f43318c078df619a2602c1b500d1300e32986f10c35300601f807e904b12544124bff8726073a5fec61b0c4f1bc43134bfb81760a6a5fcc6f10c692fde379862897eb1b5435f86228c9b05ac30f86ed0c992fce24384d0914315b40c9829a85ff0bfc081417f82e205fc011480d97e6228425a880c97e7129c255880e97e3129c43e4bef832612825f6c0a307c105e60b681790045) (ReplayFast.packedGroup 6 0x196434d4c8f842e073a63ec3610a320942638c4d318db0e6421144898912122c2a04c07980e0d1262cc5b50c09312605d81b0988b00bc023838d00d130ae5fc840701a600443184c29892a0dfa613c6e10d19307e0168c1e984300d402a4c1f836a01925f8c02700e1275611180848f3f0f5c3744705806a01f2381c1f518b91bee11180868def00d403f46f5809a0222379c073000201fa378c20d03a11bbe2c5833105951bb60878c450dd7002403e41b1836206e414d46e9807e0df2373c0350c36189c03f46df80fe002c0e746d98082307a037c39d00dd1b561ce83b683b3076461b46c187f61e7a2d8c5630b6116be2b185ae86f70dac1bd437f86d60dfa134c4a917e1095e12b826886fb0dac1be469393aa1a0e1ce8c7c8ceb1a0c33a467b8dde1a4a13ec6ef04f9196633d86588ca319ec328463d8cf618f2317c67b0c5d11e637984788cdb1bcc336440f8d82103a364c6f70da9023637b808c8d871bdc37a46418df6190235fc6bf0e091aee36f87028d5b1b7c35646af8dda1b22355c6ed0d551a2637686888c631bc431840158de2005234cc6f10db11a5e37886ba8a431bac29046958dd21482349c6e70a4111e63618478881f1abc207439b8d2e0e6a348c695073519b6349839a8cd71a641cd46318d220e6a13ec66d04f9182e335827c811b18c404640158c160052600c3a9180117f62fe865a95ab15b456a4c13878a312214fc56d053d2fbe2b48c2a97db15a461447a18ad21e820e1c56d03850b3e13082ce8b7f15ac2df457b8ad215ea2bbc5690aed024e132809284ef097c13b44a38ada128a24fc56d093d2f862b68bee894315b425044a58ada12920b3c26302cd14ce2b78bec87bf15bc1ef43e78ade0f9a1f0c56f07c10f962b783e4876314cc1d846bd8dbe1af25ecc5730f012f0e1eb839b06fa1a4c37986868b53086c2d44b9d84360a6a370c6bf0dc1137e2d684de96b7010c5ad4349869208841284b5b808a0a6a312c4c309bd01be013806e8c3319ec30c406f80e201b6312867b0d4e0eda00bc06d002e01ba59fc5990845299e01d8900831b02d422f8148830b00ec19e401b831a006c0c249e18096089404249dd824a0a6a4eacbc3074a0e9c5ef40e793aa03c407349d5946203ac59f48198c0a31b430346378de618da33cc1290cf11b960d480588da7185430ec6f30c391b3e0bd81bc8cf3036c33bc01d010519862cc84d288cb009c0d48073184208f2064c02701910cbe2408188859b098419782cc86cb009c039861d0de6185463a433d816a015217ac393072216645ec42f388ca108a0d1c005039d016e02d86e500b60ea41ce8a8505e6016c1d2839d03460414090811716aa076c53280eb072231620d1c05b073a068c133ca0f01ee2c9a0d1cc6700b60e741c9836500b60e740ed83a503462f545328bdd0b320bd20d1c05b067a0e740ed82330cee299c03a86230d7e198433c823b047a08240cf81a301122e7400b801f1032099a33bc05b05e60cf41ce8b5b03b608cc1c98677073a16542cc8c7f17b519de17a84d30d9e1b4c37986df0cbe19dc11d823d0412067c0d1808913aa290a19ecc6700b60e741c9833d06cb26244ee835f13c10cf602d839d074a0e4c1b2805b05e62d6c1ce81db067a20646098c7f17c1304e179805b073a0bd463f8a6a90330e7460985991032299a609c39d14c6206601380750c3a1bcc30a881897c70f042a04bd998e2134a40cc1a918251b961ce8b1285e7016c1ce82f316251b5637285208cdf035c00781d285e7016c1d2839d07260bcc1b2cbd514ca0d7c5ee42f380b60ea41ce839305e627dc560835f15850bce02d839d17c60cec40c805b073a2f8c1c981f305e6041409483650b32134c36a86bf0c46323a1b2ca63184e2d4a179c05b073a2f8c0f98c91067608cc10182f30cde0d942d2881d0b2a16645ed466f82061ef42ff87c48c8b1b0432242f3873a0e9c5f18bd90cde0bca648c0f101ea298a5ecc39317b20d7c5344be387262dcc5b7835f1461039e0738a2096b70e9c1ce8b2c9033299c0f88c650c461afc330823b0412021c0828129184e2d5a179c33b073a0e4c0f98819020a04a45ad859509a61b4c36a86df0d7e19dc3118c651442039c1794b5b94d6309c5ad481983e60cec11983a7073a0e4c0438445041220642ca84d30d9e1bcc4ed481986ca20645f14c2781ce0e440f88c2718c9323e6328a0e991b12042684c8b816a0162644c455190f02d40a24c858d661a7a02dc05b1621320636786f30d3d1ad6312867b0d4e313a02dc6b519022c8a02cc05b00020162641c19104550b2e13082ca9903166458f464b8cf6192a63fc12118ed2f0e63e8bc307562efa63ec3a1073e2f3a40cc4e70406206235ac6b5163931ee2de844498f316d42774c6d8a96169a635c2b106c52eee227842296830e4c5a04bb98ca61b3255fc2030e992af6020808485e70afc17949d78cf6189235ac6b507462a0a35ac6b5073e275c0908b2093af2c444eb8a9b873e2c82324c6df0c91276e32f823a8d671bcc35949d78d6a2eec1c989d709a62c8a4ebc1290da61b7c33b8ae70676275c0738ad693af0bcc15f8ad693ab005c00f82668d6b0e8c1d08bbb073e0e4c63589d5157a2aec55c8abf156216d42698ab70da61b7c35a89d7153611bc22249d9833e01924ebc39118d9)) (q (ReplayFast.packedGroup 6 0x187c30b86230cae0e7459283a3151a0134493892b1baa051c5784dd587462a341ce8b25073e375411bc12118b5051e23480b5067a0ef402c800b006e00e41c981cf03a6082411b831d0112086408282a3028d375e0948c5a9bab2ca41d08b3899c7009c6a9404f809e338a6e9c51107791bb607586ec9ba300e43344dcf90720fe44164dcd89ea0ee26e5c20d00fd372630580589b8f01341c24d53806a0e8c6a980548eff12dc255877e9b8b0e8428183b69b870dfc6a383b69b8311a41da4dbf804206226dec459076936ee67480649b730ea43744db787460ed26dac10f0e0915562aa85a0911b0e1c1f1484d85d20bb416f884c8f771eec16e87b905a61ef216ec7bb05ae0b7440947ff911a1ffc25687fa902f0e7c22983b490230f841c547bb8f7620441728816813b028404e80229b670e8c03f4db1834a201a437c69d076d1bb65fc8627075a1bb2435c03f1ad9219605380228f3b062429382768f3315b42b584f280f700d403d47978afe35e42cd86c38d861bf21f8c79707e21e641f7879c87e30fcc1f8886e8f2f21943cb83fb10d508d611a818f068d02061d180809b5f114c1ddc39f077536b61d183b6911b12e4257887a911315b42b584ea910b00d402b488181d601d2360c0351ad90fa61f486c111020fc41f68888910322141fb888c8d830fe436083f3110136ae6d58dad10ea12dc43e4dad896a12e443b4dab8ffa1ffc25987f89b53145436a4da789860e843184da58a1e0ee2654c0351952186a630c5b518c110de08283d3086d352e6a583b89b4707d427d84d29b4304142214d9f81da101c0694d9d983a10826cdc69f076d366634f8d929b2f10041cf866c9b2b00fc1bf4d9388b60ed26c8c0e503ea01d26c1c61d0c4e360c0384d8f80ce01a40c88c0c9b1b19240a2473b8e7601da6c5c11b08851b66017838d0db136265fd8cbe9b0f045c6334d858c7e0ee2316c6230c5a01cc6c1c00100f9360626481d29aff00ec1be44a1833212820cac02312de065414d4d7d844e047c0434d3f841e07423d0cc2f0f520dda302c6070c0a152c3d045ef8056121c69f45878b0e17bc2d04d7b809a02126bcc57f0b5d35de18d83449aeb1494294843907c20a442e04d7386320d126b8c39f076630f42184d6f8a1e1b526b6c3a3076e353403f4bbb88022eea6b5c02b03f601ca6b4c39309a1359e1d084fd076d359601d868d985213f46b144bd897a18343464d639a8e1b526b0c0f31a8a350a6afc21700fd357627682091801356e6ac863f1a8535660138d5781e601c20c2c6170309355623481851aa7182c1da46139952184a689c6550c3a13240f58073000a344c06f40cf8caa187426481eb0cda01d403980cf000a074a6a8c61d1aa21a7c1da4d518076186c30f86850c2e01541f8837c9a9f0d841294d4d8c5e1a9a6a5c6310d39352634e86270e0919460f286509a87118c1da46518a0e132424384d119aa193e32886d68c331a741d9460b8c321a9a046c08d0c1501be1ce8d4300dd05ae311861b0c9e1a141bf84af094e05aa66ac15f02d5299e1ce80271a7a33545334d478d121a826a2c63f00e1299e01d86150d0e299a6a1c03b00e2186c30f86850c2e299e1bf84af14cd350626484d119021b5269fc4d117ea01ca69ec0271a771b5469cc63f00e534de203866c9a6b048437d4d338df6088c628835b0366092a698c6270cb934be0058d169a5b189c68d4d2b803a01aa694c3d708653446264869b0c7a19646884d27833e093a667c3a7199d34965ce8d238256020a690c6370caa344668880d29a3f13240ef84d1189a19aa68ec4c90c61346e01f83a900f91a4634486909a3313243364d178992077c0e74d158992073a689c2bd03a51b6602383870db20e12688c00f039d30561d78c149a1f085c600458b8b160cc42df4d0d87a616d42234d0b98360e6a684c3d710d1341e0cb847d02cd34161eb88329a0702ac1f24c0b8986302a680c553091933fe1d58630973b020c5ce808499fb0f1c2a04cfb844a089c14d4c1f8082307a67cc12b025a0a6a5cec333173933de0168041180933d61e283e299e708240424cf1830a33be30a861d17e119d608280888a430b0433a852099db132c0e74ceb8092012c14d4c29874e30a24eec12713b933a600f818899cf16d423a4ce5805a019a671c051053533861d6810b00f92ff603e8bfd00e1337e0f6807299bb0f5c66b42cd8b120b3266dc12118cd33664f08c5118cd20fe24a883e99af0e9c24a837a99ab18740394c8f83c6323a669c3d706f9323e265815f191d33460ee8c5c999f132c3364ccd8ae617a2661c3ad1985332e010818699930dfc3158c00998f13340e846d398ba1b4c4804cc5822e0222661c10f00f932ae0178caa9983002c1bf4cbf8362019236fc6230c36195c31386de997b00ac0af80771806304265dccb3197318a430e8074996f186c03b4cb588f61282659c20d180132c61d782170ded2fee05e8bfa994310046504caf93ae01c2656c4330d7a1a2a380c6450e0216c2655c38d008e019a054c0a50152008a654c62700f9329e2fa8ca58b26143426b4ca382be073a650c44b0841327e0238022993b024c0114c9b890213d42684c998b2614342694c9798620e1264ac20d192a18a403f4c958caa1324106866d0026073a649cc91039d2d6e5ad80649923) (q (ReplayFast.packedGroup 6 0xd6407d81568e77164c39d4ecf82ca008a766ce9315ed3b2e0728b2902522b62764c20304de0a6a3f2c4b70fc93b1e0cc84a49847308c6f14ebb87423aea762c2d904753b0e0f68b969bbf377c36a4ec183d601ca75fc00b1a293af615e858f06213aee26184dc9d730f8c223461988b6223c27c83a10c313ade68c8eae9d6b351c2cd4eb399020eca31dc45b0c753ac60f9859909ad3abe34f8e3c98a316640778422882734642098ea6832b1a846d7411f9af6316c08f8c51032a0664609838a9cc700b405e8e629d5b130c1d386309d57101c68c476d818e0ae43b6469599fe2c22207c40f0d293aa60f48e8a88ff059423f4ea78992077c2694675806619d2752c45b077931c607a8c70860f0c1c0c4488f880e369a3d5c7ab113e0fcc4474ea38d9a00143298d169d43195468a4e9f84be098c0c44e9d88c62ec274dc4cb09b9390627e8e409d330edc5b6cb6d04713a5e14a8283018506be0db81af05353a56005859a9d2713240f28ca29d2313e41d08e088737101c077839a84570cb41154e7f899639fa747c021030504b609682270de93a360f986608cef04a433b80e09d1716542694e899826008a604c1df1811108620384209d0f08246bd442181d21082742c227025a0222741c08f01c13a065dc8ca29cff083c26e4c39808200b44b746c598721b1456d4ccb8032332a0c5c25f04c6062a73ec0f101ee2dba691c0491a4539ee20380ed084539e600e80e0973b013462d811d173939de2b6856f009a0e2a73ac0f1162939ce57580f715c939c610f811f011126fe2038401137d34e669c83b6970b11342308b849cdf15b41c54ced82be33b2736c3a109fa0eca735c1e315ed33fe20084cb19fd39a601d8c289c2706cc7094e67880e10045aa4d258082349206fc26504c2037a0a3c3a1028d2fa622c846d17d1399609480829cc706dc03243bb88b20eea730c69f1bf509de2ab82769cbf36140384e5d80e60e840364e5b8242021a709c26f003537d66ca838a9bdb00cc6794d958ade02ac14d44df8756137a65ec1fd1be908d615182348de70e8c37940d381da034a426c3a51bd90b7642682dc80df009c03745ef83f617ba440c1dd19791e7e28a8e128b7311bc2dc40118026004223cc3a90f3d0dbe0fe888085430dbc23c42578542095a190c3a91b2909e619082789cb3046c63b4c138ade304a2bcc54d0af1395e12c825b0996074a72ac35504a5394e34f8e5188d236da6efcddf0d3d393e20984ce987b10042194435987a10d219ac33509d5393623d8be09c97141c1db45458cae1512624c39d1bc9036607d82c30232036200bc01700ce31240344017808a010c5fd81b1002d392608d80fb01b5305e20a86308c5700fc1d4862b182d30160168c049c8f383431f8e1c9c8b14544354e438746364a720c4950ef938fe2348dee9a5f1a74313869f0caa08346978dca868b374433e83449c7b0e7c22683b49b7b0e7c6de4e3b87a60ffa71ac105010500a60148e349c730e8427c83b69a4f08246934e3786d610041d286309c6b069c3284e338076166a6ccc3a301da2fc430e8d989b9b0e7c2298dcc9c63069c0148dfe9a930e8c6a48d429c5f0eb403e4bff841a2ffc6e54e2d87820f7a715c40119fd38a628386d499a701044ea459b874a334a2c1c5830b351516311807284af151412b454b8a9615da654c583058130fe19682ce84db095c13683448b6303b4688455b874632a45f841cd8ca62fe40e881cd0732003c06b45518dc21a941dc40d3880e034c61f807484f316142d8417d8556156c0be8278855f1544157857a9c4f078c3384e2583d601da65dc1dd1975388e28183bc9c43153c3d24e1f833208c22dcc5b902461112315c62b18510ad615a829a9a5310046944e1d81e601d270dc02d04de06dc0c14e1984720a8c11d4e1783e203dc03a4e1588b60ee266fc02b19bd384e1d1803503520e5a6e8c0371ba13846026802290df372c313886e9b6b0eb46da4d319b9634c411c4e0f841a08e2706c463077134fe2658d3e9bfb00ec6fe86d484eb0ab413a44e1809a1a9427086e10732136a705c03f1851382623483b2990b32142114e07844635ea309c61300a934ce4f08d32803f007c56283869c0b0e9c6f24e03808e0e1a700c47b093d37fe1d18035076e37f630580568c771a7c1dc4397876e182c4804395984601d2008c39500220e5c6fe82bf0c76195c0e94dfd857e03bc06b40d381da034a60ecc1d00e91386352869d0dc21a5c21a8431020a0f4c044838b0412123c2704dfb889a0eea6fcc3b701320ef26fbc02f06ed37d62cc84c30e7537ce0268499070d37c61d084f9077137be28a83bc8dd30ea4374466b88d202d46a9463987420eda139c187003605941398540873713240f482bf073619ac31c865701ae003c6c04ded80760f5c656837c9bd7101c07480d29bd3077c28784c91bcf0ee464084d08dd31a14313803f0dd201f41e98da09bcb00ec1bf4147828e2cb26f1c1f500e537861c981fb09a1377e30e8ddd83ba01ca6edc02701e633c26ecc11718b5375603383850146314a657c423195e1ae21e3c091078d372623480b51b920ef2546ccf30471051e5468147142d2a3650b81eb1675051e1d18a8d073a2c9449481470db226e26cec0f31257367403a49278a2a30920a3c02700e6187434f86210c92) (ReplayFast.packedGroup 6 0x38e434f861d0bea07ac03a8edb01c603c479084811a262c440ff8cca881717d432a8edb065f0cbc68a42a182c2132c1d08095036a00b4020849509fa3cac6b381d70d4a1b84150440983d63caa1e7c0010b35058604a8cf7071a2c745748b2b02c207ac27b84c3092a01040fb83a7012a2ca47328d25157a020c56c82091d960f3c26e80051d421b6a1e7c1eb1c4a32dc3118b130cae07fc7698e1a82c32ba41b58cdd0d0e058466781eb08022f5a150c4dd052f08240dcc9bb0111058604a845507ae307c0588cdd0d161ab41ff856107fa150c3438655092a0de42148f0506d606d466984cb1cae333c200840908160f3c354861108ee0584150849f096e200204accd3012a24b404a8e770372336c05c829711c214be79888e8852f025473b80410372336c05c863312c213f46d7869f0caa252401785310a5e0a5c14c81670046078c676820901120d0608b8092817315b42b7895f0172259a0dcc02f00820254298852f052e0a642a281b9068223a4732816719390d0673b8f3111c106e62a28041012a39dc3198949127a00ac27e834112c2399455e81b912650d060158341077518ce2a283a1092a13f455e86d5041239aa2a2c91f012906e610480e503c6300a04ac04103ee06e404a8cd30db22c920dcc1b9012a334c50b424383ca090a0dcc02f00820de404a8cd30372336c3498d8716722cb456f83d7081a020c22980411ce2041408e8433197e06c435e8ee30d4637320dcc09519a62bfc01780950082334c015854516722cb45788e651a4a020c56f81b9020a03940328071016218842348d8c8a8b00ac04a8cd3165a2bc46de83418d3e187478c42438992121c2838de6812b025411fc04103ef00bc4b740b9892a0f5c3b74095812a15147408a291e5e13f40208cdb0db22c846d784cb02be078c34f865519e6073a04ac54519b6025457b8f3115f502562a2802f1b0e336c04a8e6d1d3502560208d8719b6328c04284fd092a0de40208e710262334c029823304362fec2528cbf00ca025408e823f048609143f9883b10c21eb40fb8319054a0d0431980b899470e9c1b58b2919462b6274dc3a706d628845328ca3899610343488cdc8efb075c669821b094a1df2514c6d91419151636c8545141a2af45148545146e0824507855189fa12541d384cb08d2154426e45458a8a328c740c6d915e9328e0208ca3010a082427e8495074e1b54735c6a50dc23a6a2a2c1e30a89328e735854580821b642a283a11d02328c52084fd010a125410484cb1d9a1372651c5451d02328c55e4e6d9e62284a651c6d919a6082410d84a51e4a28bc2658ca308d2195c3528e6c9e4b13f47964e818a8a3c9436c8e8115e93c962a283a100563c92798c4fd032a33722a2ca0f0a8a2bda797c6d91639151655e82090056132c2a28ca29e5b12543bec77d04821d2a740c4fd1e5528a602084c30db23a040f28f2d074213e40f58a41145212542348e6d0d4a1b8467984dc9e5b07ac5214e098d4a38224ddc0651376092a740c6d900823a0457b8f2d1482021424a84f70986082475d8ecd8db61b7432a86891d9a073a796c4f70db23cac57a41958d120652795c3a11a72000436a8d4718513b360058c289d0301040428487098608247668e811db53b3624384f70986134436686531d991fd624387f49e0b028c1f24ee3808239c45fd821b1e5133566408eda918f079466a48c5924a248c14d483f918e231414d483d805a3c1241dc4fd107d1fd641d87f5096220f2408c53f07622042030c0611dc53ca60208089029a094233fc67f01d603dc56d432f82ba0cba793c0e515b925460f189509ceb03cc73a4f2589fa34e2791c0e101b603ec1654c0380ee300c676461383d6184a5f4c46317d13c8657380e515ad1f260798b2685cf0b9c3e44f1f9b0a01ca5c7c1eb171d26ee04f82b101851ffe4dd80f301ca26f206ac7ff10fa21e425887fc801f034406a800f0732074a78ecdeb19953c6e0798b30971f079c5c74deb836606b414d46eb820e1bac6f54f1983c601ca78bc0f316293c561cf8ac69e2702d45774f11963203dc5984d51873a3542787c69f1b812e3e0f18b8e8c27078c5cb413d826e04f43094f0d882218c2693cdad09ea221469386f6937726ec4e143d587aa103a785c2b901853c2673e8b129e0708747814e538c3a394a783c35704a53c1612f826303053c0e110829a9b6f03cc4d94705809a06b424e85a8827301cc30e869f0c36189c1d18c470e0a04e46db4f018d0a186a77fc2bf1b02003c068424d86ae093277ec3a30d3e1a74350861d0c4e185c5f887050266308277dc61d1d813be6080815a9def03dc0758b529deb163c1874ef383d63972709c1ff1c2525c61aa89709de307fc1264eef820a03722a9c5530b413bb62838dac8c2700d430944f18ad613c2551c1fb03fa2a8a59ac0f71669107e1cc841e9dd71a7c2fa8c329dd3119c28583b29dcf1a7c2fa8edc9dcb011c6024ee392de2fea770c3a31a713b7e0f58c5c9dbb130c27c84d29db7130c27c84d09db3085c36fc6df00e53afe03986230c36195c3138ebf00fd3b5e5fd8b5a997b03dc65e407b820a082403d4cb7857e03ac0e68cb6818b0a0c06242f381e6164c1794e5d89f2397208fc0411cc600b466d8e771872047a76ac39f166d33660208e6319b13b4e0ae81ce9da3)))) (q (q (ReplayFast.packedGroup 6 0x9409f88f5120e07d412b869f0c3a01d46c880e301be23ca12bc025027e241c2878c7311e904fe012820d025d04ee34f869d0c3a189c379412f804a04bc0ef81dd11d504be0128515004a08cc145828904521d041018759025e315c35282570b860ef419f82d1004a08cc3a082610ea6097c3a8827f08c6116409d8755060a0cac3ae875f0b061b0c13c413b867e1974313865f0c3a04fc09d8075010222ea12bc12f067e197c30e802504660a2c144822904fe0d9c3aa831504ad0cfe32e86270cbe187446486f311e90c56012833f027e01d4477412f804a08cc145828904521d6409780250466147a12bc025062a0cfc4a1825711e90c5601289791216095e1d18d2f077104be012823305160a24114825f0ea21d0410182d1040205a43ac823b0a3a13641308753062a08e42e181a9084a04bc3ab85f30bf617dc3af875b0eba15fc2d782570cce1bfa212c8f5115e21ac0168633127504be2e184d9004a09843a9823b062a0b443a0825f0ea20a24146813f08c61094395812f061616d43ae875f0a921e5a212c23b02761cda205c20d0eb10f2e1e5867a83ef14540d48dfc827b083472240bf87321092012c911017e243401288f08273009c2838d38804b0e8c45f8025020e0394728869f1b061a72012c8bf004a00fc09e840b027207dc456440b827a22fc729868b00ea038c06f41f78746098413280df01c601d430d862700fa0414070413d917e075c09e81eb117206fc4a8413d8746009c77e840b076a04f45f84025917e00940fb8691115907de01288bf01be038c0fb81eb115604e6013813883ef22e42ad81050d45009645f81f70c361a2c06f80e300e201d4012802b03ae18cc0df89468d1724e46b5892f037e07fc0eb8c65126107de31383a303ee01f408286a30d1622fc1d181eb1c3a18742d446a384c20994070893883ef00cc0fb46999a5a186a348c0270cd51a2e130826501c224da344c69d1b25102e01383a30c36187c30e86270c2e1a7c69341bf836a20f205fc90d12220254455826304ca102c0268023016a0254146827f017e00c414581bf121e069c390440b922a1a2445f839d08151a2604a88aa8c67098c1328c9e8b0715242c141b381ca2d320d6c00d1b4d06ae0268e77035a06cc0d5461189020f241bb411f81ea047a0d5ccf9010503461ae8095035626bc0d580d106ba158450641ab81a202540d5861112fa013404a84691be21a7c30e842f01ca39944d246118356034404a897d09860254748869f0d3a18744da89b31b6e38ac0038070885f07ac03a41ab81a201342348df10d4a1a8437086170d5602d402c81ab09f23a1c75d43439df61a7a0d5c48f096238ec1c540d186ba2c74507842f012a26c405a8429004e246448e823318b60414765812900e22b64311861b0c3e188432b8bf90c2e1924645833d028a050c0d5800908d6034418a8dd10cfa0d0c0fe8efe885f2ca427b84c3012a26c42f78af706ba2c7406080b5085e3c240ff81eb0e4510be1d58027098601c4311861b0c3e188437086170c920cf4644800d020a18c437a842f041218922f6c0fd0e3d16a634f8e4a8ac3009c7794557989a1a9470a455189f238522a3c0271cb9151600080768387070c7008ac5030d150e2f686bb0d4511de0f484768a5f365c730447789f2118c2cc8ee707650d761ae8a0f06ba025423b89b0897b04a4044447786ba2ba45938e691e023562213c12908850d7604a835d1aca25f2204c2c501c10d7604a835d084e13f420489b6881f151c2074427874e102e0138d5486bb0d740138ef315dd06560ca8e32879f02544be435d812a269a150c15f1d26360410482bd1cf2022214bc12901b909ee1b5840104eb1a44719421b84a2012c1ae4161892a13dc0d38487097a38120a6c78b04ea1ee208fc599084d02e62ab827a812b334c05c892d023e02e404a8cf719a60e34592411f823e053405c8cd31675053605c8cd3142e01040a680b919a605847328af1073a0dac78780cf15bd05860f584c9012a053405c8c1f0162334c0b0839d1706141c1eb84531b5e1a7c34e86a10bea1a1435584d106f612a41ff4161967236f434f869d0c3a1a141e78072829b02e46698b2c8173058473b89170436336c0b0814d01723cc44bb414d8436336c0b080b90a5e010405c84f909860e9c1b58095036a086c60f8cdb02c215ac2b48cd3092a07ac0dc820901123ca40a7814d0a36180c2c78c330d9a1a1434c8ead19ae136c21589208173086c66d81611cee02e210dc161050e0a6404a80c3183d06e626183a709ba1b6c36e86550d12330468a4183800a34520b0c161023f025460f80bb023e01047318e71036a00b467b8cd300c216a410d81631c02127c4b8879c82c305840dc8a3702c202540dc84cb0542010427e8cf7071a28bc24a81f7036a00b460f8f31146a349455e82b1055a082475d86db0bea195420581d703d2060c51641b9812a33dc1c68161052e297c04a8cf7071a010415081b5005a11dc0dc82090aa20a8223bc041010a13f424a877c852f058414b804103ee28a20c1c1830036057424081d5099e0af477a4297812a33dc1c68041054206d40168477052e0a8424a84f907423aec3708e0888ef1254020808509f21df2150ca0f02c3025467b838d05422b9c04a8cf7071a0a845918161012a33dc1c682a1036a) (q (ReplayFast.packedGroup 6 0x392c4914289861e04bc14488e3114a22ec491820d0d810a26491830f025e13d414487c9184a22da144c4f5025e0c3c13f828b0466070414488a90a72215a144c703004e1e7c3118d39051231346b4430f825e13d42d1830f12ae23e43ee88ce861f168c491812f09ea14641b288ef11c6229445d802907461324465830f076d0d96491833f12da22dc264802718ba17bc1b289728b4704bc27a89110a32168c34047eb805e18ca340c92311c622ec1d187ea8b47248c264827f0a5614643408923025e13d419f85ef0b46253242bcc090d9a1b5c313865313ae1d6c6f148538c46313460447db890e232a29cc481090e20ec45842898902121c41d88f6825f08fc097892309ea214c14488b3119e1f6c014816b00622512144c0250a7a14e414582890a32088c69a8d7b0b82128c2794853825e248c27a88b711c6255c01384c90a3201cc2f7897312da0d96311894d0b2a31340188b1309a207fc240818a825f13d4491823f0a7a14ac0978481091a00c40b5896f00660d944718d4111b90d961b288b5116e30246408e28825f09fc1458233038204bc41dc0311d3d1fa67438c24825f09fc145823303821fa409745a392da248c29c852b04c2097c0df81ff0492168c58985950ae6214c42b82d310c51fae26488ef08ce090c1d988cb061f1a7c18785f51d16235a3f4c1a9034a22c23f1c3a31a5e0eda3eec8b307461d4a3edc9531a7a22ca3eccc811b491f5e2338b0e8f93083447f47b3808a01a23d7c7d90f5e12e43eb441d96ca10745b147558eaa07ac598475581e619920d9cb6b0366296a362c6c50eaa2842298c53107a11d5650280e9140517fe0ef883a8baf17fc28f441987461d5220bc419082d171e0ee883a897f1f2457444178fd21f6c20b87dc896f12dc3f587e6896f12dc3d884a90f6512de25884b70fc512b658081df163111462eb85c70fe1076e58c81db14a51076228844d16c109a613484ac8837114c25f4419883a106420d888a883b221c20e889290f726f44c580eb13a121de58080f701de286a114c083045120360f38cb68cff19fc4068a0a81cf039c589458d8b1a1502134c26910f612cc43c480d8cfe280c0778a10900f14a404944ad90ee21cc25688748fd71fac25587b6900b2014406889f100e22723fcc7fd095621e2253c4a70ff212bc43947f98ff2129e25384b50ff50b760fe859905b90e061c083e28eef1b546a38db885b7164c3bb410b8216114420082da913711742c98e7a90df164c5dd48618c4e368403e42ef807e30a427e82ee909f0e8c6978da4856b01044f0806700d20ccc04f82b4907b316c041804907c91aee10b86ba90171494616427b874a09ea404c60504a1201e2578808900b201441e88070952202a41ec4b70962226a402c4b9095a12cc40243839826008c1c180ad07c9031e02980c68c9f231c3278c08902b13bc27581990945204e3528d9285e3187475742ef9a8e36b2176ccd51be10bae113808885cb0b9417582f105da213a175c2e5103a0bbc40942e585d20bac17288148557097c155829a84d70a741358d76907730dc61a480196322e3c0f28a3e8fe736f46a68ce0877733846a683ba8f9f00bc1c6804700d51d760f3875c8f9b118c5c247cb9cee2e72360c5070d811b6611f86d8814f029c67a47bb804a24fa3d6c04f18a913861d584e084e73a7c139479d83be32523cdc45f12551e5e3238bf08efb187434f8dee8edf00fc2da84ef09d608242478cc88d530e8c35446ad88a61ab2318c3ad0c4e18c40068ce08ebf13e475d475d83d607745d0475b800200145ff4757992e37da337c69f0cde1a723a8c1a90ea11d561db860b18411d4e0138d388ea314546e447418a76123239bc4c31b451cae29d852707a11c8601381eb188d1bce2c9859916351bae0fa8ec28dbb14ec04946db87e61e6a361c57310f91af60768ad68d77382c61384f7092a130c1d384dc860f0c1c0c346ad9d6a0ed2354c453076a351c23c46a3844631f2345c4f309da16d428f467b83ea083475f466f8c6e189c3754667808e0e1c72680688aff15fc34d404b9cca04a433b804b0456021a32ec4c309f63a3232cc46f18b118f60fa8e1d0c4618846268c1b19320e64179463981da2fc226ac3a11b2511f6020808885c7065c23e84a2820f041c68d42dd80ea188c3108c4d183631b426a42db875a0f5c6568db881431eec16e80a10f960b543e640a185c60b6c3e7409f813e028404140c5852a0312199c0850666020a2fdc02d19d201aa2fbc0ed00e10f161e280a7012517ce01a8e2e8b07077470e457f8c7a1964337455b80563b82212cd6318910d9e1c68ee4861f009429c852b04c2097c1aa81ff0b420c3a19fc33f11e1032e1d180cf0c5213240f58ec100ea0014000800700fa032c0668c911b010cfe19f869f0d3a17d430e892304ca0d9c21285498c3a07ac03a80e31a2510961d18923126e07ac2648ec10a0e01d42698007182d0d9e1d18923019f18747608007019d0cfe77689228657141c01581fb0bde0e4c69c4315809a0e1a182cdc50a061a7c69c865504f3001460842638d4a18e212bc03510dd05ae13182651c2104fe0b58d3a81bf00d460c402585160a2413f828d118a037c11f8025117e07d409f869f0c3a3174455413f804a143c6fc412f84021ce206fc025025e037c10688ba81bf) (ReplayFast.packedGroup 6 0x2b9a256c187003605942ae854084bb096c12e80148873064c14f441f8ab22f8a1e1c4730ee50e1e1e48df683370a045074197832e066c0114331873a370a196cdab053e0352188c36b08022f0a083c0e51972041a173c6330c110b961ce819f1b5e0f5c229869d0d421a14355859b06f600cc258806501620ffa0c5c04d1af608240c5838a858f0e346e342a18a0e313a149c0f103fa01d2143ca1503be2822132c28705260d8a0e0c285052a070212ac0f30d01092628c824884830dac1204247808e0e120c8c3a90edd01860f282a080bf017c03040d1826203420c0c669187505f61d485c6801f0afc00741738a1e01b20a9c4630cdd05460b981810045053e1428c42829b085c04040bb830606c2034c0bb016200bc00e838702a2053c0a9846f00d206440be837707860da4395855507a215742a7809301ba0cc4161832d088e09545f084ef083e3014123814d171e10e20a6c53916360b943de82e7029905f6017801d00d205f42bc826501260f14294853b088e161c2de8331062219fc034848d0a3630140bd80a1163212b458085090f890996149826501ba024416383310586122410285a508722e3c29c8b1b166a1ee417387bc887328641028539100215cc17287f10fde17243ea4387803a00bc21c812318f6110c053838700d2199c1bb872b17c110e62208265003a02ec05e802f00d21eb40d780a71b16024c294853b078612341bb419184ca007405d80bd005e01a44508191088e380c05341918176099405e802f003a01a4450846f0ad610e45fd8017035e064434587f90b7e202c1bb47f98886111c23783690b7d0fbe411882107de20a23fac0fb0fd7046c06e47bb83ba2c121fbc3f70f7603c407a8a108fc7284c6da8a028fbb1fe443a47db844231823cec3ad08021e722d1c4fb03ea168c10880011845107e6ba851f09dd0fee2fa86b308c2164c20f8c9887ef39cc50243f587ea0fdc1fd88308fb32d8c22d8b608f93077c515428183d62caa13fc281050609fc14382851b111eee3dd8f170d02295a3ddce731459068e0f581a31d810ca61c684a2864f0ca419380868cd3025c18c866880db01b403a40f981f232a234dcceb01111a0607a8a0a8cf70b8c011466f874619bc1dc45c783ea083433d84c9000a00040e78bf71b9514f626485ee83b317fc2e381d9149114e629e85388ce711843ec8ca48cc3116c329c3a31e3d193632b86a51bdd191626489728bb3225444b85d910b518fe6c28cde8c67138c30145cf9bc618fc6d245478c3a1a7c40b453f83da34e229ec53d103a171440d453d8b9e17244214539908e207c2ec88448a5707ec01580730c3e185c24381a70c9a002c48044dd89920794268449d8a1e1f8a18fc28f05020702160c31f05820454322867287e311342008d4a87cf130c1d181eb042e1b7c00280010c66345213cc4c304f10f660fa8c0b0d9a1b5c31389d7182a00046f143b19a3635347144231832207041408230874f209c36787fc80a3014424e83868373125410781b886eb116c338409d813a030a19fc4c903d21982187c3570c010a2e2838e3084f707ec62e427989ee17ba131c4611ba509860ee82791bb9097e0478f1c815b02b4432425587822232124c3610cb10916261827a8483132c1d3869a837f085c01581e30dbd009648880250307246c04a81828317132424783a109f213720c1c33f117d009601288bf067e246a012c911025e14f41458025044635ec25184ec82d70e3c1f840259222060c012896b02d6248a0c1c183048a0e3a0c1c245076204bc491818312ba25ac24a84f710f1060e09781618a0e1daa097c923117e07ac491818304c605841208d7b025e06fc4ae412f825e146c2e1818304c605841208d7b048e09241d880950d02009472d8375061e125429f828d07ce0094098825504c2097c0c588590ff6219c424885110aa07fc2b3823505a60f6458b418b8a5614f4246818b061e1254439437584c6060c04a8161048235ec1c7430f86ea23720c5c5390a8e1f6a0b5c0d10f750586097818302d600941228263012a1a0418788a511ba39a40b08687119617d40c584811db50c3e09783b104c6060c04a8681061e20941bac54711690c3e1318183012a0e3a122c28d009a08dc408416b84c6060c09783b10a5609fc0df895d02d635ec18a8031048a0dd44a6857b0fe906fe1318183012a22dc34084c309ea39a40b08687129a17d4646818a8307060c471818311fe1f24340826309ea085c0df894d191e195c3118d6b124506fe26581b5037e248c18781ff09022c4c26886cd0ca6073c0028cbd12c51b9e3738c5c8f931a040c188ff11c622dc01383af1246130c76c46cb806a1aee10b8d6c83071aec340892304c613d419f86cb0902060c76d46cb9196062e018883b048e062a35dc33f09ea1aec4528e3111751aee491868104c61aec3f5833f117623742438e0b18823b6a35dc33f124622ec46583670d762372340c12f125116a6243864e8b4708441d78d3086cb0c2c0ad430f805a3a7a131c12f0a39060e6268262825f04bc0c188f08513033c2d44183825e0c3c1b2820d0d020a244ae8cb30c52187432a89230306378a144c30f09ea04bc14483650b461a0610689230746132433d80050002073c319cbf71b65168e10686cb129a00b4319436591c622ec49183a31a5e))) (q (ReplayFast.packedGroup 6 0x4fc1bc815f023a28541a0803f04fa06d40ca8425093e390c22d86a50d3a1afc31386851802346c6dc8209020a0f4c4b884470b56129428585931999129650a839d0f5a2c6a24fca6d14ee142c6b68557041225c458b4425823a06e41bc815f0a3231f41048c010c4e1a740c882a79c8629b213ec341032a28541bc815f073a0dac45388a313162194264845b1c861a7c352869d1a6e1afc313868506fa25fc6008d1b1b72264c08d8213042a0f4c04d850b0b26111c08a85ab0c8617a42f582a704f90d060ca811d03720de40af882912f634d44c64195942a04fc0dc837902be0e741b586a9093e100475b411d823a282450a8d6f0d4a315c2878425091e06e40d4819514261a2c10482870471047608e84a50d02282208ec1b906f2057c09f84cd023a244446989f119b2261208ec50f027e0de40af81b9093e0e741b583b70d3e17d41a0811d0992077c2978c991a6e21e44fd411d8082319c6c389e11afa398c08e8eab107d0d0628783b70d3e0d044bd44cd827e0de40af81b9124627f44c788ed19b1129609e8a4e893f239c472849e868317d426481df0682326463f8992893f27e466c898a88fb101c62841b98372285a1a0c98b1b2e2632162c0fb058a03720dcc37902be13340dc83411c521a3434f800b007e195440d89f08683294c31589fc8373147409f83791aca06e401680411c823b1c24f84a50cf611f429d829506811336266868d007e27a2266c0950d1a3594019898f12ea0c744c641b9930a06e44c7442d8a060e742164495803236fa216c4950c6504fe160813f140d10ae2888c6886ff1014266437d88de1ba2160c2c1027e285218ece290d3a1a1435286e10a0e0e7424a84c30d1a335c26d842b03590b062838e2903c7121c34f85f509b904fe09f81e3004e35447608afc83c7078c1be839d06d6390c34f869d0c3a189c60082c101da34dc0e4807485830df40f18e430d3a0dfc18e82c102620f52160c37d03c6390c34f861d08b604fc1ce8afd1d8207ac3d6800505810f563428db907a6189c68d810510150dfe1bf86a903c50c7618e81e3827e20940f1437f827e2bea18ec2ef06390df61be813f04b22bf21bec6a903c604fc4084259873a0dac2838e2903d6132434f869d1a7219b42fa8655019e1a140028001186613446c0837f06fa1604242848304b215941ea41e3827e2bcc09e81e2863b04fc57f41e383c604fc1ce836b063a2e2c2838e290d3e17d40ec842c863b078c09f839d06d60de428a8da90d3e18742c181dd1bba057c036800501ee03b43fc8b431396361c55441e3827e2bcc0ec813f073a14546d48d3900da1a7c002861d0bea19545cf8c331b02033c68a885905c20c7407c413f8b92078c195888713ca025409f8ac8911718146a74887873a14fc1958bb2827f00fc09f453f8056145429f4879940239644f5487588e21dca439c1eb1c39204655380951391078e0f1881090cf1184285865290cb1aa44c6481180562042431c46301e6397a05fc599017e0d7a3b8c3d70ee1216e015845b1c4d21660fa8e1d15f107b60f6802b0a2e11843294857890237da339c4611b4a1a7c33983fb070f12041c3417383ea05ca207c4d10b020efc2074855880211346428dfa90a3025454546958d2a2c321e1c515078521260cb83288f7b13240f287bc908f118c0af48458d3e38a2421c36b1a31209641289a88d5b0e74356483b8bea13247278d18905302544f44825812a29f2405c80b088d208e2cc84631c1a1a7c35985f518e1208634f869d0caa189c6c08d1b057a3bba290c4011a310dee2b2856706f5100e2018520903f09640e9481b841e345a266c4cd0cd9205e00c8d2a8ff701046c78abc8fdf341c011466998c601d20afc15f15cd110e77485951dd50fc60ff8f0682bf0fc4334809502be1fbc53d839d06d61fec2838e290d3e17d42218aea8ff72dec3548e4317021a743138c01041231843fd444383d610b668c8c33082a01b2126c1ff0499057e04a839d06d627b40af8a370a0e38a41d884c90eee1a7c082866d07a610b451a85bd088520461ce837482bf025451c82ef13d904fe015839d02be078c09f80728f93142c3e440b98e6a02e4396480b8b6a1fee23a86e88f93118472f43f195c60fc4577850f15d607741ce836b1c52377c036869f000a03dc3fc43f1945628dc1f887c5893a27b22dfc4c91d262ee43de43f1946616fc4c08a2b146e1fec3e48e290d3e19542fa80410a1e00bc1ce836b099234641f88c99080e28d451d8ad10b6a04a404384470412029c3e281ce900316d423947fb947212545158515073a18ce73f86e10c651fe632a85f51d4e033c68c8d151b02105410580f88fe31f345bf47ef95e20bbc53d47c582ba008a130c61d0caa09823dec50717e51ee61d187ad8a0e155a160c4c9073a0dac1da869f0d3a195468c8d970c4e1a140e984051a3636e404d82c08d7713e435d476f893a2c62340ccb30c4e1a7472145578aae0cfa337c50f1a32366a1cdc011073506e628781b88cd316fc4d341b983be06e2319c6a51b8913c62b684f08b93078c53345bf95ce16fc714869f0c3a3b7c5024587804e161a2dfcae7146e01bc3aa8a668b7b339c22345879aa23b022bcc51908e9156607b8b3e8aab142c637454f8b32134c17a8eb28a8300e41058c06868b0a941a2453986ba) (q (ReplayFast.packedGroup 6 0x373c3c842e9885a0ba215dc047077601445fd806a817b06dc1378351017a0aea217c6630f46006a216c42d085e2ca2216c46d0f9a115c5bc413f827e10b2217c44f164d04fe09f87ed0bca1f4a09fc5e7027d10b63f087df0bc61f42210c44d14ed107620e84591d3910563c087850b8a1e0a207c7670ee6174c3bc434b8bc217443c442e986962cba16fc0a116250b5e30488010c01006600c8e8e85ab0b5416b82e905be1d9216bc74305ae1d1216ac72f0e520b5439843b181060ccc1d843d584ce2c4a027c051009d0f3e08c804e879b17641e688990bc6217a1e6c5dd0bb6175442e43cb8e6a114439943bf824e0baa1ddc56f1cdd0ec60978d7b13c213946fa437d8f2621041f9883486f714543b541a796263bdc0d38a6286f316d42378606819b03341bc84b90fc90de63f684b50fcd013e6ca804f07090d2e5f487f0866b187c30b888486630e7c21a83b4863b0f4c218400980122ff2177c3a310b504ee0ee813a85530e8c53e427d8f9e06ec14283e080e71d6c039425d871a32ac6228051181909661cf83a3157107de11085b7069620220e5c537012507261e683ca838b00ac57b41a781de288209fc5e10fa9048e0918c7a827b03cc3cd411d894e1f72066c7b50f6212cc3db408d811a27340d289c6811b06a40d38b8880770a3c14f8334802b0474046858716620dac1ce811d011a009c01d8015011a359459d406f804e077469c401586d60e7408e808d004e005401dc06f03d6132476086711e1a186a00ac08d073a033401d80151b2503360668379011a0e7408e8d5b02be01bc54580ed0df6045c56e40cd823a023401381f71615023609f869f0c3a0964046813d023a0e741b589b3019a07ac76089a500ea00140718820827f023409e8e431365023612c8e29027a265409f808d04b204f41b589b90c320c7413e89a5136a038c33c40d786ba26e2046c13d132a04f44d9808d0d3e187412c813d023a0e741b5837901ae21cc0af40d79a6a1bec08b89bf1a31033631b861d01da101c69b85f700ea072c00180d6811b023430e869f1c52023430e869f027a36a44e74097934a03b443d408d84b20474046809700e60004066418f81da2692066c13d023a0e741b589ab132a143c36a869f084204f4071811d06f2057c07289a50cf21ab44da409783d60472046c37d04b100ee08e803b073a186c30f861d0d0a185c34f8de5120212bc1db4015823a31745f8802700760e741b5869f0d3a1a84313868504ba185c6008d1b06f635fc4808055031e025c19182a9039207143368015077e033404642e1833e25c212cc13d136d04fe09e89b280df01bc08e413d84b204fc1e7813d023a0e741b585071c520ec4435869f064639d40f58d39000a19542fa8d19019e30cc6c0841501f30b8407c4259823a0bbc04a83cf027e04f454080f704b104fe1ea803f079e0bbc09e811d027e0e741b583790a0e38a43bb886b06621a7c2b38209092617d432a842502be03cc07283bb03d613240ca8c33081e3462212c1b512e10f5609f82ef03fe0f3c0718095036a04f408e839d0a0e38a434f85f503d6132406784d114f212046658d12864311cc39942ef87aa04f4714869d0c4e1a142128a7f18020bbc19086a904122c34247868b161110961ea813d1c521a741e7813f023a109412cce290d3e187408e82591d82000435644258082244c488836b06f203cc0af8cd912ea1a52210c13108250f561e783d5027a143c36a8131023a04f4287839d06d61a7c209c1f50c3a01cc00286550bea3a9c6c082e10ff10f561bc815f07aa04f42878c7287ab047409e81f50d3e18740398001079e04741bc815f01e61ab412c43cf827a0df430e884486fb10bc08e413d86fa025409e82ef15150df609e842d16150c1607b8b00854f0774182427d823a1a346b380011a8904f61bc811d027a09f478d815f027e3c440da8971041207fc72a84f5012a1b5434e862718022a2a13ecb3b027e04f404a81b506f209f40af811d027e2cc45458e430d3e1a7430e862700ea30040f3820912e22c6213ec13d012a2a2c01f87f302620e7459882a7166d04f6585813d161609f459d43419516249466c427d823a04fc1bc827d12462cc4545892501e60d0213ec11d073a09f21a0ccd902bd09f628a81dd00d904ee106813a84b7079c036411d823a096c01f868d142d047612d803f023a04c43f9834114de29b413e8e288683047412d803f0fe6284c08e813104b60e74153cd4304fb0f5434e425b93d2284412d811d06f204c41ce8d430d3a1a146f28053071e1a8430b846304fa11cc69180b500b21c94258876c84fb0e3c3b4425b879e04741ce8d430d3e0dac4be825b1412010408e839d1a861a7c359846306d6145450a827d08423994501427d8bea104a12dca130a4228520dcc597090a133a0cac25b103d06462b185671ae1047608e827d142a06e40ca86d5054e13d428581911c8629ca0cac27d1426284434e819500760e7450a811d0d0a36e41e984c910c2112419086271a36041422385ab06f2057c1be86a50d7e1a7c2fa8a190a16164c2f484a9099d04761bc815f0372047413e8a131a6a27a213ec6a903720474356803313aa27a20cac195142a04fc08e837902be0e741a0803f04fa06d4212849f14e61324774850b0d3e35b42fa820912e23aa452b449f873a) (ReplayFast.packedGroup 6 0x19f43208113053a01d450a429d81da2852134c31b04d235da136c401009a0f4c6098c3d0862008c082815d0dea3044104826c84fb29bc66889e484db0c9411d8e191ae609a633e86f90b5e161466342478086114c15341c1909e2a920c9c5230a6105ee003852e82d3010c0bd816902eb0054506416982d205d42af417b82ea010c28782a7073e00540c9817b02be11640dec63f15e905ee0fa804302d2143c023838d02f632aa0c9c04302ea0a9c0c9815f0a1e07d41cf8e47032f005458f419383ea010c0b4850f008e0e34672817b992e176a0bac04302ea143c10081d90e9905d6153804302d205d40b8850f002a114c6d7869d02f6213c4fa417b91c211b453085c914b505d6287852082d3010c0b4850f097105a6021816902e905e6681883c82eb0e3c27041698086143c153839f02ea11246d2816902f2262c0d486a518ae077c69782391d0e27e20bcc39f0a1e11246d2869f08021c3468c4169873e369434f861d03ea01d4098850f02d2378a0bac043054e05c4508839f0a1e1134200871b0cdd05c61cf850f076e1a7c09881f500da34e40b4c007082504761e08246823306f439c404380862caa046c1dd1c1d010e28482a70b9a010c0468119023a2c4c0f98abe80af0d1402b411d83be26c40d482d102d204c408e874d0e7e05dc36787630ef612140b889f7006a17820b8c465184a0a7418b826c823b26c43f48a0e82330a9c021808d00620e3c4d881a90ffa07043d083e510d204640fa82c2823321f43fe83a704d2064c3d386da811b142402181bd011a1cfa021c5090085035607b80d48087010c033838d008e077c08c8df7070a304c61887cf02f2209a08cc38d008e0e140238c1302fe3112033c38d008e00bc1c28be51826065c03383c100ba37da033c53304f901165de839b1695010e153804500ce010c2ec40d5983a1562021c02f1c5a0f7c1f28c131e0a14a429d8285052a010c2bd832901aa077c40281790ba620ba06ace2d07a6077c0ba85d080cf0114153851100ce046406a8063023a1ea43b88b91090e1eaa08ec511040220bc3c983ed1069046601783df07ca304c2948285052a010c33d857b03762012033c045054e01741ef806700c60462033c2a700ba0f7c03381198a22035610087f7106a06942db40678a2230bc1be405d8a521d02022c2a7008a01740338df7023a17ec1578daa80cf0a9c2e6804500ba019c2458a0f0f4a3c1406a856d1c0211b42cb85be80cf00bc03385ac80bb00bc3d0811902f605c402e83d903ea209a1eccd0914b1017605683e4808b00bc02e8df707b2011408ece211b5501160358045023a1cac25143d9805e1e8402e81199bee09a43958ad480bb0464293847b00ba0f643d280d487b3046429d83df054e11ec01780670b7e120458e8a0f038a0f646f1861b0c4e3574596405d823211ec017805d005e1e8408c853b07be14441be42c387ae296208cc02f091a14a42a683df0232172c06a41198a2210e41be805d833e1fec02e8d8f09da168c50740dd82320b0c06e45e194c61e744fb45c58b8a298a2d6c5ad141d16fe2df88688bbb121c6d845db805e0e341bb8c450e9a199c0bd825c8bb31dc458e417587be14a429d81750919175614283e482eb3c141f28285015a15ec0ba85d390820fe43c945d1905e220c0ba8e888b9b0a9c2398b27089614243b945cb853e10e43d942df861a0b7a09ec4010279172627d84c30e1a38aa2e2c5c7158116fe1eb8ab48b6f0f5c5c840678082019a2d6c5971509168e54285a316590df6100837c8b2f0eb42e3451183de07d452142a796122cdc1538b290b2e14442d6849d13f516b63cf8c5f0b01165e5098b29054e165a2d5c3bd0a031a7c30e86551d0e068a153cb29002a14041538bcd14ea04ee36c8acf0a2a04ec6d642a78b560a9c24e850f005e00544fd8ab903ea011c1c688270b5a304c011817902ea1f3c6d58e211bed16b600a838515710a9e00a86d914ba258423682a68b5700bc2b18047071a2f942b2c3851a0e0e0a2b1c01514ba0cac5ca4501966e2ca428085630aca165e4da81f50a1e06a461285879bda1b4a2c0c77d0e0515962b28a9f0f3e27122b2c5650acf0e8c2e345658ea2267a2b1ca350ea22632280c50116510a9e34182a7179d157e0178047071a3752280c50f0a0214861c6876a8a2312744cf4501802a2c82270c50f0ed5137e12c85c71571136e0fa84cd8d6a387225cc47308361dca25acc631c3912ce00f83828963195c62b81f5099212bc1068ec50de112be0fa84c91d4e083475189728953121c0d285090056193a21bc20f03ba09844ed400f83ce003a18ec04d0b5a0e7c22b869d063a138434b8209091e1bd421b838a894f0e4465744a59cce10345a9431d809a140422b83ab0b5a1a9434e84e10dc21a5c24784df07160e6418e449f878a1fba1fac22d0eb10d461fa835081bb03ec06e44959cbe2ccc0768ade88a3114458f434b892a0d2c3c085cd0f0912563bc87750b961dca249c02f109110be5f6842e883f15bc20f41e583ca16fa236cc3919b109661ce8258858305a416041a38992068a228c6bd1419113e22780f701de287a227ca55169203b45db443582be2da2216c1211d710cce24a855f1d9e33f20b6c04101060ccc01682850532027c054816d16b50c16525830517490ec602683b086a3))))) (q (q (q (ReplayFast.packedGroup 6 0x23458240f9811a0e2205fc015060a2e9a046c1b701f205fc05f801f025e13d428f8be509c62a040508267011a13b44fc855713f90236543808d033e31120f8c39f051105fe0bf81b78a3a007a0bfc0bf01f2007c097851f17ca138c3b780a103b6099c101838d188a047433f81010f7d04760db838d008e0e1460983bb00a200bc1e7817f06ee04741b483e105223c8a050cbe5008e0eec1c6838500a200bc033820708de39641ee8445020216e41a682bb055612e405082cd05cd02fe07c8b1303e627dc560838d005e007c27a8ac301ee07c403a86230c42313460d80be83e72c4c59581f3141d099e1c68047070a0f742dc82c283e707cc1338075090a188a07cc01f0a3a03e41be827d002a127459143998b32116c154437d941e03e607c8247002a159c54140f9889e2c4c0ee801f0a3e13d407b80750c361a1407c835f073203542258b29150a116458e40f995862f0422c847917b902fe07b8eb10c2202fa046c48d1c2e188c30e8c570d3e37ec0468ace800b001407c8d808587011c1dd802d058507be011853b02cd07b6230842083b7077c3ae81da834b06942d4401f83de2c2c00f81ed071a0df428b85c30d860e341d941ed83da007c1be8517005e170c17a8bd883db007c1be851703de170c0f68cdb08ce21d20f6c01514be2aec5cb81ed178d0df659581ef803e170c01781ef05ea0df42858bd886fb0df458243b397de12e43e7437d803e170c01781ef09ee0bd65f786630f462fb46dd42a98a9e0bd41cc8c85076507be00f82a903de170c1be87d70786293c36c89f1074628f428583b90d3e17d42ff85930a16121c26b43c3855207bc00f85c30fae0df457986d90a1607ec0158653155a164c01581fb1ad62d9c6c2437d855207bc1e182a903de0df415481ef003e170c3eb850b03f600ac329801f0b861f5c00a8aab19b621d2154cb0503df0aa4270801f0a1a07bc522859307f60e342e1857310fa152c43f43fb802a29020f7c2a909c2007c22b86d903de14341fd89f90746119c1dc86a50c1a14340d28573090e13021fdc38d07f61a7c21544578552138400f81ef002a296c2aa8487194e1a7a1fdc5f508ae0fea154c01f09c2144429086d90552159c55342a98a420e3436c801f09c214441544521803e1384288801515e9144666f861d0d3e143463444ed87460e7c4fd42a983ea0aa433944e1803e13b427044f78a1a2f62270c50d0b862e642b984e10f461e02276c01f0a1a144457b81a50ae6121c26086c7194913860d285dd17da203a25cc02f0f41115e1c38ca4854f07ac77041a788ce15cc2a1842a8227115c6d24045802a2a0a00fc1131616044c022804314122c3c1b78911008e0eec0d3838d070a0f742dc801f005e2444586827909722bca089c04500860a9c4918247167a0e340238be50776336c0d385b91c3e2a2c28a8113167512e601181af00d2205a153c045008612e40ba82a719b6128a153ccdb054e12744fc44b9808a010c66d8567151e010c022856709620a9c66d8a86854f0e34237845b054d12c600a8cdb150505ce24e89e881a7046c7684009874605ca001c0ed01a6000c00444a3893a2802246c1f30a1e11ee07b835f04c30e4c0364045808a2c120d3c46f071a069c028812317f501160228a0e834f16d4023846f071a1f3c1c280510c0a0f741a64045965e010c02281a704c22cb20d3ccdb150901165958045008616d423781a708f6010c0228cdb15822c4c02181f51cb212343118ef700e9123658984858a1212c20d3ccdb089d011602185b508de01140d3847b86b20de432c86050b3e1e943e741a7962607c4021804504060e343a340459cb2336c0228ac317822d5c0768cba808b01140d3817d1639069e1ac86590b1e07d472c8cdb152603b403a8623189a1424753404583ea396466d8b13034e11ec55a8b4b00ea188c32b8045041a2d0223dce59034e07d466d8a8508b305840828c76889f2f5c5d58bbd15820ea42e24439802a2f22136c0151649098610883af0996077413086df0c5209b2219c44d089e397a0b0c69900e9010e0b080431615104e5d7801517510e261b78b0486fb00545c342a78a0e21b20b0c043141205841c482a700860df21ecc4c902f63b020b0c389008605821e1c015149505861b7838d02c10cae1958b86874f0e7c6fd869f019e2b4a1c4c04316090df61cf84530a0e07ac1dc869f0c3a31744d5437b8ada0e221b7c01516050d1607b84010db22e8c22585590d621ae434289d70a8a166a1a0c4f719790c1600a8b01174a0c142cc88548637123c18a42c3835e0aea14ec6ed0c360dba13ec01513e909d61d2827484db000460a426988660f4c0c54169873e11342008dfb0b9e1a7c0038d188137297c29f8b968087026c0b48043048f0054591409b81360e341bd804282270844425407387721a74313869f0caa18741a081dd00e5026e0218169022605a4021809b048e0a9c28a8b19073e0ee434f86a50c3a315c1348a6f13ca07c462e4269809a2c6470b898f0352076c546409b808605a404d8113942a26dc3cf8a8a8137091c02183c30086145402182a7073e091c1dc869f0c3a0b440b48a150c7e2bf4018827d03ba10041cf83b90d3a1a5c35286e118ae1a7c32a861d0262013403c826d0716123c73f8d7b041208ec70c826908620cc404d83191ae6) (ReplayFast.packedGroup 6 0x1352014c0390052023405f41339ab2187434f82a0817f285c5788d590c3a1a7c0a38d92811b00e4703808c81372fc43aa8c5c811b05d401c802902be211c11180271ab203cc039c61f0c42185c32480b5067a19d40a240298052285c039826d046e376459c8027073e1134283849480e701cc11b8beb1bb238f434f861d0c722b7a039c01517a501261cf844d187900a60128e070df634d408b8049011a00a40398a5d11d228941ce8d33013607fc58b40738a0e1bec08b8e07073e11342008dfb0d3e1acc2fa807303fe02fc23e884314a902fe19f8a1c80530094024808d1a6a381c05f8029148d02fe2838dfb0d3a13240148e371481023637d8117020a34d47038a5f144e023453a40498df6045c4ea8049006634d46be8e07044602fc09a81330a321a8c2788dea82670054013850702962f440998b4e82970054013839f072e0b842194135802a184c62e861d0d3e38f42b140bf802a1bec08b8d351c0e2f345a882f10c7100e60b48039142e04d459d4039807205fc05f4039829600e4012817f02ae00d41d185191c861a7c34e86a10c3a189c30b8bf10dee240407b8209033e093458c4157806a0e8c22d8e4319c61a7c34e80b10c3a189c31c8bf100fa038c07b810516320d540ab8add012211c20bfc135029505c60f58866829700e40b88a150296170c28c8361074600d428383b70d3a189c03e869f0caa1b0410481310992284c2268401032204440bd852f1bfe1c540cf824f046a075c0ca414b88e207b428383a3076e1a7431381310992052c0bf87e282970e8c3d686c10a0e2c6c58b88d511b2052c200818082ff0e8c01a83b70d3a189c03e810506aa03ec0ab80b11aa605ec5094171942a05fc01c40918236392431a82c5012212240b8417f804a0a2c0bf8a0683030e8c01a83b70d3a189c03e8323042634740038419016e06020bfc6c10412318428383a3076e1a7c2fa84c903721eb436080350d3a189c03e8323118623045058a1903fe164c2b9842f09a6133c0e3848102e2280c0868d37000e1c743898dff05f60684388417183fe037412f8e4881df03bc0f4839882d32a2c0b489e8826703b409940d583fa03520b4c0270a0e116c09dc343077904ce2308593094e1f22097c4c906bd00e6097803915de1a4450a40399542118c4fe89051212009c6ac80f30c46187c310861d0cae185c324869f1b263a9405a833d031a322c1c984f5028a002c01c803706720c64151819f04a608640eb81ce825f04bc0998af10d22285a099c12f026604d61d1802703d60dd2099ca0505161b046a48209140e0a843508617027604cc09a8059033e052c50c851907e209520a5c5070b26069a09dc2a10d4e192c35086170a0e118c0c680b5067201640cf8251049614640eb81ff08ea0e642d282db163504be09789e901e629ea097c9e917e2048e30e869f0a0e3a9205fc03515fa02fc721411d874211da087c1f91045036601a86ba8197100431840bf8c16306204dc1e907350236203844d109901ce69982230f31019e6b5861d0d3e188c6268507090e3784706404f8a0e0aa200fc1eb074604e2004ccb11a9a359a001c01f011a000c00480670a3e05d4097851d04ce013a033c0090006023400f812f09ea01cc02386d9071a019c28e80bf070a0f4c504809b13f21274537409b89da284c2268dfb0d3a1a5c61e89e9021e12745134073801205d40014009803e1474001801f0a3e023409784f50136002403986d904ce02fc58580cb155a2d141d1828881970e9c584407380120dbc00140098006026c00f851f011a04bc27a80090db2099c05f80cb02760e7c2298072819703640658567158d032e6d7869f0c3a2b6c0658a8681b305a42b38a88817f0e340238385182600bc08e80d88013000c00a809b0012245c23640098006005400f851f017e39641238451001212c205fc003002a2c8c001801502e2137a04dc08d003e147c027809b000600541958ba8809f011c1dd804e8137000c00a86eb003e00bc27a809b0082361c100808518ce11443948209029627641ca409b80060054375801f09ea026c09184b10746116c05f41239726156c55b409b802a096404d856308a6005431f81c0817f00540de40038006283a027cbe50932138c1c68047070a0d64017812f00ce11bc1ed84450b3a048c02782e7056e0aea001c0bf00061b6458e4003960a007c28e817f017e023400f851f06b200bc09784f5000611bc72c85b504ce077455a8bc1177a2d2c25780ed041a163c03a83950c06188c0cf82af189a195c1978c0880072ca405f801f011a05fc0ee812f036e2a141d685c717ae000c5ab41b7805e2c74023838d070a047460980d981b20aea0bfc0bf04ba2f042548b90817f02fc50740f98c36389205fc01f0a3a2c1405f8cdb165202fc63381050082021410481dd1b0e336c1b583a5094a03e4236896912ca16c449a40f999b6361c252801f09ea2cac68f848715ed02fe542817d1655000e08780028143005452d408d803e023466d86d909ea02845808413017e336c5d58a4d175a07a41a240a1811a080c6c381db0cfe0404394408d803e147400f851f01f20234580812f09ea2f94271817f0142099c0f981b7141107ce08e8c44836f2c040db8aad17662d1414e8bb0836f1d74580887700ea188c30e8c4d0d3e37ec19f8bb482ff)) (q (ReplayFast.packedGroup 6 0x2844004809703be00246bd82090352025c28780de8137026c0044101812e00240ef81a90a1e185432f8c750472150411e406f80de010a06fcb6d1d4901be1d0850f063a044a02dc05b00dd025e00a8b23012e26da06cc73909561d2a04bc09700122a2c1d1851504ad035e119822d0a3a145420540c5841e27fa05cc6c50bd9026e11981d9040206a408c4097801235ec104809703ba285204bc515184a2852048c50316da388a00fcc5d0c3a1a7c28a8753077a116c00f407f874601fa019c45b006501fe1cf899e80e70414198401f87460e8456540098012007c583405581ae26ba004c01f001226ca019c45313c5002600480b9012e007c0628055044600540198a9b02be0054013807f1b8100ce0af802700e604a4044801d0066036c19e80e319dd01ce0af8015004e06cc234807317e1015600f8009012e02e406282230dea024404d8ed504461bd404d8055076a1a7c30e8bf11e362dea04dc10502522bbc79380b508d21e5a048c0090172007c04b80c50122106c28383bd0d3e187404d40918a0e2bac23483bd0d3e18740488bf0818b00547038bc70df6045c69a8e07002a2f140f88b4c8173025c004801f0172009c0628ac90cd62dea062c0270a0e031454e84690275034e1cf8a88818b009c15340b99662009c05c850703d604e47708f148173009c28384c903d63b0477089730c3a163c34f824908562b3204bc01f1421024611186f502521b12004c01f0012065a03fc69f0c3a3b045914029802a297a004c009003e2cc4014802700fe02445f385471d810246013823716fa11a4760861d0d3e023628383bc80ff1584014ca7101a228cc11b8dd914da288c2068c5b020a29b427c83a1005236bc352869d0dc21a5c1344009803e2a1c00f8009166501f62b7837a80cf187c30b80de80ab114c2348b808053114c24b401f8052007c4d540359c92023200fc01f00520dba00fc029006a007a024c48904e500d603f8055009a35ec62d8105006a399404b4035806a11cc033869d0d2e01241e9838b09ca13a403e8042809301245b28a5102662ed203fc055012201fc63f8b0e80ff01fc131409180ce01fe34f861d1412009c7608b0a80fb170c1a5865b081d019e7528e3d01222ed202ac06700fe00d4586807d07420ed434f86a10c2e02e4003800d00a902e61d084cb1a6e2b4a04bc0fd0d8a030403e871e80ff01347328067083a11cc060872700fb02d45714067812e2c2c28e8507009a045c662806701722c043fa82c500fe08ac14180c5033201f4587858b0afa20142a984148173282458680270681019e08b804d198a147428380430b8611842c980b90b4a03ec03384a10a4e14d205cc5c308e2225a04bcb0d1ace1a7c30e8ad30c72282203fc31f190501f623780d280cf01341c58c1301b5007e014801e806b118c3ec401f803e282401a8aaf02662a5a01ac3a31ab62b8a00fc067006a007c5578a91024618e200fc01f017100d609889f114360e8c01a840708b6390c34f869d0c4e01fc03e810d0746294c28380971a3102e66cc8b46812f001c04b406780ce02e45048a7f01b2009c72c8b0f02e22c2a06cc01f176902e605c8429161602440a840b9880211341cf8429026227c45298035012237ec34f869d0c4e01fc2f98111099234640bd80978e161c3446888cd0a3e175c2e18709046a37fa048c4f50a16010a033cb0d09fa1b2c53f40298052019c048401181da101c0084091802a26ba033c02900ce381c0148067004a26e404889b701a2269a048c9b9046e37643e580911af60a1408089b7078a082402683e1012e14ec35286e10ebe04d418d4097874215444db40919372376411b89bf074219fc04884f908b626b42cc84230d6e313419f4091931e2c644e080970023132c0f382bf002215fa033c0b901b202444be89b9028e26dc0ab899700ce26640ff81eb0e9a391c70e8519072218844d18c1b05e5055e1d181eb1c8e269a048c147004a03644be8995074626dc0ab80910c76033c4d24091812226a401581fb0cc1055e4db89b502a337ec34f861d07b103660a380d88297141c58c41478a0e26da06cc0d912f6266c4d0812181ee0d7c0fe826081b326b41d180d901ee0e8c12d40d98aae263a05fc33f131d02e64be899507ce26da01cc4cb037d00a601480d90072009405c80250072036405f812101a215845024121804a00e406c8121017e03040268e650d8a03f4789871e8243009401c80d9017e051c0688c5b020a04845764147804a00e406c80bf08e6106c0608f130e4d02fe11b87cb050a13646ec8d7b009a04041f0853b182608241d080bf026a0c54247875f0dc2204a080c04d1b8e0e2c2508ac50a76024c1b98022817f08dc6ec8c5b020a0e841e98a15017e04046c9413585060dcc1b880231c26059a090c4f91bf61a9434e86e10d2e062c1e9804882031a7c34e861d0d2e2fc40248a74817302e41d0810118b6364c08283f70742132c34f869d0c3a30ac5f88a02820302e41fb810318b604a420d8320817337640268e7105921f2c1ad8237074219fc080870701722c5c67f868881731cc4397828505aa0b4c16c872d01721cd413881510396169a06cc1210ac203644f44121874213f41db869d0c4e32c454540bf81da2b72046c1210106007469186771e461bbc29b842c807305d412380270686) (q (ReplayFast.packedGroup 6 0xb5a018c00900fa00bc018838d008e0e145f2848f1a0e0e0c004801f00160254283804f13de121c3de81e50da208243578c61007212ea027c3a3009d01f600480290306002c017807d036a07fc212803d085e088410e80bd11863b5a03ec0090052060c005802f00620e340238051070a32ac03e8be517f6037424f40319422002404a80910c1e00c44fa40918746116c027c243140d00a650a8a0b001202540488029036a025c00f80bf0b3203d40f4804e812f007c00489f914ae28cc05085071ca213240f4838d008e0e143e7869f0d420f4c05885f50d5613441c383fc806327bc1ce8242805308140488009006229bc58c8a37149203d401481e1071a040c3df40318122007c00480950062025c51f814b13e6078c721409780120254048801f0062002c04b8047071a0e140178be51a0e0e0c05681830b3202fc07a8099071a011c03e851918c21f6c78181b10f9e0ae408187ae817f1ee44f6403193f200c452240998b4a11d44384097801202540af80a1012e00544fa8a410746141c0874097947e0b0452a4091801200bc048838d008e0d9c655838517ca341c034c02300d20e0a048c0150012025452d8a5f13ea1ee452a4081873a119c7748c810a160e74117859504862e3203fc1b50a3239641b0846f18fa11040fb821d17f63be2039c51906c216d4237888a807b14641f840398ae62802018c3a3048500360158af4801700c40068439002a0034018800900160254001815f174a2f1c2348038801b005401e800c80b7143c26d403d802a00c40058009007a025427e83a10006211c0af83b90d3e18742c1836e807b002c0188009012a000c4238a4b14be00e671186a50dc2140c1d0820f1cfe077c6f484ab0121002e018800b032d00360188b24801700c41368031048e00c4022845b0062002c0af8009000600bc6f8869f0d4a1a74370805b03ae01fc01c800d002a07a4039400d801206d431384f909860e842128e550412146c3128db30102170c006803d035a0c942978115080a1c0203fcdf10d3a189c34f861d09f20054203888f035a001c386870b198617dc28d846f14b9016e6f8869f0bea005400482ed1dba166401c805b00e70f9c52a405b836a07fc0e180d8807319541d0801500720f9c520400b801600c4136400b8062002c27c8246801700c400a805b0742118c1dc869d0c4e01cc0a983a108c60ee434e86270d4a1b8434f86550bea005446f88db14be130c08e8217029a06e43af8db302121244005800d035a07541bf840280b72aec02d89f480e7218c0008d5e8073085c01c8e9314bd01be0158afc806300c4004838d008e01f401780030306005c622828f17ca32d45f0872b1bed016e0f584cc806300c40048047071a00bc5f284b307090166023838d0ead00de1c68047070a0f6c03e802f1bee0da425640338b86010a00fc45b003d00c6004838d008e0e141ee802f18a5007e2348a328013007c00a89af0066026401980090062007c04b850f006e16ac03f4037806e00cc1d180090062007c04b8059133a35ec1048def0d3e187432a81a280b300cc1d1801f132a35ec104803307260024018809703ea007c02c80e3031e1fac15e864d03a101660048031012e07d42878668806f00cc1cf801f136a00c4004803307460e4c1c8809703ea007c01b899d138601346bd8e6518b608243ff89bd020a38fc690869e806f00cc1d180090062025c0fa801f0a1e00dc25a8996806f00c4004809703ea007c287804d1cca1ffc33440338066025c004801f0062171c4ca4033802a007c4d7803700b60164018801f012e00cc03784670512279c72c89bc80df116c01bc097001200c42808da4806300c400a801f135d00c6018801f012e002424e89948063007c4c58031006e136400f898d1146229c04b80090a1e37ec34f86550bea1004226839f03be13246048ea70cde32640dc84830b22004c1b68d170d92082410586fd0dea35e40394037803e26340048233012e147403789908063007c0048d7b0412025c01b81e5130600c426481df0a1e262c22d8def0d3e1a942fa865518ae302475380bf1932073c11c823b0902163c4c3899302ba067c19c85b503120abc13783b10c0100de00f80371321016e00f845b08d2270a02cc01f137200de00480971b8a1a94370869f0bea0e8428781df1812083c73f84ab1d31007e0048015012e143c00f80c9018a07d401387030c3e187430b81a908ca1d4c3cf858118ea016c02c8b6711fa23ec01b82d1054a05042ef81008193002404b81a9018a07d42c38926818b05d400fc01f01be002404b850f018a07d43a9879f01a50316004809701be05ca00fc00901be06a404b850f003e07d438184650ea61e7c2c0861f06720e44224861700b202c404d815902b6041408d80e30192116c54a409b88d2116c54e401f803e026c06f80c502620024119809701ae147c2e185b508de39640868779093a00240d48def0d3e17d439e80970a1e27e44f581df099203bc5e58749037209ac0bb8760821b002404b849d0c1d035e00481a9012e143c39f80d70b6a11bc63c86e30c09035e00481a9012e143c39f87a30f0215cc25140c580121d4400487c5012d007e004823301be025c287851d03521cfc1188759018a025c00481f5003d031600480d70189037e00480970a1e037c0fa87e881bf) (ReplayFast.packedGroup 6 0x115422f81228033006400f402d8c8e01d200cc14b00f206c400c803906ce037c062818b020d006601e80790362009401c804f021a04440c58e1d0992186c31080cb0c92306c0898019023e031200cc1b501e6117c016838d008e1f3c1c280f10162028c1ed8177028a030c0ff8105055a012400c840880f300f40d8804f02ce05840f580c5023e01e20b3c18f1aae188c32b8c4d005e0e340238be5070a0444028849902ce0e0c03784871d26137410484f50a0a31e40874161809e044208fc0f31c3a058430d81050d0a1ba46dc8d0d08e903c6078845f05ba0e1c08f41b18296042e02281950e41019e033827a80f3044c085803c809f013c0d884d900f2084428e84ff07e906c60278038825f11ac22f812e835b19740a541a79d3e0cca01acdd70069068e1b58274834300b417a40eb874a34a2007c0eb001d066e1d2831082db0a340b6419980060112027c04f003e06640a5819b09860ebc022818d004e3b620cdc3670189066600f806f04f2052a0cbc1fd00ed065605a8044800b001416f4191800a0f520c7c00503890636002819a831700141404183800a1eea0c0c005097d039e00280e682ff001473e417b800a25a20bbc005162505d60028a6882e700145ba4171800a252a0b4c005129d057e002898882b700145184159800a29aa0abc0051281054e0028bc082a300145ee414d800a2dca0a5c0051655051e0028bae828300145d5413b800a256209cc00512a904de002895a826b00145314133800a2f5a097c00517b5048e0028bd482430014532411d800a2dc208cc00513bd0456002891c822700145944111800a2cb2087c005165d0436002891e8213001448c4101800a2f7a07ac005175903be0028b7681c700145b740df800a2b6206cc00516b1035e0028b5481a700145a940cf800a2d2a064c005177d03160028b1c817f00144e940bd800a2e42056c00514b102860028bbc813700145d14099800a257a04bc005139902460028b9a811b00145c44081800a2d7203ec005173101be0028af680db00145214069800a293202dc0051509013e01f8c290d1e18bc6874045800a26c201ec005164d00e60028b04806f0014574401f941e001600f8005048d00c65f2802f008e0e342b2401580062b8a005c2e70a3d00260e486fe800b002400a8009000a000c0af81750016016c0cb4029825216f4213401f8012005600280030abd002e00a8b03000b00c4004802906ce00dc005801f000a0e8c0378d608017002c00f8037000a0bbc5af4037800a2cc2018c00510a20022005c0090016001c014c005048d003628c835504920de4014859f0f49001e1c6804700a20e145f2849900610016002801f0012060c04a800b0a0e00341c6804700a20e145f284990062001c01e81b503fe339401b8481099207ac2688c4d0d4a026c0464007801200341c680470a0e001400f8183074600f40da81ff19ca00e401b8481099207ac26886cd0dae31344eb86a51d8201d41dc80070822347201cc01f03d61324004800d008e0e3401e8ce5000a07fc0da85070306011401c84d1090200de01b8058808b0024005800d071a0144023838517ca12640188aea807b007c004800b001a0e340288047070a2f9424c80310a0e00f426481eb0bde1334570403d803e141c26485ef15f100360068009012a011201cc3a30dae31344eb86a50c5a01d409b83b8801b001400681ff001206d401c801f002a0e8c2838eed0d3e17d426481eb09a201b42408ccb0a923c8201cc015000a00240c1800b001a00bc0da8425007a088410e82f5017a245c76b400d803e005430983a30a0e003469c400580720014005800917ca1264023838d070a014400f80950a0e013c0f584cd006211ec54c404f8a0e00e4005800500122f9424c8047071a0e14028801f074600c4090804f1c8e2b92027c1eb003d00e60048005008e0e3401c8c050a0e002400f80950a7a2a9a01ccb1500120014023838d00160e1400f805117ca126401881fd0746141c1fb806c8063011c1c6802f180a32ac0b38068800b0054002801f001202542838031025e2ac2018c507000a007c0048183001600bc1d18031007207ac0a88e47162e057c03f82f50b4a2c6c2b985930f0d00e6090801e806307ac102874d0a321694379874e800b005400480951506007c002815f1ca600541498b10800b002404a80051506002401881b50a0e001400f8183012a002c017839d1566240c2218acd0a3201fc63e8349158e08741eb82e51dae17544014031800a002400f8095001608145518ab7154e02040158651159a067c28c8d4e800b141c00f83a302620edc34f861d0bea19540f58ec11866068c10a80cf000a01b200fc01f142900a60398355049211bc1b2401f807200a401881ff001206d4005807d003e060c04a802f0a0e024445e84c9002a27d41c68047070a1f3c02783d3016214bc1de89fb0d3e1a841ed80370bea1aac024848109160ffc2dd84cf0f4a15cc2c78a010a320c3a048c5070746002c004807d003e00c40ba83b90d421aac34f8047071a0e140da87cf01620f4c01c804f07fa0f2442b883a809f1c5c2bc87188073002401881b5001600a403e801f012a27e451980a10a0e39441c68047070a1f3c264869f0d420f4c05885f50d560ff41ff83c90ae215cc6fb8a73090214641ab84cf0b1e)))) (q (q (ReplayFast.packedGroup 6 0xc0028031005e0ddc00a84f50056052c0ef801f00a306044298074807730245fa8582802b010400a823f005e222401d81af00d63a5c19640318db2016a015c05b012a00e2003c00700a900260c0801e8003001c017800100b6025402a81d904020ddc0048097047e010400a8063005613cc2778031058e37cc09680510a3e10ec6ca8d0106a20ac4173402b800e016c01780550002018c0208377002a017404a81d90402001400183e307de00ac032847280c7010404a8225181d005601787a10a9a1e940354001812e001402d838d002a04a40004015800e016c04a8003000a01540ec8201071a00bc02089e100c60052015c02b0f1e20dc1fc882a805700ac3c683f3106100ae1f683eb0f29005636280fd0f861f041f683eb0f163c2c3e34009800e025c0028055011e0e34000843d087e16d402d8095000608040ec800900be04bc22e80e2801320cc41683ed07d61e445f788388003001c02a84d900b60254001847307ca08040ec809f00b60254001800102e202040b4808d00fa02f4048806d01e600242c140018992016c04a800100f2050409c80150276026c07a806901e601da000c001005604d4056819b0241027e0a6815302a20124682408f800e016c01780550ad608fc15a406580b60254001868b1d2e0a7a031c0a703de0f8a002c05b000a0a5414280950376016c017809f00820192002c00700aa0014019cd2300b5001602d809f0066016c04a8003052a0a140178041055e15ec2be85290a4a149c24585c306ee010c1c683290bfa17c41ef84f300c602bc09280fd187e05b4002406380820294041403380b60254001847300c600bc0478377071a027c1f4829100b6010404a80ab07be022429b84e700661702047c05b047e0a6401780b080c7016c04a800300c604940478e8301b6040c17f82f90c060ba428f83cd0085018e02d809500060a44142806306c6080c07382c901fe001405b851f04ee180a031c05b012a000c14c8291047e00bc05186c501fa02a416785890796010c28f860305ee018c058c3710569018e02d802f06ee006c1c6806302f20fa2054c2950522016c0178095008202c40428229013e02a40b7806481630c340588312816f04fc02140b180b60254001814f0bf200ca051c16d00b502761138abc812f319c02d407f83060a1a03dc5130a0a051a03cc5090349016e003805a803335643108649003101de03b8009874a0f5c22584010c36188434b8e37183603ac21884c5098e32844378423064a00246bc4073826607d409a405f825e03ba02ac05b001b003401e4013881a068a006c00d0025011e0a580d1022100360068047003e0254022809500aa0654079845f009a356431086491c6a051202ac00d006d011e0238055009e05d41ae80ac80ab025402a404f804e356430f81850189011e29c8172807f02d4027401988be321a006c095001a00646ec80fb0cf200fc0224019812a006411b801f008a009c008811101be062c062840700ee275c1204019803e02540228019007f04440a58113048a031200cc02718b6041408980110222052c06f84c30756028a008c0ed01bd00360bb819100220064006801e8033396c4ba821f003a00d2006c09503ce01146ec802700ee186c342800d0202376473480c8802305dc00f80950022396c1048045004e203406f401180321a4c088801101bd006604a82371af608240228027007e009c00c80df0756004201fc80d01b1006640680d6802700f401c8111008e017c03980370032052c01781df09f6130c00f80f300ea083c44086230c360e540378c4d0cae067c2688c111a7e1204009815d057a38ac183829702250066088805f00e600dc0a580fd03be13ec0178019003e037c6c88279041e00fc203862313ae01bc1ca826f0482195c0cf80c518221f3c0ae809c80e7017c0608037032a052c05c804f0cf201cc0ef872280e70bf433b80fc80bf007c0bb817f007205dc0ee80750c4631340d6811080b3065401b4047803e000c02280390222052c27d81f5041e309201fc4fb041e07ac21b80750672188c30d8c4d039a3af439b401981d2037a003c00702c1005e27a850d0085003671980c4800f052c003800d003e016401c400d803e00340038027016200f2006c007007e00640068e59004e05dc33f81970c36318463b862700f5003601f800d0031001e00c8007002e000c023815f02fa02fa00bc007003e011401f801900e6005c01e84c9018a043c06f836b075201e200bc019007e01cc00b8177099200f4087850506bd005e08d8635005e08cc01283551c9203ec06e801d0042023c0538155002e09fc05d844700be3c0c0ce84e304a101ce119802500e6003403f8204800f00640cc8019000e011201fc03f0295011e0018096807f00fc00f8047003203d402c80b3800626d2023c3ad007e007c2e38038807f044c01e801f007e009c02380b1821e019e0c685930a0a1912023c5c3007a112c200801f007e03540bb83ad00320d54013823302620454084818d00ce1c8476086e700de02dc059861b04260d1c0ff870f1a3900fe01e8047007d028e61580f8807f00fc0624047808e011203cc4071a16226a02cc0270e0606a419a403f899200fc0cd4047808e0e341b38cab070a016402e8532803300dc0a58019003e05f4062855f0215013e23987270093) (q (ReplayFast.packedGroup 5 0x862d984ee801b016c1198025000e146411184f1007600340108473012a275470386fb13c2011c6818127006a312c15b816a801b016c08b86fb0019011e10d805a8077016c1428291024a1a6a01ac05b13ba1a6a017c01101fa00ae01480210096016a014c05b002200a40108129010e089c03f802b1a4619dc62d867907c60e3c29b874705fa0b2a015c0530047000401b402180b6003409486fa803b016c023803680130024008c05b000e25d400e8d3519b631fc02280111afa00d2008c03d0072052c00f800b00fe009c087850d09921cea005c01f002200f2001c00b0005006e059800b0231005602980c08017025402d4001808a007c003805b008200541df802b026200bc11f800107921cac1b48193030200f40a581f500ea04f431181130cae04a401484bd0782107c104806107a201bc2ae800a802b00ac00083c9007a037c0a5845f080e07d46ce400b8992074468b82bd02ba3a0c0d78188800b39dc04c4001803e00bc00a848106ee0e340038001000a016c11f8095000600f4005817704061d7407b809d0036148c296817b02ae04dc13285a70b320cec40e401b835e006c0c382af05c6040c25b400b80b60254001803700b600140038015090200bc1bb8021007a0254079800b0ada15a43cc817b026e07ac10485090efe0e52010c38d005e010414782eb077e089c19b84f30cf61b74194400b807a00bc00a848106ee0e340038001000a016c11f814b00a207ac02d8095007200bc000805b047e00140d780f306ee0e3400380950006010431e80750c46313432b800b060e00840b28163053609bc00d830306160bf40708129008611cc1f2851f078e008c2f885750b19008e0d385b30c05002e0d7805b012a000c020803b004606240c380a7055e0c241808029096e0334239800a80a3016c04a800301fa00e40ef81af01e601d4311861b189a195c5fc803b00b601040118189011609bc67d8089020a367c06f403b8a1205740b182e3053612dc13782b309923a9c75e81d2802b016c04a8003002a04d40a08073026614240284015802a13d402d80950006052c015801f007600da00ac0150062016c0038001000a00bc04a8003008201542e180430b6a2054275853b1d9e0e04014809280ab005402d8095000611d402a804305d201ec1b8889080ab016c04a8003002a11d40038441000208fc00280411d0a06bc017837100aa059423f849b03123b240c3405580b608fc0008007002a0dc404a800308ea110400280411d0a06bc01888150b76015429483e30052201c24981a11009015601785770b42201420b849305c60c1c1018cca802b0004003805b012a) (ReplayFast.packedGroup 4 0x5e008871f002e1cc2021c3a51a21004e00980448007000c00c404188ca006201dcc25003100c60188044807304c40c040358dca006200dc011003500960d480188043014c02c4017804a0082002c4f5000a00b2001c003008a009c008801712e50016002807a802f001400b402d800a010a012c32700b500860028c6a803b021402d4019800a00e2009c04100b5003e041805a801b045c02d4005802600140088112800b016c0098233004a007c0a58095008a009c0068035000a00645688435023a013400e8223025a0224082812b008e020438281ab0cca0a6c2648ec10c46186c626865717f2003c0108176803300640034021869e384c64d8ef0803300d400c80a100b6007c04a804f0089006602d8095008a02d400f814b0446009c01680e500e2188432486f5020a00640a2814308920ce4024812f0a3200842da80470c0a2064126807c805b016c0a580d1006a003406c80cf04461bd4082802d08be034a01ac05b003e003404a8045006a2b446ed80d2806b00dc02d8095008a007c01380348027016c025803b0296025402284c900260312025c05b1c0e001a023c05b003e02542958044805b016c0068ad1012a011400f80b5029607ac362802c8077003406f403581ca33c2006c01f00b60254022800d021e009c01e80670295))) (q (ReplayFast.packedGroup 3 0x140018027000e004401c80710c42192402f81488017001439880070066004400b871f06a6031a003c003000a001c01684f5003e06340204007807a004c018801d001e0824082802300360034200800b031a052c06280df06d6010a002c005000204c400380b5002a0064017802900161c7a00cc0050262000400a803e800b007c01e818d006e0014009801b0062007420082090296011c0624005806e0044089818d0006317430f86170802009c01b8011000a052c0848115004a00ec2258035062e035402b4003807a052c00c8593003e07d431e80370992000a023c36b074a132468c8c930d0e3a52022c0b50001) (q (ReplayFast.packedGroup 1 0x2e00280070022056a002c0070022008c0018007002200140778181005603f4010800a800b001c00880210072001c0088005001b00ac07e800a800b) (ReplayFast.packedGroup 0 0xc0038011000a002c000800f02b20024006400f808a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20193 : (runProg 6 (evenMask 217) (s20193,get4 s20193 0) p20193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s20193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5392,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z6900 u70 70),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,(R u37 Z2278 37),Z3312⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5789,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),(R (R Z7042 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2541,Z3616⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R Z6146 u110 110),(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨Z1537,(R (R Z7227 u10 10) u74 74),Z1537,Z1537⟩,Z2867,Z3885⟩,⟨⟨Z926,(R Z6716 u70 70),Z926,Z926⟩,⟨Z1799,(R Z7480 u118 118),Z1799,Z1799⟩,(R u57 Z3111 57),(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5465 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1183,(R (R Z6924 u70 70) u104 104),Z1183,Z1183⟩,(R Z2351 u38 38),Z3376⟩,⟨⟨(R u91 Z546 91),Z5863,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),(R Z7079 u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2642 u116 116),Z3691⟩,⟨⟨Z759,(R (R Z6216 u10 10) u74 74),Z759,Z759⟩,⟨(R u27 Z1566 27),(R (R Z7260 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2929 57),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u52 Z999 52),(R Z6745 u118 118),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1961 37),(R Z7640 u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z3205 u110 110) u118 118),Z5022⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1231,(R Z6950 u70 70),Z1231,Z1231⟩,(R (R Z2429 u103 103) u109 109),Z3460⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R Z6035 u10 10) u70 70) u74 74),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1470,(R (R Z7146 u104 104) u110 110),Z1470,Z1470⟩,(R u52 (R Z2673 u36 36) 52),Z3763⟩,⟨⟨Z796,(R Z6320 u104 104),Z796,Z796⟩,⟨Z1627,(R Z7301 u110 110),Z1627,Z1627⟩,(R u121 Z2945 121),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R Z1040 u116 116),(R Z6776 u118 118),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2093 121),(R (R Z7773 u104 104) u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3260,Z5093⟩⟩,⟨⟨⟨Z182,Z5743,Z182,Z182⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7007 u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2449,Z3550⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6068 u70 70),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1510,(R (R Z7188 u10 10) u74 74),Z1510,Z1510⟩,Z2831,Z3824⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6584,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1652,(R Z7426 u104 104),Z1652,Z1652⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u21 Z1100 21),(R (R Z6860 u104 104) u118 118),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2219 u108 108),(R (R Z7816 u104 104) u118 118),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3281,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5405,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,(R (R (R Z6905 u10 10) u70 70) u74 74),Z1148,Z1148⟩,(R u37 Z2287 37),Z3316⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5799,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1383 91),(R (R Z7048 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u98 Z2577 98),Z3645⟩,⟨⟨Z732,(R Z6159 u118 118),Z732,Z732⟩,⟨Z1544,(R (R Z7233 u10 10) u74 74),Z1544,Z1544⟩,(R u52 Z2872 52),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z933,(R (R Z6723 u70 70) u104 104),Z933,Z933⟩,⟨(R Z1815 u97 97),(R Z7504 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z3138 121),(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5470 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u85 85),(R Z6932 u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2382,Z3384⟩,⟨⟨(R u91 Z555 91),Z5958,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),(R Z7092 u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u52 Z2649 52),Z3707⟩,⟨⟨Z765,(R (R Z6226 u10 10) u74 74),Z765,Z765⟩,⟨(R u91 Z1585 91),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2933 121),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u52 Z1008 52),(R (R Z6750 u10 10) u74 74),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1971 37),(R Z7657 u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z3210 u110 110) u118 118),Z5039⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5546 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,(R (R Z6956 u70 70) u118 118),Z1242,Z1242⟩,Z2435,Z3472⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z6042 u70 70),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1494 u85 85),(R (R Z7160 u110 110) u118 118),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u37 (R u21 Z2710 21) 37),Z3795⟩,⟨⟨(R Z803 u8 8),Z6368,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,Z7344,Z1640,Z1640⟩,(R u57 Z2953 57),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u21 Z1046 21),(R Z6800 u110 110),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2117,(R Z7785 u110 110),Z2117,Z2117⟩,Z3268,Z5100⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5764 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1329,(R (R Z7014 u70 70) u104 104),Z1329,Z1329⟩,(R u44 Z2453 44),Z3572⟩,⟨⟨Z675,(R Z6084 u70 70),Z675,Z675⟩,⟨Z1514,(R (R (R Z7194 u10 10) u74 74) u104 104),Z1514,Z1514⟩,Z2850,Z3840⟩,⟨⟨Z883,(R (R Z6620 u104 104) u118 118),Z883,Z883⟩,⟨Z1658,(R Z7453 u104 104),Z1658,Z1658⟩,(R u121 (R u91 Z3029 91) 121),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨(R u21 Z1104 21),(R (R (R Z6884 u10 10) u70 70) u74 74),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2224 44),(R Z7836 u110 110),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3285,Z5181⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5431,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1158,(R (R (R (R Z6911 u10 10) u70 70) u74 74) u110 110),Z1158,Z1158⟩,Z2333,Z3341⟩,⟨⟨(R u65 Z450 65),Z5839,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),Z7056,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2595 52),Z3661⟩,⟨⟨Z742,(R (R Z6186 u10 10) u74 74),Z742,Z742⟩,⟨Z1549,(R (R Z7239 u10 10) u74 74),Z1549,Z1549⟩,(R u52 Z2876 52),Z4459⟩,⟨⟨(R u91 Z967 91),(R Z6729 u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z7531 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3166,Z4959⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5478,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1199,(R (R Z6938 u70 70) u104 104),Z1199,Z1199⟩,Z2403,Z3403⟩,⟨⟨Z565,Z5974,Z565,Z565⟩,⟨(R u91 Z1426 91),Z7119,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2656 52),Z3742⟩,⟨⟨Z777,Z6250,Z777,Z777⟩,⟨(R u91 Z1592 91),(R (R (R (R Z7280 u10 10) u74 74) u110 110) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2937 121),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1021,Z1021⟩,⟨Z2019,(R Z7673 u110 110),Z2019,Z2019⟩,Z3234,Z5082⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5612 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1252 u72 72),(R Z6977 u70 70),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2439,Z3496⟩,⟨⟨(R Z639 u5 5),(R Z6055 u70 70),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1500,(R (R Z7173 u10 10) u74 74),Z1500,Z1500⟩,(R Z2776 u38 38),Z3813⟩,⟨⟨Z816,(R Z6390 u118 118),Z816,Z816⟩,⟨Z1644,(R Z7367 u118 118),Z1644,Z1644⟩,(R u121 Z2976 121),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z6833 u110 110),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R Z2166 u74 74) u108 108) u110 110),Z7790,(R (R (R Z2166 u74 74) u108 108) u110 110),(R (R (R Z2166 u74 74) u108 108) u110 110)⟩,Z3272,Z5141⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5772 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1348,(R (R Z7025 u70 70) u110 110),Z1348,Z1348⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3589⟩,⟨⟨Z685,(R (R Z6102 u10 10) u74 74),Z685,Z685⟩,⟨Z1520,(R (R Z7200 u10 10) u74 74),Z1520,Z1520⟩,(R Z2857 u103 103),Z3866⟩,⟨⟨Z913,(R Z6654 u110 110),Z913,Z913⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z7463 u104 104),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,Z3052,(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z1109,(R Z6889 u70 70),Z1109,Z1109⟩,(R u44 Z2230 44),Z3295,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5460,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1173,(R (R (R Z6916 u10 10) u70 70) u74 74),Z1173,Z1173⟩,Z2342,Z3359⟩,⟨⟨(R u27 Z520 27),Z5850,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1392 91),Z7071,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2632,Z3668⟩,⟨⟨Z753,(R (R (R Z6201 u10 10) u74 74) u104 104),Z753,Z753⟩,⟨(R u27 Z1559 27),(R (R (R Z7245 u10 10) u74 74) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2894,(R Z4575 u36 36)⟩,⟨⟨(R u91 Z980 91),Z6734,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),(R (R Z7540 u104 104) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3178,(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5491,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1224 u8 8),(R Z6944 u70 70),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2414,Z3446⟩,⟨⟨(R Z586 u10 10),(R Z6018 u118 118),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1430 91),Z7140,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u52 Z2665 52),Z3749⟩,⟨⟨Z784,(R Z6282 u118 118),Z784,Z784⟩,⟨Z1606,(R (R Z7285 u10 10) u74 74),Z1606,Z1606⟩,(R u121 Z2941 121),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R Z6762 u10 10) u74 74),Z1032,Z1032⟩,⟨(R (R Z2035 u8 8) u38 38),Z7700,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3247,Z5089⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5712 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7001 u70 70) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2444,Z3525⟩,⟨⟨(R Z665 u69 69),(R Z6059 u70 70),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1504,(R (R (R Z7180 u10 10) u74 74) u104 104),Z1504,Z1504⟩,Z2806,Z3818⟩,⟨⟨(R Z828 u72 72),(R Z6463 u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1648,(R Z7375 u104 104),Z1648,Z1648⟩,(R u121 Z2980 121),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u21 Z1096 21),Z6854,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2188,(R (R Z7806 u104 104) u110 110),Z2188,Z2188⟩,Z3277,(R Z5154 u36 36)⟩⟩,⟨⟨⟨Z300,(R Z5779 u36 36),Z300,Z300⟩,⟨(R Z1357 u74 74),(R (R Z7037 u10 10) u74 74),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2511,Z3603⟩,⟨⟨(R Z694 u10 10),Z6122,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1529,(R (R (R Z7209 u10 10) u74 74) u110 110),Z1529,Z1529⟩,Z2862,Z3880⟩,⟨⟨Z921,(R Z6706 u118 118),Z921,Z921⟩,⟨Z1765,(R Z7474 u110 110),Z1765,Z1765⟩,(R Z3100 u116 116),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z1113,(R (R Z6895 u70 70) u110 110),Z1113,Z1113⟩,(R u44 Z2239 44),Z3305,(R Z5376 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5393,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z6901 u10 10) u70 70) u74 74),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,(R u37 Z2281 37),Z3313⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5792,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1380 91),(R (R Z7044 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u52 Z2542 52),Z3620⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),(R Z6148 u110 110),(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨Z1540,(R (R Z7229 u10 10) u74 74),Z1540,Z1540⟩,Z2869,Z3890⟩,⟨⟨Z930,(R Z6717 u70 70),Z930,Z930⟩,⟨Z1811,Z7481,Z1811,Z1811⟩,(R u57 Z3112 57),(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5466 u36 36),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1184,(R (R Z6926 u70 70) u110 110),Z1184,Z1184⟩,(R Z2353 u38 38),Z3378⟩,⟨⟨(R u91 Z548 91),(R Z5953 u70 70),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),Z7084,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2644 u116 116),Z3692⟩,⟨⟨Z760,(R (R (R Z6222 u10 10) u74 74) u118 118),Z760,Z760⟩,⟨(R u27 Z1570 27),(R (R (R Z7262 u10 10) u74 74) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2930 121),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1001,Z6747,Z1001,Z1001⟩,⟨(R u37 Z1962 37),(R Z7652 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z3206 u118 118),Z5026⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,(R (R Z6951 u70 70) u104 104),Z1232,Z1232⟩,(R (R Z2430 u103 103) u109 109),Z3463⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z6036 u10 10) u70 70) u74 74),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1476,(R (R Z7149 u104 104) u118 118),Z1476,Z1476⟩,(R u37 Z2703 37),Z3767⟩,⟨⟨(R Z798 u8 8),(R Z6338 u118 118),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1628,(R Z7317 u118 118),Z1628,Z1628⟩,(R u57 Z2949 57),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R Z1041 u116 116),(R Z6787 u110 110),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2100 121),(R Z7774 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3264,Z5094⟩⟩,⟨⟨⟨Z187,Z5750,Z187,Z187⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z7010 u70 70) u104 104) u110 110),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2450,Z3563⟩,⟨⟨Z671,(R (R Z6070 u70 70) u104 104),Z671,Z671⟩,⟨Z1511,(R (R Z7190 u10 10) u74 74),Z1511,Z1511⟩,Z2837,Z3833⟩,⟨⟨(R u65 Z859 65),(R (R Z6606 u104 104) u110 110),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1653,(R Z7428 u110 110),Z1653,Z1653⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R u21 Z1101 21),(R Z6869 u110 110),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2220 u108 108),(R Z7817 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3282,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5408,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1150 21),(R (R (R Z6906 u10 10) u70 70) u74 74),(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u37 Z2290 37),Z3317⟩,⟨⟨Z406,Z5805,Z406,Z406⟩,⟨(R u91 Z1384 91),(R (R (R Z7050 u10 10) u74 74) u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u98 Z2587 98),Z3647⟩,⟨⟨Z733,Z6166,Z733,Z733⟩,⟨Z1546,(R (R (R Z7235 u10 10) u74 74) u118 118),Z1546,Z1546⟩,Z2873,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z934,(R (R Z6725 u70 70) u110 110),Z934,Z934⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7509 u118 118),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z3144 121),Z4906⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5473,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u85 85),(R Z6934 u70 70),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2394,Z3385⟩,⟨⟨(R u91 Z557 91),(R (R Z5962 u10 10) u74 74),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z7109,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2651 52),Z3727⟩,⟨⟨Z768,(R (R Z6227 u10 10) u74 74),Z768,Z768⟩,⟨(R u91 Z1586 91),(R (R (R (R Z7269 u10 10) u74 74) u104 104) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2934 121),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u52 Z1009 52),(R (R Z6752 u10 10) u74 74),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1972 37),(R (R Z7661 u104 104) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3211,Z5043⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5547 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1248 u72 72),(R Z6973 u70 70),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u44 Z2436 44),Z3475⟩,⟨⟨Z621,(R Z6046 u70 70),Z621,Z621⟩,⟨(R Z1495 u85 85),(R Z7161 u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u37 (R u21 Z2716 21) 37),Z3799⟩,⟨⟨Z804,(R Z6369 u104 104),Z804,Z804⟩,⟨Z1641,(R Z7362 u104 104),Z1641,Z1641⟩,(R u121 Z2973 121),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R u21 Z1051 21),(R Z6803 u118 118),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u44 Z2118 44),(R Z7786 u110 110),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3269,Z5115⟩⟩,⟨⟨⟨Z191,(R Z5765 u36 36),Z191,Z191⟩,⟨(R Z1330 u10 10),(R (R Z7015 u70 70) u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u44 Z2454 44),Z3574⟩,⟨⟨Z679,(R (R Z6090 u70 70) u118 118),Z679,Z679⟩,⟨Z1516,(R (R (R Z7196 u10 10) u74 74) u110 110),Z1516,Z1516⟩,(R (R Z2853 u103 103) u117 117),Z3841⟩,⟨⟨Z906,(R Z6622 u104 104),Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7455 u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨(R u21 Z1105 21),(R Z6885 u70 70),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2226 44),(R Z7846 u118 118),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3288,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5432,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1160 21),(R (R (R Z6912 u10 10) u70 70) u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2335,Z3351⟩,⟨⟨(R Z455 u74 74),Z5841,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1389 91),(R Z7060 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2597 52),Z3663⟩,⟨⟨Z745,(R (R Z6188 u10 10) u74 74),Z745,Z745⟩,⟨Z1551,(R (R (R Z7240 u10 10) u74 74) u104 104),Z1551,Z1551⟩,(R u52 Z2877 52),Z4503⟩,⟨⟨(R u91 Z971 91),(R Z6730 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),(R Z7533 u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3172,Z4962⟩⟩,⟨⟨⟨Z88,Z5481,Z88,Z88⟩,⟨Z1201,(R (R Z6940 u70 70) u110 110),Z1201,Z1201⟩,Z2404,Z3434⟩,⟨⟨(R u44 Z574 44),Z5982,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1427 91),(R Z7122 u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2658 52),Z3743⟩,⟨⟨Z778,Z6260,Z778,Z778⟩,⟨(R u91 Z1596 91),(R (R (R Z7281 u10 10) u74 74) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2938 121),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1026,(R (R (R Z6758 u10 10) u74 74) u110 110),Z1026,Z1026⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7675 u110 110) u118 118),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z3239,Z5083⟩⟩,⟨⟨⟨Z141,Z5650,Z141,Z141⟩,⟨(R Z1253 u72 72),(R (R Z6979 u70 70) u118 118),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u44 Z2440 44),Z3517⟩,⟨⟨(R Z640 u5 5),(R Z6056 u70 70),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1501,(R (R Z7176 u10 10) u74 74),Z1501,Z1501⟩,(R Z2777 u38 38),Z3814⟩,⟨⟨Z822,Z6458,Z822,Z822⟩,⟨Z1645,(R (R Z7371 u104 104) u110 110),Z1645,Z1645⟩,(R u121 Z2977 121),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z6848 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2170,(R Z7794 u118 118),Z2170,Z2170⟩,Z3273,Z5144⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5774 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1351,(R (R Z7026 u70 70) u110 110),Z1351,Z1351⟩,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3595⟩,⟨⟨Z686,Z6106,Z686,Z686⟩,⟨Z1524,(R (R Z7203 u10 10) u74 74),Z1524,Z1524⟩,(R (R Z2858 u103 103) u117 117),Z3868⟩,⟨⟨Z914,(R Z6655 u110 110),Z914,Z914⟩,⟨(R u102 (R u98 Z1751 98) 102),(R (R Z7465 u104 104) u118 118),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,(R u52 (R u44 Z3069 44) 52),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z1110,(R Z6890 u70 70),Z1110,Z1110⟩,(R u44 Z2233 44),Z3298,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5461,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1180,(R Z6920 u70 70),Z1180,Z1180⟩,Z2345,Z3372⟩,⟨⟨(R u27 Z531 27),Z5853,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),Z7073,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2633,Z3670⟩,⟨⟨Z754,(R (R (R Z6202 u10 10) u74 74) u104 104),Z754,Z754⟩,⟨(R u27 Z1560 27),(R (R Z7247 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R (R Z2906 u104 104) u116 116) u118 118),Z4659⟩,⟨⟨(R u91 Z982 91),Z6737,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7541 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z3181,(R Z5017 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5494,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1225 u8 8),(R Z6945 u70 70),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2415,Z3447⟩,⟨⟨Z596,(R Z6030 u70 70),Z596,Z596⟩,⟨Z1446,(R Z7142 u118 118),Z1446,Z1446⟩,(R u52 (R Z2668 u36 36) 52),Z3750⟩,⟨⟨Z787,Z6314,Z787,Z787⟩,⟨Z1620,(R (R (R Z7290 u10 10) u74 74) u118 118),Z1620,Z1620⟩,(R u121 Z2942 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z1037 u116 116),Z6764,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z7702 u118 118),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z3251,Z5090⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5734,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7003 u70 70) u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u44 Z2446 44),Z3539⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6065 u70 70),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1505,(R (R (R Z7182 u10 10) u74 74) u110 110),Z1505,Z1505⟩,Z2827,Z3820⟩,⟨⟨(R Z829 u72 72),(R Z6464 u104 104),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1649,(R Z7376 u104 104),Z1649,Z1649⟩,(R u121 Z2981 121),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R u21 Z1097 21),Z6855,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2207,(R (R Z7807 u104 104) u110 110),Z2207,Z2207⟩,Z3278,Z5159⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z5780 u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1358 u74 74),(R (R Z7038 u10 10) u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u121 Z2516 121),Z3613⟩,⟨⟨Z700,Z6133,Z700,Z700⟩,⟨Z1533,(R (R Z7210 u10 10) u74 74),Z1533,Z1533⟩,Z2863,Z3881⟩,⟨⟨Z922,(R Z6713 u70 70),Z922,Z922⟩,⟨(R Z1786 u36 36),(R (R Z7476 u110 110) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z1114,(R Z6896 u70 70),Z1114,Z1114⟩,(R u44 Z2242 44),Z3307,(R Z5377 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5403,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z6902 u10 10) u70 70) u74 74),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,(R u37 Z2284 37),Z3314⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5793,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1381 91),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u52 Z2552 52),Z3642⟩,⟨⟨Z724,(R Z6157 u118 118),Z724,Z724⟩,⟨Z1541,(R (R (R Z7230 u10 10) u74 74) u104 104),Z1541,Z1541⟩,(R u52 Z2870 52),Z3891⟩,⟨⟨Z931,(R Z6719 u70 70),Z931,Z931⟩,⟨(R (R Z1813 u97 97) u103 103),Z7482,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u57 Z3118 57),(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,(R Z5468 u36 36),Z35,Z35⟩,⟨Z1193,(R Z6927 u70 70),Z1193,Z1193⟩,(R Z2354 u38 38),Z3380⟩,⟨⟨(R u91 Z550 91),(R Z5954 u70 70),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),Z7086,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2645 u116 116),Z3694⟩,⟨⟨Z761,(R (R (R Z6224 u10 10) u74 74) u118 118),Z761,Z761⟩,⟨(R u27 Z1572 27),(R (R Z7263 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2931 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R u52 Z1002 52),(R (R Z6748 u10 10) u74 74),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1969 37),(R Z7654 u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z3208 u110 110) u118 118),Z5029⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5507,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1234,(R (R Z6953 u70 70) u110 110),Z1234,Z1234⟩,(R (R Z2432 u103 103) u109 109),Z3465⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z6038 u70 70),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1483,(R Z7151 u104 104),Z1483,Z1483⟩,(R u37 Z2706 37),Z3792⟩,⟨⟨(R Z799 u8 8),Z6354,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1629,(R Z7337 u110 110),Z1629,Z1629⟩,(R u57 Z2950 57),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u21 Z1043 21),Z6788,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u121 Z2106 121),(R Z7782 u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3265,Z5098⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5761 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7011 u70 70) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2451,Z3564⟩,⟨⟨Z673,(R (R Z6078 u70 70) u110 110),Z673,Z673⟩,⟨Z1512,(R (R Z7191 u10 10) u74 74),Z1512,Z1512⟩,Z2839,Z3835⟩,⟨⟨(R u65 Z866 65),(R (R Z6608 u104 104) u110 110),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1656,Z7429,Z1656,Z1656⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u21 Z1102 21),(R (R Z6871 u110 110) u118 118),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2221 u108 108),(R (R Z7834 u110 110) u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3283,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5409,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1151 21),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u37 Z2291 37),Z3326⟩,⟨⟨(R Z429 u10 10),Z5820,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1385 91),(R (R Z7051 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2589 u116 116) u118 118),Z3649⟩,⟨⟨Z735,(R (R Z6174 u10 10) u74 74),Z735,Z735⟩,⟨Z1547,(R (R Z7236 u10 10) u74 74),Z1547,Z1547⟩,Z2874,(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z935,(R Z6726 u70 70),Z935,Z935⟩,⟨(R u98 Z1848 98),(R Z7516 u110 110),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z3155 u109 109) u117 117),Z4957⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5474,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1197 u85 85),(R Z6935 u70 70),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2395,Z3388⟩,⟨⟨(R u91 Z558 91),Z5966,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),(R Z7112 u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2652 52),Z3729⟩,⟨⟨Z770,(R (R Z6228 u10 10) u74 74),Z770,Z770⟩,⟨(R u91 Z1590 91),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2935 121),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z6753 u10 10) u74 74),Z1016,Z1016⟩,⟨(R u37 Z1973 37),(R Z7662 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3219,Z5047⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5587,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1249,(R (R Z6974 u70 70) u104 104),Z1249,Z1249⟩,Z2437,Z3491⟩,⟨⟨Z622,(R Z6053 u70 70),Z622,Z622⟩,⟨Z1496,(R Z7162 u110 110),Z1496,Z1496⟩,(R u37 (R u21 Z2720 21) 37),Z3810⟩,⟨⟨Z809,(R Z6370 u104 104),Z809,Z809⟩,⟨Z1642,(R Z7364 u110 110),Z1642,Z1642⟩,(R u121 Z2974 121),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z6821 u104 104),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2129 44),(R Z7788 u118 118),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3270,Z5116⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5770 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1331 u10 10),(R (R Z7022 u70 70) u110 110),(R Z1331 u10 10),(R Z1331 u10 10)⟩,Z2455,Z3575⟩,⟨⟨Z680,(R (R Z6092 u70 70) u118 118),Z680,Z680⟩,⟨Z1517,(R (R Z7197 u10 10) u74 74),Z1517,Z1517⟩,(R (R Z2855 u103 103) u117 117),Z3854⟩,⟨⟨Z910,(R Z6626 u104 104),Z910,Z910⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7458 u118 118),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨Z1107,(R Z6886 u70 70),Z1107,Z1107⟩,(R u44 Z2227 44),Z3290,Z5187⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5441,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1162 21),(R (R (R (R Z6914 u10 10) u70 70) u74 74) u118 118),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2339,Z3352⟩,⟨⟨Z512,Z5847,Z512,Z512⟩,⟨(R u91 Z1390 91),(R Z7062 u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2600 52),Z3665⟩,⟨⟨Z747,(R (R Z6198 u10 10) u74 74),Z747,Z747⟩,⟨(R u27 Z1554 27),(R (R (R Z7242 u10 10) u74 74) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2878 52),Z4539⟩,⟨⟨(R u91 Z973 91),(R (R Z6731 u10 10) u74 74),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1882 37),Z7534,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z3173,Z4963⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5484,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1206,(R Z6941 u70 70),Z1206,Z1206⟩,Z2406,Z3441⟩,⟨⟨(R u44 Z583 44),Z5994,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1428 91),(R Z7137 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2660 52),Z3746⟩,⟨⟨Z780,(R Z6264 u104 104),Z780,Z780⟩,⟨(R u91 Z1597 91),(R (R (R Z7282 u10 10) u74 74) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2939 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1027,(R (R Z6759 u10 10) u74 74),Z1027,Z1027⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7679 u118 118),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3245,Z5084⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5667 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1254,(R Z6983 u70 70),Z1254,Z1254⟩,(R u44 Z2442 44),Z3519⟩,⟨⟨(R Z642 u5 5),(R Z6057 u70 70),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1502,(R (R Z7177 u10 10) u74 74),Z1502,Z1502⟩,(R Z2778 u38 38),Z3816⟩,⟨⟨(R Z824 u72 72),(R Z6461 u104 104),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1646,(R Z7372 u104 104),Z1646,Z1646⟩,(R u121 Z2978 121),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6851,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2172 44),(R (R Z7803 u104 104) u110 110),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3275,Z5145⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5775 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1354 u74 74),(R (R Z7028 u70 70) u118 118),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3596⟩,⟨⟨Z687,Z6110,Z687,Z687⟩,⟨Z1526,(R (R Z7206 u10 10) u74 74),Z1526,Z1526⟩,Z2859,Z3874⟩,⟨⟨Z916,(R Z6656 u110 110),Z916,Z916⟩,⟨(R u98 Z1754 98),(R Z7466 u104 104),(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z3091,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z1111,(R Z6892 u70 70),Z1111,Z1111⟩,(R u44 Z2235 44),Z3299,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,(R Z6921 u70 70),Z1181,Z1181⟩,Z2348,Z3373⟩,⟨⟨(R u91 Z541 91),Z5854,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),(R Z7076 u110 110),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2639,Z3689⟩,⟨⟨Z755,(R (R (R Z6203 u10 10) u74 74) u104 104),Z755,Z755⟩,⟨(R u27 Z1564 27),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R (R Z2908 u104 104) u116 116) u118 118),Z4723⟩,⟨⟨Z985,(R Z6742 u110 110),Z985,Z985⟩,⟨(R u37 Z1959 37),(R (R Z7543 u104 104) u118 118),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3188,(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5496,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1227 u8 8),(R Z6947 u70 70),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2418,Z3449⟩,⟨⟨Z608,(R Z6032 u70 70),Z608,Z608⟩,⟨Z1447,Z7143,Z1447,Z1447⟩,(R u52 (R Z2670 u36 36) 52),Z3754⟩,⟨⟨Z790,Z6316,Z790,Z790⟩,⟨Z1621,(R (R (R Z7291 u10 10) u74 74) u118 118),Z1621,Z1621⟩,(R u121 Z2943 121),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R Z1038 u116 116),(R Z6773 u110 110),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7770 u104 104) u110 110),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z3257,Z5091⟩⟩,⟨⟨⟨Z175,Z5735,Z175,Z175⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7004 u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u44 Z2447 44),Z3545⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6066 u70 70),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1506,(R (R (R Z7185 u10 10) u74 74) u118 118),Z1506,Z1506⟩,Z2829,Z3821⟩,⟨⟨Z830,(R Z6570 u104 104),Z830,Z830⟩,⟨Z1650,(R Z7403 u104 104),Z1650,Z1650⟩,(R u121 Z2982 121),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u21 Z1098 21),(R (R Z6857 u104 104) u110 110),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2214,(R (R Z7809 u104 104) u118 118),Z2214,Z2214⟩,Z3279,Z5172⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z5783 u36 36),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),(R (R Z7039 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2529 121),Z3614⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),Z6135,(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨Z1534,(R (R (R Z7212 u10 10) u74 74) u118 118),Z1534,Z1534⟩,(R u52 Z2865 52),Z3882⟩,⟨⟨Z924,(R (R (R Z6714 u10 10) u70 70) u74 74),Z924,Z924⟩,⟨(R Z1787 u36 36),(R Z7477 u110 110),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z1115,(R (R Z6898 u70 70) u118 118),Z1115,Z1115⟩,(R u44 (R Z2245 u36 36) 44),Z3308,(R Z5378 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5404,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1147 u70 70) u118 118),(R (R (R Z6903 u10 10) u70 70) u74 74),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,(R u37 Z2285 37),Z3315⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5796,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1382 91),(R (R (R Z7047 u10 10) u74 74) u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u52 Z2554 52),Z3644⟩,⟨⟨Z726,(R Z6158 u118 118),Z726,Z726⟩,⟨Z1543,(R (R (R Z7232 u10 10) u74 74) u110 110),Z1543,Z1543⟩,(R u52 Z2871 52),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z932,(R Z6720 u70 70),Z932,Z932⟩,⟨(R (R Z1814 u97 97) u103 103),Z7503,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z3132 121),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5469 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1194,(R (R Z6929 u70 70) u118 118),Z1194,Z1194⟩,(R Z2355 u38 38),Z3382⟩,⟨⟨(R u91 Z554 91),(R Z5955 u70 70),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),(R Z7089 u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u52 Z2648 52),Z3696⟩,⟨⟨Z764,(R (R Z6225 u10 10) u74 74),Z764,Z764⟩,⟨(R u91 Z1584 91),(R (R (R (R Z7266 u10 10) u74 74) u104 104) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2932 121),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u52 Z1005 52),(R (R Z6749 u10 10) u74 74),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1970 37),Z7655,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z3209 u110 110) u118 118),Z5033⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5508,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1240,(R Z6954 u70 70),Z1240,Z1240⟩,(R (R Z2434 u103 103) u109 109),Z3470⟩,⟨⟨(R Z616 u108 108),(R Z6040 u70 70),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1489,(R Z7158 u110 110),Z1489,Z1489⟩,(R u37 Z2708 37),Z3794⟩,⟨⟨(R Z802 u8 8),Z6366,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1631,(R Z7340 u118 118),Z1631,Z1631⟩,(R u57 Z2951 57),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R u21 Z1044 21),(R Z6798 u104 104),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7784 u110 110) u118 118),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3267,Z5099⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5763 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1307,(R (R (R Z7013 u70 70) u104 104) u118 118),Z1307,Z1307⟩,(R u44 Z2452 44),Z3566⟩,⟨⟨Z674,(R (R Z6080 u70 70) u110 110),Z674,Z674⟩,⟨Z1513,(R (R Z7193 u10 10) u74 74),Z1513,Z1513⟩,Z2841,Z3837⟩,⟨⟨(R Z878 u85 85),(R Z6612 u104 104),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1657,(R Z7438 u110 110),Z1657,Z1657⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u21 Z1103 21),(R Z6873 u110 110),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2222,(R Z7835 u110 110),Z2222,Z2222⟩,Z3284,Z5180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1152 21),(R (R (R (R Z6909 u10 10) u70 70) u74 74) u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2299,Z3339⟩,⟨⟨(R u65 Z443 65),Z5824,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),(R (R Z7052 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2594,Z3651⟩,⟨⟨Z739,(R (R Z6178 u10 10) u74 74),Z739,Z739⟩,⟨Z1548,(R (R Z7237 u10 10) u74 74),Z1548,Z1548⟩,Z2875,Z4327⟩,⟨⟨(R u27 Z941 27),(R (R Z6728 u70 70) u118 118),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7519 u118 118),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z3158,Z4958⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5477,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1198 u85 85),(R Z6937 u70 70),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2398,Z3390⟩,⟨⟨Z560,Z5970,Z560,Z560⟩,⟨(R u91 Z1424 91),(R Z7115 u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2654 52),Z3739⟩,⟨⟨Z775,Z6238,Z775,Z775⟩,⟨(R u91 Z1591 91),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2936 121),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z6755 u10 10) u74 74),Z1018,Z1018⟩,⟨(R u37 Z1974 37),(R (R Z7664 u104 104) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3233,(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5606,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1250 u72 72),(R (R Z6976 u70 70) u110 110),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2438,Z3495⟩,⟨⟨Z628,(R Z6054 u70 70),Z628,Z628⟩,⟨(R Z1499 u85 85),(R Z7164 u118 118),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2774 u38 38),Z3811⟩,⟨⟨Z810,(R Z6371 u104 104),Z810,Z810⟩,⟨Z1643,Z7365,Z1643,Z1643⟩,(R u121 Z2975 121),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6826 u118 118),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2142 u10 10) u34 34),Z7789,(R (R Z2142 u10 10) u34 34),(R (R Z2142 u10 10) u34 34)⟩,Z3271,Z5127⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5771 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1344,(R (R (R Z7024 u70 70) u110 110) u118 118),Z1344,Z1344⟩,Z2471,Z3579⟩,⟨⟨Z681,(R Z6098 u70 70),Z681,Z681⟩,⟨Z1519,(R (R (R Z7199 u10 10) u74 74) u118 118),Z1519,Z1519⟩,(R (R Z2856 u103 103) u117 117),Z3861⟩,⟨⟨Z911,(R Z6653 u110 110),Z911,Z911⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7462 u104 104) u110 110),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4878 u8 8) u72 72)⟩,⟨⟨Z1108,(R Z6887 u70 70),Z1108,Z1108⟩,(R u44 Z2229 44),Z3293,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1164 21),(R (R (R Z6915 u10 10) u70 70) u74 74),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2341,Z3353⟩,⟨⟨(R u27 Z518 27),Z5848,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),Z7070,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2620,Z3666⟩,⟨⟨Z752,(R (R Z6200 u10 10) u74 74),Z752,Z752⟩,⟨(R u27 Z1558 27),(R (R Z7243 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2879,(R Z4563 u36 36)⟩,⟨⟨(R u91 Z977 91),Z6733,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),(R Z7536 u118 118),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3175,(R Z5013 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5485,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1208,(R (R Z6943 u70 70) u118 118),Z1208,Z1208⟩,Z2407,Z3443⟩,⟨⟨(R u44 Z585 44),(R Z5998 u104 104),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1429 91),(R Z7139 u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2662 52),Z3747⟩,⟨⟨Z781,(R Z6270 u110 110),Z781,Z781⟩,⟨(R u91 Z1598 91),(R (R (R Z7284 u10 10) u74 74) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2940 121),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R (R Z6761 u10 10) u74 74) u118 118),Z1029,Z1029⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z7699 u110 110),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z3246,Z5085⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5705,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6986 u70 70) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2443,Z3524⟩,⟨⟨(R Z643 u5 5),(R Z6058 u70 70),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1503,(R (R Z7179 u10 10) u74 74),Z1503,Z1503⟩,(R Z2779 u38 38),Z3817⟩,⟨⟨Z826,(R Z6462 u104 104),Z826,Z826⟩,⟨Z1647,(R (R Z7374 u104 104) u118 118),Z1647,Z1647⟩,(R u121 Z2979 121),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1095,(R Z6853 u118 118),Z1095,Z1095⟩,⟨(R u44 Z2175 44),(R (R (R Z7805 u104 104) u110 110) u118 118),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3276,(R Z5153 u36 36)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5776 u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1356 u74 74),(R Z7030 u70 70),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2488,Z3602⟩,⟨⟨Z691,Z6114,Z691,Z691⟩,⟨Z1527,(R (R (R Z7207 u10 10) u74 74) u104 104),Z1527,Z1527⟩,(R u52 Z2860 52),Z3875⟩,⟨⟨Z920,(R Z6680 u118 118),Z920,Z920⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z7467 u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z1112,(R (R Z6893 u70 70) u104 104),Z1112,Z1112⟩,(R u44 Z2236 44),Z3304,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,(R Z6923 u70 70),Z1182,Z1182⟩,(R Z2350 u38 38),Z3375⟩,⟨⟨(R u91 Z544 91),Z5857,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z7077,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2641 u116 116),Z3690⟩,⟨⟨Z758,(R (R (R Z6204 u10 10) u74 74) u104 104),Z758,Z758⟩,⟨(R u27 Z1565 27),(R (R (R Z7259 u10 10) u74 74) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R (R Z2911 u104 104) u116 116) u118 118),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z989,Z6743,Z989,Z989⟩,⟨(R u37 Z1960 37),(R (R Z7554 u110 110) u118 118),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3197,Z5021⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5499,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1228,(R Z6948 u70 70),Z1228,Z1228⟩,Z2427,Z3451⟩,⟨⟨(R Z612 u74 74),(R (R (R Z6034 u10 10) u70 70) u74 74),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u21 Z1455 21),Z7144,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u52 (R Z2672 u36 36) 52),Z3756⟩,⟨⟨Z793,(R Z6318 u104 104),Z793,Z793⟩,⟨Z1626,(R Z7299 u104 104),Z1626,Z1626⟩,(R u121 Z2944 121),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R Z1039 u116 116),Z6774,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u57 Z2076 57),(R Z7771 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3259,(R Z5092 u36 36)⟩⟩,⟨⟨⟨Z176,Z5736,Z176,Z176⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7006 u70 70) u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u44 Z2448 44),Z3546⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6067 u70 70),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1508,(R (R Z7186 u10 10) u74 74),Z1508,Z1508⟩,Z2830,Z3823⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6572 u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1651,(R Z7408 u118 118),Z1651,Z1651⟩,Z2998,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨(R u21 Z1099 21),(R Z6858 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2217 u108 108),(R Z7810 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3280,Z5174⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z5784 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),(R (R Z7041 u10 10) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2537 u97 97) u117 117),Z3615⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z6138 u104 104),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1536,(R (R Z7213 u10 10) u74 74),Z1536,Z1536⟩,(R u52 Z2866 52),Z3883⟩,⟨⟨Z925,(R Z6715 u70 70),Z925,Z925⟩,⟨(R Z1788 u36 36),(R Z7478 u110 110),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z3106 57),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z1132,(R Z6899 u70 70),Z1132,Z1132⟩,(R u44 (R Z2248 u36 36) 44),Z3310,(R Z5379 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20193 ok20193)
