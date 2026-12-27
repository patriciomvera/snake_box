import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s36247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 9445723866517553774662) (lf 57349)) (node (lf 130304007577765) (lf 1080980471888609364) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989263) (lf 1062947927746248716) (lf 6375989263) (lf 6375989263)) (node (lf 13429734148749317144620) (lf 1071933684510752780) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 8855211860285916020764) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 135802974240838) (lf 6376087579) (lf 6376087579)) (node (lf 70926084153425) (lf 738675006653104154) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1677910025) (lf 3219847) (lf 1677910025) (lf 1677910025)) (node (lf 12953542813) (lf 1026930677881012270) (lf 12953542813) (lf 12953542813)) (node (lf 140752589668572) (lf 1044919782924828680) (lf 140752589668572) (lf 140752589668572)) (node (lf 974951) (lf 8117450188125295378468) (lf 974951) (lf 974951))) (node (node (lf 29140078370853) (lf 1116999921246863400) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 1080990369439416422) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 1153052355081388040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 115457138711701987074490430) (lf 130857453863016) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597573) (lf 3244321) (lf 1062977062656868432) (lf 1597573)) (node (lf 97318524477583) (lf 1080989267981631588) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 990890334647713818) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 6051225688587089690638) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745353871) (lf 3277145) (lf 11745353871) (lf 11745353871)) (node (lf 516153) (lf 9150422816960100646942) (lf 516153) (lf 516153)) (node (lf 68725718556701) (lf 999920075568562268) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303419314353) (lf 8560081968405024210970) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8043618172539877081226) (lf 878287699444989976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980025501) (lf 1080987068354396218) (lf 16980025501) (lf 16980025501)) (node (lf 59930430971973) (lf 13288128520) (lf 59930430971973) (lf 59930430971973)) (node (lf 1121531563521933496) (lf 8191345250811324891172) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412526040113757855906) (lf 123158389964846) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736546106338197510) (lf 135799081369608) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044840) (lf 8191048000041778364428) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 70927023841393) (lf 8560181059691454447664) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 9445777922907221852254) (lf 2483134469)) (node (lf 35737416622121) (lf 1008893188150378520) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 16577331248) (lf 134705007206597) (lf 134705007206597)) (node (lf 110621361578709332299202606) (lf 120955809267726) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10537345171) (lf 3408231) (lf 10537345171) (lf 10537345171)) (node (lf 2023575) (lf 123158725460008) (lf 2023575) (lf 2023575)) (node (lf 8265136760400524181660) (lf 1153057310265835630) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023651) (lf 999883785980477466) (lf 2023651) (lf 2023651))) (node (node (lf 2080595991) (lf 1144021517937393688) (lf 2080595991) (lf 2080595991)) (node (lf 4228243487) (lf 9298276011418640646208) (lf 4228243487) (lf 4228243487)) (node (lf 134706081112293) (lf 891820483057057800) (lf 134706081112293) (lf 134706081112293)) (node (lf 9372081034554964132026) (lf 130853695766576) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1384489) (lf 109964250529850) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 120958292295688) (lf 876635) (lf 876635)) (node (lf 128108474212521) (lf 107761535320076) (lf 128108474212521) (lf 128108474212521)) (node (lf 141304358969569) (lf 8781713125362212110384) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607919) (lf 9371810764144247308312) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951382) (lf 1112519961656279088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1974385) (lf 9445615749340171108366) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8855464068462118993960) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 738668406630367240) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389566517) (lf 108862657576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 999903581552459926) (lf 1116999920575774750) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575985) (lf 1080990367828803686) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 127550328799240) (lf 1892455) (lf 1892455)) (node (lf 141304224719085) (lf 140750776959046) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 128104984289445) (lf 1144021520621748288) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058124478226382986) (lf 882803942651101196) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040960235) (lf 8191237151226128269324) (lf 16040960235) (lf 16040960235)) (node (lf 9482770506746634698944) (lf 8560289157077627813956) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 548869) (lf 3162383) (lf 9445732873716808532038) (lf 548869)) (node (lf 11611185293) (lf 1035945575126450262) (lf 11611185293) (lf 11611185293)) (node (lf 13893165199) (lf 1153019920293822476) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091627) (lf 8707854071681992327180) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652997285959254020) (lf 3195211) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716797751741530148) (lf 1035951070067343388) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853203) (lf 1112516664597741638) (lf 14832853203) (lf 14832853203)) (node (lf 111225898279995991999184944) (lf 8781388854094412939290) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 16980074677) (lf 1117015864568119342) (lf 16980074677) (lf 16980074677)) (node (lf 17181712604) (lf 792723697592205320) (lf 17181712604) (lf 17181712604)) (node (lf 2023655) (lf 891802891542118436) (lf 2023655) (lf 2023655))) (node (node (lf 88253503491431971867082756) (lf 878300894926897196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 1135043460572610680) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243941) (lf 7305550241306580729868) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358887615) (lf 140753461313646) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597575) (lf 3227941) (lf 1153051255569743952) (lf 1597575)) (node (lf 131403519221903) (lf 1080990367493259366) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 806241101328810020) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298240007367613317292) (lf 8707556835206096961550) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1163404) (lf 3277149) (lf 1163404) (lf 1163404)) (node (lf 1564857) (lf 1026943870946803742) (lf 1564857) (lf 1564857)) (node (lf 1567320846287667228) (lf 1112518865097424988) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1153054011731804336) (lf 8117450182627737239578) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 51129237069837) (lf 837753102903230488) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671697354908) (lf 9298276008120105762874) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 64328745918501) (lf 15570108424) (lf 64328745918501) (lf 64328745918501)) (node (lf 8389615707) (lf 8707863092075386617892) (lf 8389615707) (lf 8389615707))) (node (node (lf 8412526040113757855876) (lf 1116999921649516590) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7896134315035445444742) (lf 417800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659657) (lf 90169349013516) (lf 128108608659657) (lf 128108608659657)) (node (lf 70927023743041) (lf 990888681219424304) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 9445795942803289505896) (lf 11074117765)) (node (lf 62125695672361) (lf 1008900884731887640) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269653364932) (lf 16577511494) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203907735783) (lf 140747018862606) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537345157) (lf 3309929) (lf 10537345157) (lf 10537345157)) (node (lf 3825639465) (lf 1117002670025932840) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 9395339272) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056371) (lf 8191345245313766752282) (lf 2056371) (lf 2056371))) (node (node (lf 2080563215) (lf 109961632899100) (lf 2080563215) (lf 2080563215)) (node (lf 12953575599) (lf 1144030867007455316) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644005) (lf 1044942872669356040) (lf 134705812644005) (lf 134705812644005)) (node (lf 68727329366109) (lf 120959433146436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26940786647049) (lf 1116994971498381370) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794253) (lf 140749501890568) (lf 1794253) (lf 1794253)) (node (lf 136904835670185) (lf 122055186694156) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304358772929) (lf 8560181070686570725444) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 12953460909) (lf 1008922874964770840) (lf 12953460909) (lf 12953460909)) (node (lf 8120885333) (lf 107764152664132) (lf 8120885333) (lf 8120885333)) (node (lf 62129856946225) (lf 8191345238716696985614) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517438318590189256710) (lf 3391859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416524441) (lf 9150666016837537234984) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 990869989521211400) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980582645) (lf 127554355527716) (lf 16980582645) (lf 16980582645))) (node (node (lf 4362330141) (lf 878297596123529256) (lf 4362330141) (lf 4362330141)) (node (lf 12953526449) (lf 1144046260170244208) (lf 12953526449) (lf 12953526449)) (node (lf 108203214782563847118798886) (lf 1044956066809085960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249050861) (lf 15838576720) (lf 17249050861) (lf 17249050861))) (node (node (lf 8560118009301034123428) (lf 15034024003) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906611405) (lf 76971183071244) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 9445615748240659480588) (lf 16846282987) (lf 16846282987)) (node (lf 3318163) (lf 8781695121958818873412) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 999920069864292432) (lf 548871)) (node (lf 1062946280693858444) (lf 126458871177318) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 184725470322766) (lf 738668412200583182) (lf 184725470322766) (lf 184725470322766)) (node (lf 132507057823917) (lf 8707863078881247084556) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734477) (lf 3211601) (lf 13758734477) (lf 13758734477)) (node (lf 12416622757) (lf 1144037461124431900) (lf 12416622757) (lf 12416622757)) (node (lf 16846151899) (lf 135804450734160) (lf 16846151899) (lf 16846151899)) (node (lf 141303419363565) (lf 120956614574106) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85232590957989897477251082) (lf 3383707) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953493677) (lf 1008911881727377460) (lf 12953493677) (lf 12953493677)) (node (lf 15369789603) (lf 990882084149297160) (lf 15369789603) (lf 15369789603)) (node (lf 113643749955258445950943288) (lf 8781541981979301953572) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88255274414894044227608580) (lf 1026927928967725100) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125908377215173) (lf 9150621013826612281444) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243881) (lf 8559928838321111941132) (lf 62129454243881) (lf 62129454243881)) (node (lf 140203773386943) (lf 8191237171017337569328) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3424553) (lf 8781650099156684619868) (lf 1335443)) (node (lf 1071961176731410598) (lf 1117024662070427760) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51132995625029) (lf 1112497970618089508) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826572574823) (lf 7305649321597894688782) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1441932) (lf 3277151) (lf 1441932) (lf 1441932)) (node (lf 1564851) (lf 1135030262003892254) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 1112518865902731368) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007715) (lf 8781532969282489057306) (lf 1007715) (lf 1007715))) (node (node (lf 14832345243) (lf 123155503054859) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 1026943873228505152) (lf 1564735) (lf 1564735)) (node (lf 107598382910851810972958756) (lf 882802288551657480) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 16980599019) (lf 9445795905419894161444) (lf 16980599019) (lf 16980599019))) (node (node (lf 6912598055) (lf 109964250480692) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147973) (lf 135801497583624) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 738667310071709708) (lf 132506789404841) (lf 132506789404841)) (node (lf 70926621089857) (lf 8560280138883256778800) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 11216124835161333661736) (lf 7896017195049270280216) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5839052823) (lf 15570722920) (lf 5839052823) (lf 5839052823)) (node (lf 131407411994799) (lf 8117360104038119899150) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295670937) (lf 3260781) (lf 14295670937) (lf 14295670937)) (node (lf 4362543129) (lf 1008923975550156840) (lf 4362543129) (lf 4362543129)) (node (lf 12913288357382577635406) (lf 76971182751752) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 9224480056518695862450) (lf 9445723842328297963546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86441664369572064459407374) (lf 123155771842588) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325087) (lf 126458871218278) (lf 12819325087) (lf 12819325087)) (node (lf 130307497435301) (lf 108857020432392) (lf 130307497435301) (lf 130307497435301)) (node (lf 14020102025499227553884) (lf 130855037943876) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 57727649128457) (lf 963877535526600768) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794255) (lf 806229005090111500) (lf 1794255) (lf 1794255)) (node (lf 9150634525732254580904) (lf 140746884644876) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 141304224686305) (lf 999906875724660804) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1188972293469052934) (lf 3178821) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16174686377) (lf 1080987066072694808) (lf 16174686377) (lf 16174686377)) (node (lf 189121772027928) (lf 1044942877702815812) (lf 189121772027928) (lf 189121772027928)) (node (lf 70926084202545) (lf 8560289127390813863950) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 1144024268058640428) (lf 1531963) (lf 1531963)) (node (lf 140202699514015) (lf 738675003700232200) (lf 140202699514015) (lf 140202699514015)) (node (lf 16980549861) (lf 7305703376888051138596) (lf 16980549861) (lf 16980549861))) (node (node (lf 158333969612828) (lf 109962438205480) (lf 158333969612828) (lf 158333969612828)) (node (lf 1153027620231119024) (lf 1117015867118256212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608643271) (lf 1044957166320730120) (lf 128108608643271) (lf 128108608643271)) (node (lf 16980549853) (lf 127558113624156) (lf 16980549853) (lf 16980549853))) (node (node (lf 1417261) (lf 126457260564582) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 990890333708189708) (lf 5436465223) (lf 5436465223)) (node (lf 68726792478821) (lf 8560181039900245147660) (lf 68726792478821) (lf 68726792478821)) (node (lf 3178761) (lf 990900775847329862) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1153042459476590672) (lf 1106053)) (node (lf 11142112670088899641358) (lf 136354475827320) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 184725470322766) (lf 882803943590625306) (lf 184725470322766) (lf 184725470322766)) (node (lf 139104127590605) (lf 9445777877827245113356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961593105863866925062) (lf 3342673) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1482917) (lf 1008901984646184990) (lf 1482917) (lf 1482917)) (node (lf 9224371956933029675162) (lf 129754385449040) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303419363505) (lf 130852219371546) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980123821) (lf 1144037462735044660) (lf 16980123821) (lf 16980123821)) (node (lf 8634112179769926238370) (lf 1071946878649925640) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956185273) (lf 1044925280483409956) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 125905424130181) (lf 1144021519279570988) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 9372063014101892137072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738601) (lf 84671790792716) (lf 66527500738601) (lf 66527500738601)) (node (lf 9445881518900173848766) (lf 9445615768031868780592) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1089541) (lf 3359023) (lf 8781713149551467921500) (lf 1089541)) (node (lf 1071961176664227982) (lf 1144050657881211000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 1112511164757819428) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826438291503) (lf 8781388847497343172622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1728659) (lf 3424613) (lf 1728659) (lf 1728659)) (node (lf 1564823) (lf 8855211866882985787432) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 1153049059969204328) (lf 139103322218701) (lf 139103322218701)) (node (lf 2007267) (lf 8560181047596826542106) (lf 2007267) (lf 2007267))) (node (node (lf 14832345229) (lf 1080947480969371672) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 1144037463540351040) (lf 8523358271) (lf 8523358271)) (node (lf 128108474425509) (lf 999895880608120840) (lf 128108474425509) (lf 128108474425509)) (node (lf 17114816731) (lf 120958090969136) (lf 17114816731) (lf 17114816731))) (node (node (lf 15503515811) (lf 1116999922052169780) (lf 15503515811) (lf 15503515811)) (node (lf 15570903238) (lf 135802839924744) (lf 15570903238) (lf 15570903238)) (node (lf 132506789388489) (lf 8707601870102859120652) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304359002353) (lf 8560289146082511536176) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 2617319431) (lf 2617319431)) (node (lf 106114751783081) (lf 1008908581313396760) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976631447) (lf 882803945067020336) (lf 122609976631447) (lf 122609976631447)) (node (lf 8855513644349823500462) (lf 8191237152325639897102) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087519273106) (lf 3285391) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8120639513) (lf 1117015864165466152) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 1062926485121237000) (lf 123710025195735) (lf 123710025195735)) (node (lf 8121131093) (lf 8781713113267584204826) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218043535) (lf 1144021518205829148) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 1035953272043389028) (lf 17114325151) (lf 17114325151)) (node (lf 8707908163813707907236) (lf 1062958370958917640) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17249050875) (lf 122059079008326) (lf 17249050875) (lf 17249050875))) (node (node (lf 97318121824421) (lf 1080969471201927232) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925315) (lf 1112479277309526028) (lf 1925315) (lf 1925315)) (node (lf 7449976939) (lf 8707655913298387664908) (lf 7449976939) (lf 7449976939)) (node (lf 141303956119745) (lf 8560280149878373056580) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 221195) (lf 3293509) (lf 221195) (lf 221195)) (node (lf 483379) (lf 1008893188418813980) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 1071964475467087940) (lf 1794139) (lf 1794139)) (node (lf 62129722695729) (lf 90170288537626) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (node (lf 16845856923) (lf 8486340039101441851438) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161129118) (lf 891797393312530440) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16443547829) (lf 8707655926492527198244) (lf 16443547829) (lf 16443547829))) (node (node (lf 15235063971) (lf 123158389915688) (lf 15235063971) (lf 15235063971)) (node (lf 1614019) (lf 9150621006130030886998) (lf 1614019) (lf 1614019)) (node (lf 131407143526599) (lf 1071984262045827080) (lf 131407143526599) (lf 131407143526599)) (node (lf 70927023726687) (lf 129757271130206) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 59926403915789) (lf 136352865214584) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 1044912086343639052) (lf 6375989319) (lf 6375989319)) (node (lf 62129722662957) (lf 990868890010124300) (lf 62129722662957) (lf 62129722662957)) (node (lf 3293449) (lf 1071965570347958342) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3260685) (lf 8560289158177139441734) (lf 90117)) (node (lf 11879686285) (lf 1117009268907638868) (lf 11879686285) (lf 11879686285)) (node (lf 7449731087) (lf 1112518859728715788) (lf 7449731087) (lf 7449731087)) (node (lf 13429788193594314407980) (lf 1152998479011381260) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206980094170578948) (lf 3260743) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466531) (lf 1008911880116764700) (lf 1466531) (lf 1466531)) (node (lf 6107586587) (lf 990900781685899334) (lf 6107586587) (lf 6107586587)) (node (lf 70926084153393) (lf 8117306067439661121562) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3825410057) (lf 3375485) (lf 3825410057) (lf 3825410057)) (node (lf 16980123835) (lf 1035937877135769646) (lf 16980123835) (lf 16980123835)) (node (lf 15101313244) (lf 1062934181702746120) (lf 15101313244) (lf 15101313244)) (node (lf 974935) (lf 8191237164420267802660) (lf 974935) (lf 974935))) (node (node (lf 55528357437477) (lf 1135014319756378152) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221260487139394) (lf 1117024664016584816) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870068535266164902) (lf 5682236762817187397644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358985967) (lf 140753058660456) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1138823) (lf 3277089) (lf 1071984262045827152) (lf 1138823)) (node (lf 131403519221927) (lf 1117018065000661092) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698586323) (lf 1062947928685772826) (lf 14698586323) (lf 14698586323)) (node (lf 8855504637150434525356) (lf 7231817309306648477710) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892837519) (lf 3178845) (lf 13892837519) (lf 13892837519)) (node (lf 466983) (lf 1008911880250982430) (lf 466983) (lf 466983)) (node (lf 1567320846287716436) (lf 1044956071842349148) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1153054011731837160) (lf 8707655920994969059354) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1286173) (lf 878294296514854936) (lf 1286173) (lf 1286173)) (node (lf 16979959965) (lf 1117015865373425722) (lf 16979959965) (lf 16979959965)) (node (lf 59930430971941) (lf 655368) (lf 59930430971941) (lf 59930430971941)) (node (lf 1153058410315186360) (lf 8707854084876131860516) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8412490009117514285188) (lf 1026927929101942830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 98416625664008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028456) (lf 8559982881516640485388) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 70927023841345) (lf 8707755012281399296048) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 8781713150650979549278) (lf 4630618117)) (node (lf 62125695688745) (lf 8855148807692109463576) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804037) (lf 13154803780) (lf 14832804037) (lf 14832804037)) (node (lf 132507192090855) (lf 127552879132686) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295441555) (lf 3457383) (lf 14295441555) (lf 14295441555)) (node (lf 9076653869361316282518) (lf 1026930677478359080) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 639588113840177160) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023603) (lf 1044919782925271066) (lf 2023603) (lf 2023603))) (node (node (lf 2080595983) (lf 878288799225069596) (lf 2080595983) (lf 2080595983)) (node (lf 8523341871) (lf 9372062987713613070400) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132933) (lf 107757508788232) (lf 130307766132933) (lf 130307766132933)) (node (lf 2072701) (lf 140749300564016) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 963877535123947578) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063621130) (lf 135804450734088) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136905372803273) (lf 108861046964236) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304358969537) (lf 891820483728162884) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (node (lf 16174686383) (lf 123158725328920) (lf 16174686383) (lf 16174686383)) (node (lf 1108003719927611542) (lf 1153019922709741616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129856946281) (lf 8560181040999756775438) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 3482023) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 9150611973642008690728) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862863) (lf 9529573384) (lf 140202833862863) (lf 140202833862863)) (node (lf 7852564565) (lf 11006509092) (lf 7852564565) (lf 7852564565))) (node (node (lf 999903581552459918) (lf 1135014319085289502) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664705568816) (lf 1117019164847833190) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 61029942616135) (lf 130849266335752) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224719069) (lf 14764703824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 128105521160357) (lf 116561655914580) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738501) (lf 882782500765073420) (lf 14832738501) (lf 14832738501)) (node (lf 15906726115) (lf 8560172032700990390284) (lf 15906726115) (lf 15906726115)) (node (lf 9482770504547611443392) (lf 8707863109667572662340) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 90119) (lf 3211535) (lf 8707908146763358076998) (lf 90119)) (node (lf 15906218149) (lf 1080981571400237142) (lf 15906218149) (lf 15906218149)) (node (lf 16040845519) (lf 1153057303689166860) (lf 16040845519) (lf 16040845519)) (node (lf 139104127639781) (lf 8781641047976964751372) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10537246853) (lf 3244363) (lf 10537246853) (lf 10537246853)) (node (lf 1387172460663054386) (lf 1080987066341130268) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16846135515) (lf 1112518863621029958) (lf 16846135515) (lf 16846135515)) (node (lf 111225898279995991730552880) (lf 107762474844186) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673631771) (lf 3473789) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550774941) (lf 8855464071760653877294) (lf 12550774941) (lf 12550774941)) (node (lf 6913040483) (lf 882795691481792520) (lf 6913040483) (lf 6913040483)) (node (lf 2023639) (lf 8117459195324550135844) (lf 2023639) (lf 2023639))) (node (node (lf 88255274414894044227608610) (lf 878307491996762156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747322053) (lf 1144050659827368056) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 639588118269378572) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358756543) (lf 7305793455477668479024) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1153052355081388112) (lf 1204363)) (node (lf 131403384938639) (lf 1117019164512288870) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 882803944261713956) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 90169483231246) (lf 1957999) (lf 1957999))) (node (node (lf 11812323468) (lf 3342685) (lf 11812323468) (lf 11812323468)) (node (lf 1515687) (lf 1035951070201561118) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 1071977669606621276) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153054011597586608) (lf 8191237158922709663770) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 6241361933) (lf 878304192119652376) (lf 6241361933) (lf 6241361933)) (node (lf 1135012671697289372) (lf 123158725656640) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 59930162274341) (lf 15838576648) (lf 59930162274341) (lf 59930162274341)) (node (lf 8389615675) (lf 8781650068370359042084) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368103) (lf 1135014320159031342) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1466376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 6493992581253686394892) (lf 128108608659625) (lf 128108608659625)) (node (lf 70926889590897) (lf 1044931877553176624) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 9445804950002544263272) (lf 13221601413)) (node (lf 62126769446957) (lf 8855211858086892765208) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 1466448) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 7231916388498450808846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147990681) (lf 3178861) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 1144024267790204968) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 792710503452475400) (lf 1826911) (lf 1826911)) (node (lf 1859795) (lf 8560280126788628873242) (lf 1859795) (lf 1859795))) (node (node (lf 6375596055) (lf 109964250284060) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 123159665246294) (lf 12953575583) (lf 12953575583)) (node (lf 128108474179749) (lf 1062957271447273480) (lf 128108474179749) (lf 128108474179749)) (node (lf 114852675792889672658419804) (lf 122058944790596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727649128485) (lf 1116999922454822970) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925325) (lf 140754065293320) (lf 1925325) (lf 1925325)) (node (lf 9150666052579048063176) (lf 127552744914956) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141304224751857) (lf 8707755023276515573828) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 891803995751956615) (lf 3440961) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16174686381) (lf 1008923974476415000) (lf 16174686381) (lf 16174686381)) (node (lf 5839167513) (lf 990899682174271556) (lf 5839167513) (lf 5839167513)) (node (lf 70926084202601) (lf 8560280120191559106574) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268893331) (lf 3424627) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 1008905284120641580) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 999877188910170120) (lf 140202699612319) (lf 140202699612319)) (node (lf 16712114405) (lf 129753378816036) (lf 16712114405) (lf 16712114405))) (node (node (lf 4362330137) (lf 878300894658461736) (lf 4362330137) (lf 4362330137)) (node (lf 17248559289) (lf 1144052857240010876) (lf 17248559289) (lf 17248559289)) (node (lf 108203214755541699262988326) (lf 1062970465587003400) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 17249050845) (lf 15972810832) (lf 17249050845) (lf 17249050845))) (node (node (lf 1044931881915957412) (lf 15034024131) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14832738445) (lf 76973800554508) (lf 14832738445) (lf 14832738445)) (node (lf 1126030764565946594) (lf 891789697402585100) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3326211) (lf 9445777908613570691140) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 1044956066809086032) (lf 286739)) (node (lf 1433647) (lf 131956428636171) (lf 1433647) (lf 1433647)) (node (lf 22549241934) (lf 12013649934) (lf 22549241934) (lf 22549241934)) (node (lf 139104396091597) (lf 8781650055176219508748) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7527046286980775231620) (lf 3244369) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515701) (lf 9372026939125384740892) (lf 1515701) (lf 1515701)) (node (lf 14967070875) (lf 127550328799283) (lf 14967070875) (lf 14967070875)) (node (lf 132507192107185) (lf 122056126218266) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957988797898440714) (lf 3408255) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953493661) (lf 123158725558324) (lf 12953493661) (lf 12953493661)) (node (lf 15772475619) (lf 999889283538255880) (lf 15772475619) (lf 15772475619)) (node (lf 141303956283625) (lf 9445624768634053771300) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125905424130211) (lf 1080971124496269356) (lf 125905424130211) (lf 125905424130211)) (node (lf 7822338331541218279556) (lf 9150666049822886068324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500754985) (lf 8707502790911056789516) (lf 66527500754985) (lf 66527500754985)) (node (lf 9445881521099734106334) (lf 8560172052492199690288) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3457321) (lf 8707908158857985982556) (lf 1597587)) (node (lf 1071953480082833550) (lf 1135039060579942512) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241820741) (lf 90167940087844) (lf 6241820741) (lf 6241820741)) (node (lf 62129856897071) (lf 8191093037137563779086) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 1466535) (lf 1144037461258649630) (lf 1466535) (lf 1466535)) (node (lf 123709890928845) (lf 1071984262045827123) (lf 123709890928845) (lf 123709890928845)) (node (lf 111830139851395718072385586) (lf 891797393983979546) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537361549) (lf 123155503407128) (lf 10537361549) (lf 10537361549)) (node (lf 4362592315) (lf 1080987068757049408) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304034852) (lf 891809487940616200) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 16980599003) (lf 107763951239216) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745435815) (lf 123158390014004) (lf 11745435815) (lf 11745435815)) (node (lf 127556839325892) (lf 107756703342600) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 8117306059743079727116) (lf 136904835915977) (lf 136904835915977)) (node (lf 14167680482238421467248) (lf 8707854091473201627184) (lf 14167680482238421467248) (lf 14167680482238421467248)))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 97318524526761) (lf 1008905282778464280) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641470535) (lf 16577790056) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773452463) (lf 8707655914397899292686) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670941) (lf 3309933) (lf 14295670941) (lf 14295670941)) (node (lf 8120705081) (lf 8855401018067335692328) (lf 8120705081) (lf 8120705081)) (node (lf 12913148743045081579550) (lf 990868890009567240) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 2007157) (lf 8707863086577828479002) (lf 2007157) (lf 2007157))) (node (node (lf 87421577519247) (lf 123158389817372) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 131956429357168) (lf 17114325179) (lf 17114325179)) (node (lf 134705543946405) (lf 990900775847247880) (lf 134705543946405) (lf 134705543946405)) (node (lf 14020088513050675347548) (lf 140750642741316) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728185999369) (lf 123158390112320) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925327) (lf 1112473779751305228) (lf 1925327) (lf 1925327)) (node (lf 9150666052579047833768) (lf 7231916387398939181068) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 141304224555201) (lf 1071964470836330564) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188972293469052932) (lf 3195205) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16174817457) (lf 1117015863091724312) (lf 16174817457) (lf 16174817457)) (node (lf 1549304248285167640) (lf 1112516664463523908) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 62129856716849) (lf 8707908115977032499214) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (node (lf 1414197357364863026) (lf 1080987067414872108) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 9371954918371161194702) (lf 10334978056) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980549845) (lf 792723699739787300) (lf 16980549845) (lf 16980549845))) (node (node (lf 158333969612824) (lf 109964250382376) (lf 158333969612824) (lf 158333969612824)) (node (lf 1597507) (lf 1026943874704900182) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 1062971565098647560) (lf 131407277777095) (lf 131407277777095)) (node (lf 16980484317) (lf 129757136912476) (lf 16980484317) (lf 16980484317))) (node (node (lf 26941055082509) (lf 131954818244720) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 990868891822161932) (lf 6376005711) (lf 6376005711)) (node (lf 59930565189677) (lf 8707754992490189996044) (lf 59930565189677) (lf 59930565189677)) (node (lf 3211529) (lf 999907975236288582) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1044957166320730192) (lf 1138821)) (node (lf 11142328850567662002214) (lf 138553499082876) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 22549495889) (lf 891811142845382682) (lf 22549495889) (lf 22549495889)) (node (lf 139104127590573) (lf 8781713105571002810380) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598986) (lf 3539287) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443154597) (lf 1008905283181117470) (lf 16443154597) (lf 16443154597)) (node (lf 1810525) (lf 135805524607056) (lf 1810525) (lf 1810525)) (node (lf 141303419347177) (lf 7231916395095520575514) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6862900449933387776138) (lf 3211649) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980123805) (lf 1144024268998164538) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 1153011673150554120) (lf 1876069) (lf 1876069)) (node (lf 1153058410315284712) (lf 1062939679261327396) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 125906229502117) (lf 878307492130979886) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 9372081028500401651824) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 7231817308207136849932) (lf 66528037642281) (lf 66528037642281)) (node (lf 9408965512754617893054) (lf 891809488611885104) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3408175) (lf 9445795936206219739228) (lf 872488965)) (node (lf 1450033) (lf 1144052856904466556) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 1112516662316040228) (lf 121510330785989) (lf 121510330785989)) (node (lf 110621361578709332567834702) (lf 107761669537806) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 6862972514117985091624) (lf 2023615) (lf 2023615)) (node (lf 139103053717709) (lf 1153057309863182440) (lf 139103053717709) (lf 139103053717709)) (node (lf 2007251) (lf 8707755000186771390490) (lf 2007251) (lf 2007251))) (node (node (lf 1810589) (lf 1080971123154092056) (lf 1810589) (lf 1810589)) (node (lf 4228341807) (lf 9150666030031676768320) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681093) (lf 1044931877552914440) (lf 130307497681093) (lf 130307497681093)) (node (lf 17114816699) (lf 122057602613296) (lf 17114816699) (lf 17114816699))) (node (node (lf 11745419399) (lf 1135014320561684532) (lf 11745419399) (lf 11745419399)) (node (lf 15570903236) (lf 108863664209928) (lf 15570903236) (lf 15570903236)) (node (lf 132506789388457) (lf 8781388846397831544844) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304359002337) (lf 8781650074967428808752) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 4764803079) (lf 4764803079)) (node (lf 11879702697) (lf 9150422813661565763608) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 1112496871911751728) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372026984762365821102) (lf 8560172033800502018062) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087250788484) (lf 3309935) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526453) (lf 1135030262674980904) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 1071933684510195720) (lf 140202833862875) (lf 140202833862875)) (node (lf 8121131061) (lf 9445795899922336022554) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592719) (lf 878307491057238046) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 1080989268317175908) (lf 1581121) (lf 1581121)) (node (lf 9003056068993060733092) (lf 1153030364848504840) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 139105067180253) (lf 127556637229126) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 128104447402149) (lf 1080971125838446656) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925339) (lf 12013633548) (lf 1925339) (lf 1925339)) (node (lf 7315742819) (lf 8781442889593360089100) (lf 7315742819) (lf 7315742819)) (node (lf 141303419248833) (lf 8707854102468317904964) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1155211) (lf 3342661) (lf 1155211) (lf 1155211)) (node (lf 417827) (lf 900812294920142876) (lf 417827) (lf 417827)) (node (lf 6376104027) (lf 1112519962998456388) (lf 6376104027) (lf 6376104027)) (node (lf 70926084186193) (lf 6493992588950267789338) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429642887) (lf 3473785) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 9150422825756193669166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918370892693662) (lf 84667764260872) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16443416757) (lf 8781442902787499622436) (lf 16443416757) (lf 16443416757))) (node (node (lf 15235080355) (lf 1026927928699289640) (lf 15235080355) (lf 15235080355)) (node (lf 1630403) (lf 1080989269927788644) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 1153049056546455560) (lf 131407143297191) (lf 131407143297191)) (node (lf 115457138711704186634747998) (lf 130856782774366) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1351139265060642852) (lf 138551888470140) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 7449731143) (lf 1044933529236733964) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930605) (lf 999876089399083020) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326217) (lf 1153030364848586822) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 8707863110767084290118) (lf 155653)) (node (lf 15906250925) (lf 1135023667417153620) (lf 15906250925) (lf 15906250925)) (node (lf 14966972615) (lf 1071955127001006092) (lf 14966972615) (lf 14966972615)) (node (lf 13429788191944845590572) (lf 8191345237617185357836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206988890263601156) (lf 3342663) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466515) (lf 123158725361692) (lf 1466515) (lf 1466515)) (node (lf 8255135771) (lf 999907980940656710) (lf 8255135771) (lf 8255135771)) (node (lf 62129454063665) (lf 8191093043734633545754) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 204809) (lf 3391869) (lf 204809) (lf 204809)) (node (lf 12550840493) (lf 1144024268192858158) (lf 12550840493) (lf 12550840493)) (node (lf 140752589668572) (lf 1071941381091704840) (lf 140752589668572) (lf 140752589668572)) (node (lf 2040055) (lf 8707745998485074772004) (lf 2040055) (lf 2040055))) (node (node (lf 55528894308389) (lf 1144021519011135528) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459212463387459588) (lf 1135039062526099568) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076870067985174806694) (lf 78074720927756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358985951) (lf 130857722298476) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1204359) (lf 3326241) (lf 1153049056546455632) (lf 1204359)) (node (lf 105015240155279) (lf 1135032463510175844) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 12013830180) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007368015970476) (lf 7305604285601620901902) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7600842271574514024582) (lf 3195229) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93696104730989123072213014) (lf 123158725378078) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567303803656110108) (lf 1112516666074136668) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1085498367919587504) (lf 7305793443383040573466) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1946378253) (lf 878297595049787416) (lf 1946378253) (lf 1946378253)) (node (lf 864793395117523100) (lf 1135030263882940474) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 57731139018789) (lf 14764703752) (lf 57731139018789) (lf 57731139018789)) (node (lf 2056315) (lf 8781641061171104284708) (lf 2056315) (lf 2056315))) (node (node (lf 8412526037914533249156) (lf 1035935128356700206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 135800021008392) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 8707556834106585333772) (lf 132506789404901) (lf 132506789404901)) (node (lf 70927023808625) (lf 8781541988576371720240) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 9445804944504986124382) (lf 4630814725)) (node (lf 62126769446959) (lf 1008898685708599320) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482325) (lf 16577495108) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735787) (lf 129751902421006) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295474323) (lf 3539303) (lf 14295474323) (lf 14295474323)) (node (lf 1515577) (lf 1035937876733116456) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 693631310173929480) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056419) (lf 1071941381092147226) (lf 2056419) (lf 2056419))) (node (node (lf 4228112411) (lf 878294296783290396) (lf 4228112411) (lf 4228112411)) (node (lf 8523341855) (lf 9372081002112122585152) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132901) (lf 990899676335603720) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889607277) (lf 108864805060676) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 26940786663433) (lf 123157785698362) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695949) (lf 122057803939848) (lf 1695949) (lf 1695949)) (node (lf 136905372803241) (lf 9395896332) (lf 136905372803241) (lf 136905372803241)) (node (lf 141304358904033) (lf 8117459212916736180292) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 106114751766697) (lf 1080973871933161496) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553853078) (lf 891820490371940420) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084202605) (lf 8707754993589701623822) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838675991) (lf 3539313) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 8855473075661373751336) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 792711602964119560) (lf 140202833862815) (lf 140202833862815)) (node (lf 7852564533) (lf 120957285662756) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581552427150) (lf 1144021518340046878) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575601) (lf 1144040762612105318) (lf 12953575601) (lf 12953575601)) (node (lf 57731273252903) (lf 140746078945288) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249050869) (lf 14898937936) (lf 17249050869) (lf 17249050869))) (node (node (lf 128105521225897) (lf 117661167542358) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906480325) (lf 891811141905858572) (lf 15906480325) (lf 15906480325)) (node (lf 16846266603) (lf 8707745985290935238668) (lf 16846266603) (lf 16846266603)) (node (lf 9482761497348356702400) (lf 8781650085962545086532) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 155655) (lf 3244303) (lf 8781695123058330501190) (lf 155655)) (node (lf 130303739076749) (lf 1117010368419266646) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972559) (lf 806229005224329230) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091621) (lf 9445723834631716569100) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988677) (lf 3342667) (lf 11610988677) (lf 11610988677)) (node (lf 11363716797751741530148) (lf 1117015863360159772) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853147) (lf 1153030368271532102) (lf 14832853147) (lf 14832853147)) (node (lf 111225898279994892218925104) (lf 108861986488346) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859676187) (lf 3539325) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980074669) (lf 1008908583192444980) (lf 16980074669) (lf 16980074669)) (node (lf 15504023779) (lf 891802890870751240) (lf 15504023779) (lf 15504023779)) (node (lf 2039929) (lf 8191246171619522560036) (lf 2039929) (lf 2039929))) (node (node (lf 88255274378863047984037892) (lf 109964250415148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 1144052858850623612) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498665) (lf 8117206980551277395980) (lf 57731273498665) (lf 57731273498665)) (node (lf 140204578824415) (lf 882802289357127728) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1335435) (lf 3375401) (lf 8560289170271767347292) (lf 1335435)) (node (lf 131404458745999) (lf 1135033563021803622) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820755) (lf 1112496871106445348) (lf 6241820755) (lf 6241820755)) (node (lf 69826572574827) (lf 6493992582353198022670) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11812323468) (lf 3162463) (lf 11812323468) (lf 11812323468)) (node (lf 1515671) (lf 1080987066475347998) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 1153042462899437660) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007733) (lf 8560172040397571784730) (lf 1007733) (lf 1007733))) (node (node (lf 10537361549) (lf 878307490654584856) (lf 10537361549) (lf 10537361549)) (node (lf 1135009372759752860) (lf 1035937878343729216) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 107598678076773038304280644) (lf 15972810760) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 8523833403) (lf 8707908128071660404772) (lf 8523833403) (lf 8523833403))) (node (node (lf 3154452519) (lf 1144021519413788718) (lf 3154452519) (lf 3154452519)) (node (lf 8486466154191170060422) (lf 974856) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 7231862344203410636812) (lf 136905372803303) (lf 136905372803303)) (node (lf 70926889590849) (lf 1071953475720052784) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1351813) (lf 3473717) (lf 9445804952201567518828) (lf 1351813)) (node (lf 62126769446953) (lf 1008901984243531800) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376054855) (lf 2023504) (lf 6376054855) (lf 6376054855)) (node (lf 140203907735759) (lf 7305703364793423233038) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295474329) (lf 3195245) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 1008922876038512680) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451415) (lf 882782497342062600) (lf 69825364451415) (lf 69825364451415)) (node (lf 1859763) (lf 8707854079378573721626) (lf 1859763) (lf 1859763))) (node (node (lf 6375596047) (lf 954870333855924252) (lf 6375596047) (lf 6375596047)) (node (lf 17114341567) (lf 1144031966519083094) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079493) (lf 1071964470836232200) (lf 134706081079493) (lf 134706081079493)) (node (lf 14020102025499227619436) (lf 127556503011396) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 31338833158153) (lf 109964250579008) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679499) (lf 806222408020246540) (lf 1679499) (lf 1679499)) (node (lf 9150666052579048063144) (lf 129751768203276) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141304224751841) (lf 8781541999571487998020) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1188963496369373188) (lf 3522881) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12953460905) (lf 1026943870544150552) (lf 12953460905) (lf 12953460905)) (node (lf 8120885273) (lf 999906881429028932) (lf 8120885273) (lf 8120885273)) (node (lf 62129856913489) (lf 8707854072781503954958) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671562903) (lf 3473779) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 1008911881190506540) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579599) (lf 1044913185854963720) (lf 140202699579599) (lf 140202699579599)) (node (lf 16712114389) (lf 130852890460196) (lf 16712114389) (lf 16712114389))) (node (node (lf 4362313753) (lf 878304193193394216) (lf 4362313753) (lf 4362313753)) (node (lf 17248559281) (lf 1008923978502946900) (lf 17248559281) (lf 17248559281)) (node (lf 108203214782563847118569510) (lf 1071977664975962120) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 139104664527069) (lf 17180917840) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1044936280432255142) (lf 125357748936804) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15906480269) (lf 135799081926668) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 8117459182130410602508) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 8781713136357328388164) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3162395) (lf 1062970465587003472) (lf 548883)) (node (lf 61026184060943) (lf 131956428636227) (lf 61026184060943) (lf 61026184060943)) (node (lf 184725470322766) (lf 1112510063769780238) (lf 184725470322766) (lf 184725470322766)) (node (lf 139104396091565) (lf 8707908114877520871436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3260753) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 6862945487022662680606) (lf 12416622757) (lf 12416622757)) (node (lf 14698569883) (lf 127551335628880) (lf 14698569883) (lf 14698569883)) (node (lf 141303419363561) (lf 127553684439066) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85232590957989897410068490) (lf 3441023) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16980123829) (lf 1144024268595511348) (lf 16980123829) (lf 16980123829)) (node (lf 15504007331) (lf 1044925280483049480) (lf 15504007331) (lf 15504007331)) (node (lf 141303956283577) (lf 990882084149657636) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 125906229436579) (lf 1116999921515298860) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 9150666050922397696102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 8781289767206029213708) (lf 66528037642341) (lf 66528037642341)) (node (lf 9445881521099734106302) (lf 8707746005082144538672) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3522857) (lf 8781695135152958406748) (lf 1597603)) (node (lf 1071961176731410574) (lf 1144046259834699888) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7852499029) (lf 1112510065246175268) (lf 7852499029) (lf 7852499029)) (node (lf 69826572574767) (lf 8560027918612425900046) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237139) (lf 3342687) (lf 1237139) (lf 1237139)) (node (lf 1466519) (lf 9372026940224896368670) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 1071984262649856104) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023669) (lf 8117459189826991996954) (lf 2023669) (lf 2023669))) (node (node (lf 14832345243) (lf 1035935126880305176) (lf 14832345243) (lf 14832345243)) (node (lf 4362592303) (lf 1117015865776078912) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132963) (lf 96762392346632) (lf 130307766132963) (lf 130307766132963)) (node (lf 16980598971) (lf 108863462883376) (lf 16980598971) (lf 16980598971))) (node (node (lf 15503532199) (lf 1026927929504596020) (lf 15503532199) (lf 15503532199)) (node (lf 13490503876) (lf 107764152565768) (lf 13490503876) (lf 13490503876)) (node (lf 136904835915945) (lf 8191093036038052151308) (lf 136904835915945) (lf 136904835915945)) (node (lf 14167680482238421401664) (lf 8781641067768174051376) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 11879702701) (lf 9150395792063801491480) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038389123694614) (lf 15839158380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372026984762366017742) (lf 7305793436785970806798) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 810733705035399300) (lf 3342701) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3825541145) (lf 1026943871617892392) (lf 3825541145) (lf 3825541145)) (node (lf 12913288357382577569822) (lf 999876089398525960) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 8389599349) (lf 8707908122574102265882) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031887) (lf 1116999920441557020) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 136354475868280) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229124) (lf 999907975236206600) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 14020102025498824900700) (lf 13288210502) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 89462576903014139050622984) (lf 1026927930309902400) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1695883) (lf 738667308125552652) (lf 1695883) (lf 1695883)) (node (lf 9150666052578913616040) (lf 7305703363693911605260) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 141303956250849) (lf 1153029265336959044) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 106507) (lf 3227973) (lf 106507) (lf 106507)) (node (lf 8855301943827497320616) (lf 1135030261601239064) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 189124053745688) (lf 1062957276212330564) (lf 189124053745688) (lf 189124053745688)) (node (lf 70926084186217) (lf 8781695092272004923406) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642899) (lf 3408249) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 1144037462198173740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8265145767599913156766) (lf 792718200033984520) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980549813) (lf 8117360116132747804708) (lf 16980549813) (lf 16980549813))) (node (node (lf 158333969596440) (lf 954870334661230632) (lf 158333969596440) (lf 158333969596440)) (node (lf 565315) (lf 1080987070233444438) (lf 565315) (lf 565315)) (node (lf 131407277777063) (lf 1071978764487606280) (lf 131407277777063) (lf 131407277777063)) (node (lf 9445872513900345131228) (lf 130856648556636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59926672416805) (lf 131954818703472) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 1112510063635562508) (lf 7449747535) (lf 7449747535)) (node (lf 68726792478765) (lf 8781541968785162420236) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227913) (lf 1044943972181082182) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1062971565098647632) (lf 1204357)) (node (lf 11142328850567662002190) (lf 139653010710654) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5839167571) (lf 1112497969947000858) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 9445795892225754628108) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480967) (lf 3211609) (lf 10671480967) (lf 10671480967)) (node (lf 2007221) (lf 1008908581716049950) (lf 2007221) (lf 2007221)) (node (lf 51133398294557) (lf 135805658841168) (lf 51133398294557) (lf 51133398294557)) (node (lf 132507057856689) (lf 7305703371390492999706) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8043492070650799079562) (lf 3309953) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12148121757) (lf 1008923976758116410) (lf 12148121757) (lf 12148121757)) (node (lf 59930162520133) (lf 11811553288) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445854497302812360888) (lf 1071946878650286116) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125906229436549) (lf 109964250431534) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511682) (lf 9372081032898448162936) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 7305604284502109274124) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 2105473) (lf 8117459201921619902512) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3440943) (lf 8707908159957497610334) (lf 2483101701)) (node (lf 26941189365801) (lf 1008892088638734360) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804051) (lf 1112518861339328548) (lf 14832804051) (lf 14832804051)) (node (lf 110620845065368920025317422) (lf 108861181181966) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 3539301) (lf 14161207443) (lf 14161207443)) (node (lf 1368215) (lf 1008908582387138600) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 1071986461069115443) (lf 139103053717661) (lf 139103053717661)) (node (lf 2007219) (lf 8781541976481743814682) (lf 2007219) (lf 2007219))) (node (node (lf 14832345229) (lf 1116999920173121560) (lf 14832345229) (lf 14832345229)) (node (lf 4228341791) (lf 9298239982621621616704) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 1062946276330831880) (lf 130307497681061) (lf 130307497681061)) (node (lf 16846250171) (lf 127555160834096) (lf 16846250171) (lf 16846250171))) (node (node (lf 15503581351) (lf 1144021519816441908) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 135802974158856) (lf 745551) (lf 745551)) (node (lf 136904835899593) (lf 9445471633052583362572) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304359002305) (lf 8707908134668730171440) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849705) (lf 1008911879848329240) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 1112497971423395888) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762097385646) (lf 8707745986390446866446) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954862087519223940) (lf 3375473) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622761) (lf 1144037461929738280) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 1152998479010824200) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389566565) (lf 96768029491236) (lf 8389566565) (lf 8389566565))) (node (node (lf 855771350710796430) (lf 109964250300446) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575999) (lf 1117018065336205412) (lf 8657575999) (lf 8657575999)) (node (lf 9003074083391570215076) (lf 120952453726216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 16980599021) (lf 129755660517446) (lf 16980599021) (lf 16980599021))) (node (node (lf 128104984289447) (lf 1116999922857476160) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794187) (lf 16577036300) (lf 1794187) (lf 1794187)) (node (lf 8255283307) (lf 7305793435686459179020) (lf 8255283307) (lf 8255283307)) (node (lf 9482770506747171700928) (lf 8781641078763290329156) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1171595) (lf 3162439) (lf 1171595) (lf 1171595)) (node (lf 417811) (lf 1008898685977034780) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 1153029268759904324) (lf 6241869851) (lf 6241869851)) (node (lf 70926084186161) (lf 7231862351899992031258) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953542837) (lf 1008911881324724270) (lf 12953542837) (lf 12953542837)) (node (lf 9371950412022486253726) (lf 990876586591076360) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 991351) (lf 7305793448880598712356) (lf 991351) (lf 991351))) (node (node (lf 1017911383462019235) (lf 1035935127954047016) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1728707) (lf 1117018066946818148) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394310) (lf 1071986461069115400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 115457138711704186634747966) (lf 140752387571806) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11879686309) (lf 139651400097918) (lf 11879686309) (lf 11879686309)) (node (lf 5302181903) (lf 1044912087350706188) (lf 5302181903) (lf 5302181903)) (node (lf 68726792429613) (lf 1044912086343876620) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178765) (lf 8707854103567829532742) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 8781650087062056714310) (lf 286725)) (node (lf 130304007577741) (lf 123159664312331) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1112519959240359948) (lf 16040714439) (lf 16040714439)) (node (lf 13429788193594314358828) (lf 8560280119092047478796) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1206988891270258698) (lf 3162443) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1482805) (lf 1144024266984898588) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 1112511167039520838) (lf 14967087323) (lf 14967087323)) (node (lf 70926083956785) (lf 8707601877799440515098) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12349284502) (lf 3416479) (lf 12349284502) (lf 12349284502)) (node (lf 12550840477) (lf 1080987067549089838) (lf 12550840477) (lf 12550840477)) (node (lf 17181712606) (lf 11006148616) (lf 17181712606) (lf 17181712606)) (node (lf 2089207) (lf 8781532974780047196196) (lf 2089207) (lf 2089207))) (node (node (lf 55528894341157) (lf 878297596391964716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259480481796) (lf 1144046261780856944) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 7231763265011608305676) (lf 1908841) (lf 1908841)) (node (lf 141304358887647) (lf 140753327095916) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335431) (lf 3195173) (lf 1071986461069115472) (lf 1335431)) (node (lf 131404458762415) (lf 1144039662764933220) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 16577232932) (lf 14430134419) (lf 14430134419)) (node (lf 9298226494919463764140) (lf 8559982882616152113166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11879440525) (lf 3244381) (lf 11879440525) (lf 11879440525)) (node (lf 1515699) (lf 1144024267119116318) (lf 1515699) (lf 1515699)) (node (lf 1567320846287716380) (lf 1062970470351863900) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153054011731837104) (lf 882790194729222170) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 6241361947) (lf 878300893584719896) (lf 6241361947) (lf 6241361947)) (node (lf 1135012671697354924) (lf 9150620990736868098106) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 64328745918533) (lf 14898937864) (lf 64328745918533) (lf 64328745918533)) (node (lf 8523849851) (lf 9445723847825856102436) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412526040113556504708) (lf 1080971124630487086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489772093634) (lf 135800692178952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835916005) (lf 8781343810401557757964) (lf 136904835916005) (lf 136904835916005)) (node (lf 70927023808577) (lf 9445624775231123537968) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1155205) (lf 3375413) (lf 8781713156148537688168) (lf 1155205)) (node (lf 35737416605737) (lf 8855193843688383250456) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443416773) (lf 13289021510) (lf 16443416773) (lf 16443416773)) (node (lf 132507192090799) (lf 130851414065166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295670931) (lf 3178857) (lf 14295670931) (lf 14295670931)) (node (lf 4362543157) (lf 1080973873006903336) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 738667307118723080) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2056403) (lf 1153006175592775706) (lf 2056403) (lf 2056403))) (node (node (lf 6375596059) (lf 878307490923020316) (lf 6375596059) (lf 6375596059)) (node (lf 12953575611) (lf 123159531028564) (lf 12953575611) (lf 12953575611)) (node (lf 134705812644037) (lf 999906875724562440) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889492573) (lf 13153992772) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 57727112241161) (lf 123158390063162) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679555) (lf 135805524606984) (lf 1679555) (lf 1679555)) (node (lf 132506789159081) (lf 120955675049996) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304358904001) (lf 8191246189211708604484) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (node (lf 11879686313) (lf 1144024266716463128) (lf 11879686313) (lf 11879686313)) (node (lf 9076798001593970114710) (lf 1112497972765573188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856946257) (lf 990869989521752078) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838725143) (lf 3359091) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 9150620980841263448104) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 882783596853706760) (lf 140202699612375) (lf 140202699612375)) (node (lf 7852433461) (lf 122056797306916) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080612377) (lf 878296496611885096) (lf 2080612377) (lf 2080612377)) (node (lf 141300197744817) (lf 1117024662405972080) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 999920069864292360) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224653533) (lf 15570108496) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828759099802173604) (lf 15034023947) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13758931085) (lf 1112497969007476748) (lf 13758931085) (lf 13758931085)) (node (lf 16040943843) (lf 8781532961585907662860) (lf 16040943843) (lf 16040943843)) (node (lf 3252619) (lf 8707908145663846449220) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 3260687) (lf 9445777909713082318918) (lf 286727)) (node (lf 15906218125) (lf 125359359549540) (lf 15906218125) (lf 15906218125)) (node (lf 16040714383) (lf 738668407637180430) (lf 16040714383) (lf 16040714383)) (node (lf 132507057823949) (lf 8560289126291302236172) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11611119757) (lf 3178833) (lf 11611119757) (lf 11611119757)) (node (lf 1387172460461703204) (lf 1135030261869674524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967070931) (lf 1153057307581481030) (lf 14967070931) (lf 14967070931)) (node (lf 132507192107241) (lf 10335420442) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85232590831888008332066826) (lf 3359103) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16980074653) (lf 9150422829054728552500) (lf 16980074653) (lf 16980074653)) (node (lf 15772459235) (lf 90165322481672) (lf 15772459235) (lf 15772459235)) (node (lf 8658034793) (lf 8707755005684329529380) (lf 8658034793) (lf 8658034793))) (node (node (lf 88255274414894044026257412) (lf 123158389948460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 8855473108646722584676) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642343) (lf 8190993956846249820172) (lf 66528037642343) (lf 66528037642343)) (node (lf 140204578824383) (lf 8117450194722365145136) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597579) (lf 3408169) (lf 8707863122861712195676) (lf 1597579)) (node (lf 855780697969049742) (lf 1144040762276560998) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5704933445) (lf 891811143516471332) (lf 5704933445) (lf 5704933445)) (node (lf 62129856929839) (lf 7231862345302922264590) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1441934) (lf 3211615) (lf 1441934) (lf 1441934)) (node (lf 2023609) (lf 1117015863494377502) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 1112519964743286878) (lf 139103053766869) (lf 139103053766869)) (node (lf 958563) (lf 8707745992987516633114) (lf 958563) (lf 958563))) (node (node (lf 1286299) (lf 109964250251288) (lf 1286299) (lf 1286299)) (node (lf 1135012671294636188) (lf 1144024269400817728) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 107598678076773038304280612) (lf 17180917768) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17114833147) (lf 8781713118765142343716) (lf 17114833147) (lf 17114833147))) (node (node (lf 6912548903) (lf 878307492533633076) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489704943750) (lf 2023432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 7305649320498383061004) (lf 132506789404873) (lf 132506789404873)) (node (lf 70926889525313) (lf 8191345257408394657840) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1613957) (lf 3522869) (lf 1613957) (lf 1613957)) (node (lf 11216124826914795126824) (lf 6862999526919656341528) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376054807) (lf 14765416540) (lf 6376054807) (lf 6376054807)) (node (lf 140203907735727) (lf 792711605111881742) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295441541) (lf 3244397) (lf 14295441541) (lf 14295441541)) (node (lf 4362543145) (lf 8855392010868080934952) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 891789696731021320) (lf 69825364418591) (lf 69825364418591)) (node (lf 1728691) (lf 8781641055673546145818) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915343) (lf 963877533110681628) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 125359359590500) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079461) (lf 1153029265336860680) (lf 134706081079461) (lf 134706081079461)) (node (lf 14020102025499227619420) (lf 129755526299716) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 57727112224777) (lf 954870336271843392) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695939) (lf 1112467182681440268) (lf 1695939) (lf 1695939)) (node (lf 8855486620552901755048) (lf 130851279847436) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 141304224751809) (lf 990899676335702084) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1188972292462395396) (lf 3547567) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132504104607913) (lf 1035951069798907928) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120868889) (lf 1112511166905303108) (lf 8120868889) (lf 8120868889)) (node (lf 70926084202577) (lf 8781641049076476379150) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893319) (lf 3539315) (lf 10268893319) (lf 10268893319)) (node (lf 9150449853405299277976) (lf 1035937877001551916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 1062927584632881160) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712114357) (lf 7231916400593078714404) (lf 16712114357) (lf 16712114357))) (node (node (lf 158331687895064) (lf 878307491728326696) (lf 158331687895064) (lf 158331687895064)) (node (lf 141300197695665) (lf 1080987070099226708) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777123) (lf 1153042459476590600) (lf 131407277777123) (lf 131407277777123)) (node (lf 16980549869) (lf 122060555403356) (lf 16980549869) (lf 16980549869))) (node (node (lf 1044936280432255140) (lf 126457260105830) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1062970472097415308) (lf 990868890009886732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930667) (lf 8191246158425383026700) (lf 68727060930667) (lf 68727060930667)) (node (lf 3383707) (lf 9445795923012080205892) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 1071977664975962192) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 131956429316208) (lf 61026049777679) (lf 61026049777679)) (node (lf 184725470322766) (lf 12013748250) (lf 184725470322766) (lf 184725470322766)) (node (lf 132507057627309) (lf 8781695091172493295628) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593097067773902854) (lf 3293521) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702591025317) (lf 1008898686111252510) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846119067) (lf 135805256138832) (lf 16846119067) (lf 16846119067)) (node (lf 132507192074417) (lf 129752707727386) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102815008792731) (lf 3473791) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953428125) (lf 1080987067951743028) (lf 12953428125) (lf 12953428125)) (node (lf 15772442787) (lf 1062939679260966920) (lf 15772442787) (lf 15772442787)) (node (lf 136905641238713) (lf 999889283538616356) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125905692598437) (lf 1135014320024813612) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 9298276037806919712880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227497) (lf 6051225687487578062860) (lf 62129454227497) (lf 62129454227497)) (node (lf 9445881521099733975230) (lf 8781532981377116962864) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 9445777921807710224476) (lf 7158066364012550996100)) (node (lf 8781505959783715618958) (lf 1135043458626453624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7852433477) (lf 999897534573559844) (lf 7852433477) (lf 7852433477)) (node (lf 61030076833839) (lf 8707601871202370748430) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269907) (lf 3391845) (lf 1269907) (lf 1269907)) (node (lf 1564839) (lf 1008900885805629480) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 1112519965414375528) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056437) (lf 8191246166121964421146) (lf 2056437) (lf 2056437))) (node (node (lf 1286285) (lf 1080947480969019403) (lf 1286285) (lf 1286285)) (node (lf 4362592287) (lf 1135030264285593664) (lf 4362592287) (lf 4362592287)) (node (lf 128108474425541) (lf 990888681219162120) (lf 128108474425541) (lf 128108474425541)) (node (lf 17114816747) (lf 11811815472) (lf 17114816747) (lf 17114816747))) (node (node (lf 11745419427) (lf 1080971125033140276) (lf 11745419427) (lf 11745419427)) (node (lf 127556839325892) (lf 107760126033928) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803301) (lf 8560027917512914272268) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304359002361) (lf 9445723854422925869104) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1543577607) (lf 3473719) (lf 1543577607) (lf 1543577607)) (node (lf 132503030849709) (lf 900822190256504856) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 15973376110) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762366017710) (lf 8117450176030667472910) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954848893111255172) (lf 3244399) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639529) (lf 1080987067146436648) (lf 8120639529) (lf 8120639529)) (node (lf 12913288357382309134366) (lf 1044912086343319560) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 8121131109) (lf 8781695098869074690074) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076303) (lf 1135014318951071772) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 139653010751614) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 1044943972181000200) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224768221) (lf 120959567364166) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 89464347826477860678582308) (lf 1035935129564659776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794243) (lf 806234502648332300) (lf 1794243) (lf 1794243)) (node (lf 1925227) (lf 8560081960708442816524) (lf 1925227) (lf 1925227)) (node (lf 141303956250817) (lf 8191345268403510935620) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 122891) (lf 3260741) (lf 122891) (lf 122891)) (node (lf 434227) (lf 1144037460855996440) (lf 434227) (lf 434227)) (node (lf 189124053729304) (lf 1112518863486812228) (lf 189124053729304) (lf 189124053729304)) (node (lf 62129722695761) (lf 8781713106670514438158) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546503) (lf 3424633) (lf 10671546503) (lf 10671546503)) (node (lf 12819325083) (lf 1008908582789791790) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161194654) (lf 882790193923571720) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16443547861) (lf 8191147092427720228900) (lf 16443547861) (lf 16443547861))) (node (node (lf 11208532131) (lf 963877533915988008) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 1117015867252473942) (lf 581699) (lf 581699)) (node (lf 128108608413863) (lf 1062977062656868360) (lf 128108608413863) (lf 128108608413863)) (node (lf 2089087) (lf 127558247841886) (lf 2089087) (lf 2089087))) (node (node (lf 59926672416781) (lf 136352864755832) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465167) (lf 999897532962947084) (lf 5436465167) (lf 5436465167)) (node (lf 68727060930661) (lf 9445624755439914237964) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260681) (lf 1062958370958999622) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1071978764487606352) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 1035953271707844708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107603027) (lf 135800021450778) (lf 6107603027) (lf 6107603027)) (node (lf 9298240007368016167116) (lf 9445804899425009385484) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222791) (lf 3227993) (lf 11745222791) (lf 11745222791)) (node (lf 16443154597) (lf 8486340030305348829214) (lf 16443154597) (lf 16443154597)) (node (lf 68725718605853) (lf 140754065293392) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303419347121) (lf 792718202181648410) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8043618171440365453450) (lf 13423370251) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980025517) (lf 1035951072080609338) (lf 16980025517) (lf 16980025517)) (node (lf 59930162520101) (lf 13153894408) (lf 59930162520101) (lf 59930162520101)) (node (lf 1153058410315284664) (lf 1153011673150914596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6641602578041397330052) (lf 963877534318641198) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664488512300269574) (lf 98415686025224) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 8117261023746805940236) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 70927023841401) (lf 8191246178216592326704) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 8781695136252470034526) (lf 4630585349)) (node (lf 35737416622125) (lf 8855139800492854706200) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916741) (lf 12013928496) (lf 14295916741) (lf 14295916741)) (node (lf 110621361578709332567638062) (lf 9530114062) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 8486340035802906968104) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344076) (lf 1153057310131617900) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2056439) (lf 990876586591518746) (lf 2056439) (lf 2056439))) (node (node (lf 1302559) (lf 1135014318682636312) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 9372026958916594040896) (lf 8523341883) (lf 8523341883)) (node (lf 125909316706469) (lf 1071953475719790600) (lf 125909316706469) (lf 125909316706469)) (node (lf 16846119099) (lf 129754184122416) (lf 16846119099) (lf 16846119099))) (node (node (lf 8486285992611741450374) (lf 878307492936286266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 12013142024) (lf 876623) (lf 876623)) (node (lf 136904835899561) (lf 96766418878476) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304358969585) (lf 8781695110963702595632) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4764917767) (lf 3440955) (lf 4764917767) (lf 4764917767)) (node (lf 12953460911) (lf 8855301930079440338968) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951430) (lf 1112518862144634928) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372022478413690945710) (lf 8781532962685419290638) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087519273092) (lf 3441009) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622745) (lf 8486529186987256873000) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 693632409685573640) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389566549) (lf 107763145932836) (lf 8389566549) (lf 8389566549))) (node (node (lf 999886538786652302) (lf 1080971123556745246) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575993) (lf 1144039663100477540) (lf 8657575993) (lf 8657575993)) (node (lf 9003074085041038983332) (lf 122052099571720) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 16980599005) (lf 130855172161606) (lf 16980599005) (lf 16980599005))) (node (node (lf 101716705222821) (lf 1135014321366990912) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925259) (lf 882782497342382092) (lf 1925259) (lf 1925259)) (node (lf 8255299691) (lf 8117450174931155845132) (lf 8255299691) (lf 8255299691)) (node (lf 9482770506747171569856) (lf 9445723865418042146884) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1269899) (lf 3211591) (lf 1269899) (lf 1269899)) (node (lf 1482931) (lf 8855193845887406506012) (lf 1482931) (lf 1482931)) (node (lf 8255168603) (lf 108863664291910) (lf 8255168603) (lf 8255168603)) (node (lf 62129722499121) (lf 7305649328194964455450) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 12953542829) (lf 123158725509166) (lf 12953542829) (lf 12953542829)) (node (lf 141302345490653) (lf 999883785980035080) (lf 141302345490653) (lf 141302345490653)) (node (lf 1040503) (lf 882795692287361060) (lf 1040503) (lf 1040503))) (node (node (lf 1351717) (lf 1080971124227833896) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 1144039664711090276) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394278) (lf 1153051255569743880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 115457138711704186634616894) (lf 129757942218856) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318390243469) (lf 1035944475614822484) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1112516660705427468) (lf 7449862223) (lf 7449862223)) (node (lf 13429788193594314408036) (lf 1062926485121794060) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195149) (lf 8781641079862801956934) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p36247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf82231c70b06fa118a8e3c2ab0461471621086d0a387074484248e991d21aca8e0c047025a02dc06e51bf804e068a3fbc8d90fed46f602185210fcd46ee0e891b9820a01c28dbc147236b04140b751b380520f828d8c4a5234f461444848cd919a240444847f587c6469a039c8f10fea01c6039800100e146be2199118a34f0de48d384bea35b110421d91a0a3530de48d451ab81da41828d4c04f0731469e220843b2345445e3859116a34b06cc118482590ca20928d1d1a107c144563859114a34317a42f386d0a33f0a54161519da3363fe41ff8ff2a3370fd41f99006a33300cc1f051978f2213e28cac7870cb5464e1bf86d0a32304140ba518f847602b28c6c865100d462e07f806ca3130d840b851838f0e121c1f5813909fe13048c184f2a30f23644115185920222928c1c43d08c5460611d80b0a2ff1c2c231517d890e1e1c27f84f8a2f70de41f3804b0a960e528bcc07f016e42fa8bbc0b7092604728bac8a911b2225420d5173900e219444c841aa2e300ec042516f9122106a8b6c70b0e0e13f28b5c70b0e0e13ca366c2b30d9a15fa8b4c3cb078a15cc8b3c6970cb1205604187fd0ffe23fc48088150fe6043c006806e8e2f1c5c3685165807601ba40cc8d91031458e34c865aa2c31d643b286d0a2bf08bc32f509f8396427a8aec3cb078a1a542b98654a2b70a141418036a2b341c430151578ae60ec41d551558e86180a422c8b31089454e44c88ab08260ef42525151809e0f8c2218392a29f06bc827514da0e21802469c8b311a5452e1f3809289f70ba408344f789f60f4427b51498c9a19141f0514781ea1182869c70706a6434a3cbc7070f2d451639386ff0f4218d43be51438dda0372446c88d078545064398890a27f010c89ec0852277104c89cc80710ca226289bc2e101a91c7e382871ea1631c14858513580de44ce47887f48e471c1417385c30e4543c63828722921f43c4487513192022332841c705210544be03d80aca1ab4354145512d85da420a891c5c5224544ae1a687c706e10bd613c810b05e944a613c82f482bb01fc03e82ad05520572893c911121d449603d807d0159448e38282eb0e39448615c8370a23f443c042511d901621ce4808872a23741cc3fe511986ea44460219111010542c62e490b0a22f03e488ac42108c5444e1ba808522230e14887c80710ca21ea886c8ad11fe223a436c86d10de2432425c8f91095216e488885aa21709c405650e38b76438a884c5b12209441e37a80dca20b06d42c051038a6a1b42880c1630515433e38282eb219d43fe38285bf0e3943f6343867d0ce2409a87dc705219d43e6378860d0ee943de1a58370a1eb1c1417586e90b8a1c7283cc3570cb1213e0eb82a520f220b23f6c7ed109d0a2e13b828aa1e71c1c3978792a1e32444479483391c620ca877cdc7024e3662876c86b11ef23e447b4163909223d20afc15f0572058a875c26b0d5543a60b790e78ffe4396480881ea1c71bc4306855521c31b143ba50df8fda21b286ec34d06e1436e76581251c0d230e47188c2a1b31c1437590d705561c72473c7050dde0b8438e47ef8fde239c35950d78a1a160286ac8691093241c42450d38e761e5a868c2c904ee073c0e3907b051921463f78851054920c647c8830917f244445f50cf8dd21c72470c8e311c141a61409068a19b0a04383873b0da1432e76e8f3f03f236fa864c33b218f1cac17950698e7641a2862c18303ad430e45f8911105908d63978794846708cc15b8234a18305dc0df50bf891a047285ec70b01e2108423050a98e0a1bac85450bb8d8a155a5ccc2a520f2219a535c70514d5157e38481b90a2a15fa2acc5590d72157a5cbcb39170e1ec45c54b3b96762e5c3d18b98a1731bdc2aa48c985d207b21b3c36f06ce0b0a3f4c7e9119142de467887591e221d285ac2e70e45227643989011139418e0259062907b087c152883d11f221521d5c37b075542ce38290b185d61c8a530c33506862982857c6b70d8e11223c0c6ff06861e0410f8917107f238c41f50ad85d242ae078810683df06d42c141eb83d60aac0f750a985d61c82534ca6914e5429e176872294d70bb43904a6994d611a453450a5837a14342bf50a38dd61c6a850c0f909de0d6423086c70f2d427e02081f3010a093c3ff8901108142761ba8521007e0e1a3f3c08510021f9c43a8386a1371484300509991b222a284bc3750a560e1a84ac3750a5601141c35093807a073c03750918bc20f82847c879105722cc415508d891e1b42845c2150131422624983e0a0df0104837808580ea0212843c1c9210b016c03750838dd21c7a04cc077013142061728370a0ff241c474487d91fe21f283ec6690c0141ee152884720f32444428507780ba0262064c3590e5e032283ac7fd101323fc404507391fe2052838c8d311662012837c18d100220a64788828a0db148c30042f384f20bca064c70709ca1eec3cb40c18182032401b506b88161972834c35305f5419e20780a4a0cb064c0cc8036a0c70f9c1ca506185ca041a82fc7070ca62e560de858495cf417c5ca859715cd417e2c4858d15d141762c48b66a0b706d42bf50598b12142c2974289858e09dc0c38288a0af03c4230505583ca07741614b798e021c0c5bc505386660cd457d5051858e0d8a827c50b0ad1295616382d114a9) (ReplayFast.packedGroup 6 0x44cc8f352a5a3c21b442f283e0a547150c90d52a190aa22ba94fc37907ca0f8294ec6cb08c14a6e0e0806ea5270f94949520b8bc2101c347920aa5330b8438f5297817210a294ac03103454a4e2a891d6a4fb49f48f340df83120a1c06cc0df003a0362948c1f303924a3e8b891db22c94a36007906ea51707c4311528983e20212943c03b039e49649079164a50b0f9429d854d07224784263860b07c14a0e8ed8084a5032304456852ea4ff0fa430f91d98eda1d6c8f091d90da149962f0820124c949f68ed9170a4af495c8b847618ec21b4293dc3e924f31d9c30f527780a215441cc52758ac20e82939c7e50fc61cbc3cd527186a61cec3cd51038a82440a937c50d0afd49b646182a4a4d7108423052698382034c0d052678bc249963498622a4c717843478622a4c311f4089525f88f6129292ed18d0105496e43e8870a4b314941c352578086479c0c18386a4ab21f41d052538d3a1514311525189a622c4441524f90fa1fc2926c3e50d3a150c311524b807e21d49165249808e0372923c78709e503de07980f7006d49164048096a487206440780968c0b1d0c30252418ae60e9a91fc5230b3d42262059088a47b1bdc2ab523ba41e0e1a91cc7f110fa0e7a443c887122946f60bc91bca46f22dc46052358b2e01ba919c1ad04350e8e22583a2a46310240328213014948be021922d88660e12915c177006d044623e8110923310fc368486390c62462914c53f0aa61b42913c6eb0b4e14342ab5225a0e611f4087801510a5488e2b183a0a4430154036521f816e047290ec03b0105486e1f1804f08860e6290cc043070944462269110a42f0ec48f75215880e482e2b98658a3a7015404b51cb880e0ea28dec5390ade14628d7c8e10549467602a8098a33721b43a75197881201940525183816e035a8bec575037d455e10a9076a29f003404b514b8ae60eaa88cc0651171444602e839ea0bb01543fe8809013141462059182a09f03b4083491d8d7e472a488c0752221241e1f88414920b01d48d7490186ea46f247fc07522311f9e1ba87e691f3103c8e948f18816465a477c701229d23b6380904e8ad71c042b5456d8e0215b22b4c7010ad10e161ba838487130dd41c4438386ea0e0a1c3c375070d115638184548e231bf4388477f8dfe1dfa3bdc6ff0ef51df637f877c87470ddc1d1411580f20452089c0790225044603c8110873b0ddc1ce43a186ee0e82475c58b20b9043e03c810e813701dc04d428f84ee0a3a146c2770519025e03b8096873f0ddc1cf48e986664142041c0750105021e03a8086811301d404448e3a33a23661f8919a9173101c8ab486f881645f2431c86f10c520d64378834903721bc40d488791f2221a409c8f91025219647c88b8802f219400b481190ca204242ac90110a9209e48088269177238c45d48b7920e23a2459c907120922b648388b690bb241c42e4837920e20da41cc91110712286459891c81d32364074489f91b22282445c8f1113d2206478888090a723fc429488991fe22b2359c8ef0d65221e47586b290af23b435943c391160f0a42ac8890785214e44383c2854b215c152481390aa0a923f5c853054903a640980e8802f1fac00b507787fa01dc83b512d8e0a44b28a3c07b22951c8e3eb8722a28b0d0c8a251058e124412884c709221143fe2139146846b1c1c11a50f585d643fa86cc5a721b1435e38490d6a17f01fc85f50a18e0e4282853c705214d428e38290a2a16b1c1485a50a58e1242920f7c70903dd046e03f811a823f01fc08f412180fe04821d7c37b075d0e9e1bd83a6a0cf01f483340a580fa02923c9c7070f2529561698a5485f70a0417d479b8e0e1e6a3cac7070f29047603f811c88530df4214409380f6024a390c7050e411c76382871c8e371c1438d439386f20e4a3ccc7070f3116063848580972b1c245ca45858e1216122bec7090af90a263728288a0b71c2482d457f8e1215fa2c1c7090b050eb61bd83ac87530dec1d4451986fe14621ccc37907310e5e1bc8396872b0de41ca417d850605f282bc70b20ad117e385845e88cf1c2c23344618e161182232c70b08c91b361bc920a8d871b0c36647cb8f9643d2854c5bf21512de637e8b78a0c70de4831521388561302458c8d9116148462bd81bea41f21cc3f9520d83c2068a905c05107c611042a98398a413101c1f051e189164782903c3c507a21302902c2212181236e45988daa40714dc2a386d0a4030f8c8ffc37907720e5231fc7790c7d45461bc9150a3fb103c1148658a3f7084c31e51f9809a068a3f3c04303f214ac3f35151877245428fbc5610b9d47d63a191f38a36181a861d0c303ad47c685b8600a3d3010c8f451ef86f245428f6c89900da1fee43287faa3d71c3c5aa51e98106201e4038865113210528f3c05b22c9479602d91cca0ff0a94359907f10a506a60f182c2834306a400f81a0a3c7054c16151e189121b428efc0430fcd46768ce83f907f6407a42cd1a10ca9208e152886f10b1205e48088168fef1fdc41150e58062036a452d0e5114947761da85cea3b71fcc3ffc9010ffd47661be83e0a3af0de40288394a2ef01fc8bb48a99152236443b51d58e721e5a40ac03b1029474e3c4822d0cb5473e02d91cea3a31ffc48091cf8fe64736082806ca3971b142f485810cbd472636891a106fe)) (q (ReplayFast.packedGroup 6 0x3ae1eb83dd01de03ac01b544ba282104aa24c03f00d9511e0218084a88b0fdc04c524984fe0a1492454438ed6130aa20c52b0a46378aa1fc521070d50f634892eaa87714d48f052c580864b12a1cc0f5006d50de2bc83aea86b0f6c1e894338e121c1c32f54319b6e14ac70a542f8e4e1ee43a788b3122550b65a58a6308da2d52a15c3f7013550a62918ac288330fcc20c542787ee1052a12d1410829508e0e881cb1a2d4cd636d933491bf23dc46f54218b3616445b151138086444aa0fc3db07a2507638487070ca92dde02a806e96e3019c1d54b6d809a0352534ca6916da2ddc2358b7096db11bc2368b6ca83716a486b5419a832506c5ad859916cd506e2cb859b16b950665638ac90b2a2b0aa0bc685120d50562ec83f510a5504e33f8416a2c71e1c8b144d7827e112c26b5385a70a105aa08d14f021d503e094847d021d503623e84a6a81711ec1f98854a81311f40939320899301741d044c389860f2426454058ffe2024a028082a80f010c9d15159a2b20222a02c001012d500e02d839ea80310cc20993ffa2820e129fec04301054fee0cf81a30b6e239a314c7990f260aa435b871e8c4318841e586288e6706f42bf41b7806e456c0db82c28e631cc439983e0a7f30bb408353f786861df29fac58b11d94fce00c8027034d4fc61bc83e307c141c6020852320e1477e1ba91dea7df1b7c250874e8f731c9c3be42358f720d5c3278234a7db19243cc53eba7d62b24562858b15854fae9f585990b262d629f5cb630b1a2d729f4c3f308224f9e88684d0a7cb0efc4498414a7c719fc48353e187ee10549c38098a5d7178431250978e5e1e5a41bc47b094d20be40087ff10ea425c975838683f7075c0fd8837105d4f7e243840b07c148060289200a7bb01040fc8084a7b71a4c2078658a7b30fd43368414a0d71e1c83553d780b6488c33693d59102241a9e9c1ff01254f46095937708254f3e1ac879aa79b19bc20853cba46e15a29e4c5d70e861892975c05b0fe621fc036806f07420b5497553c790662132995d32b243d22b60eb88ad0a5d4f161ed8622915b22b441753c387b613029e0c711277f43b41b153bd89fe491a9ddc43f25614ee602393b78272024a9dad38708254ece2f285e32763111c48c53af89264eb6096921ea757012c2a581e1073207fc0d080d301254ea69cc91cca74f44ec9d2c03b274704ac04153a1a26647929cfc03b22794e761f8939ba3ca4e669bd8412a72f123408f52478816491a922d2450fe14e5623e84a4a7271c142e652af8c52188c39892aea723150c931538f8bca178c220938d88761b429c5d245111d4e260a1938387ee4e0c2095387902222629c2c853111d4e0e447880923a54e060a18096a6fb19dc9be537f911e10429bec03d25a2241c9bdc7fb11314da69b483a0a6f31d9c25f52ef8aa24bba900c551240122064408892a6ef44e40415375a34e12a29b9c40d09e94dc630088cd120d4dbe94b91a0a0e318048388084a6db44e4042536b88fa21529b4c58d21090eb61bd85110a1a00dc1d683ab080a43fa99bc37b266d4d9e2498164a6cb00fc91653638bc2196a9b0c4c70e6217aa88ed11d070d4d7e2158470a6bb055c8bb535b870e21e443d882b0ff606349acc00f00dd4d5e00691cca6ab0ec48bd53538772418a9a8d2a109a54cbe23e810502de207c41088172266043c002932ea69f03fc06d534d807a4bfa847d08f03194d2e01f934988664d1e99088a907094d16248848f26494d0e0db817ca68311f4990533f80ba0ff404b533da642228c453907310ea043c0028384a6770534200805d089a134c45a933990224b6a96fc10525bd4cde20391a2a117100c8455335859a1c42999c2bd04614cc626284c10de61cc4368532f801a01b2996c73b06a61e52995c351023d4ca6459874c97332e641b147f78fee05ba993c497092a4c9629d854d0da14c8e0a191d2a5bf015496f53218866129298fc1b90a2a05f298ec47910a54c6e09f921e88cb03e4232507d8bb241f244ec385113a11c298cc6f10aad4c5e0a98460a62b0ffc429531382562442988c22b045a0b0a987c43d25614c36052930b82b24c260ad82c2a60f109c8bf530582624c0e05b811ea6034bec8f252ffa3ca016c91cc3f9089a48e2965c0dd02a64b2a97ec40d07c14bee3f987ff24394be606b92cb01b9116622c8428831f02e422b8428802702cc00980dd050e063a97bc0ff02dd4bd60ca8036a5e7051c240810ea5e3018403182c2a5a70f94969522387f6488a8f1c15523c54bbe10081a0a5db4ac41f052eb835e430c47752e9887e48a2973c47d0286490c087491186ee2442972c02703494b8e8d09088a5c31e1c28452bd86f64af296fc14d25b605bc8c3880ea30704c48c152dd80d20b0a96dc401029a025a96cc05d07fa050c0929075812e41d404152d787d21db422284c6a5ab1784844c07f21114b4e2a89264a5a3073c84252cf809e110c966c0d701ba03b4965c2df020d4b260829220a58f010c29092c5a566020a961c51b0c09452e203914aa583011c04952bf87da08340248092a57b178490452bb83e6021294cc6ef253124462198910a57315842cf52b7808607cc29292b5810a4ace8878386a5631794957c5e30da14ab61d082130ac21962955c74309454aa6226839e911b463444652a79002) (q (ReplayFast.packedGroup 6 0xe1cacfd141289d56763a18620a11f011484743ad8d820eb2973c12725cd489603c9224aa6343cca9855298dba54a2928c3f924a14ce61fe9338a0e307e483853cd87ea4f32acdc03f2399058e1668162a9931a14a64551b8f56546a888c3fd22214eae1f393aaa7b708a49ed5599808a4962acbc03d24b1494e1009252ab07145cac1552b8b1254aaa83c3392a0d13261fe84c8a9771634a5d54bf8db652faa1bc407286d565607893f891df163447751f1a3e20e1a9dcc3eb277153be1f594eeab271f34896548d80965232a43c3e7290d46f62f391bca1ff1c2c87f50f58dd643d2ac8c3d30c49563e14c81a0ab1b562c20a54f787d253daac5d141070d56261c39587a2824f62ac2c47b09a5560e39e85eaab03222426a557f8c6a1352886d10d09a909f6094827caafb1be42aa427d84fa09e49305079a0f21952abdc50d0b56416aabcc0432aef0fdca0054c7809a531aa56c677295909ee90c921327f9005e1fb837500ee09f413d8055007e105400b8898a28f012c8a35575826245e2ab9c48b264955c633c8600a893016ca24556f87e2529aab6c48d026a131aab5c54503450e8e2b083a309e955a6176871eaacf105c89c94f2aacb010ca00556387ea104aab0d41526fd12b625683e0a497492c400519fa456467aaafc44b08e9557602a92daaab7014c8e6555982562412aabc7ef12061d3a8c9c37d2325555601f9400aaa708343135551877a104aaa7c12d26b955362c383b8aa971bb438d51a3801e0632255c379087612ac8d1539f87e24e7aaa4c37708f60fe442955478cb2195c1ac85e92a8b13943cb51ff809e47faaa1c3e5235155061f89398aa7f1ddc32a553d80b64aa2a3ec4a507e64264a3e553ba276487293bc3e524ed54e60e7803d2999423e8478386aa2702dc090531588564862431c42108bd1cb623d93148cbb19dc483433f867e1cb417988630ef9195e32e83d30cad058ea898163266954de1f68092aa6b02dc08d522b86f601a491552a987f24aa2a99c55b07ca155aa98c79921a60d34195552f8dba1cac2fb874caa5b1b94145552b836218cc47655298bfa1d32a93c6d70b32549616b8710aa470a640d35521868e0dc2a8fc8e10d11547603d807d0151546e36a859b0e2154660d681d6aa2f1b8414555158b8a42caa89c6db05191f3e3e782e7210554460fc8ee2aa1f1ba438d550d90960a2aa85c72b225154261ab8798aa0f1e8c393877eaa0b0ca41a7c34f05f5540e26395018a3610ac1c454518d265142a7fc51b25890b8637782e0a9fb1a1420a42e185c21c82956c3fd255953ee18f84c6a9f31a7c3b48624a9ef1dcc31254f586f60df4a3948b58f6e420a408c811116953ce0958086a9e34ebc7f154ef827a537a95dc041257553261fb805503a25322a76c577218153ae04287ff112251a2a74c7710da1205603a8814a9cf019401b54e58522078c0cf54e390124dfaa2ec40128b9537e02494dea9c30f6432f54df8412024aa65c05b2996241aa6ec17d006d190603288970c82236c1e0863aa9b7112c1d754d9a34e129aa6bc3d9006d0756152883303a94916922806ca9ab12d406e54d3827e0d6c0b851bf803246faa68c0270abe0eaa968c03d25a1533e286857ca99b0fdc02a841529974dec03754c9882a4dec8b2524f866a20f2842c05b210a493c91154c78532067aa62c12f26b9530e2a7853d0da1168638688e70b4216740e0851b034119062048897111e236c44484d509a204fc22580a5075e084c2b08640a9830fd41f98fe4a78b0f249e254bf859a0a32a5ec279067a208aa5dc1af0ad7142c2b55167881e08a48b354b9881e01942bc83aaa6d300fc448888f112621cc43e913326d20e1aa5bc3f50cce105aa5ac6850835466603f849705f24662a59c10528d952c61fa8414a95f17841f493df23aa0f82a56d425287d498e2a283ed041a498a956c05d101221f49568098a673444402e93391109494602d844d24a20e7aa55c47d024e043aa54c03f070948de28585210bba48dc476460987d20f6c30484c6a94f016c1d054a58e8617faa51c1c900dd52860fb8084a427048c909549f807604ac98048a9870a22a4251549d82564d2aa4dc0f908c152662a28620a92f129c92ed25d1155525605f8428a8ef0414a3b841aa237446c041549386d209d2a48c7690c414de624384ff26f1475e1d891d6a91f1384531477b8e4e1dea96ec06725b952361f38392a917055c09054898d02106aa43c04b0731521602d806ca90700c400f80daa1cb013487281a6a903075c9e3828ca8ff104c0f8936ca8fb225420952898ffe4a22a3dc687083548261bd9208a0ff142c83f5479824a4ff2a3bd37b00e151d60328409075149062039240a8e703c48bf547185720aa4083546f87ee44ea8ccd199023d51b602a83f728d74e6403652e580324b92a34c3f50ce61052a33c3e30731519609f9066a8c70fc42095461809a036c01881a4a8bf0fdc209407380e62002a2ec14f23a5516e3b987710aa9516609d80d8a8af12d43798774a8ab13941ac87989c6b51547178e350a4238daa2ad4550a4a14ac73954559cba148c72d53b784e602b428480cf87d64eda061c0cf018600daa29d229284301441cc4ac9a8422b242c78ac4a8a30804975544f87e6104aa26c461075d48ee01f923b289103be731814f1d71) (ReplayFast.packedGroup 6 0x37c38482af057e1ad436087052bee322c9f28f2d03ce157461893e32bca30ec1da85d09e5b044c06f95f72d12322e38286c10d6a0afc1578709007e0e046458f2d03ce157461e81c92c9e532c65886610b993cb601f817f2ce6518c448888f11265794439887d226652a41c386e32d0d037e089903b01be3cb433f841b112221cc9b293e51dc9107e411841f0d655a3e9b28f0aad17224c8999641807e4792796d6412d1e01942048f2d03925a2cb48c87b0ff646e2796d469007e3c8c79794b52d2a3cb2b47d44f2d1e518c802568f88260ef41f896911ff9590644991332d1e224443993651e45037e06f867f0836044c06f93e50cfe40ec1ba807d1122223c898887329524274215969700ca1024b4c8ee9008e04e48e090ab075e15cc7738eed1cf20fccb2050aba1fe037406b82df21555a661bd83eb090e0f842eb9155a77259ec0f89154ad2f044c449913301be4f9481d803f23ca3b8206fd03b0226037ca27810508361a1c7bc8eeb039201c43f98873295210ac24383eb1f0e04e427f84c081bf00fc4488893104e21cc89994a908563bac0e4807100de03fc00793b9027207c406f568f839246e2b44c67f2d115a360bc8518a07740ec33f81132d13106c01f9679912221ccb3c94a8a077044c81d94ef2d1a51a4a2784132072410c1de934b0246049c9ae8ed894ff05b453f503b822653bcb4786610d0e1a14b46944f08260ef41f8903b2d115a562b983af2d27112cb32c1052cc95a26207803f205e40f48028105086601942b994db113940ee104840f009201f481d9689237a5a441bd80652c4a15cc8ad83af08ba115c0d49309052206842a491a10da21e3432a5691a69604dc093935d1d755a2601f838120160eec082843300ca5a241d4503ba07640cc7fe8787026e4574a6f568f88365a3644888732d174d947b9568988962272b43c3f100b6529c0379685838a15a2a32c05328c959ae03c966a8227044c69593e51a0d1ed61b087790f6959fe2b983aeac430c7c06e522d8bb2180a089cd2b0cfe106c6958891230a205c439967f077a0fcc69394ef1a4a48b4002813726ba33cc09381132c42129ab41c4ff097d59fe448967f000653bc6928375026e5a0c21983c110e646141c185f109455a0e42a940b08fa5a06693935d19e559fe44888732cfb0e14b3cc3870856146cb3c567b87d604e42635667a3420f6c14a87190a92599ab3cc049041204dc14c930381ba00c40d35281825a4c0a2b4c50b250215a2b3bc8c311f54f9633f93e4aceb22dc46088eeace319fcb385673807e4e84a345671807e241c9d0d3a111254d3e059934ea54301e424092a12c214c2698890672c264c22b37d099268159b618e81a4acd711f4a0a4a07940e502ab34c44901b54cce15c9332accf069401a83e10ca2191c2e6566588662272b31c78709fe1f8ab19c52b2c6559862198f38acbf011429581f523e1597613f82830349596e1f883f31f3d59662ec8f40acaf0a1413f80daacab0014a555653808a5002b28c8172955593e342890722834504acc564daaea3692b25d0952c9321d44499462ac8f11143685645825e047ab21c44d2c2159062ec95dca4ab19dc1f88907295a223c0009254ac7f21f4911563da12a0fc4a12411981e60462b1dd1e32ae958e6ae18386ac6f224cb1ac67708354f9684a80450a5607d443a93e523e158ce2ec91f0ac6310cc23e8127267958be33b86671f7d58b63398685208d58ae07c8160ac5310ac1c156278a062d4a8fdc3f50bb247ec8cb5231827e48c2b12c15b2c4708b48cb519f80fa04c4aba80b701ba054c0aa919eabef1024afb561da1fe00daa7dc47d2c3947068e0812d07d61234a7d93b8ac431d0c1788209053204dc196561f85320c9ab0ec1270949586e8f1857521815866116815b20cd43068f180a12181558603c847d2ac1585ea0a888eac2b0824a6341a983b606a2912c417244a223ab09c575218158460a3848109a51fae42e87eaac1f02dc09680d6ac1b02dc0978b6cab630824ad8535188f64d42aeec0792bb9544e2499512ac174cc41f05609826a130a08cc35102320582b03c12d2a69569e1b08250a60b1784ad352f5891a4c127f8cff123ca357294ac19d25e9007600e9294ac0b09fc14181a6ac07014c94d91beac03048414280bf256157fe23e8129094d57f60ab95fba0ce009409055f987920f6c31255f78e121c2c03283ae8c130fa431086090c4d57d62108448abe711f423d8cfeabe30814af7c7730c4157b6021936da6da1052af5c20529ed4a961f492a4abd304ac92f55e787d2187c1ed84beab230f14ac855e587e2578e02d9368abc31a7c20682290bc24652aefc3f32bbb120442955db80b6488aaecc1df2b613b0623e847b1d815546aa884a6abaf09fc140832cabab0a14140811eaba701340d081a7038200c45b680dd01fe10ac038920f295157460f895cf8866444aae6c40d02ae095405255cb825e4c6aae4c0b7025e013414c80dcab8f055caba55c5870a570e8a0841aab830fcca0055bf87920f6c31355bd91221062addc3bd082156e64038082ab6f0eec1d555b5810a0fd440355b3804200d40cf55b185220682ad7c507098956b638580f9058556ae1938117065d56a63b49096a7271c249c955a78ae64f6a31fc3ff0c7d5696378855aab47010cac58906ab43)))) (q (q (ReplayFast.packedGroup 6 0x1e74b70867520455796af28906add707f4aec56e98c7a236c44b94b6adcf07e477650b780860e1c85b96d8ad875b0c7764c3b987652dab72c57324822dc432a907908c21b1c3cb522d8e8e48b2b71c1fd04e95b86331866520495b7e3638774adbb4b7422e83aeadb719dca1356d98bb219942ff56d78bb2198c2ff524580aa4912b6ac7070cad5b46b6891deada711ec25156d18a56148477456cf80ea585eb0b94b6ad9b09d42e682130ac218f2b65c031003e0372b64c89110e60e1cb63c51b2d7d5b161fb913ea45b199491656c38a56477a95ac51b25695b0638287070fc55afe0fe958ea7ff1a84203857327fe2dc43c49054ad7b17643338602ad7717643338600ad7307e468353ff8d425ae28ced3ff0829447602a804307ee4f848ce85f922395ae620385732296174c5b880690e320b0c3c4c2270f12195a417c043105d09ee3ff887304f55ade03283a8a31304940a39188ad6b1d1c25356b38dfe1c0431d56b1891a04d426256af8e861f941ad8174ac1b0a64b0656ad9a4e599c6795587ab0e5662a7fc12529fd5aae89c921cad53199c1fa9424ab6b199cada4073839201cc95d56a387fe5842903c3c507a2103490396a3098d5a9e092816eabfb124cafe56a587e644fab51c76b0a0d5a863ff88912969510e09d9442ad3f1a147bf569d87e244fa84dc5d90cc6426ab4dc83303ad5a667b296671d1d174605a85d0ad2f07448425695a3c6465ab49c6690cf2408a88dc12522365a4a2efc37f02f200da23fc5df08fe214ab49c12525e50bbe14882ee8c7b0fd431e568b87ea57b2417c3f1105d5a260fc8edcad0f0fcc821567d83e63baab3cd41f22d9599e1ff95dcacc3193c32985cc8c7b176431e56338cce58cab2dd0af05f5593e21594a88227044ca275615a2fe13f29bfd66b0cce0fd49bf550d91024aa29a5c891289d07a60d981e8a11f23343034aeb869208c206fc0df15d602c27f8d50d10bd2bae79b8ff11a463da48478aeb1dc5484e207806527c92baea778503020a04dc14c82092426003401f967d10e241cc43b918710f61fec828842b00a6016ca6f83c52696585444f83c9211e01c40e884772c9e05cc1b0824702c62baab27c13f275a3a3ab0ac147090204541788105064a0d6c0b9534b807e3fcc0828071113a07040e8844b03424d2c80d54618842415c06a53598dee1122909c03f2cfa483c037806d16db070407f8b6c9fe33fc4aa78e8e9fe3348c7b48ff1211e3b8a7f8cd23081a0e04a778ff100ca484c43d87fb020a01c40e0820905324144b0a81a10dee05e4224855508ae4d2e1d493098b520eba909d3651ec53fc601f921310ee21ec84c87fb28123fc2909c03f2cf92db609b82992c2a00c45b6515d8bb20fec42a508f807e425429581f5039221ec84787fb26b1430e093847d2695414614c81370092036406e80ff006201c40e096149f7711344f24faf889a117c4f24fa7869a1e62631c06d00de03fc0e09460853f01348cf40df8162037c14f8c6307ea3d02631c0df2c9e0a7c7d38c631f5e224443990951db9318e1ba8c630826224443990951df63bd433395612a9e39ea631c413090e3474448913110e64254a548efb0856318a7d3c0df2c9e0a7c7d38d1d007e59e47d7d44f082a199c7dd4fa79f4e430c68e4fa79a3a104c24383eb081a01f4448913110e652a42158fa706f60f842eb8f410cce45527d3c89110e652a4215913120763e94631c6670bb24552614c03f29590a7e06f964f2d120a7c6318065007e103c1c0905118520fcc9f2844b020a22742158433008e3e9c7d74c29807e0e049f2844b22ba5684a27852b1122223c4398889295258442158e7b238230a28aed6871ded414606f964f2d120a7c6318065007e103c1c0905121860fcc7d7969327c9430e01f9698a0a30124b4480df2c9e0a7c6318065007e103c1c093e50896041444e842b1f4f04e48554c63acb618ac7d38413007e52b44488873212a318c7784fa7acb618ac0bf84132cb600fca568f3518c700fc4488873070e224c899888f10fa016ca53944900de1dc647781af0206430a14fd6892c9e037c14f8fa700ca00fc207838127ca112c22b8771020a598444e4c29a12a52a42198ef48ee357dc01f807d07d6121c614887710ea461c449841b0cf61dc443784ff027e041444e921302dd1dc663187709f6f084c32b4c29a12a30a43b84fa79f6e457484a887511263e9cb4b84129f4f104c1f88c5d20a23e9a8aed03b1de13ede33d841b11225a2c43990951de10a7eb44964f01be5a54032804900fa0dec8ad96252bee00fc207838127ca112c22e8457053e5a6c20d86610cee19ec082889d08663ec47db857303521e1c984915d0caa599c32b569b912221cc9b28f38853f115c22e844b00ca012403e837b22b657dc1f58487266e00fc082889d08560a7c378967aad33500479c429f809204e414f80dd01b200c427d81a4ad2b5a2406f9694a0a321bc0ac9050ad2f0ef41f88f9d2696048c093935d1d395a5681d8f348ee30fac2438771088a4cdab44c0df1a395a1ea259094ace7051c24084d4ac9f037c79f477187d6121c99b87712cf54f961d483af0ae60eea81dc03f27393cb62bd83ae991710ccae24c3b912221cca5488932266223c43e83f1280611aca2445d1816e0582089c89110e64d9206fc1130702) (ReplayFast.packedGroup 6 0x17943ca56f982765be2629c3af06f6314c2bf5179a2f2518ab91c7732d615c862708460a9d31d7ca74571f9eba07e4770571d887a02e406b530385324c0ab8dc12b1a492d9e095812519f92b265648b6716c2164c5635303809a4c0ab8cc31d01b55c5e0ef81d90585453e0a1914f29554c0e1c383850a3610ac9815715905e3dca930c2f124c15c4e1808120ae230e1c1c286098a3610ac30441bb836e06ec161570b85565c2ab87c2052b855c3634e95f0ae170aa411c570987ea44fab83c2050c421dbc957570587e244eab81c20529215c061ed84c6a3ef146c8fb56ff905e34aab7cc7732be257acafc85e325ae156ab7bc1f12ba61dccaf585412bae57e4263843d175e4ac2b68c12510f15b1e0928eccad87060c8dc56a78a365682b4cc69d03e2574c3b983e92bd614d42a095d72bf256441ef83d9098e10f462692a4ad1f0c2406e568b905e5a060958f72ab3b1514b5f5551ab3a5542b31c87b0ff64732ae2d5f12b86198421595c4acbb1dcc1f48626ac37129c1788743065557be4478412aba71a74af755c38ee618227dbc5611f6d53fe1a6865aa3a3088c8e852078276481a963c12f243d477e13f8283033d474611382c2a2f344e4a034f81870e0e1428d842b1f01417683b863309913e0602681fd053204ec9814c538a260f82617d0830e3e1bb4263490182464d7243cd1d1010520be4178d2310f2427443d87fb105e30bc2f68381258e240409181f1024a544462881c100e203fcb068e8e90f320bc6178f66905f30bc41780431a521484a1f887511265b6cad092c702460494b408ce2905f30bc43c905d22f23e04b6881fd008602143ff8891289e5b44400913304765a2c480882f23be146cb019067009a5764b028f5b18a63ddca76d3e526153e06b4589011f014f9603281d90af648128bccc2f10f2010c4808c3b1c854176617887912025a2c109905d1c8608a47c04c3ba8de021243ccc2f03e245e461d88791d3319dcae1909c98a3013414c96bf298e00c40bc90b901b921e60f88e9910f2314481d91971eb531460f88e9910f2010c62892c52b42048c0928f7726ba3a52628c29918a631440f8807506ea146c2f996eb2d7e574c0ec8123025e4c2c90e8e951eee577c3fe4e99808652ca724c6c505f530ee11d821320ba21e411480431876148496395892b42048c0928f7b26ba3a6261dcf8107ea52dc61d93a7112204fc7b887ff2aea48740928e9490f3010c72185210cee4274a5692c710f221d41df812311a6224c2ff911d05321d0c724836d065d45e661791790fce010c7748521258e568409181251dce4d7473c4c3b98765be28bcc7e700863ba471583f7295942de0fe8135003a42fa617cc2f1a4642dc9f287e7185e3b8a85bcc2f216e0784a8850b7985e07c4b78951122f242dc1148697189a09d462596bf013a0da428d961b258a462e0928e8ea2f35afc28d92c5024a04ac7b195751d1d42de617951103e2010c85b8f5500b60134a6382992d7e00c428d8387258a21ec09187fb2316035285bc1f1185e53fc78896f12a22010c1ba95f700ca53b48bc8f6b1eda1764b5f851b070e42dc43887432d32054cb06829920c256aa8bcc157189645e2a7fc0a12de145e69858e8f29fe5baa789c87d0ff93c4635096fc985f30bcb7887e71a0e078402196bf0a364b14ad08123024a5a0261bc1fd034209d41b69298985f45e4b7887e7008656d411d8587010a20bc61b87ff11224474a278c2f03c23c4434b822923be146c026965d2726584c2078043010a1ffc448911d100244cc1c083b50baa3c4caad80a49e27010c04287ff1122513c7b08f590e324c2a788c043010a08ec2c395b5105e3d7a617c043010a200443a8f111e1a5b0c78986970f0e195c2ba8c2f10de5a3a617c697185e30c40ad815905860d9c38c96632d1d584e0319612986f45e461b93e583c25b1c8ef4c37808645e404287ff1122513cb7880652bee102440191871002222cada91df0a361f9c1c096c3232e5a9c34b857327ca195c22580f906b213bc61b810520aa11d438685ccad4f04fc7958157020a5a9c74456c384525b0a8bcd6f1008607c4b7b81e122f25c04b7f903b1ebe1a5c13a836d1ec25b2488e570184525bfc81d8f5eadff010cb6494b6a2f35bdc0f081f12de20e04204806522f2465cb7f86970ae609d49f2865706da4282b7fc23b0b0e02541cd9179232e04fcb7c81e100865c0490e8123024a3a64b5f935d2e0545e611496ff2e0202848bc57038a3656847bd5701808620043ff887511220e1c2fc841aa2f348749d28123024a3dd48bc8e98adff0e6c0f081f1012a161c11d80430cce52dcb7c8891112e1ffc43988db243a0e1c12f826302d2146c2fe96cd167a2ccc0d096fb8f9a4a62b7bc7e72de25bdcb7d903b0fce3b82b7dd6f100ca465cafb840903e21f9c1c096fb0d2e15cc9f28c250cae03e41ac90a120aa5bf61b68274adf708ec2c396f1012a0e6c8cb813f2df21f9c77656f98fce010c33394b71122225c449889910e6236c8998825070e473402c8105237205cc16781d7105a22fc41c856b0c7a0cd410c56f78452028477683f5296e4e9c4488ee50ffe487409296f5aaea39e2b79c0ff2c19447633d841aa0bb010c1fb911d20ba0212b78c081015147c62ec85210cc647c2b77c49907c15a2e333968aaddb)) (q (ReplayFast.packedGroup 6 0x223c3ff887d244600045d9d71b01052e866b48d770256104c1f2889123fe1ffc2a8808300823452596c07506ee52dc448888f0ffe44c48ae887d08f22bbc692812b010600049118d2895df199c2ec844324360f8c28d88ca8953013c1fd8aef19922e8469583e50a861a741cc8413085610fc22388910ffe461459681f1249a18843a18bb32e36020c02084a91a212ece34e81e123be5d525d0d4b711221ffc59681f90ace341a596c08529e601042b38d10960711e4206929e95df110c90d83e30a36150c29b854715de104c4489131160634ac90d854b2d712c0eb5d8d2a95df2e845cf8cd923c217643338411112244c4465c5ff0e86168609d84c683ab040c0ea8d231a3e33248bc8d2483df146cb1441d5820642145dc81d51a3e0fec0f78075119620bc02181f10b422bbcad191e90a36048cae24aef8cc25be22d0d7691aee345c29295a283df331cac38cd683ab01340bf839b17720edc84281030c5608ec2d088cb03e207bc5778bb7176635242b1866d120e2d84447827104e6098c43e8ac5165a2c0c91181ad059e0cd402f81d495df07c4081804315de04ec3b982992b8a1824197851b11220db4ac493cd1af52bbe021807507f65da420a91e91122048c439930291970fec89f97391a911686026839b076e18ac6668cd70ac619b446581f103de2d84577869f19ba4f6444b87e90b425cea577ccd7199a495466c48cb99ae158c1cd862b1196336410081ef15dd232e8f8909b000258fc4654bb9820642145ee8bb907d21a7409d96f6977301f4081908517ba0fec9cd913f17722ed4ba7539b820633229b0c541287547762a285e3034605dc2c291dc97bb34ac1fd936117ba332441781f91a152f763338bdd105e4db40208d0a97bb33345ee8cc6a6c3199c1fd81e102765afc5f6842b0a364d849b8c82f1a3d4d866669425070542160818d2283df07bca67855f03452f662ec93708207029c1fd90852eca040a5ebc5d9296e199cb67889108f244c4a5284c6836f07e4ada4103820642141fd839b26c20f940db91ff0aa24e6c9eb8db6836f0f9402783fb0a861a741cc843f088e06dc9cd8bd917ae5c1a9cdc03d273506de34e85870402078492981b72eab4e4c9585361a10a0fec9b08413111e21f4aed8dcaa6c3040c84293610ace0fec20988932266223c43e805b06ee4aa48f2803d1b7236cc6da966b298a365a9b8c66726e14d8608190852436152c9b0803d1b514d868f29133112652dc6e6410382064214bb38dc0a61b04947544bed809a07f40f0829917d94216081839b261a3d1c1f2936123fe15447b390851dc54d862a1921b1b8a527c7b1530d9b8a4c349b096991ece5dbc7b15699873645429b0cf690ace5d0c771530d82063d1a903c0b901b9443e09d87732bae324264bc3e5009e150c34e8399087e5c1a648c3e506f204ec3b991ef0886486c9428c6387a2131a5fdc07d0276110c90d83e30a6e151c90391e126c24fc25f6c0dd0062531a2b3c1e10a965afa0fdd1ef2436152c1dc4103814e40ec1c08c6317da2fec1c0882f2eee081401f805b07f608ec09d87730c125c443f9887f10f6459403695db294e46340818567010a07ecb4c8c972ea9318e02d81fd192256746e28f6724b6318a648c1fd00b63244986910f1b895dde78d8c9b2ea95d1e01f813b0ee6512cb8856c99c12381ca5b81e12d912feeaac8bfa97db2fb4ba38db0a21f4e948878c62ab3b0784ace4c63853200fc1c383852606146c215812318c6476c9fe530d9bf220bc80a4c91807e3e0443d87fb2c812fee78a8c912ea906de8ef81e117f50076206804d2bb2068c8df801d02ee06dc98655bda81656f2bbac03d23995dce6a2966b19ed42de24681e1003a06848df8135216e047c902822105fa16bc13a577182ae0292bb7d5db1e264e9285bd6eb23c642da9b9c49302ae4dcabb6c69f2eb55dae3b98608aed3199c3368d76aecf0fecbb2c03b27355d8e1dc9292aec3016c448888f112621cc43e9133070e55bc037851b0ac207042e6572387d25c8abafc51b29495d7639886d0aae71224ab9575b8ece1882b41c4872d055d6612d80a4aba708142a195d2aeaf0fec226953d0ef2220c45884d0aeab029cba3cf472e8e5d4e6e295591ec55d460a384d4ae8f5d1c03e8d2302763da410287732bae5d3c8428f66ae9f1dcc09d820507d21a74ae995eb2bf2564429a854107b2131c21e92a4ae9b124c0ab811caa27055ca895085807a4212ba3d7471dc55d2e05b9644ae9311f409396b4ae8f3d1c053909510f61fec417964119a142160e79084ae8700f4ba1525ba4b6576ab6cc7472db15d1623d9250ae8747940fc9282ae831dacab6573f9122518ab9ec481028e049403a83ff2236020c00a87fd0ffe2224aef889109aa18b420c52078886481a94ec55f02fa4a741d7573b8e1e2d8ab9cc66d07ea4db400089071102488ab9bcedf2e6b07e46e05733931206144c857318a0e2e1ab97c3f50cce07c428d84112d532334b5d41b780fa08940db5633ad5242525eec0452c652f4e5e98bd105852f6e5ee8bdb058556961bf83c707b21894ad286228d831b040be572d87ea0fcc709572b8d02387ab63c12b2d8d513634084108d871b3c361944cae5304940958e908c13010c3ff887301060e1c1c281230c115c9e092812b1d7d5be610296f8ae4b) (q (ReplayFast.packedGroup 6 0xfeea5b88910ffe4f74447807500ca0dec03e84a9001200e4021941522b6351c685848107f633da254d4b711221ffc9ee8083024a20bc25446058012010ca0a8d4708f635122a9c66707ea42dc417841511221ffc90e93dd024a3d24254cedf00ca0dec03e804d22b60fec7454089820602247aa40c18a36181425f40898bb218ac0608cd1177e12a4a628cfb024a20bc6a185531ac2198c00e8d0f008207e4291914d011100760fe801c8aa7531467d807d2bee10245df89311aba11f402780650762159cb5b83ab1a1e11742bb804103f20224402880311a6426491695ff094a35943a1842b0d420db43c5839709be169c3ee44a980ea019420485d90c56357c1ff8b2d009e12a46b0866311963574095847b0a061d8c67d872d0aa6228c463844b094a0ebc23485610abe16748c585231a1d1d8e032840906f601f405b812f006e2a2c4a8855f192e0ebc09f844b26a112a60278bbf00ca1024afb837b00fa0ec425496b70756357422585710aee154c67d80b70ec51fde3fb8070803b01942048933298e53442af83af1266531c14c84092bee0dec03e845d08ae0074914849107220e34a41873107c2041c39e8369230524ce03284092bee07640ef8c329263110c90d83e30276121c0c793f1098e143ca7443c386f602dc09780370abe0ebc22590ab085642f423889331262222c1e148cb809e0194204837b00fa110c90d813b21560ebc2af91f08e5b41ccb33801525e5154e0a392a12c220054b2888ae8a7302dc17c9644818303046e24473827657dc02681e12d7e07f414c8bed0a72531c21e803129d2035419791ab04be465a1fdd5f72c1a572485e8ba08183176401d92cb07f61cb423994c52e4e020c40191871196154c284836d14d600ecb9380831006461c032837b00fa3c64082816f027e465c110822504aa54448ac87431502292c06080cb02fa39241934f1980765c9c04188032132200489987fd20e63d8c74795ff0e8647348c1800d24c130ce98597588aa700ec1fd97270106200c8c3855314d7325c300c13f2369154e465803b2e4e020c4019099100a234c2ec8a8b0aa629aca12939b06da2ccc3008a8b0076020c4019099230e20048998f191d0230ccaff81050e9229c40b791b901960cdc0a090d1162d5096b93942503f248b2535d01320e23c522a9c03b2e4e020c4019099230e07f45798f631d1e57fc08287470bfa29c47b68b7b2d5e154c5354bb78abe462a465c6631ecd11ce01d83fb06f601f4032804f22b61024afb85d907625adc1d5845d0aee2234b938083100a234c5db84730a12138426f86a106ce465cbac822505861c642ea975f0fb911ce01d888d2e4e020c4019099230e2004445806508120ec41d585710aee5adc22b845d08960dec03e804f22b617642b388cb0d4216941cb842b287650940fc9159020a11cc3d68174a87740649ca8ec6919700ecb9380831006426440288d32bee232c545939b284a18060fc860115e6099c18e8ad7030a2c5aa12ce811e2a11f4b5a539b8076020c40191871e3e04140fc816f15e604fc8f4c255232d2ede01d83fb00ca10241d883ab0ae215dcb5b845708ba0dec03e804f22b657dc3308665176e142427084df06ce465c11282c30e3245843ee4bb78cc2019420483b1075615c42bb96b708ae11741bd807d009e456cafb8f6d11970db48b0878a911b019420483b1075615c42bb96b708ba0dec03e804f22b657dc05b81572b9a00dcbac817d0a960072396c03b25960fec027806508120dec2ec862b00fa232c3969727111a020c33190710ffa41cc5db83af0abe00dc059918b1d024bcc78b518b83fa0a64a63957b034d2ede444844b1eca5a8c747472da3d20194204862b06f601f405b80370abe0ebc225803b00ea17643fe880111161cb43319071176e048c855842b1d8704142384bb78a0601d42ec812f2156254485e960d176d1cb640091330ffa404c80d872d11ab00448e648cba596013c032840906f601f41d896b7075643fc2bb85710ec700dc2b3817c87f70dec03e8065009e456c20495f70bb247bc221921b07c60ec41fd851b1d86121c9f8850f031e1d8cb7088cb11aa4634041812329d2131a3b1c48709fe12fc3b1975c9d8747bc1d885d9111a198c8388ec311aa46348c580829d87486c28d83e308865b5c3a1813b098e122424594531dc5223603a8ec320360494240911b07fe020c00a888ca59720bc7a3478b8fca1f8438c878b058549561b4871ea3e349bc8528037056e17448cb51e9a74a3d8a8efc42b2b91460e0fe961ea16f201c9d2509b801259aa842c0650812199c5ee816f14be04fc8cb975904c6291a68ac0090105134e032840907561584b5b844b0cce0fd444b888f11b6222431e923109a52fee5328bfb192f098c8cb4bfb8812523cb5b4a5f8ac2164caaf83ae9487465c131825f148605a452f4bdd8cce52dc44b8899104a236c0b792310c792f6693584c69773144c2bf48578df21b422b5c10d090a05cc42b82cf2d3511fe42996b308fe215c46188330ad6075c31d82d7099a11d2427c17502de0b3c19b884e976f3c543968f169743019420481fd2d6e0ebc2d490b6965b20bc6a14297852e15240d044a9992e2fea1fdc0b72aea04c4965918283ab146c5ec4103814e075408183fb073642142548cc9165a5a645d093d91122) (ReplayFast.packedGroup 6 0x1f4032804f22b6199c1fa862b216e00ec20a81b711221ffc90e8123024a4d7400e8e8289070dec03e806508ff013c8ad8411881257dc498435da6e2199c1fa90b7105e0d74a628ea90787105409296aa86bb20bc33383f52b8e073420a4141821a022433383f50bb218ac0a0835d0952104466a8891111e4614241850319a60f0c2398cc4878711ec027806508120dec03e80b7078604bc01b80ff0abe035c1d7842b08fe497a254c62b021a02240a0835d009e11c4032840906f6199c1fa807d296e224444b888f1126461446d88892266120c28184a90a5215ac269842b087e0e2c2a983af0ac2157c31e8037042602d48cb8161056e15fc5dc86c52ddd154e225847f2c22497c6cf44d3809e52dc44991330a5215ac25484d30aa515ae6da849d1c1d154ea5b889711b60194204837b0cce18ac03e83af0ac2157c31e8037042602d48cb8161056e0aa4a38857f0d721c8453444d3895252dc44c88251126222c4478889009e199c1fa844b08fe42ac26996110196368c08290848a5318ac027847100ca1024294843f07222edcb5f83af29365d62238c06508120dec03e84708a5312a4241862b296e224c4459133009e01942048299176e0ebc87f84d301b638147078da101fe10bc28fca5f00e1134e25494b71126222c899888f1112013c03284090cce0fd422590ff08fe584406d8da301fe01c452f8bdc895318ac027806508120dec333807d016e00dc2af83af08fe04bc8558a8b087e4c5c64b449d820a12160e78070828b12040a295dc86bb57dc33385d906ba33345cf8cd519ae0dd429084191122223c4399667212a50fc1c18cc5198e000c215829f2816334a1aec66707ea18aca5b8891112e21cc3f4835c88e7049c396435d80ca10241dd8473075601342b0835d1b5a378ca2081cf0b3d0d762f6803f295a50c41c341418bb205041ae94b71122223c3ff84830a0612145b3808300125ab2242c62b090652dc44887ff111e013c03a806508120dec333807d016e00dc2af83af08fe020c00494151a4a11ec69344838c56232a1aec62b0282013c032840906f6199c1fa807d216e0d7428194b711221ffc90e812508fe0ebc2af8037016e3a4223fc123009e42ac21f90bd08c203e464b8a4302ce2ab21aec03b0cce0fd4221921b07c6146c20a889111261ffc899921d024623545eb41418c560504a5b88910ffe4f741ae804d08e70194204837b00fa0eec238d6b729a258721aec82f1a15050633383f5216e20bc7a480650812199c1fa8141087a0eec20a96b70756225c230856111b603e48fd4141905e199c2ec8141296e073644887ff243a04947454141905e57dc098848d2baa0a7c0a0841911221ffc9ee8ede82833f848388f02821b01942048089021a0ec48f783ab0ac205040e6888d06ba334c662842f824e199c1fa85d907f655845ee813f02d6465c64b825f13b10d76032840907561584b5b844b0cce0fd42ec94b7112e224c44c88db1116209431e863b0426465c09f84e106ba0fec082847502e62d4c3d386a11c190fee093922486bb52dc44c88251126222c4478d9f020a05bc4f4847113ce1274a0a41cd81120434032840907620eac2b096b723de013c33394b7112e236c31e8213232e03e42818461087e0e5c2d28b5282830ec48f78141111a0734a5b8b671122223c3ff93dd0106159c0048d112cd633c20e6c66707ea42dca5b88910ffe48749ee81250ace3a0a0a0c3b123de0504a5b88910ffe4f742b38d131a2211ec269414180ca10241d883ab0ac25adc0278667296e224444b87ff11b6487431e8123042642ac8cb843f29350436044810307f611fc66485870cce0fd408694b7111e224c89994c50282377c6cd847d2ac20516005800923990506a5b889110e617b401f909526ca5b246d9410d8b0e0fd424d95c7085e2f8c5ef8be11b3604142098891111e224c44c91312266209403884a9028211cc6d6803d039a070c294851f03064734b5e80570016120c242810d0d66555c0b9835d104505060b7817517ba05140a082cf297606bc93644a997c25aec23997351b5910beae3866707ea176411d803f2c6610544488897111e224c44c887311b644cc41294a9070e5acc28e8527020a4734217807100b2015c0058f8117aa365c2b5884e88ff02241fd8cc901120fec08194b7111e224c89985530a0611fc6f08ddf08f6002c8e6800300125052005c00b0022505223fc899104a224c4459133112e236c4488873111e161c33383f50bb208ec01f94a92c660e1c215851b0a3a149c23f84a90c0a50046cf460586f601f4032804d22b6078420495f70cce02dc9158605232e325c556825f044a09545998b532d9a57640b585b3058629c407883ae8c0b02dc026813f23c60a5406e80db02464bda2a9d4b71b82224c4459133112e236c4488873111e161c03295f706f6199c1fa85d9047601f401f94a92c660e1c215851d0a4e11fc026915b233e3664254c375111e176403c95df1b9111fe1ba8db517aa0414acd842f00e2002c02c847e87f70fec2548553296e224444787ff298a2ecc41780092ee5154e25494b711221ffc9ee882f176a11cc68544a98cce0fd485b882f298a12a475481252d5652da254d4c5105e199ca5888910ffe48749ee8125183211cc73e43fb80ea154ca5b8891111e1ffc1fd86051765))))) (q (q (q (ReplayFast.packedGroup 6 0xf942a1861e973f1a1484f4b2d877a4d1a577c3e902761dcc24384c691d3014410588e8956b04dc04945538aa6023c04683c3854e0ad413f82850785154e08d823b015e011c2a981372a6d154e15382b3023608ec57781e7156a01ec141828501be31d46158bb50cfe07d40e4803d12ce532c2a98c6495df2ad408d823b05660a9c141827f009202bc57781a7033e07b42a28b2c95df08ec1068aee965b046c11d80af15df037c6214ab580960a9c15a827f050a04dc1e14a81826e451a535c68503a2532a4ecca5d02ce2a0a294c4430905046e61f85290235233603d83790096456a08dc11b182518f60a1812528be2244a02888e82375bc408d442f807630ea08dc42f0c7a04dc08d8ba312a2233460c49518406451a31ec42f12a20fdc9da83f723a62e7a217c3f7085e18f45f888a393b2290a2f7d18507ee01dc093847d082e21542f784a68c7b050c1fb804727122f04093847d13b22074451816f094a03fc31e4a4b9012290e447945e8cc70fdc0a191d31012223c405918500aa01dc093847d25ce105c25380150bde2152217c42f0cc527a610193b8885f0a9c15a827f050a04e421746c382761b0a4ecc80920e6453a4a8c13f05020a145e68bd1029a04842498bf682370ac415a8281050a046c9b395d491d30a0c13f8551034d235601d94b2919b00fc606945f28da011c44880ff10e6593cb2b488d807e55da31ec42b2cad18163ff88730ff6495a294c07d05060a1429486050c7a0de44468065118f013c01b488d850222345e28b9f1776544c1f88ba3024a013c15382b5020e104cb2b88910856110c8c293951781223602782b305620a9c15a828104fe0a1444683f110f22fdca898bd3020e595c06a842b0886048c5f8841308fa46c2446c37900fa013c8ad805305022f94642803b2a265b4460d487987e25d92427c6210e86129a361c7732bad18f63028529187e310c31e8bab2076311a31ec2810c7a4bd403e82b1056a198c41786c30452465c0b0848718aa1d8e1f492bc8d87315c5d583f505024bd43618c230e5b0494a9d46c387ea5c240f897468cc70acc15882a7056a2f6a31ec2b305620a9c15a82810c7a2fc45fb8b9f17c2544c8618bd28c7b18f41408663176a31b463a8c6b2a2604ac9d28c19100611f48c39099094e1d0c5da828104fe46441ad8205064d198e31e82810cc62f145e095130256501c5d1966f1005198eaac82811942329ca898c21024a48743fe87ff10fa224433195631955198eaf085e1195a4f6c2b0841b2ade1a046419305194518f6005863d18d620bc5f8463d8d7a0a9c140863d176a31b45f08c79274a544c09582290ffa200c60c887d213211f4aff96b50e8631f434c836d0f0e195c3ee85610e4255bc2b98c648c7b0acc15882a7056a0a0431e9513105e2f4c8618b9e8c7b20bc5fb4605814e30fa2a9c065008e00da294cc3f0a52029c2a982b1056a132c0b08c17175612040a385ff17e218149288be48c0b132c36482b10d9e0ad42048065192e465c114825504be1e6c602800b18021814604876708c21b0c31087dd0b7a51d2302c7790cde2ad22ffc03b2236049400688788ad70fcc9d34553814e2eac1f982b305620a9c15a93a717b514a65d58c3f0282313c1f982b305620a9c15a93a7014e2f6a28fc229081e1784349865889532254a2744838272492223fc2c721aa23a20a0c135028111ce2c386a4885f011c1e1c10701a90d76107953682831234aea40c381ae0b7c06e408980ca10241bd807d2d6e0eac87f857729b900762a092a48017040c044801d0016370c33383f5018605041ae8d530256105c448888f298a1ffc67c909b01050d7633383f5090e10544668aee8283030c33383f5216e05020a2c1251d69030e1ae866707ea42dc4178fc52b8e0f0c752400b803a022433385d9020618ac0618ccf1bde106444788932266222c2178ddd009e05146f6847b001611cc6ce847f1be2424c6d795c9176e583421580ff0772140c03884770b262d4223fc5672eea36ba0a2c6670832224c899888f112244c41fa85d90886486c1f1851b0bfe1d0cab681451b3910be667866708322244439888f0bb20dd4b1994a92cce36bc21595c91b39030e33385d900ea030c5dd8bbd1aaa106444887ff22624f74686842f08fe354c0958d15281511fe90d86cd0a7e4784577442f81860d764178d408187199c1fa90b7018605067ab803b0cce0fd42ec844324360f8c28d8415036e22443ff9131243a17fc09287432ada04360fd8e7e818720bc7a2401d86ba33241ae8141021a0194204837b011218ac03e80c3009e456c23f94b7112644cc4458483003a147c29484a9085d14a624e8db28a3f52dc4499133111e381c6db847d007a134e00591cc8953041428f448380ca013ca6294b7112644cc1bd807d22b618ac6d1810500e2073c00e8d9688ff0dec03e8065011204340a0835d08fe030e0328409018653141dd94b7075615844488873090610bc6ef909d1c0d030e032840906f6199c1fa85ed0c5601f41dd96b7075653442b08415112e236c31e8213232e13840828b5317f61a8c06194428907366c84e8da286bb0504086806506f60224315807d06ba013c8ad8483095252dc448888f0ffe4f74a628b6701060024269966b003a3442269c37b00fa0194027915b003a33c2254c48306f6) (ReplayFast.packedGroup 6 0x3b22a73c3c707b2189aa71c3e507310bd619e82f4929325244a58036a9c30f3ca7053798c6a4fda573c5f726f21a22475c8eb15cd53761f6861e98c70f146314f2da22202ba5c9c1790da12e4606f80ae959b2b342508ada96c70d2c0b04a8f951a2a3c3cf8a9096c301a42038f2c96bb05dc0d14b5987965c02570c4c70a1123ae4758b630b2a2d8256fc51b15c22b7a56ec79f15b92b9e5ae8b590b1e2d6a570c5990b2a25fa56fc9811462165c5114ac595be2b9c5c98ae117212b0e5628ac30b222d62561cac3158b16242cb8ac49fa73f4c7cb86671f193f4e33f86691fa553462d786a4846f06cc05082369077217441d54a58e660ebaa51c64f0461523e2f483e08a7314e4455543f808650faa35c0412279510e0a6847b07ee202c44888af013655fc20b5441aaee0004960543f82562cb2a1dc18f28a550c6992921aa84f053c9c152238ba24b3a440c05d244619b44405425a0f2425a959c03f256645c2a02c71b21461ba430f45ef87ee050c9738097002a202c404888f0bdd4ffe36b85950e214f6e39b8792965b10cc5969400a12301f42079090a6eb4dd420953c387964f0a0c8c2e7185d062e36d9335265223d2003c191000e062a9eac52b0a463f62714ced3029a38a29e9c447290d42ee35b90ba8a2314440be53b589c2119224cc6cb0d8a12625c7c6b70d8a157228bc03502fa1b2c36285172ddd2b9636586b908912b8e07684e502c12b862c88ae295bf2b7c5c78ae10b162b925c7c5990b262e3a46fc8df0e212b7e2cd858f0b2a2b7a9cdc5b522094e56318877d0d164de64708916a6e306147744c65826e31929b4c2b70552079a976c379268a4bb2957c43f088e4aba9b3d3452789228e1fb88a2a6a34cfc9c39462a69701049a3c1f922794cf62f0840b253d4cc63ff934aa657049c8db522187a2488298bc03b25fd22064409426a60f5aa4a5b508580b6421297bd1a117b908b6116906698cb0fb463252f396ee1fcc439959691bf237c345486d8f5e0d8c436952ea18b16640c28c048eab06b411e90c48ea31d443568754a5bf194c85251018b5249ba5cdc7a917192cfe36d910126692cee1aa8b3b17362cfa965c2ab057a041a960d44f270e4b6a955d2db270e1062843c03d210d4a860e481d11dd10d563bb83549a2b1e9c68a528586f25692902c1d92409076e0ed9612a4db19ecb7652618cfe5a4a92bc1f72d11494633f962ca48f19fcb17511b8a7a446a609c2e7182548de05b932a98031b9c600429783c60a5a0c7c48f031d48d634f9702a45b102cb3c4ea585ae546a64cc0f91d4903d607a93068967046c64c44ab896612aa912c527246d48861bc92848c830ffc3204013800a004a8fdc3db266147c691a8386a3671cdc1f051ad828610cc23e933ca34b048c96f515787e657ba62bc3f118ae455a8cfc0b7025a124c09f811ca31704fc9d64cab87ee32aa8b1c3f900b632b28adc40100ee2024429801125b545662059162a29f07c489f4c55912231544475141a28253f28a6c03d294544ee1f6855124c647fa84dc1d12135007629a801c8aa7012c2a9511b82f2445e2bc8be0a223029c06f50e1839251da86ac41526f64882868c3b127fd430e01d936ca13f00f4a59509d917200642a9509b8d0a51da842c3f128d541c636585569fd708343114fc58caa41e48ea4f9983e2444a78cc04f0aa53ad634195a68177428caa591a880cf019c05d83a901f242fa5b8cb7124d53a96270926a9c9307dcb3e4def9bde3f9c7f786831f2937be6f78f930cea3e626f7c67d0cf23faa6eed29901a936de3bb84d09b3f59b40d14d9b8c9e0d5c3ca40ef81de400a5cec6f121c2157212ec25d23492d065cd8b3b167b2e6c5ce435586aa2cec5cd8b3c86ab1e943d487a1168108de1aa8236973b1ebc5ce4b9b8f621e9c5cd4b3d8f4a1e7c59e4b9b8f5a2e6a68ac79f166d343ea1885210a4a36e2668c25d03d1333622191c08ca319440de8bb88a7346349d14497892e14e2656d50d0825305e2218c172ad932ae20988812221329e28d94869947521c8a3861b098d3286a43861f190b10ac9554c83abf2131263ec493258d31d601f94b298db102c32f86590f0e1aaa635c0df015531a610780ce98cb083c9604c578ce6538a62ac8171012453a627c6d1087e10a2623d365007e0154b314c3b80f65234619d1ad17b9308e3b4943c984304cca6f451587d24de20dcc1b90a2a160260dc143267d305e09d80b72d1e4bd2609c7d70b6e1c72606c2e70dd61f6438f4c058f5a058a600c2cb05192fee2d6871b21e21ae4155857e97ef16dc8514bf18e02142cb3a4be597ca2cd43d48b8a97cb1ec43d28b3897c70134a914be18bc614625efc05b07e24da4a7e486f890e491c88b886e97bb0de41f193de89c7138c26d83e097b7154402881a297af0fa43b3943c97ab0fc49d34bd380924f4a5e8c6ed0e3d2f3608d8c68978b17847a84bc1a7aa55ba5dfc677008207e483883bf26d90ace03284090755022e15982a7177e022c2a281ec8d9f01f420791b320cd1af635e86cf04fe0a1422480dc850708040f085450341022e141827f041a4afc04581a6977f0a0c13f8049041a067a5ddc07d05060a141bd94e6976f17841f493de976b4ed404c455387ca150c1d883948237154c8c0811a97670fc45d5d13b25752e8e01f97609743)) (q (ReplayFast.packedGroup 6 0xc5c18884f10f2e13ac4e28aab229113c632686450f1a27240b044e3869a09cc3e39081062e0c443ca8aab09e1028e30b84e3069a09cc3e38371055a420418b82ff12521cdc4e3816502c2028c4e4c9c52331271e27182ff09ca1e344e384f092531e5c27284ef14b211b458e4617869a09cc3e384e306e20b9c17f86170f2e13945914617869a09cc3e384e306e20b9c17f89cb02ba1ce427889c5229113c639b8739069a09cc3e3837102ba3e9c2788a5089c70c6417f8273069a1f1c18884e31252270c58789cb15422ca44e482770596545c4238a570d8a1ce439b861715f6293c59394bd055644aa30bc7c704e6193c7d386a70c2e4bf41194a579b361e5457d8649164e293e3808a4e938709cc173912a92570b9c38f49298f8e0bfc139834d2102138c52d872314ad13b61738bd089c70d343e38273210213b43ca86491b361e5c17f831106e20b14171892912565df489284e308da270a495cb0d0db609dc37e828b108e24ac55f8a951576293e0d895cc92571b6c145884704ee1bf44958a9f15f206b4ae6492b8db60a2c42382770dfa2a740d795cd15ed24a6495892914b2138e32284e3138b024405844ed85fe0c4427682cd05b2293a276c2ff04e60d343e384ed224a271449585090a0e595c3c686a6938b11b4284850709be1e344e196570d4d13b6139834d0f8e0bfc4e287370d8a1ce41b882ab297a0b8c54e8b1f0e6e1ce437e831905fe09cc3e38311161a2af44e38a59164a09dc0d7951708da211c58e95cd15ee193c7d386a709da185c1f04aab8066008406a4a899556059c54454bd8c924fb42c2837b080a29461f086170d4d15268c985492e0123160d7870111de2314a5e80e301ce294447788c110925dfa54dc8ef1182212454d977f8dca0614146577d89be557abbdc5b90765510e32a81bd0cb520465a98ac10b222d42317c3e5072518b60dc858106fe00da04dc47b07ee01dca21940b0c5e18b404d881109a95de61fb8c55082d5d6e2f0868f0ca9472621e844523914f567ed93d51e0153ce34d975a8d5f07cc6e045318a621abc2994215842a3d42865d0cb29e63732865d4f321955dde2ec8f5eaeeb0f74848577383e6573aa50c043294156963b995a4aedf486cb4d9228aed3122c39884c6ab4b53dc96b95a4aecf0a64b6596ec97271d743b792770aa210fc5c996eca46b146c91a513997062e143d68b32900f201c95d508ba94244e4a09485390121764429801121155d9621d960ba3c2582a1d3c70b0e120e9aab9d5732b7d5d862158476aebb07cc9b6574f91225d1e0f88608ae772e2c5c687ad16715ce634992eaad1b15e4b465735a3c210ec8d093f0ae4f1da434d8620ae4b0ab415481648c17182c30c83e0ae371dccad25719ae32035a60bc04f07c6305a1eec48907ba0f4400e533da68a4cf2b84c48709fe21bc25f570384062ad2b80c2db05c60692b7cd6d10c495bde01f958caddf5b4410594e6addb082c5f156e1826e537ab6bc6f308915b463ae876f23254d6e01f935aad9f011c09696b7015d25460998950ad9b0adc15481eca937146cb1c52b580861dcca7b861f03e24ad282dc4e9293516c62d8905aad9306c431c88ecad7b06b412081d6ad730bec1944a4b87ee292c04b53c9a30a21549e484a6ad6f081ca9b538b87ee55dc209800127154e1623d9384a73b00f49ce56b589260472a3ec47b28f95abe26a82130eee196ab56d33f270e1972b54c7c30f294e5e09a9396ad3702e4b4d56a388ae0ebab4dc04d02760a6421e80dca5af0f6c96b930ead2701a42bd83aa8963103c258568f86da1f72258c4b7096212f43fa52f3839e4bcab44c207277159f62f086932bd54a0e020928325a112ae22084aaa55f15449579276a7771bcc9dd567988fa04a403a8377082622443ff918510aa021c2fa95feaceb0f9402794e3031e4bb2b37c661083559b61dd9474acd717842818509232b102c3489194897309dc19b907b2ca112b625c84ac8f6f1edc84b566785ce1c72b31c34d23a9595e1f48bb72e4a138a53fca7f148d5946370828ca8731bb4ab440fb81f650e2b27c8bb109959169ed90f30c49329e2158ca69907083c09e8773190558fe14c80daac5f0fdc1fa8d94ac5b1d0ca4b548b896e11228abc4b508910a160f081a085030a041428493291527be2c789ee968b20248ab4b4186aa2d045a255b780ca1024adb562988120194a3a85af075d587e2c69370ac3b18543cf89de967f0b3459f561387e64db2af7c2132889577e08d8c4aabbb13bc1ac80f90f2e1b1c23355d7917200641d89241079617a41c983950842480a3aac03f00aa0fdc2fc841527c24354a66888f035a0b544048755012e20b4ae6c34101c62142976c54d25d9571627391d49da3049476855b59e6607dc6e0511f824a3a421c4c043223e0e22ad2cb5929ed568e8a38c650ab155fe1a4825f06e109861a4826106e155ee139912a85e70cec179530d9b8e3ce40f98ee4828b05146f64ddfa61a377aaafc34d0f2d555e1a687c306e1548e7048ddf0a5636ca865d0cb03ea36a2a8dcf3903ea3b9286ac3f721a92b3606f8f9494fb2b3453e54d787be535aa89c3dd07ae00daa86d7371e9d53f60928eaca9e739248655369a6d20dc286dd0db29e604ac6d154f3824e436a6d5cc650161332e6658dd7039e36aa764ce05024a) (q (ReplayFast.packedGroup 6 0xedc5be4a9d964e21c466e803f1c322dcc70e8c0b18120dec59185a107b20f1c1be83cf0c461894942851b29861cbc54f8a9d1c3d2be6593887119ba38645918bdf1c0529ae942872f298521c64388f4316363e0c35592b72bbe010c5b98b230b422f24a738af92da229ac64f4bc98086146c1c3887b0ff6470c6974b1b96e616841ec83c7163632e465d96f920912c6e4388f4300862c8c2d083d9078e2c6c31186250a360e1c43d87fb23862f2c5e496d0963721c47a18b73164635fc0e88b1b24f921c65b98b2310e22c3e814903b1afd21c6aef8c13191a2c344fa85a100862c8c1ec83c70c46146c1c3887110fa2c3caed866d1ac92c3e2d0928507b20f1c312862306fa0f3c1bd8b0f29861cbc54f8f88991b2dcc59185a107b20f1c1bf802f079e40946bd8cbb20922f5431291d9206d304e5868b7316462df482496f10d26040c8254b7d8cc20dec5b98b2306fe2df4349857d13e2158c81595e51b012df681495e51afd2dce1bc8f5316fa20bc5b94b7d96e616845938379006a00846f48b7d0a3614842958e19241a36f25bec379164e37a466e803f070e21ec3fd8379164e37a4591964119b92dce59380b0963707dc7c345a1964e16841bd8df71636380c81d8cdc8b4316845b9842b07ae0084019974b025e0c1406e4b739f322c6a488c3c706fe0df4a74956c8b4316845b981f11636511c3ff889128c63b1a2d0c1f11636511c4008875262a2c6c02181f1288e20048998b73004200ccb8c80ff290a0f5c1e3837f06fa24445e58d6f17921682488cb1b16e604944884b7386f6323c64681f116360f5c1e3837f06fa444c2158b7320021686a7485a096e7574458d4b6b901221f482e4b698b3625f25b2c1b50b092d7e5938dd0969b092c12389f50b8225fa5a4c2e326d12cbe510897b0b36288a593cb271e860f1c010970296531c2415d82bf0e0e457a593cc6504762e4458d4b25a55a290a587c3d9079e2c3a591c37b1ec12c7eae6882d03ad2c76330851b2b192c6e1bc8f52962b0f641e382052df12c3ea0e8cc0961b0dec1bc83b2960b1a14339904a95f72794a7a892e95f32f2c6bf96ef1a352bde378855495e311ac49e4ad1881a01f4248948e95970f949764abf855a448255ec67b0cde3f0255dc07f091a1d8a555c4bf01a61312554c03f2b412a9e1f9944c95431a047a14a9fa886435c32a4a9da4b60e1a54dc48f29852a5e24894c28eff0adc2c090788d5b19dc5e045838f520b1c1b1886b10ce212c893828b0d5a1dfa289c5810b06144c3c8840b0cb52a561d892409513331c4178d16950f0b3c8cd89c894cf0b8c137912a94b71e7c39393ee8d63060c2fe86dd0b32549c47d88f5117622cc29786b12a51295e16993ff21da1912528c209228d293e3758554938f26ac3d689a89253108c224464d81da0d64272816121a64bd42824259869209641b8411785ce193408b871e918b1b840c0828d278e138a278c7d722450996146964f20b1045e36986ef0dd62c545af892905da045c59782651596271c85388c50b5a2d9438081af04c22c140c282c904ee0a3442384f1020d23165b4826515961b4c3778b150dd62d7c49482ed022e2cbc4e390a70b0e0614164957f160a090c0d69480851f212414642658dde2c544948117165e0bb43758b5f0da62314147817f030e2bc41329369022e2cbc3758b5f0dde2c5436988c5051e061c578826502fe1c4c0f548c5908e21343f688bf1176243446289c7822e193459748c5822e2cbc49482ed0dd62d7c85395150b6a23145b48b6504ca54ac1b883491609045e3758b5f0dde2c54163952d138e2a9c4948117214e1ba45b586eb16be21343f688bb121a23145278acb0b8a2da43d7952f02d22c6c1858a86949f21244348847117e271c55383371252045c85386e916d61bbc58a82c70dd62d7c35d818513922da42d68b650e0252ec0d7839b097251cc0738b4c93931ebc1268362938f24a4176904e822f1c4c3ce86ef162a0b1c49486d3051621244348117154e0cdc1b1823b16ae1f545b48245049a2c1456581b31191045e36986e916d61bbc58a82c705161fb4486879d0dd62d7c08b87510bee2da43ea8b56822f1e743758b5f0dda2d243748b6b0d6e12845ab8a870faa2da4a978b1b06a2045c17d49298dda2d2435d8a67138e19343768b4914ce1aec49489c7965e05ac5ab8aa7138a11ac5a649c581f25c82494c6ef162a299c37686e916d642d4051884d0fda22ec48688c5062e0362462c5870dd62d7c3778b150dda2d243748b6b0da62bc42fe81870a5e14c435884330ea51b3e174904e89e3038407684f110a119363ec8b568c8b0cd41b14617a1ea1882278c341154d138e11e951889b71bac6094463a5ba0eba165c6ed2ccd057697880a481470b2ca8b4091a0f6545a046c273069a1f1c84083170622138c03d820f011a024435380a30c2e136cb3140a38f8e09cc271820f069a0c4418b80a302ba024435586a70c9218ac03d837105ce0b8c16282ad210213c42dc84630c8a193436788c515a229142368ad88d9f2df4536846d16e519365548a9b152d19165448a6e8c2f452401980d488c71914ae291492412118a278c2730f8e1a9c322864f069a13c4ae286cf015d13c63e38273069a0dc417390812859138e13980b082bb138c1a682730f8e0dc40ae82ad2102) (ReplayFast.packedGroup 6 0xf641e3837906fa25bc250896d1f321c1c11a872f0c46310c8814f99953a276c51cc5c71399128612c896f12d2168430a89db1472128454e4a3984b225a44b786bd06ae425c51c84a113b928e61bc837d13a6137c4e88469139e25de379915692d3096450485a112ee25a24ffca390f4628da4b4c259141216844b789831a361ebc4bf85c312e51af612c8a090ac616841bc8029079e1af44b789691f32260c4ff87af12fe25e4347945520953e662d085631412096435e904f0e0a3e62827c96912de0de401483cf1a3626043d387b112f226144bf80c90d1e412e0528214928b277454e89e12c3a276a4a1c7ad0f4e28ec30a8a348d7b096450485a11286266c4a286bd162925162d08945135a1c1c7ccd5df2da125163d487a7134e17144d4494384b228242b185a106f2250c4a28f990e0a248a7ccc37f06f20dec54e8f9913b62784aef868f22125b444eb863918f53e661bc8a9d20961e9c51895df0c2a5b447cc8994a0970de451a95df0c2a5b444cc8f99847e316a4a1c2591412158c2d0837900520f3c4a186bd042a02944be8f89146e1e9c50d945514753e262d08c8f0f5a1e8ca2a8a3892fb16844ef89dd0f3e2784a2a89d292ef1af443885c716e51af61ec83c70b8a16fc30f42159c76085479944a185d6420a12cc0331412128435e897705fe0f5c18b811f041e158c1bc8dc104b23a2a4a1c3d9078e0f3c34786590b56187a12cc2e306f200a41e7837104b204941a58943014a050c71d497787b20f1c31285bb29cd1af618d877306f2008458d86bd2da125b61ec83c70b8a16fc31144a186f200d401084a112da577c30a860d12ce25ec0d1831512d6061c4bacc2d2da125b64b68985094216844bf87a50f9e26024b6c4a1128b0de4383892398865b42485c2af054e5b42250ca090ac616844c18f890d1e12844c0879f130a25e41a6879909be25dc89582e508da248a250ca090b42158c7c48983126a17b41ec83c70b5a16dc4be862712f6142c36e852d1176242c173831705fe25144b6872b0ea612845e889749f13260c4bf87ab0f4226044c282e72aad32ee23489ce991f1eb450c4a6b927a1eb449648bd8a5a22f43f6828a943f11a44e84a0997be24d62b18587197629ac49a8a090c2a183450f837f06f200d4010837b1456288c4ca857d220a192c4c081a31352060c11e8eee943f29ac50495df1976161c2b18a1f0b32323c38396d099a319242be4c8f8c1a1854aef85a11f321e9c7c48c8f12fa3344a7086a899a30b8c01a8021062a069c6684f9986fe0dec517910513093e261bf837b13ae44144b74a1f8c1a577c50f8c8f8e125b42504c37b0b0e0dfc65d8a6b126a2824647857d0c9216841bc83b31811323e1bc837b1456166450f977b13e1282649a8a6b1976161c2b185a1141228ac5e48a2d12fa1e7c171912b145d28261bf837b0afa0dfc1bd91050c9226044c1879f130924d62c3837f06f624d42c082ab21e127fe4c187a3130924d638295df2da2161c65d85a1145a24d451787a3216a275a49accbb0b0e0df41bd8a11214e552c49a89ff08d628245b4c4df08bd29ae2c383d9078e50141bc85630b4229ac3418c590b0e323c5b496d110e1302e5158595143d2da62c3856306f2168453586830cd63e5c3bf8cbb06fe0dec60582ab05c616045b48a2a8eff0f641bf83cf06f61dfa605c56306e129ae2c38cbb0ac60dfc1bd8a29220a160415582b718162b7c535837113b532ee2d0856306f232ec34186811f1932ee2d08cbb1f123e643878a30991f0f641e7941d191d3e662c38c0b1f320b9c4ed859112dd3e2665d858707b20f1ca028f88a04b16242c6897e9f1332ec535858b0b1228c2535c35b0ac616847c48a6a9f330bac6054a6b8b0e0de41be8a3110e2288c3418a9d0c36316462d8a6a9f131c3c2d04f878e0e1cbc8c94d8193ba162c4ea4cbb9976161c6c08b0d19713e0e16396509c3f0f641e78a6705c6098432f4d81aa2a32ec2c3837906f636042c683b313d936062c3837906f60ecc4b94cbb8c2232ec2c38cc706f20dec6c083b71ac936062d0870f130135962c989f8997718342d090f51aca161c5868cba9acb161c2d08b0d181132ee4fc89fb0f5a299c4e64c0993f227ec3cf89fc962b271c4cd456399762c5460485629a372f2c4c1456397be0de41bd8f450ac63d4265dc37b162a0dfc604857d1975331e1bf8379006a00849fd8cc18dd6156a65dc37906f60ecc4f84cb993da162c4fc4c8f86f60dfc2be837918ce31cc63d85630cd628a2646c0350042239c87a819e982728c4514859312fd302658a837918123d32605c3d9078e43ec38e86eb0c3d30262d08b1518121a041bc8f4698131a4c1bc837b076627d25e4cbc914592f7e1bc8f4c979725bc3d68980979328ac3d689d696fb0edc5b9c9cd13f21eb44fd4b158d3a2c6caef8b1496bf1cbc54e487190e228cc51887ad13b52c9e3978b23953a28d43d38a3096370de46224a9d953a1ea43d88a38961f2c3c3d487af14752c3e51a87a314652be62de89f4953b27843d289dc90e321c44ef87ab13b921c63d887af146d16861bc8f5316e616845878b228b4321c459385a10d3a02c22d0d5df07b216841e38625153a2f2cb684a9d96be010c1ec85a1078e188c28d838710f61fec8f28b2290e32c9c1bc837b10e2386457c8f43153a)))) (q (q (ReplayFast.packedGroup 6 0x242c30a8ab52a19242e4c98379006a0c4c25094c72a191dfea2b80dc8ceb097c32d433d8b420de419e867b1e8d18560f095b2867b092419e45af869253fa2a4c1871e0912861e3802104d2024a18bc2b10b42008401984a1062e0c4418c894307b20de401483cf06920d341a5865b014a08544d389ad0f4226aa250c2b1049216841ec837f06f200a41e7837b09420dc415b8349069a0d2c32d80a5042a16144d389ad134a18c47cb867d1fd91286158829b049216841e3803500420b9c17282db29ca19d455a90cb132e26543d5899285630a6c2d083c70042185415882730942024c067831b0626152415582a9058a0b8c2d782310c9e142448545af8a12161c4c78979134226cc4628a1a8a9309cc55f85a107ae0df41e7837b22560dc4485834b2c2a1412250c273157e185414d82490b420f5c1be83cf06f60c5c18c808d12161a9c25083710696585428344a18632023413983d9079e0aac15482e50942197c2d78c08894308bc05084a10a921e7c4b1893f02ce255a2a4c95512c2059c49e44a192b225040b3896485630084019854904c20b9416d84a10a92098416d82e50492185413985a10562265433a89970f3e2664377c64f0d4d19d601080330efd1526124829b0c2a09cc0108029079e00cc33a80a506960dc484082db0a920ac44ca86ef132e1dfe18d80d48ddf16843cf898f13321af627285068a930abcaef83d907ae00d401082ff063202343a08549042119d613980ac8c2b0b9c130829b0b5a170c1bc8029079e09ccaab837129c20d2c05286bc85630de415845638de60372296c4e521a50c061bf837b19a10a6e12485a106f200a41e78bdf06020c5c18d86151bde0a6c17183712afe1aac2b1429b8492168414d833d0d5614b230ac37904e609b414d8f4f0a5b19d44c98a210bfa28ca19ec3791e9d0c065ef8249004200cc180833d04e609b414d834711ce450cb33434795be2cba14dc37f06f200d401085590aaa0a6c0cf433d86022f7c124837900520f3c6f7833d068e14b41b8957f0ac70d2c3bf904b134d14b61bf837b05560b8c2c08c12868f0924355433d91ce0b9c87d952106590c06124837904d237bc0198319062200848758a3301aa1684853908114620d343cf8a34856356d47a7425986f231c4639812502563ab47ec8497122211148c94249926a0de47a6856304921a3c12c823304b214b415882490d1e0cf42b185a106f208544d589a90f3e26b44d0834d1f4e137c4cf837105ca11b449242598dde0cf42b18021006609641a3830112850966124868f067a158c12c8349238e098212cc033067a14b41ec83c70ac60924aef868f05621bbc2d082591412248c30a8627062e008401483cf014a0d2c4a1d08101a918561ec83d706fa00a41e7861506e20abc155910304621d04a2a80a492471a3c485834d22560aac118808d134208f44c7490b943228743cf8a1a8ddf14b4aef833d0ac60c4416d94e70c2a0dc235ec215133918561ec83d706fa0aec1a683470e82440a296c249067a09640e086150c1a2c8c18a8a9d06f23b7a158d5df0e0a5b4415844db953a3b7a158c249067a136c38295df07b20f1c01080330c4e0ac48c986ed0dde0c5c06e42b184920cf426d83d9078e189c1eb82ff011a1d02124c3d9078e092430f833d0ac60df429682b10d7a2c6c88142b1867a158c15883708d7b0f641e3862505fe0f5c86e87408a5b0f641e38625067a008401982e505b6128618b80d4849309640e084a11646242c19e8315141209641bc8249132626dc0c08c2b12e9092612482432afe261a250c319067b28244b68259038216841bc84a10d7a248c4a28707067a276c43882430ce25b4430d899b2cc231e219ec25912da248c4ee82d70dfa168425089450d7a24d42b185ed0c2a184434789df13aa25f436a895b13a6250c57c8d9b2a12275c39d84df035e142c4df89d10a5a09e419e494386f200a41e7904b1335248e35e896d1246170c4e649238e0a0de4491896d0d7a16841ec83c71302187a35ec4a1041625b412c89350b420de46398c711dd25b444a189af030a275430886bd10e1250e4b6893506f212841078de307ae00cc182831d128e047ca7e44a1941225b412c81c1126a158c2d08379131608f4124899b13b6577c4a18c732da2539c4ef8cc713ba1e7c25089e09287262caef81c1164609241bc89430392347a4a1c379185a5b444a194e6964700d4010956a867b0cf445d80e705492be61bf837b0c962e5254ed7330302060c4da4a0986f228224c0c9cd130216f44384a2b8b7a27ea4a1c981128525b61bc896d1413158c79949818b7216dc5b9496d86c216824b4ca1b0f4628724a1caf910e122f66478a1a8d7b0f641e3837f06f2189430f820b1981171e010803301b5128632786a884b325a412c86e90e0a0f641e3837f06f200841be802f079e00cc8419299225a0a9c8ec966884b312844b486bd126a17b42d083d9078e0dfc1bc837d06f625b412c823520be0d5c3119097063e171c3d88a1709be282c23489771401171e5118a2b1372142c16386e5117909662d08a09094225b412c8a9d12862c8c4c085c713f12c8e3d389850b8e27f24a1c3d9078e188c4a18a3092db12844b482590b4218345918969141212842b185a106f20df4383872f22060d8462c44a192d21af412c8a090b42) (ReplayFast.packedGroup 6 0x256c4be83592bba1394315864f13a21e5c58a86b7036215544ea8d810a1623b47e48fe11182114c45b44db853624944ee433d8536168426d89dd13c21e7c4ef86bd12420a6c26d86bd13ba16844f0879f13be0cf40d38123004200cca6a46bd8b420a6c26d89dd13c21e7c49389de8ac7069c0918249078e0084875809289b71684108893509b61e9caef856306fe0de41be94e928b61c246398a270b1628ba2b1c9271241136e2d0893505360cf40d3812304920c2426d891a8613069c09180210066244212bc1a702460a6c12485a1004200cc12b833d0ac60c2449a45638b420a6c12b833d034e048c1248021006627744f0879f13be0c2639a83090efd0cf619e89d284af0a6c2d0837f06fa433412b8563117a274a2b1c1a70246008401983090ac5095e0d38123127e41a2108c1a702460a6c2d08833042227744ef879f13c2274c49f9069034e048c14d88330422277c2d089dd0f3e278412483791e9e1d1c4e9893f042a1af44ad4215937e048c1eb83c706f2042c7548329098e059c068892c842316844198935034e048c45e893f04220f1c010809320d20a6c438826b04921a9c10a878d0a0d08560d3812305360ca438395df053a464a108c1a70246168441988bd126a24fc83482111066069c091829b065108460d381230b4220cc45e8935053621c4124894106560a64108945504ae21c4108837900520f3c4e380a504d60852108c697042125061bf837d053a433249fc3d70066047c296811c926b27fc3d687a7147520ce4198925924a249e12481a702460a6c2d083c706f2008418f8299124e024ca8687a71315249e13f86f51f0e0f1c1bc8021063e0a64049950d133124960d3812305361684010803301ba1bcc49084b513a60cf4491c7070e5e577c8c94921834e246e091802100660374379837906fa1122419c1a702460a6c2d08021006627743778833122312d406e81a70492048c26dc3c706f2008426d483386f20df4b6b883289b70c7c14c809309b520ce12481a702460f1c1bc80211e9e20cc18f8093132a56d45f6950c9067048c010803301b91bbe091802100660cf4383872f2bbe464c37991068c2b0dfc1bc957c8bf30dfc1bc86eb0b9316dc2aa44dbaa1a265219eca1d0f4e2862190c9ed063b0de41bd85c30765069e0d3813b0679069e19e829b049216841bc80350042136c18e89df06420c8c2e4819f034e1bc487190f50eea2d7c4ed45c985360c744ef82490646262c19089af06f22e7430a89d4863b0a6c12485a106f217e418e855913aa4f543a38f4e863b0de42d082490bf220cc14d86ef0be627542e4896f030a060c18e45c98b922732377c3790b4209242fc88330e860a6c4388a390536168412483790e863d3c5e586ef13022752377c5fd030a0c764c5831d135d17e62d08743053600d401085f910e21bbc51c89811b3d1bbe2d0824906f21d0c14d88711e9e1d1c4ee879f13c23f6418089d70b26346c37786aa8bf30de4124837f0bf2244452785f9006a0084a8a8d9e922300d401085b70b8a367a2fcc74325320a6c4ed824906f200d401085f91bde07f464681a68bf3168401a8021130227342e481a489b717e426d48339e0a1d1c78047b386fa0dec5b445f98b4209241bc8f4f0e8e3d2226dc33d053609242d08379006a008426d85f906420c8c3d98833034e1bc48718b270ee920ce12483230b420de401483cf026e54344ca87a70f62263c4cc8993019208d4052910a8f97198c71d47b38bf20cf41248323006a0c8426d85a106f200840cf8b9d0f66543409987cb006a00840cf896b0c2a25ea3e5c379048e2a747778e7d014e342c77f93891c5d1ece4ca898912ce264416987a70f621b6c54e85991332264c1468235109a261c41996bc8ddf0de41bd81e116f917e62848a1a8a931be42ae425784ae1bba26dc33d09b6152418e87b313760b1c2fc89bb049217cc51286e50b420de44c181851e0a1f2c17690f113f60a342e185b3108e28cc5168665917e199447747cb86f20df43e5890b8dda11223e5c02100665c622f9c37f06f217ca3d9c24906fe0de43d986eb145615523d9c03500424a640d285f9a16227ea2a4c4db04920de401a8021132e15243d98a25034e068c47385c503c228cc12585f91f291ece01a802121ea4a640cf454989b6265c19e82490a9117ce375855c8a930de42f944db867a09242d08379006a0084374832106461ecc0d3854909b626442f9c1372a19136e3d48321064600d401086e90f66069c1bc837b09b626cc4db89892b263d3c3e5950d0be6249c4b58133153a39f477e8f011dfe05ac1f883fa89b71ea41908323006a008437487b3034e0de430a89930f96136c4b3461586f2061c76f4549867a09241908323006a008437487b3034e1dd43978379133226f430a8a270bf215223d9c37f06f215542ae85bf2b65185637482490eea1cbc19e8321137a0c8c4cc80350e1a16841bc80210f6628d448d8f4f0f9646149fd89852e6e06040998e7d281a3c0219ec33d0a12254a19ec29b128e16841bf837d062e0cf44aa87a712b21c1caef94e8867b254c14d8947062e564c49084b5129a0f5c1e3837d06f630bc156917f08d6253a18bc5a107ae0f1c010803312ae131c3d6895528723772158c46b14150a6e158829b04920c5c19e826904da264c1e383790042)) (q (ReplayFast.packedGroup 6 0x96486689bf04f24a644ee86d50b42274c124870704fe464c392893f0dfa21c4064828d12b625f41ac821502be18ac327864902c224b404a8b151792038416c833b0362208c282883d121a126c11d87530bda037a146c0912532274c124894707ae0f1c0b3892d01a2131c282425d86fa086404889e12532274c124894706f6137caee905712b6059c496425981224a644e9824907ae0f1c37d8ae08493024410c89e101a6273c4ee87b3143d08fe7f882f4843308642d0877706f20dec1da8c088433168411f82190492052412e9299051a26ec37390b5181a09644fd428d8b420864124814904ba1b7c3d0823f216a30344fa8259a16216cc12c425d940a1e8450042598b4209645128a331376260c51682c9030a18c4477828f1181096637f87a10e4e26dc510897f145209dc16481850a160964a7a8a0b083a1fbc423828c84b310ac2e3424994361e8450b4219847e1c8c4fd8219064208fc391824904af27ac0a489e2849308fc37f837d06f627ac85a85ad0b8a27c44b981af253226c413b82c9030a09244f2917f29ea4ed4070892f12ba30041a2907a8493061416486dd0e4e107412487ed0519092628586ff0d6609dc13c89b105fa270211fc0910b42277c3d089db04370c744e640918b4202443bb87a3126a2c3c18e89fa81231684048835b16e608461bc837b076906ae2d28300812302440d589fb0b7a2c320d5c0910b4228940d582111466052450286e313f62c3485885870b66260c94c8a2d059e09340d789bb0a1606140eb88ad0cca20b20a4c021006650e45e88149226d06ae04881ab0b8627ea0d5c091147606ac51688e713f642c44dd8a25006a00844c181a52c3d06ae2d6830081cb170caa540918b42092404881ab01ca25a41088d9b0d6e448c10d40e583560924048825d047e095c18e8af913fa1ecc6cd86b70e4a1cecab4912312e6278c4f6892f13ca27044f882cf035e1b7c0728703083a09e4199907e84af08fc2d087af06fe0dec5878a0114421ecc82f86df13ea282c51490b10e061074812850b12fe4a644db8277030a3e0c423884d0fde22ec3a2852e847f16843d786eb2ad208645878a0112761ecc15841ab849202442d087af035608fc12e825704b22c3c18e89fc84b316843d783d9079e0dec3d9852d28aa069c392829b04b2436410c865885370f3c586831d0b66551a12cc62b13ea25cc4f189ed13ca270432486df083a09e45f889f084af42c44fe81a70d6e448c4fa423f84ae168210dc23f043506ae12480910b4206ac12bc9690422545412c821b8436283c10cc21904ad09662d08211047f170c4f5421b8a3625e401a802111ce0c040d289b32c3e28420d5c2490122086ca8a82490122086c0d581f104ae0c7412c85870b5a08fc4d1897b059e231494c89b4847f1b742fe823e84bb0de41be86ed02920c5c224423f92e626744f8823f059e06b40c1850b11590966124821b035607c40488257063a239c4f689fd12e626744d88301059e23142c689f084af43d42db8cc6843702442d087af161e269c4af87b314161c0c073821b14421bacab4816b1275086e2d087af13ea42c44bf9299059e06b44db8185097106ae1248091063a252c1248091063a00a41e780a50356263210cc6110bf105261bc837d096e242a065c37f06f627c48848972812316843d6835b00520f3c4aa8871117a24d4048896104b2032c4e5873b21a60d4c6cd84df0f2a2c540528a0d0c92039c5e481b1029226540d5c26b011e02b20a4c35b126a0d4c39d88710f5a0bec183813313720b1c25c81812216346a065c0910b420d6c3d6872b04ae29ac0a482c7019626e20a4c5a1043622f41ad893504b205242d0835b10e2032413182331b56037a0a4c21b04f2258419b835b10e20dfc1bd8b1504ba265411f82f310be218441f8149035606c42c28bc88293204c0a482188437258419b893506b621c431586490c9e2f2458a81b104ba265411f82f31076086a12ec26b011e02c212bc27906b616843d688bd126a09640488961066e21c416880e304ae204c12e86490c9e2f240d88b1484bb06ac2d0887106fe0dec2c28bc9036206bc58a8d1b06ae097212cc5a110e20dfc1bd87010e062f2450686490b0a137c15b879884af16843d6809112c20cdc42f90c68123168449a88bd06b621c41ac8f8909ca4fb43278bc9162a06c41ac84e50b421eb429689cb04f23e24327905306f657749f68b79141a024432685a10f5a2bc45014091819a034c49e8a551372039404842498b421eb4124825702da24f212bc1230b42092445e8935127e1eb410a816912c10926091802100660924a1c929901b9092609180210066377210ac35915c5069e1ac9544821711ac4f240c9821603240d38123004200cc06e943901a9084650d87af142d042e94c80c9834e0a6c12485a106f2084412b8259019221c451b8f4f0216185451185fd21d62652085c1230651032610a81a704ae09644e5833d0066048c1eb811f0b420de437780c912c2042c60c8f8706121bd448d4259924a08542d087ad067a084414d837906f621c41808bc904b2162c512977b16e509660d382110b420a6c438856306f209646f14215867a00cc0d3812307ae095c08f8211053609242d0837f06f20dec4ee89bf0dfa09e426d887113be3d3c18086d50e8a1d1c5e489d3042a) (q (ReplayFast.packedGroup 6 0x27e401080332b261f340a496fb01b500a64b9810b13ea00d4010870d0b3600a42ea89ed031627ec11985a10f62273418a89b1034a4dc2119c9f50f3a1eeca9389fd0a9223cc29789f0831727b408589f50b360f641e3874301221eac75285f70c3e23f486f818b0f92273486286b1068a26c44c683051381062e4fa89fd0a9200bc4f88631208d00a6014810b13ea168404887a513f627f437889228053042c4fa89730e1a1e740c589cd0fa61f244fd89fd0daa3a9439388f311ea449c4599145133a0d2412f89fb021627d401a8021005200cc3a685ed0bf6037c058898d011e08cc4a486f727de278a119c37f06f215542e9822f0aea08ca0c5c79d12e60b5c08589f50b3609340c589fb0f7627f419c93bf046b1c4436c856313c5062e1ad82d70e1a27d41bf837d0e863a9427c87dd11ea23f442490df068a270439d90cd04fe1bdc4d8831713c5042e08589730196091c4fc818b0f3a1f6c3e887c5139a27ec4fe8727046a16ec10cc237094208644ce418b821625cc12389f92bbe168404889fb031627343d389fd1f0e1bcc2fc42478faa545211bc0910f3a1b541bf837906fa244c459825713c61bdc22490b9093617b43a5421986721c9c048879d06fa0deca8382190ef908d619c872705a602443ce870d06fa0dec4f68cb90ad223cc45f91272d92541c3be899d0433132c315845f046e2794267895c83171f441bf837b221209c42848e1f0ee61a9a085c021021627e430a823b0316091c4fd87d10b4208d44e6850906321dcc06f8218846b1e9c12089fd046a2672123c10b13f227b41be837b01221e743ed87c52a4e27344fe88f3048222fc893899d2a0e2be426589f108be3eeca5d418b8cc2171c4fd80910daa1e743ed87c5139a27f412082470e4e0ce44ce898d15f218444f8850b0b2626c4a92818b180a23ccb2f91270bb21df230ac10b13f20b5c01a8021005200cc30a85c713f602443ed87c5139a27f431689490bf20de41be86f7291518b619c872701221e7436a837f06f20d8c435886911ee22cc3888a5b0e9a161c4f185ed2171171eaef83c70fa21bc42e385a11f0e27f43d389cd04e60c6ca6f80b08c2b042c4fc89ed0c2a18b42b189fa8c5b0b5c048879d0fb61f14a9389cd13fa23f419c846c8c2b042c4fc85f993c6095e234846f15f5042e1be837b0faa095c04889fb2b26420c49782ad22fe042a153c6e91f0e0a9c45a45c786fe0de4306855c8b6f05fc86545698dae162c388456386f20df44bb454986fe0dec017857c8a5f22fc31888ee8a5b0de41be86fb0891142e0cd850a805f0f64010802f00520f3c019837b288618b432a450b86fe0de42a4427f86fe0df413f885689f31c1438387dc89cb139451884e51452162c51044e5981616242c78a22856b16fc15a44db86fe0dec5b241ed855a0af40f644b987ae0df41e7837b08be45fc07c84f8896f32e44f844a18c724fda15ac3d9078e0dfc1bc82b50dd6065c312855488db437c1b1445381221e744fc8357967e26c21a2c2cf0666272219ec58701221e741bf837b172a169c31589ed15ce1df2190c33306c50ad61bf83791981086e15a821a863b1a1c55e43178dce0a2a189c20529f10c261f69552836f1ea40db430787f2590a17ac043070d0bce2a591d685b7011cb07423784b608da163c3e527210ac6031920483b708ac0ed42a5884a416a14dc4072d2502463a18090851f0fb4650428dad821e2a134c09d21810996202893084bb101cb7242598cce5582124c4892b5d08fe2ec922484370ab4b6e42198fb64eda10ac3cb23f506de3308b3c8357049c8d641a787c6328a0c2c4ff10dd045e02081b681cf0ddc8ae40e187b6580206bc37f06f64e6a048c2110121033610780b0812303344fc85a101221eac4fa4091819a02442d080d714ce302206bc0cd0122035c0708973035627e44f882d71aca09cc046912b01ce263416d899d118a26c2073d12b05560d34a5140e1819a30242d040d7843227f406b80910192023405894e71e59035e1398090819b024410c82e7019a0c74abd89fc819b0244173821907b20f3c0668b0d216216cc2de92990e3e1b4c35b80d7069a5aa4abf865881af28d44c28a2f144e26f42fb82c9030a0992066c21913fa02441739557019a04dc25040cd81220b9caab826d01220b9caab80cd02920f5c1e38029079e55fc0548269014a13940d385050d6e131cb3383130b0e26344ce897313620b2446240cd93d602441738219019a2874aab95df069a1c141ec83d706fa0f3c1bd80d7216a51cc38f85b30d6e557c3ca84f50cb203b48e840d781220b9c5e88021006603844d9831301ad038614385c6819b024410c89c30e46045a048c0cd012203844d786e10b42086c4ed89cd161a42c42de85870b6625bc4ea89d7059206140d785f70a1622b43388568819b02444e98507012227744e980e1135e0b3413b821913c2137c27289d112b6039c4df872b019a11b449640e781ce02444ee86fd0b4221c410c89e106fe0df439d90cd265a366c3158649162a2f241a081b1054a230c9fa846913aa1bdc4e740cd812208644f089dd13a6137c4e884e5042a033465d42158122256c4ee80e1135e0b34370823f128d038610c809113c24a644ee89d30492251c12e89d101c213944ad8167125a034465d40e181220df41bf821913c2) (ReplayFast.packedGroup 6 0xdec88484b713f206144fe80cb004203243ce89fb0e4e27ac3ed82191399035e06b80910b0e00a401080c90f3a0dec4b989f91aca16644f889ed15f20c04a67899d13fa18ac3488343029227ec39382370f71035e01480210192026e3ea89ea812302440c5819700420de41be837b08be035c04d837d06f6117c4f280290cc20084064869511c610540f3888e81af00a401080c913d61f443ea87c501ad079e01083790052032434d8f4f123e1e741b989eb0fa21f543e287db13f627e44fe89cd0daa133419c9415285d065e048802106f20df41bd8fd11f5e3f0a0c5c0910936140c4f540d78fb60084064879d01ad06160148021030a0322048c0290042032404881858f8a27aa048c4cb00520084064879d01221f443ea87db01af27f44fd89f9139a1b540cb409b9f763f22014c02913c6026c4f589f5004203243ce83d9079e1f643e087cd139a27f44fd833901ae42a44b9824d030a27c432a86310b221ee448b81e72a3d06162d3854881af008406487cd13f61f044fe87270fb2273419c89f507b20f1c1bc83cf0c3e27b42fb81851fce062c06b8973049a0cf44ce865b0c6a3fb20c5c9fd13ea00841ec8379079e27c432a86311fd906164fa85870b1215244f8409b84ae27e201ac25f0fb900ce955814d013500a601486f70dda00ca014c02903d2062c01080c907b20de41be837b232608cc3c2845f13ca00d493d81851f9611347f1403580520dfc1be8233219a270401080c903d227d40c591930eae27ec3ce83d7078e00d43e182b50f8227344b98aab049a26c4370847e846707a40c5919313fa08cc2a48587046a169c01a423580520084064875713f61c940f489f509361e741ec837924f600cc4f681851a96035c36e89730e9624244818865224e14c48a28183039226744c682551f2908ce01489fd03d227d401080c907b20de41e789f10caa18c46a6823324f606147f6423393ea18c401080c9005207a40c591930eae27ec3ce83d9078e0de401a82b512e616447f481e71fda18942a28f0703921a247cb88dd04aa449c8a2899c83cf00841bc85ed0bf63f4c2f981fd131900d60f480290316464c0f3803483d327d401083d906f20f3c3848707283a27c44fe863118f500d64fc89f509360084064879d0e4a1d5c4fd86d50e96242447b8ea512e600d4388933505b226c4068892e83cf00a40f384b513d5079e4fa89f906f20dfc2f690b90b0e0084064879d13f617ec4c6850b06ad062e0108379179900ce014802106f200cc0f3818b18e606120f3c0330052172c3848185804203241bc89ed13ea17dc4fd86f30eae2f348c940338052008406483d924f60de41be837b1f9627e44f689f50b2a3f9c019818508be3eec7f14029804203243ce837906fa00a4224852d0dda27e44f689f51362165459f41b3859e21b20d7d00b1ce640f46559020834b00fc86a419785a61c44487950683170dfc1bd84e5220a0d1a0a4c37f06f22bda085cd031ad6228c677402184220082051c13306b902461eb83cf097213ca019c5d509b6172a017c2450c8900a61bc837d26b100864f5810b004200a44fc802f00660b4c16c82cd139a24bc4d880d120c2278c078846913c900ce4fc89f513fa1e942d08035006627343e989fb0daa1c9c38888f511661d342fd898d0622114a019c9f913ea27f43d285a1006a0d6c3ee823511ea23f442490df06721e941b1824b131a0c7c4d886db051500be08589f5004200a44fc8035005e1e743dd87c913f6273436a82d30e2223d447e884921be024401982dd05d226c4051892e812308ec12d8645133900d61bf837b0b0e163c88289f08067042c4fa8021005227e401787c9139a0f641bf83cf06f600d40199105119227c40d9858f0cb2267412286331f7d00ce010802913f2042c4fa802f0f92273416987bb13f61b543ce837f06fa161c38888fd21be00cc04885450a82079c86681b31382267412283208123042c4fa8021005227e401787bb13f61f244e686d505a61e742c3871111ea2124019814911f623841bd8091131a092c7d1868d1a7a2e8ca3141498bda17ec4c680918a160a2c4d8403393f21b5416985870e2223ec470803313e900d601489f9021627d4010802f0f92273416987bb13f61b543ce803513c602442c3871111f623840a4803393da17dc0194149805227e408589f5004200bc3dd89fb0daa1f244e682d30f3a161c38888fd21be23d4459837f06fa1bdc86689c10e560c843a68b4d0bda26342858452812327ec36a89f507b20f1c1bf837906f644144f8858f0e2223cc47d88bf117602444f686f72172156c0cb862481230dec1bf910513e217dca959059133a05fc0f44035925e11bc4fc403393ea0dfc1bd85870b96417c26d899d0c560914344402f8b421ec44e6826d05c64372014c02913fa1f0404882a713f500a601082eb005227ec3e690828053042c01080d713ea27c4318874301221e8439382b50fb227b44e685f70dba0ce43dc93291225008608589f506f625cc01489f9004227ec048879d0fb21f044e689fd059e093439383390066152401789f10c6216440d793950f724034a318915122e224441888e110e6075c84a8688806700a44fc802113f602443ec89cd0f8227f419c872712e6042c4fa824d059e1e744e48867224e45143be899d0c620cf44f840218052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf86010929487bb008495243d9804252ba1ebc0210e610f3e01093de878f00849714389804242221bfc02120c90df601083e0806f008401b437b8f0e140a1bcc20b1726189a1b9c4932e265ad21abc773068d0d2624995ca868f0fc48a786092e7d0d161059498867b10cc1c1433b87e2594a199c67720d90cb62208547290d07beb5f81ef17d90c869e4880a8223490c088431fa64a47fa18bc69b24f50c0601086cd07c6103c03e8395072614fc25884ab2ec90bfe2b091fc84a700842f083ed21221a3c207807b176e094c1ee856f29ba49eca12975a85f3080c54042f18e125b52174c203019d0b7643f860511090b5e10382c685934b8427e40298a3e0b1c2b081f100510ad602d880910fa51147db956e854f2f040d894cb21aa0b5458f42a1a616057213fc04907da081c34e925303c2498c8ee426f890e4ef2131c1f117ae3d0a0d3d1ef088604e490d9221034d098601083e524ce5ce403e8229081e147c848933d0e62435c99282bd05560adc24a80c884af4deca27425380421784207807d07d25dd493f424ba7761882123c66d2a710916b768241298d068e0d181a102f21bec3684243804202dc4634241836a16ac86b414f829e1004094907481a7451c0699486847b178c94f8ae482d327640b58169147908de37b91c483af04e49dc848d03ad08d61d882b30ae20222108d43702f907a63a3867b03d210ac1088603077e0f04119c4170433469c251421191a2234c84c88972b76128a0f4c67b290e146c847911c83af02dc0239281023a48dc0b280ed060a03520c5c18b1c563b8c1f88413111e21f40eb8e792a9e3b9ca9e8d0683af008477183f10826223c4448891230a062c71583770736011c03d8c27184a01e423e8127060e215499084a51dce175c76f842b081a0f9c1c9948707c2124424781b3a4060ee20c5cee326a24ce409f81431dce4ebc73c4185830a4d447714185827e050cb7a4183827e0534b5a8ee682c717841f4868f25690526091970e81cb4ddc9e6408d811a122c0728757098a0fac05840e5811a122c3af8a750986131421583e907c60fac0a480e518d63fba072c08d1e86039453885fb0bee19fc70183891fa905263af8a7501ca29c435b87af0f5629744958a72811b02343af8a74811b05240728a71011a122c3a184c507d20fac12f825514ba1ebc3a18a3d14920cac2fd82f91c3a049476d414981ca02342458757098a0fa41f18a75047629c41b68a5d0fc21cec52c832b066607f41298b8f148a06cc53640e5811a098c07286c70d7e1b143648215091605243ab84c507d20fac539875714ea1b543ce848b09361c943a78909030a212c3a087df05fa0bfc5298a490b6e52fa0a4c0e514e60234245849b0e4a1d7c53a84c50daa0fa435386ab0c56193c2c38a770f3e1d3ca178909054223dc38840e58ebe02340a4808d0916039426283eb147a02b405081691481052652e82e70fae0982072c263011b1b1c35f86c50d920854245849b149a058c0a481d714ea130c26283c507d20f8c0c58a6d0dba0234072823b0e4a1b143ce87bf0fae1a643a78a7714c22974486942f21be18e43228a6f059e16c4522408d8dba293435b808d148a13c42e2912314ba1a943ce87bf066a18aca178a76811b1b7452687250d6e02340c1879d0f7e1f5c3a78a5d14c22434167846c8307293435386ab0c5616b4537865f11de1cec460818314b102365268241047a297452482e70fae023438e86a70b5a197a0ebc14902c61d5c07281d70b86298a0ebc8e701b1062e36286b70b9103960728a6282931d7c5398163149a1b14245849b14ea130c26283e907c6062c3ce87ad0f3e297453b81490b0e1a8c85c864914da162c53741498e761b140a490b90b72298a0a4ca4d14b229d4536814904de1a9c315864914de06c447688c103072174864414994da29cc53a8a4d148a0234524832d0bfa05240c18eea83171b5439286c50e9e242448188f7224e062c53b93f7094218ac53785b1148a5494a938587217229b20c5c90310b6062a0c2c73b14b2243486f890911ee1b543e3878314ba0b4c1908711047611ca0b1ca4d091606143af84c507d229c4539875f14ea1eac36a849b0e4a058c3a5890310b6449c9bc8a7703171cec0c5416389161b143a187ab0bf617dc26184c5149229b41f190b9171e161c0bf819b02c6294a0c2ca71149a1b14245849b030a29dc0f48a590e6a29d426184c5228a0fa41f18913122a22cc41882110bf617dc5248a6d21722e3c2c385bf02fe066c5228a53035a090c16481d6842329dc5388a750f421d420c2ca71149a28f4245849b0e4a1cbc39d8a750986131452c83e907c60fac19d821114ba09143d782190ea2240c486832b10b6437c8948185148a04941338dd884331ebc39286c50bf617dc5248a6d21722e3c0cd85bf14a629143708a8684231adc17387c30e3d07a617886c70d7e1b14364821509161ddc3af874083cf1ec452b4197887613020c5d0c914b1061619a82cf1391052616b86d502fe138c416883510b623f4864871114b21eb417e8a5c81af00848ea91b30f2d032ea0c90d7159103260b0815c81374a847dc81d1039e3bda048c66d1fcd00a6ab78f1322e1008610880290042032404d802906fe0dec06b91090122161c25b80cb0c1a0522065c0d700520704048858706fe) (ReplayFast.packedGroup 6 0x3ba4022964b070a10ac9a8814323823b52129c9e904a50b6e16d964b0bda444471545c58816121c8b583eb00f60f3c2f4813923924f0a2b1c67f112244c48e4915485b70b6c81d8d288a1f178493c42dba076011c09c82532d6e029c677425382362e4405785e10d1e094c207941c83ab060c0ea850e854f110c2b140cf83e2033a0eac2a705b6075419d85b7a7725cbc90d433ba73a347a0eac2db054e3b7c9dc921b03e2075216dc2a705b60cec9ce85b68b7f16fca2f45b79a9a517c447880918363334682433b9e0e517c44788091836333474442db854e17b416d939d1a590b6e1f88e391e0e104c447887d1a3254f4795858b081a04e42db42a7867658cca5b888f1012171402e92c118364cfc09f82db002f315c2ec83f10cce52dc44b88db2d6658cc01f8017054d17162f685bb2c6638aa19dd64b0675158e2ec866707e2105c448913101ce11e48aa450f8306143c2e285c70b923bac2b18d2a8b930fc47978fed1afa00f408292450286333476c45c78a1e40ec02e92c11ae6121c9a8813f02864eb46814563807a4b249bd85628b8b060c28781832d12170e04a80ae8b7f4e1c60d450f89f2143c9ce8d2a8b6f0fac03d921b23de110c1dc85370b6d16ee08180de8a1f13e41f5807b1c6e3cbc0818ef901be19cc782841b111e345c43e953d1e52162c20681392436110c28785b788e617aa27ec4fd01bd16b62d691ee8b63150ca7945ada5460ee22c5c3eb00f61556243840d06f913e610793b889b7012c634424b89b6453201cc773041e31a409e80392e2100ce02e85ef1b3200cc24995cb149500ce02e83771b9e00cc6e441838496060c29741e99146292c09f81e889e301749a892c1114604fc82193af1db108fe21f84972405062e02e92c1205e518c44788091836155499f418389e208fc27c818b030634ac68f858b012a16ae4a880ae8b1701742f78cf283074e0c9c4939d1cf204b405b81828ad339f49d78f0283d353c4757418b89f208fc1f88377031615a468f81e904b2341c2c585ab19ca254466f45ab820634722c5c1f519c652dc44891312d76146ca4385d907e20ddc12c8cf32a9e162a2d0c5eb06f9162e1bb8d2710c6140c2268a0683d3341c0f4858a8b2308a4178458b9a3a16260538ce283d3338c1f89413112207d40f48d2d07e219fc025918506ee2ea45d68d2f026e1a542c484cb2a9e1e1c679812708fa12e4a7d8a93094e176c2ee842d086a221c3bd45899a4e140c2268b7510c642aa2b4c4f91a56062e9ce818a8ab7102ca0f916a8aab467c7664431a4060c2ea4393d3123108fe1859463112221cc11f809500ba4b044518a4b027e40ec16d909502164ebc6b9423f861608fc1f896530861152667784fd820635f2218d463112644cc447887d112221cc11d84310c56341c271c05b007e4214ab7806f0ee20e1a218d463112221cc27e8103067740ec68c430b8616138a153c05d296e199c44793e110120a9c99f423f8a92518c448888f112621f4899833b047e017496088a3149604fc81d82db9a264ebc678423f90e6037c1f883771c5a338471b8c11181e016c01f9085295255bc037838701fe10ac21881c5047e0b6c25c8e2089fb0ddc71c8ce11c6e4dfc01f90852952388407f84fc8a931524185d463112221cc81d830a8a93344477a96711e450c2e84a8d6a85af0c2c13a424b9b56092c16b852f99924e746d442d787e20b5c77483b9082622448c2833b014e142ca46842b29f64e74297450ba73a352216bc20707e21a7416b850b0096150c8a394e30a5b1884266c12308561332285c0a71a3e4e7429642d78d3a0fc41c09463076a029c16b96530a150b5e449913300b600fc94d82d68a6b396c9c496cf1d5914c6451852fad9e3402296ce2f11465b3c73e450b99c2228cb678cf085af2244447887310fa0e1c8fb83a0849736ac1258e071b66334c34e803d25fe479470287f1226621f4449956f0836158416b8e0b0bc2102c28f92ad1b190b5e0818b6b1b19092e08d807b040e0fb4125926705ae3ba46528d69007a4bfc81d902d267a3f6216bc3ed040e5ce493386f10a36046c05386930bc201ec16b85350a62142c7808d45269a3f5a285c4e3008a151cad0852f28c5092e1258ee9206a35a401e81030a5a47942858e6a8497081c08d869d0a92029c2aa855b1a8a2f0c125455b87e2046c2ad803d274215a408291e5083649143f8814316d6254476745699fba158e8f2850b8a16106a2adc69d040e3c0461a824a8aab1a741038e57182a092e0258543249a092ca714549814e151c81d935102865b3c67e4547a07633a22a0d1af0d1114c620583d7099d14be448888f10e64ab41c3840b008a3c82296ce6b111e202460d96cf1d95142e5b587f0873b11ec22684d1073a1ddc2b0975a89fb10ac16d44f99dca4e7469244f19dd24e7469444e58ade2f82260ce6f00ba4d4496084c12061138e81d8d1089b74deca3d44cf88165074846837c899b1d0c9ba44c5a8c64dec84344c1827e050c9d78ece897301e49b544b78d0a57b225ac7730c3d12c634982050eba4baa256c3f1227912ae33d95b889430db41b482a121a500860108ad088ff0084305447380425da2237c0212c1511b601084ac81ef008407b41bb804206ea07dc02101f5114e01090908893008496a440180422eda00ec0210039)) (q (ReplayFast.packedGroup 6 0x17b45c88d1f07e2104c447887d2806224c8998891230a02bc5c89051085653ec745954f089a3d2a069c03301a6042c1f3805d258209fc5e993ab205a35a414286610cf640dc3c382b514850a161f88415111e20240968c1b1d9509fe0f4867f1e7107a602e92c107e2105444788091ede306c99f919f1d2106be09b81ee82173d2481d8d2481cf00fca6640d38a5e00cc06980a70a8e395a069cf490bda037c67496711ca100ce069803301ce025408581af26a2228c09f93af1da9042e069803301ce4afc451860481a700cc085854b0b8607fc06982848217498c01980e700ba025496081e9021635ca0f4d03b03d1039e073903307da0174960902d089216fc765418b892217a41be40e7a4c6062a019c3f10066039c13f832d1ce6178495f855124ee1334184427f81ce00cc13f8e731cb64afca318123112204b48c293411c4d09fe315817f24c639746778259a8c6224c899888f10fa2244439805b09c600fca54956f070e01bc21c968481cf14bc0538c6501be3d3a019c0331cda498c73540338a5e00cc8888fda8067498c19d8d68802f060c183827f002e36140198dc6802f005c721807700ba3dc42f78259296e224444780e7101211e499f813f275a3a5212cc05d0a6a3b5c9a892c1027e45dc81f4017865a096403b805d06ee17bc25c94b71122223c073880908f24cfc09f801709834eb47454017a96e223c404933f027e01dc44880e708f201742f78017275a33ca25cc25906ee01742f7805d097235347589383258204fc9d78fe4897301749a892c1027e40ec68293af1ae90dde12c84c10cce01dc4838891111e039c404847918364cfc09f93ad1d2109667208e47015e38ec1f894b7112221cc1bb82592076337c09681ef83c207ba13fc183060e02a413f83e709720cb426490471ce6228c62b8ed51f7a13c60968bd2899315449a944b984fe0cb4bb19032865b4eac057427f865a12e413f81af026e4afa13fc27f09e20fc41bb9463111e202443e8e4500ee01744518a4b258241dc2648ed3027e18dc98e93ac89730cb425c827f1cd632ac81644b9a05e32ac736432d865a12e427e810b0a6233b229ace75114604b476b44fd84fe042e6779351027e4ebc08544f189e239da25cc32d1ad209fc7b9432d8996016c196903b03d209fc29a41e983d23972196c32d067740ec7ec432d84fe40ec7ed427f84fe02ba183c18306760c1c2e4818306760c1c02d9463111e21f42e992a91c250c1e2e383070a5e17b41968d2d0b76347a196c5ed06ee518c448832d0cce17642dd8f4b2816000c8428b6d29950cb6a3188932266223c43e889110e617b40bf8f5104a7094c06f43078a5e171c2f984b91a520c1c27e8f4e860f4afc2a2946311224614196812d060d12e61f8837728c622442fd85f90bfa12e428d8aa91e9912e695f84b90c0b04b474a45fda0763f822fdc5bb1e9d17e61f89463112246141bb820d257e151409184b90bf220dc3a194990612198434d85d70a0a4e141da89e68bf340ec0968eaa8be717cc2fd85f91af117ee27e8fec8bf30fc41bb92bf0a8a518c448812d097234122f9d16320763f922eac891111e17cc44945c79a4a171c297c3e72dc10cee2ea852f03060cec6e783f106ee0964a628d988be721cc43e913309c517560c1833b1b8d17262e98cda8a5f14bc0c1833b1b8e103403e811b28c622448c285c90ba7040c05845c9980e386c93b842b087e111ca7d92b11b4e124c94f452f83060cec297818306763322297d03b1b810cee19d96e107ce172429785d3020634b22e9c3f10bda037c1bb8d4d04b2553c67b452f8b925b841f3833b0a5e040c6b645c9adc20cec2e483e7014e17b406f9463112644cc44891850b97553c828842b29f63a2a2e4c3e70b8f40ec7a4452f8bda037c7a4433b86765b841f683e71e9d12e68c292bf024612e423e85d7094e1d0c184433b867640eca318d69112210cc8c294fb2a9e340219dd03b28c613f444883ed0a8a46141968c21060d0cb695f81230782175c1848743094e3492183c3f106ee33cc25c8d2483ab103c1f485e10d1e114ca0e81d484a708ec27141d5a6c212d20c1c52f0073060c0ea8253007202542e3933928be4e7444788091836075c67f403987e2104c44788890b924e7401c8253067645441968ceb060e075c66f432d881e0fc4209888f11124e7408d8d27060e33345d2832c8b93094c01c8ee90b920fc4209888f10fa174c08d8ce1174e172a2e9c11b2a7a38cc61c85cb881e0cb22e4c3f11e06104c447887d2a7a342a0d3c07b034d0cb6196804b07d601ec09c8443243642ac23985372406478494b43cf827e15a216dc0a71c75094e1f5807b079e094c01c82db06760fc42e442db93d20fac03d83cf07e2046c16d85c98826224489885638bae04e49dc844324362d640f892c285b70fac03d83cf0bd2175c205848707e23bbc61685630825094e03d84010072046c16d82531fce32c41dc8c3a84a7046c2e4825300b6092c4f485ca84a701ec2008d4b178e094a2e5c07b08023e5462f82528b93171427f807b08023fbc65f825285b701ec2008ee91e0a30f4129c32d25ee10ec025848702724ee405c96212cf500e616d82530b8e592c04a81d728c64d44448814310e600e471445c780ba4b0404a93510286075c742425385b601ec200964904a6) (q (ReplayFast.packedGroup 6 0xd5c1f8804321163baa1cec3f1022e07cc89f41f7a80200e49864117807213246df84c903ee045c43c8d3e822f13241ce8117099201041f8841311221ffc9d188791a6d045e264839d099a132408b88791a75045e08b85470082150c16d81f10b623d0c29a812301c9151e43c8d3c8a6b30fcb2e95c318824e3a266cf3309930cf45d9833d10f2341a1e2c0391b8107de19e81f7078a3cca256c04107e24d1a1e2c39d1e7a01041f883c5227a07c40fc82c71a790f169cf81f103f213221cec8791a1107de19e83f117560cf42a38edf176607da16dc041095907de77481f70a6a0b6c1ce8d1685b7133468341f7881e0fc416d81f70bc21a3c1f282c7174207c43a1939f1a22344c2248413078a33c20fbc3f1073a34440fb8d16873b5c14724917085b70fc48b182db1a22104c000888f211621f4444839d1a2d151e01c918e8a6b046c0ea4531990a550a27ec44b1b6d13361f8803b211513261638f3e898b4aa470844c1807236a225cc7ff274511462f09194878b469caff439f812a00e405641f783ee19fcab3433d8736060a180c03919910a2e207830105160ee2196d239210d0c1e24a811e854f11eca6c841885171b348de854b2e6a0e62133c0df1e6507a65668e52830b19dc3368fc080f34a84750403983d2011c17481e900f255d409f8ccd00720fc40c28413111e202443e933f1c96553c698953d1f21061615381e900720fac13396e101020e6c0c186772c7a342203cc1e902720fac040839b00f20a2c18380a717a6060c9be8184860f00e40f480790516099c183839b03f63cca183c39b0102060c9be8edc85b70fc4656428b80f20a2c0f4813907d602041f8839b054e029c5e981831d2e3914991880d22660c1a153c28b00723cfa133c05b051607a49dc813907d602041cd8381172200fc5e982670306161caf283b70ab22b0c2b0956f10fe221443987fb23e101e616d811b007207a49dc813907d6011c03d832d067a47bc221921b073e029c5d88cf500f20a9c69f840f08e60f140cdc19b240e48a21e2c39b010255340c1439f83d2486c28d8443277207c409c83eb01020e6c0578bd304d6060c33b865d1122223c89885630c0e5aec3a18d2d18c64ab4671433d873607a409c83eb010233dc69880a717a6339c2988182865b0a2c0f493b902720fac040839b07022e445e9826b0306161c33b8521076e15645ad42db851634aa02fc4ff0b8900e60f4813901024ee40f8805f007219fc9f18897108a224c89994ef073608ec0c1858703a207ac038825102da0ee453d403980720a2c0f4839b05b607ec7a742db873600e414581e90102060c2c391511e9d017e0f483eb2dc20b6c1cd808103060fc433f8415111e21f444b87e9108a2244413803903d24ee40f88d1f2436146c02f8d0685b707a41f596e1073600e414581e90102060c6a5817fa3de161c1cd83b8807307a41f596e103d200e41459111030900e60bf839b01020fc48a08038851713e40f44185830a38aa0f4c28b065a07a417c82da860f3bac9688d2a85170c1c1f396e105150c1e1968f49065a0cf4145852f1e66505c44991331122461468f82cd83a24144038842b01fe53ecb068e8a85170cf4196830718ca0f141f383f1073647fc28d828b0826133476e428b851607c4540428ba82e223c43e88970fd22114448882700be426c683405f8d0a0fc40e5859f000e168c128824f0e02159413b86db059a0a2c19a884710a2017c228839e878b0f142648eee878b0e6c1db81eb0ab21a141e28f051a1607443568ac71582158435587d527d50f161cd81cb098a12e20f4c4c1078a13f433b81e88a63050cb5644fd898231947b943c589820f12271c8a31d5d130619684e30b8614bc02e8a4b027e228c2608bd3025a3a2a260c3c90981138e02e832d060e0e6c2e184e32582292c451813f0ad20f9c8ff8203026e568a271c5c300ba0cb49608a4b11464e7409f82f91a8e4ebc67b44cd912644cc9688d1c899334c49be8f9489730edc6a58559285110e699e91fe878b0c1c7b84377ac92566219ec0810736005a196c08107e20e6c00b832d067a30a4692433d865a02041cd801718ca35ac1f895e328c50cb6040839b002e31941f88413112221cc19680810736005c1f884132bc634aa19dc0df19c50cb6290833c860f02041cd8587002d0ad667280df1a61062e205818a850b12441be427fac1a388a12cc40d2ee1094e34c906a81a7082cac7403386b24d8a00bc183002e00cc069810b812a02a2069c183002e00cc6e583f10826060c00b80331b0a060c00b80330216034c129888f10fa0a1412c85612ade332212cc22903c21a5c2a58c370b99094e449913304a6330c6c3944904fe03fcb068d8284a7224c899888f10fa22440bf8cc90bda21cc31582531b81034e0c180170066046c0698bcf1986364c81d85e10d1e361c5c98ba081a7224c445888f10fa042c0c18017006618ac0bf82850d2e0784ace8cd92ade09642b08de522ce152c1e585cd28421c3406942858306005c01980b08217060c00b80331b8d034e08297608067034c019828500ba17bc0858d291d2a4e0c960813f275e3dda085c10b0d2e0a14b7083cb078a2c92142c10b050a029c9d58e42850b029c0bf862b047638ec67185d528c5042e297810a84ff0fc42098891230a5022085c0d30066) (ReplayFast.packedGroup 6 0x178434995eb04c2081416395df002e0bd41a687fd1002202443e887500ba1814114840f0a3e0bc49b1857503ca57f43c8835683cb005c16e922f0b6101762f785e10d2657ac1308205058e0ff402e933f20ee04fc109966b0942102c24981e48943017400b860b245e17ca1abc4a103ba09d21a6c34d1dfe501c78a434d80824e8c7b142f58bde178434995eb04c20814aef801706ae1814114840f0a3e0bc49b18575069a17bc2f086932bd608141ab8261058e005c16e82f50b633bfc6a1934d1fa10d363c881dd29260a8217ac777040a005c02193a30ffa2004444913310ea16c48f381c105ea09d428d834d0c2356a431045b19d8233ec2d88d5e85bb005c7e78f151aba0b742f780172022357473383f900b649d428f460ba5b64042302d6f11b150cb602d832c8bfb083ca7b45fb8a3613022f9d2db1fa113564448438899f0f5c9d844c98316133a21cc40f027e028426484d481930f940644261802e3d8c1308c65021503268ff8693081e08a42f0941d07ca147c03e933d0b7e07dc86b82bd05560322130c4392bbe005c1cd85ef040a098471f45ef8be6005c79b44398bda10e400b85ee8bf3082c14c90e48be717b42ea84388bdf4c4c7a345d5810246022e9c49906f9172603f80b7006d171e3dd90968b8b07dc8ea45bf80fe4c9c1be45bb908a3ad22d8c3f92ea1108e2118d228b47147c122c1b9048910e621c80171ed1164eb188da4887331941cf4423a5423eac0e78ef287e34a8466542b5856a374a1cfc0171b890dde22980211535098628f870904c10ad63578dac83ef0adc86b9078830b11cca2940178b26005a014c1851f79005e0fb8017073e0ad40148d2d11020dda00bc2b5005210e400b43778ace34a200bc3f10826108c014839f03ee005c08d82b507e20e6c447880920ee4cfc109813f1a4a159c1bb967919e5108e014839f056a4b4c695439f873e07da1bbd2c7092e57241e48423286a0dda0fbc02903ee10e415a456380fe158a1bbd22923fd07de6718d25005207dc03e8377056a005c1f89679175e158c67943a38d9a577c2a89201074608040f0869d2eaa49321bbc1f706ee34aa2b1c0b72bbe01440fe82990ac6177c29f93f286ef00a410082b507ca49dc2a895df0b46078434e83772499168e15a839b23fd0ad615a859390f2005a2b2cbc529ed0ad668f8017056a0d5e04a96f0856b005c1f883572dfe010c15a859286af005c1ab85651e92168c1f893a7002d168e68f8565a076159469242b5a1160ad22c9c0df19dd16360fe8c508ad357247454565a2f2005a256c1fd095a05e4a63430182565b1c65483008ac7125c9d895c886f349dc223843f25620f942a88378895b31dc092855b1d5d00e6222930e802f005c25680391b8200e481d8cc88ab75a6cae484972c8d143e09f81432c99142e22191e126de4fc2145c07d07c6014414544c58f3a141a1e2c44308e65dba0b2c40b090e09bc27f876b0e161fd2076d23702ca03b4b0640178072371c00b805d0072228c52592c1027e372463e8d9886035afcae4849725d1005e01c8d850736005c01c830127ae373c1cd801707e2104c447887d294e15842c383b92bc6016c01c81f70a3e0f1428184c50cee2d4c34c850e878b00a40268561056208a4207839b002e161c08d82530a160f14284850f23fa156c2a4c3cb0bce4ec41c9450f84e22b042c68593169e2fdc5aa450b8f1a247216dc20b05b513061f486910a1d12b60148439873607ea1d1c43b24ed0dde9c993b2850b1794142434788a6122c244831e83d30f9421c417f824e365a014c02902fe1302014c02903d2550496841f7807202c20f4c30102ff21e4683887907e201049e88d2503d205fc01441e9805212b4285866103d20d1c1bb81f71a890d1e33683f11ea2512cacc41e98052142c340866d095a0fc40c1804107363d0c1a383a306ae07a21d1cf4307463e3c448928917ad0d1e7da8f970ece0d1a285c029120e224443995991a3d12b60148bbf1a550e8e7c78f431f2e0fa4a2787672e123e4216dc691292107de2f095ea83d30b6c1f8804100724f44986418380821a14bae411786b208b2014c39b030600a481d802900860fc4a008117105e34941ab8d2a805321e46838117008207dc0148f4d05b607c40fc83a303d23dc21d1c3f127a2577c1cd8ca51cd640cc0818261206900a60fb8041005207a446a8d2483d351bc9d141e587461962014c1f7022e142c0f284ad17aa07a47b9802902063dd2256cbd51c8107962568d2b0d3a150c1f295df175e5c1c21f954283bb10340ee81e50541142e0fb804107e2104c44887ff27463d220fbc1f72d32142a2a3ccb7221d07de08d8041022e0b6c0fb88d50a8e4b6460b8cf28a8f07c401c950d0d3a517c44887ff0106048c62295a483ef0b6c0fc81f1023607dc2a382c710f234aa2a3c54710f2352a0fbc11705b607e40fb92a310f215222a3c1d51c7507de0fb869d1c76040c29acbc52bd507de7f681031cb907a60fc939e822f0e6c0c181f7022e0fc402181e90a6a0d5ca008ef48a6b07a408b81f71df2037c71692572d8907a60f4811706ae45e401c83f1261a44fa0f4c1170fce07dc1c0803903d2432cb6244c98eee4d8a1ced4011c150cf6a008d8c83ef0cf42648117073a0fc402181f6899b5c9c79344c9ad3a045a1cec117073a)))) (q (q (ReplayFast.packedGroup 6 0x12fc26f91ca89fb100401680230056101c2f0941d07d2187c3b6875b222e13ae24386d108ae472c214843b0775135620385e10d2650749058573044e5d6c10d83af0f1a41548e884572206173427287168873101c2f08693283a2aec1f4807d0a3e08a4982831308a615e48cb936309120f7493f83590a9a058407c966c8193032468380c908723b9225cc8910ffe51e221cc0c91b5210e4064805d1dc110e605880a906af4e941149197027e1352064c43901923492189c693080e13f217ad3052de1032608582f506260fcc21c804101924c3489e40c986260d5c22884390192390434984070bc201f4114919726c604fc3bb8f49253e11e4250c3f3221a104a228d59f2b2d0d5e17a88d506260bd421c80c909d611441ab84a122323d22250c3f3008212847d8435788a201f41f984070bc212e494f847906ad13ae06482f508720c4c275930d2d4913ae1f984cb0082101c34996f10452465c9b183592b4244fc28d81f10c210c4e17a88d506251146735909d1cad0c4e06482f5087202c4228860b0626390434984070bc201f411495e1232e4d8c0ab84eb253e3f7c6ef96ab29110c4e20385e10d2639a47eb807d04520f948cb936306b20c4a305d5970a4a21d4962889329123dbc72082292bc2465c0ab8ed088a31a4c203845109720f9484e8e6b205a13f61148453232e13ac9b144b99cae4c147ec4451880e1a4c1c096f104524c148cb9363205a13bcb36444985d6197221cc0a905ea032422884fd087211241f981831a3910e623d860b008210e41f984a11a7510e623d83f3087212e4457460b87e6019420385732eb60ebc3bb844b0a634f9c209445185ea0104064845109fa14c430584071a5215ccbad87871a3a4aec3ff889108361a1c697460b9a7235c40f991192b9e351a298c07d080e17843498229260a4d8c8cb8d7109d64e8c095929f10061ffc6a49099112214c227ec0c905ea13f405845f389de0eba27ec229232e04fc27e4531a58a081431644fd80824e8c26ac12b08d7200c8c391b488a30bd40648451016201f420385e10d2608a49b1919706b211ac1149197080e1a4c9b1807d00821784af084eb253e4e8c40087ff10ea2244acc94891a9d11ae02093a3100221d492c8d4707ca0c4e18980d6825304a423e881488a30324058807d080e1784349822926c6465c1ac8451080e08a43499363232e0d6428f857b039e161c08d83bb2cd651d456090a12b5a09b417587690fc90bd66e384fd08f60fcc23580c905ea0194203944f111e22246e5857309aa5d6a21cc693045210e48cb44fd81920bd423580b100fa101c2f0869304524c1432d91971c1e13ac277929f2cd9135627e83ae89a3112c268446b85ea032466480b1007a01f420385e10d2608a426a91970cb611ac2c383bb28ea112c27796651bc111ae1ac845187ca4a7c275831323a9112623d83f306af1a4c1149197087222c425442f5815603243498cc905ea0d5c6c2803d2aed0e2601e92f31b090d5e2f08d8707ee01541ab8de10712378c90a821317690e2602a953921261a043f88de9101257bc228435780aa0fdc2f082571bc648541098b4501310bd666480c90d260bd41ab909d080e1784a0e811b1b22383c02a945f111e2024a2282130cb2196c2bc878d2762063c992954286af36140e7803d07ee4e645bb42f588f60fcc064909d07ca332401e84070bc21a4ca0e811b289e224444791851012222417a8d9100aa51b4a2e80991b46084c2df865b0c3e1ddc3a184d108d65b4a17ad44f112644cc01e81cf16ee36120f4c3f710122224b57942a8193032402e8f5681930b74aac864f05ba032417a81e907120104207807d00ba17cc1ab92bb100642640f981c90d1e01042f0913d251e0ef4007906f0a363d142988ba086af1a3c2f08f8b1f3e0f94326844906ad17ce08d805d0bc23f246448fa120060f9495d933d0892200c3ff8eb921322244aff87430c1507a617a82dd0c9e032403e85f30b0e046c02e8c5d1f1607a47cf460bacde187a17ac2dd0c9e032402e83f305e912860f9913c871301740208d3325761ffc44883892ee6355c347944f0c150e2695d87ff1122200443a804124b20e24a448d5a8193010431a80c92ab2178420786930452196c178851f00fa046c02e84a10aea04ac3268fc70f220774150865d840a524a326d29f174211e4b1644a182361972064c6350c9a08a402e858701923d1494384a100a63d640ab90668193046c064465d80ba03247e4464d8d26010402e86351aaa57846ad93a302561ffc4489489165a182e6aa8d410c16193231ccb2d0c72049c6ce44d588f60fcc114869304ae014ca27906709aa223a1c4c69125761ffc44880410bc235041f2944f1aaa0e24228864d04262e7a327c05d2de2370a326c5e119f235046ab8ba1025211f4b1642c7a8fe0b1a12bc257212508465b082108c73240459642f585ea51aa31bc81f103a205c40494108c6b0104319c3f327a118c637587dc8a2f00b428b462d8a365542312c4c1201d185663280ac8c170f9422446058a4a562c55345f3ad424aea2f7c685154116c615283ae894314949628f5702523a321fec47b236210621cfc05d1ea90d5e0948e9c85eb07cc79a42dd80ba370a130c891230a5b4a0f2c0f70585017663285ef00ba1a4c2f095eb2b3a098202ec39f0bde) (ReplayFast.packedGroup 6 0x3f216ecbe5172e2e0c3d38b32858f2a343d28a90856b01340128031016a5c5c0cf829505864744908426387760ea20dbc35516822cec0db87ab168509860ef92dd06fd092ead692dd2395069e29481a68313577c0c441d5829a38fa0c4c07b07da4af420384010bc21a4c1039739283a2f5c8ec85791f89006e632801a83070984a27416380aa4b02094c2070251053e1dd91ca8253011c096953680570d6484b401b8056006c771402b80360e7c00d802b1b89032602983ae805b1e74280402b805a02ac17a802a805b00ac98280b0805700acb3e80ab003600ac0168c4b013357dc04c409babbe10e2039c00f229900ae01580b0805b006c0168f46805700ac00d8dc48057006c691801b005a3d9c0e78041080e1784349941d2bbe01cc0f8809b01923d1c1f2926709624cf49a293250056008c22b91cb072210a2064c5e10d265074aef8f4707ca499c2df8e8f1ec638fc7b28055029d026e34984070452465c9b1813f01920c4c04d83e502523f3a064c3592b525ce41f28f4680e7006c0168f6700e6010404288012266073c5bb8e3e80e7006c0648693080e08a49b1919706b204fc0e7812900e63f3c1f2831281931a4c203822926c6465c1ac809b00e7073c0208085100244cc849800f20de146c039409b8452465c189815707ca3a9a039c693040a1842016c01b1b8a01cc00d802d2cfa026c95b8f368137006c016967d1f564aec40088752266201441581f30846011490c916500e210ac00780ff0c1500b600d8dc5005a01ce00d8d22805b006c1c0802d2b2e21ec8c6834c805b5564809401b80ba1784064801b005a36bc039868f02c64a8c77e407380ba006c0168daf1a1a30c406483e902363ba40398efd2cfa3bc4a6483471c6101ce02e801b005a34347748daf007603242f08381076e59f477881eb2542532434289711c6210042078f0d08320fccadc8ac1112212dc091846d10e607c4b88402d803636a408d80c900e6006c683801b019259f401680ab1dd200ec1f4811b2bee114c04d8661030607c43b995731dbd060e8b9917081370fa42298489091601f420095f7023618ac0c19325013607c42b2418387d2178425a409b9dde3c0c3429612805b032400d967d015601f4200831f0cc21dcc01681f10c1245ba016c03b26da0fcc773401b803601740168d20813301f4648402d80363324064811b005a01ce0ea82f5015500b6016809b015500b6064801b07d2046c03e95f708a610e4200848b091200b403983f3023602640c194311a610266020811b1a9234ec99281f309824db43438d7a80e7032408d8439003601f420083e908a6122c244802d07e601042f080991a761494039958c813301041f485e103e64db4039c661256900b6afb811b1a7235c495b94311a8d006e00d82dd0036032408d807303aa02ac2b9840702365d6c34785e120f20f6401183af089600b43bb920b04262aec26a8dc907e6026402a8bb481330fcc6c184810a6101ce0548099003601cc06483e908a61224245811b087257dc03e84070bc207c415a93252ae64764257857928ce007c28c4073819257dc08d83e908a6122c24494310192006c03980992bee046c21c83e908a6122c24483f1031207ac6e98685049637a455385bb112d092e34883bb158d062608d94311bc50266039801b0192026455d83891b46509c6c8409980e60fcc00d80c9023610e41f880992b2e21d44498aa70a4a4504131935a813300f42f08dd7013207c45eb8e192cba1a1ca4d409987e600f49ad851b098238643438419233a092c44888930856003c4139133031201c414380ff28b101ce039801b019202ac08d86931b96073c6c283f700aa00f45bb87f11012026410984eb1b9101ce00d80c900fa10046e4401b8192046c2fd807303aa006c02e85e10d1e058c1f9803d2cfa0b1c72a861f1f15058e1f492b48037017406485fb00e6058c347811b0bc211442058401283a006c0168f451742150c3b6875b28ce13949c64451a5463f1a18fc3e90bc24ad2039c5fb01920fa402e807307e61144b3e831f08a618b427e818303e239345eb85ef2a710c7e01e811b063e13f40c181f118ba3e2c3b99572863f1224245811b1f9232247d0932503e60c7c9b6445187e600f4228967d1f4207cc959936d0a360c7e343862480e717ec064807301360c7c055462d9f42187c731431f87d2046c02e807d08a610042458489190e0c7c7e3409bacfa0322039c0c92cfa02ac03e80730802026a2fdc0c92cfa17ec055461f80aa4a421ecc5e10d1e50741f4837d07b24d8426045fb819259f430f83f307d2114c08d95f70c6a18b40c184fd03e21dccab98f3289fb073c01e936d09fa17ec2f7462d87d2114c244848b02360754afb85e10c9a07c40f9862d1f2519361f484530912122c08d81d52bee00f42f0936d0cc212d408d851b264a13f40e48f928c6b0fcc01e85e12d4a07c4a7b8b1d2cb9187e06483e908a61224245807d0802046c0ea95f72cfa178404d80730c3e07c40f98f910c5b4c94b2e461f819259f408d81d500fa100404d807309fa146c90d8f4a80e701f42008073256e3cea039c03d1f724aec0f980732522201488980ff001e20ac215860b83120a1ca2c44fda51a4a3a275c4fd0802008c0158487080e1784a0e83e926c619643c6857909d61db42a686f70776)) (q (ReplayFast.packedGroup 6 0x1ae05e845880bb4a6484181e30341008e02e80230156026c3b4805d004602ac04d801b00d6022c18d92be8117006c02e80230156026c03580a90162103c03e85e10d26080411485af062a196c13690970342178429e854f0c1a1864264406b98ca076405880cb08161784349941d0036080402e8023015601ac114851f062606d428981df054101ae01183b700360804349806b00ba02ac04d808b01a6433c12288ea81a7068447394188197008c00d80ef2276006c077820d2772178400d806b01de032c33092bf02460fb4932805d004602ac04d80d30e8606247fd9009054e4002077c01b033203ba0ecc01b03334a4c01183b881df03bc02e802301561dcc04d40ef80ba008c055809b01de3d840698189a19e5b3484b8501076e053e5aa8b2b0f4e2d5a077c05d004602ac04d80d3219e01ac11d8693076e03bc114850515fe2d4c5aa8b4f03ce2caa077c02301a60edc035869300ba02ac04d90cf011614045a98b550b2a2d3a069c01b00d6034a065c3ed1fd501ae02e80230156026c00d85e10a7a15442a7860d0c3201ac26481e500fa032c8678241076e27dc04589ef13e5032e2f0805d004602ac04d860d0c32006c29e854f00d6132403e81e5015a006c02e80230156026c30d85e10c1a186429e854f00d6132403e81e50aa209d411183b3019501ae02e80230156026c306806b0c3218542f0840f08a6171454f406b80ba008c055809b0c1a006c2a883b701de433c12081990eb6147c0ec85e1029e0ae415d81f700d6530c1ea8188833314145958b5116a62d542c787b1201d03be00d855100460edc02e80ab0136183430d831304ea088c86b805d004602ac04d860d014e186400d967d184214140af881101de2a920a7c0230482183484b825b0cad02ae08d8c7e8137006c2f081990416006c0cc94510136053c055419980360fb40cc80b10d260804310419987da02c40cc801b004618742d1419987da02a20a7c07d0046006c02e85e10a3614f42a8854f06ee13245de8c67190219840cc40ab8036026c29e854f029e0794055420b8416189a113c5df276107962f0807b07da1322065d0a30196022a0ccc03f2c71062605c837e829f183c349801b0136102c2f0814f00f60df45948198829f1a4c055409b829e026c0c4943d07da02c20cec2fb2305062604d8691287a0fb4310801b00460db417a82410a3e02a20a7c20b0035026e63280b1003608043499591004617843108a9f03ee1e5c363945107d24b4c1db8501214642bc22f8b4716aa11a45a5408bade237c2011c01b0046022caef84070ae65d6c397868f0bc241e4a0e85452236026c10d87870352173494c86e925ca5a8c368409b8d1e101c2f0857320f25d6ca0e85452416446c84b85c70f6e1ef4b30822703c606a422d84628117008c34783450035008e00d809b0046022c05840238136008c1f4801b2236101c2f0814f031244948ec41898036008c04d85e103120c2405841898036053c1f4911b0a9e47843b18453225d026e0118189013602a20a7c2bb080e178415f95f7283a50cc349822e81fb03f472c81431d5503f60a681471c4503ee5598ab10f3e2aba019cb8307e22e12011c01b01f60b6c284803301fa006c105911b0bc2053c07d86230c4e577c3b7875d00460c7c3684023880e115c24784f5241213cc011834c81f7053c01980fd01f6006c04580af2bee0dda0ccc48f152d064e47390b30341053e1f680fb806602c2079c291032a06740f2403381fa006c88d84070bc21a4c96995df283a00cc25892652986153c22b84c90046098a019c01b01fa577c07d80f300660b6c2844033879a006c07e95df01f603cc019836d0a1100ce01984070bc21a4ca0e95df0036082c15a826081f7101c2f08693283a01ec1f692bd03162a6c93240f381fa101c2f08693283a577c00d92d3223603cc25892652986153c22b84c90046053a079c01b01fa577c01984070bc21a4ca0e92d30416446c07986212dd61dbc3ae92dd0da2115c0a740f3803603f420385e10d26507407983692bbe097c05494ed232d03ce00d95df00660f241e684070bc21a4ca0e82f504c206640c9971701e603ec27a40fd98ca02c414d801b041603f461184070bc21a4c258955f0ce90a6e6d58c650036101c2f08693283a577c07e92650962530c05c84070bc21a4ca0e95df00364b4c01982f504c25c5c011845b029d098620385e10d265074aef801b0066098417a41ed86a2588a0bbcb87170a1e8c59940fd87ca0f2400d820b0bc20a6420080fd2bbe1a4c307861301a62f8c18f81ed2d9a05dc16188c905c64394b2d832681fb006c14c804d07ca082c88d84070bc2507407e876f0eba1864069960527e61b440a78421215a17e207ec3e50776006c10583ed0c4202c414d801b0a9e101c2f0941d009a0f941f683cd041600ccaef82b504c2531c01383a905ea0da412582c301e203f4b1f42f585ea5b8a200c4072c1a04bc96395c9246e0eecaea90bd074e092ca3a972486f71f941bd87dc87e31e7c5c3424b8536092a1ecd13907b22e243d88b3687b31ebc3d58b34873f1e8459c438995b62b7456c435586b2035a1a6c4070c9217ca116c15504590d1eb9d8d1517121e8c59a431f880e57dc59442278fca1e0c3b040338d26101c11380a90066465a189c27505eb08a405440fdabea) (q (ReplayFast.packedGroup 6 0x2e6c59b40e18f3a006c10280e101ca1de428381f681cb038405583e50f3a006c102964501ca141c11740e5802e038405583e50f3a006c10296450a0a284c50a80e5249a175cade8fff07622d4a072c20515e61e74011836904da2b5c0728033062a2c5c97781811dd90396b3390fb0a9a1882011cb870f3a2ccc0bb82dd0f461dbc01190cf11ce1c7456b8b1705da06045388f2502da0a9a070c2050156006c337868101c2574caf583df0a8d038605582f90f3a141405583e500360814b2280e106b61ebc3d482dd171a420c89682eb14ee09d40b580e501422aca070c79d0a0a02ac1f2801b040a591411b86810cde08141f28017049249342a1862101c209840958f191ffd0386070831b0f9e0b1a070c76f040a1e7416e8a8301ca1c1438f830f05d60384050827484931e7470b9035025602ec09782c6846f1e7428280ab003619bc1f2879d040a591400b82370492150c310831b0f9e0b1cb9482619e3237d2124c6810cde385c76b85ff1af108de33783e50f3a0814b2282dd03b22bb459b876f0e36420c94c8543055a0aa4b758b11166205840c38aa3028e3a22072d0832e161122055cc65008b02c40729689008a02ac7b241d588064c8a055c01b008a039410281d5015619bc1fa82911b9108be10287732bf20fa43ce84bf006613b40bb40ab840a32bc05541d598de02aa072cc65008a3d940228dc9008a1e74282822f003607543378237008603940958f6e8483157ca6342379bc23f5c095812f151508be00d8045040a3d940ea866f07ea08bc11b8e051b42049c23e8cd5007e104cac688910a3646144274237808603940958ec8845f37847eb812b01ca00ec6a341d59fca384ca1f9030808b0904022879d05b501161208261008a09040ea822f049237141ff87791e6e08dc74742498f3a006c7d68e010492098c76242618f3a098a124d18921ce51e211bd1890902051cac0881c83ab011411b824082bf07540af8ab2846f1e7400d82370ef2141c1f4879d040a59143b995f92be207dc25f8b8d0dee1eac0ec9255171508de10282368487405c3388fa883ef1e740fb8b8706b643cca8483d90c2e09d2120cc65045e0114ba9422f808a3d1a0a5d64515e901166328044815b4f6c3c9873906f9011602286870476052c00b80ad0482106444888970ffe21cc450822f04b61ed43a18dc307d2010ca2393fd03e2048c31095f92a0508be343823b06c20fcc3ce801b045e141c3ce81f716661ddc3b997230066369c173814706e20d2c5564241808a08ec0a5801b015a046c12080170d0e106412d8f44848301f400b83e90d0e0fcc6f38fcd18f6201c20484191e0e226441291891d621234098808b04474b5c1be414b808a1a1c3ce801b0a0a106412088910ef21ffc7a88dcf280e3dd2022c79d0036052c111826104860a6c15a829f00364ee41068efb008a18141248fbe85b7141c13c42b58036376c05683f3002e105c12d8dd48537088cb44814b04c20a6c3ce801b053f1de428382418f3a0902121c26102961e7400d8243015e141c15a42438036052c11182430ef209841f4879d1b82081c14f42618446052c3ce801b0cde09840f38ddb04931e7408d801b18c201ec1f485fd0ee604f410783d304920074310429b8036373a130d68904c109e61f48c8284c3006c3378c070361090e6f396891f2d088e0a5879d003614141308243056a088c14d827884471e7414d8222856b1e7415a8dd31f2e0fb43bc8b87041e591215ac79d0536029c6f342438f3a090c14dc779048109860a5801b0cde098414d82790cde088e11183f3007e029c1ce429b84c219bc6f380a71f2d09e66328dda84c319bc121c22307e6104c44788092aba31946ca422398ca336a0a5c3f30036052cb78822304860a6c13c8017082e224412d87ff18ba098213ccc61082e22443ff826184f2511a12dc40900ca1de41f982608487088cb78814b07e6006c12d8f970ef2005c20b8f8b111e0194204824284b71e7400d825b0ef20fa415a4261911e090e12186411112084c2b0919709ae0eba111c14b0cde098411180432d4e57c2148c2050086105cadc8891024621cc14842b58036081414fd6452e610a6e02183f3082e56e444881230ffe21cca2381f1052357c4a80971a84f307c405542638a0e5c8a130c66f0296006c29a8f9684b731ec0d8c2050155052e3ce801b0a0a096c3bc866f170e07dc3cc92710f2643cca8482b9056e0cc41ac8b210d8e1b145c28b07155a09e4b78919708ce16141af814b028e2dd45c0950b0e0606c43f5425b8036096c00d8f75008618ca12dc3f31fba4e9c6a64245877a525a121c40900ca19bc1ff8779112e223c32088db1112158431f83af07821342120c1f7170e0d6c879862907b108de00d8c9d015508be3b9841711221ffcba394468447006c7a0421b80363daa0fbcb871f4e2cca0f3c1e703ee3d9a105c50105b907de33586831f59079e34385ef0cde3efa0f2c7990f260aa435b871c8047552c93b401b8046006cace92630161078eafb969483bf0f447e24029a48e00a20a0c1410ab502ae36180aa8327428c0c941d98f5e0e7a0dac8e906f1068638582368333101410d41898d321e2203fc07f048501ae247806a81df01dc42940d3809a58fa065c5210ea902f619c8582815704ecad2409b804631b2045d5f7053d) (ReplayFast.packedGroup 6 0x75e204806507d6316c03d848d06fa12341f5807b008e470497a85c9087a111499b95828023044c0678b911f1e01740588f371c96075c74d8481029a01dca2792c109422244447800d0022205ca0a811484cf061c7c68fa901be0ad424081d71d3d044e067826700ba033c79b81131c9605349c18d30822751040898ce4856b3e6c99d8e4e854f513c4489131230a11ec2538183024610ac8a3948703e247ca14fc13b24450a6e33b8b5284c304ac1f995672b720a9c2fa8002830f005c79a40ef9e6e033e0678b911e9e2e4407780cf0162061ca77867f04c10a460478af28507103c0328573232e0ebc32b83592c550506026814084bb2854b0b41e9abee319a0a0c0b70bbe050208ac33f022903be06780ef1e9e03bc7b980df01de01740f483f32882555467741e99ed203be0678b911e922e440c380cf01620174141867f01de38ec148825d0cfe1064447801708f63d14204806503d23d442b98503075e284c22595bd27d2175ca9f42918cfe106444888932266461468f82cd1e990a2600b8f448507061c5c8867f019e098668f8257a1c23b7a0f4c47b0cfe140c13041e78a062b5a077c67f0832223c00b847b07e603bc7a28f51029a456c20385d703d10716203967e830f033c5c88f46819f0714067818703cb005c7ae41c58162012c1f381e70162079406781872d3e12cc057804b2bee102403282571aee52d444b87e90272486c221851b030a42ac0e292b9075d095e03284092bee012c20d8893226609340e2807101fe04e490d84432e3a036485d90ab0df21b4428683ae849b110c0c241e58162079405880cf00ba061c1f982570d0a35dc209810511262264899882500e209340e2919104f3048c52842578a060f9cb7081eb15ae071695094231aed033e0588187019e071412b80171a4219fc90d854b002e09b68708ee084af005c690867f29de08fe9509476838b033c05881870cfe017412b8279002e07146a990e11e15071633f8017023611ec136823f1a42005c2c3867f291a16f42e085a90a0628545098b8315ae2e045b796170db254940e296770ad908fe20c8891230a005c21594fb189208fc746426da90e10ac2818a15142609b45bd42798a96521c215867f002e140c50a8a1316f63d5c136c1830be256f212bc05d030e02c4067826d0cfe10644488827002e348400b92a126a6146c7708f5b03ea095c01e91a28007000c00495bc84db19fc20c88932266005c52881231a423d5c1fe822f88564142067c0b100960f9c06781e78762418c29b81e68297521c8fa84c2819f09e4058804b019e02c41178279027a09b402e8187016208bc13c804b07e6504c44b8845015e07ac33f824f04260a0c8cb814b148d0a0e06780ff157209440478a7e84f302bc058822f030e02ac33f81eb0a062b5c136d2a11a52072c683422f816253bc0c380b100ba140c11783e705e63dc484d8d24845f19fc50a8a1307e6504c4489185281608245288af3024608ba130ca13142a505212ec503142909260fd8dae8487575c12e4237802e370a0c3c1871ed1083e87f946101b9076635d9070830f061c1078237088602c4a43823700ba061c0ec804b015e57dc2048bbb0486061636694870a7e478402583e700f604e485592970309090e032840903d6108c567813921560ebc569922708d22ba211bc1870162140c29781eb08462b5a0ecc3b9291a10ac11b86791ac207647fa4237a3de589a117c5f5106d086e3ee92df232d083e33c8f66830f02c40f2818683cf02bc044c2f3076202220f2c0ab015d061e058852f030d0766a9e844d1106227c761418780ba348c771832d1ea9017602e8f3a82bf4684b46405d9eca057c02e4181a0c65234159850d2479057e84d8d26829751c4911405d80ba3dda070c445087a11ba066c3b10ae6101c5b88a9480bb02bc06f8f4b1eca02c402e80ab87ce10241d88065075615c4179804b0111017600b8f58805b02ac06692a300ba006c3ce80ab019a0604011802d0ef22e1c33882431a6a11ecbab8f191f35017602e80ab2546033202ec20500460334055854300361e740c0815f04361de41f2814b00ba061c05380e0830f150c5bf8b870b0e0e043ce85ed03b20b7418d8315058e2c640c38db102563c520ecc7cf25322ce458c82890dca061c42688bb0a6501762a1879d0506017418a82dc82bf081431040cd80361e7406681e7005a03963bc81d8819b319406640e18b56057a066c0cd0ee6006c070877901ca19ac0ec40e580463d9a070c01b019a008c0558e01202e11ec00d9017193a1d0c0959497008206d478e40cd805a1de400d81d9005a1de4055801b040a0f943ce96450c4203945c6854d0f56599c5c5402d8436008e05580cd005a008a066c22f00361e7406690f3170e1de405580230a861d0c07080170162154ca43842b04f2060c7ff4023898a006c3ce80cd21e608bc05581d90ef207940258773041e0d74579831b004507de0e78efa83cb038405840cd815607940708543019a18820f2c22f01561e7400d82370a0e1e745c281d903ca1e7c0fb8b82846f08bc3ce801b0a021e745c281d903ca1e7c85a8b82845f0384055879d00361a1c0f3866f002e3c647d241f78596599c2a695e6805b4a8c01641d98f3a2e1c7d390f303b107963ce817703b307941ec4181a7b643cc5d040e583b2))))) (q (q (q (ReplayFast.packedGroup 6 0x29c6e741518246049c9ae8da68213054401d93a50256200440187ff021244cc8c388912c6a099c65a8cb3020a46e48e6919102de0b3c02c8057066e2e62133c151076251d422593a50ffe2244b1a8803230e20044459133007604ac084918d020a46e48c8915308ea05bc1678337086a4f020a8c4092bee01f4aef815104fa099c7c280a71c2e384c08294c51b4e11f40939675085612948a988a721321fec445889500e211dc2cd841a84fb57dc133827d07ca029c70b8105289e224c44c804f226620940388485265607046dd8da70aa2080495795d916ba478c64b427d814e386a133c0a71e32386a0a8c39b012a00ec9d2812b0ffa200440187ff231a41cc899888b230e22442b58267020a47348dc91910826106c8a9816f00b2015c19b82cf077a10b4a4b87af04fe166c23a870308aa226c40d882304fa054213fccb519661502133d3a50ffe224440191871002222c899812b0076161c1d89475089604148e691b92322106c23a816f00b2015c19b82cf1e321bf43d88cbd0a8108e60bf813283ff10ac0eac04f2a8618bc2a183b882ff00540a1849b045207540ff95f72232465c053813f033a08e4133817f04fe58d4449889922662094082807102de05cc0e0812306b607f414c96bf2dc60916122832e84ff126c6d190db265d05fe13f9635112622648998825020a12140bf816e84ff126c7748da321b600f423e824284cf055c7079635020a224c89984850ac636d211cc229232e04fc03280a72bee103c24d83f30826223c44c8889104a561422583af047243bc8da42398ac608e2122c3250d321cd487c4239a63e01fa0ffc14303fe08e2121c10502de043e40f8821102e44cc9ab810e8473029c11b41ff833a050a0eac01b014e37340cec229274a200c8c38801226600ec095819c833f20044019133230e067608291cd28ca05ba0a1c0f3002904ce00b8f5e82535c7c89e41118252101c1d883a7022104a634b840b07622a542b983a708ba115caeb865520f21e3482a92030b9d044634b83b121a2090a084c747048a12aa07ec1cf247d03ce17c80a881db58d472140cd80363912024c3b120c614dca4683e700f62a54066818b0341005668f819d014e067400a8049033e0fd41018c65026e3974757805503aa11f40a18127101618dc0b88111230a0d6cb0d4069a7b24dec2424049809204a47a74049814e01a4099820307ea0124a2f888f008e202404991d307924c6a024c1330406005c33383f50c5601ec7178e550092308420b83c9112244c407681e1016e5afc91b922b0a3608e4b6c8f111cc103b61338e2e802b347c0ce80a7002a01a684f8e3a802b067405380ed00d203f47838e5f1fda01240ff807707ee01541f696b7024603cc758847d2ef24b9c9918661002a0c82079c0f31cbd03f600d8e5d09c6006c0798e5c80d3577c0ce80a7002e03b407e819f1e8a38ec08484cb00d20f3c9c1406983fe01242f6807b0266308411783cb0816078434b8573237a45a4a0e8068845f124c90f822f2c1901a603490790caa0ebc0cc878d08ae474414b86d084cf04242f6827f243e08be367858c833f38ec3318e8a823f08bca7d40fd9cbe099c079c49323164e0a034c493004a009c03491bf2d6a047c0cf835101e503b605380ed01fa006c72e81631fc503f67838fe51cbe3fb48d292be81db029c07e829102c604cc0768e2e852304cc78180ed98420f2407640fd81fa1f2c9c18e2284cf397c3318eb0833b06746e042418d2e15cc2f98656833b347c0eb8267033a0904a86842f1c75099e0eb8f51002e0d5c7a2424180363d420cec0a9033a370210dc899104a224440b9185024e53eca55816f08564d3a0ced5df033a347c0ebc3f5274d067668f812b03fa4e944019187033a0784a6380271ea208a434b906729a65b8a0ced3a51006461c095801703d2075c7f48fc904524f948cb813f02de5bcc24d801b07de4e94401909900fa3ab42ff95ff1fc21d0c0ad930b03160da40ce41d7a74a1ffc448801703fa58d49d3841b289e522433081d7003608a47e58fe31fde24ccb7e41d783fa3f34a608933048256da0c2c73f06f903b607692c6822b1e7434a80108137084c2b0809a822700dc365817c81df0004adc40eb8d56006c35440c1802e3d5a044c3f707e6363a03cc5212c71017615b926e80270f8c06094668023033c79f80b10022012c1f3807b019e017405780791e6e004c0328089015e017406780b1002201e47a18f370026577c20495f700ca012c09c8443243642ac0c283af244e14342ab93190df259ec06c96cb01ba51c407585d120c2086a009c01707e6104c44788891122209c40b91310096333409c844324364ee40fd8e9d0a3607c47788481028e59ccb5d8013022902261d89063075a022203cc0af016200441f380cf00ba03bc1f98503030e02ac032840900f234dc7d881050826224c89984852dc23bd203cc3f307ce044c0eb84131126226489988252dc20414995807100f2073c73d41d787e634ec67a8677028e049c1fd82a7151617d4148411387e6012c1f3812d00fe347420988931116308498f8105075e112c9af90aa8023017406780b102263d0c79b83f304ce577c5c88f8f002201942048d31020a104c4478899111220940eb8e9b028e5844b39817308961ddc1ad9475075e0eec2d9876b0fb9) (ReplayFast.packedGroup 6 0x465c09b96e10a2e00dc07b85d102322d8ca3880f30652133c06c40f387ce5b8414e80c70aae521a05dc3e70036192c32980110f3a02ec0bc80f30bde3ef206dc12d00960f9c03295f700fa43fc01b8143054a03e4904816108c217a42f382b728e210fc185817d032a036a0a1c07d00ca012c87f803707ce10248cb822b2dc2145a096c06500fe14bc10883e7009604b40498207041e03e418296068067050c1d882b30aee15c4a3a840900ca01f4aef8f1901620f9c025917b20c652342d385a503420f5c055849106fa4c7c39e8737006e0314063832900662bac8cb4033abbe056cad68c9906d63d0c18e8032828736ac35280290162012c1f381710286063cb70813703d6024c0f8841b112244c40dd81bd03ee05dcb2c8603093e082c7df83331df5082e08289371272585a0fbc6a50052041451f41bd8812019403e92cb28e208c48cb84dd138a314a0ddc6a500522a2c56b8177037607dc7df41bb94261764301849f04b905de0938ea28287126c204807d0a0602c41f3814300521a94008879d015a05e485a950f02ed05e6008879d0a06082c01983190636451a0a1c49b02e202c4aef804b07ce102403295f700fa04260dd814302124ccc94f82b702f21264a5241bb8812019403e9197048e058415b826702f343fc2308037087e49dc28b417182e2553c0584171881201f424d80b107ce05c401486a500221e7405680110f3a14143ce804b07ce04b405d809300660c641054171814602c2084d33308120194afb807d04620aac0de81088147012c0514143809e17942f1865127620ebc93b90ff268600da084c3af21fe06ea079c6610cf60042059c0af001302cc0048015802e3482004c01501e6029c00a80b3001208cc07980650452419c09f91192bee126caef8143031e0564084817102f2198433b867b1af6094c8ac857b0af24684985836722c21c541bd417980ca08a4833813f19e605e48b74171a232126c5b3818f00ca08a4833813f003657dc6818d7702f2207c4488171083652241ad86611afe094c8ac857b0af20f2c2f491a126164ec438a91a928a64c641bd41798ffe205cb2a93a28213013c00d862b0936331466c810908fa049c20d88911132086c8c2882505c25d24253817119ba1d0c1ad81788287013c11980f300ca08a4833813f2232332411e814319fe35c433b8bbf1a260a6410d841a8287050c130423d80ca419c09f801b1ae6340c99893a3000a503c40c84a8846703cc032822920ce055c0a984092bee01fc0978563030b4c7c10383ae8013005405981852bbe03cc69684092bee01f424d83f5047a08cc10c8b6704aa11f400442558016340a004c07d2bee10241fa8233001234aa119c18f093608e41029675159611e49b395bf085619843a18232847b126c15a821909362d9caf980091ae6340c0a3973d000a0104a078d171032159c44a93d91aed08660058cd8830b005405980f308120194afb849b009e04bc24b856300fe531498f82b3075e0ec4103850304fe083c85582b9192e5d64a9a82fd05c20e443cd8ac505ba49cc6bd41798d320dea0a1c6771a51042666d811119b219dc66b40f1aef233ca004c0750cce0fd4b0b80092b7102ce00a80f3014e0054059810881a71cf40c240b381e6002c0a180f30166577c20495f700fa0fd411e849b040a59d411c842b08f24d149b395bf0cc21d0c10c94b0816703cc00595df028603cc1fa862b0936140c204806500fa013c15a827d01e204fc0699475075e0ec4209855f112200dc3ff881701664e94a558da481a703e487f816108c200dc15b94710d961084069817c81e3126c28182b504fa013c20480652bee01f48cb8221044a097c12a80f128ea0ebc1d887330826157c3628891006e0bec3ff9185016a0b0c1498325064e048c3a1921d106e3842078d197044a088424d82b5009e102403295f700fa43fc01b82bd08e203c494e82c308c205e436384250522168215ec3b10ace4c7c15940f181e20ab403e8065009e43fc01b919704421024bac8c97093611c42af841311221ffc15e851702fa14441c586b921561c840918ac5243a385215ec0d307225afa13ec40900ca57dc2b1812f00fe09fca9a827d192e465cbac927105ee0ab415e931f04be4d0c28882b30d720ec43909273158a0b7482442b5809e102403295f700fa0f9478c81b508e20ad4163824702c20adc28b803721fe099e13383ae858f102403295f700fa325c8cb82210a2e00dc05c90ff2e0e44041d742b5840a57dc097827f243e325c99393c484ff04bc13f429185560e3c1c680372dd605f213fc15304fb1024032935d00fe081ca3a83af0762157a133c57f1772126494f4247857a03e41d7857f1772174a11ed3a71b9908e61f282852cea08f49d84207809e42ac21f8460831f10fc0c741d7820a01a20a1c1d70206050a0ebc143014e075c6e1417f802e3a320a1c14302fe005c10382f91b11081e00b86631b86005c2d58e8c82ff050c33383f5216d050e1fa81d7002e081c1dc817f2ac64a4c44991330286398c24e8e308287558c00b83f518aa08e4b678142840f091c05485430d3a012c10396b70a5a521a123c0171cca37cca59803d27563c3a11ccdf1048e36ba0bfc0171cca402c6f9866d048e0f9cbbc8f0f09e23aea0a1ceb91cfe091c7124109802a050c0bf82390212)) (q (ReplayFast.packedGroup 6 0x57dc082841b1122224c44c87ff2266209490e91b902e604940e0835b00ce3a0a048d0db04863b2a02ec05d0cee105444887ff223e487202ed0db2a75001600480351b82017400282370452577c0bb8091232e57dc032840f00fa013c221921b182e036c00d8e11182e3694240921b0886013c88c8e15020a04fcafb8065081e01f46dc803d090a090c89981231126106c855829f29121984a1b850b022e0d2c70e93190c610246aef81770452465cafb8065081e01f402784432436305c04880db8d9a14fc28590ff01f2026601b83e102c251c4a41409180fa103c03291192bee465c0488677083619dc44c88251126222c89988970fd2486c28d8443009e04fc082848500e2297c0b9816f0b3a0d6c091870f259e42ac6de8119286e142c3b5829d06510246221804f027e383c082944f113220940b78123259e42ac2e894370a1651c414e80d8800b005c6f691190036382470386770452577c00b8ded232e04fc5fa8bef17e6025431581050836224c44c889522662094242807102de05cc6d981c1038e074c1ad80671c0a140c1f980050122493c5838a4d0d32429c706870f1611024602b844f01d1019e9f281230452103cb1282a1053207f4b7182452dd501766e3805d002e3624a59803d04910176aef8dc70222006c02e80671b26058c70840678112019c33b8415111e20246c291d3027e55d40a693231b41019e6c881631c1d01761f1801b090e01740338c03020a364c1fb84432436063c28791d3248a203c404803d230e223c6dc816f291248a40918e1d0eae131a033c05d1b0a19dc1fb8415111e20248e9813f2aea0fdc06d405d87c636445ff83f728be52cc447803d10123ba499186cd031e0f1c6d140358012577c01a80911b823d2404c82891ea2102400b81e907760acca3a805d07d204b423887730266123409a806717b104ce1fa8105082622443ff921d024a3ab402680691cf904b61f4840900fa121c1be85e30ca2465c01c812c80bb0fd4032801703d200ec03e805d082a22443ff921d0016049409940999ea23d2404c801703d21a740d8401d8812019403e801d08ae4c24a3a40999b8202647a441339d5e02ce89e81412a1902661fa803b0016104c89e88912a1a1ffc0f084ad243900ce01987e0812300d46e088d51c7501763338090806b00240548035018201742d681fb0266005c01d83f502510176060805d0746005c6d78df5020a4a8c0348df080bb005c6f9800b1be900d605480092bbe02cc01a921702ee068c04c81bb082622443ff921d02461024032804f0886486c855805d075e42948cb405d809e110c85592cf00ba0eba0ddc3f52d0d068eaef80991b990656220843b271e0f7429d927a825b121c22b84e107ba1db425f4035816657dc204806500fa577c2f6921702b205dc0ca80510d9a110c90d80350a7e465c8f093f10bd61b1c09689c5075e157c02e8036806b1b34afb840900ca01f4221921b0a7e42948f083af27e200d42f585070d8e04b20cac17700165b9c8b887ff1122513c81f8bbf1e5505e6235921c82ef01f4208415b890e0f8c27084bf2632486a02ed21b00ba174201ac0510d9a0f8cafb840900ca01f487f85df23c24fc42f586c707ae1cdc23082ad01f21c8464b8035232d05660058dce825b0f8ca2983d7097d02ceaef815901660ad47b940b3816600ecafb840900ca01f40bb8933025a056c0bc903882b701441f2828502b505e61fa90330cda0c04adc4177816604b47ba803b07ea057e0af8ee90cda56e4a62972882bf04140348f708167382c704815f1c0a3c640598e0702ee36cc93b85510856140c082841b1126096c899888b1c1a01c423b869f0b322dea0bbcf191c0e02cc0b8c1cf28ed057e1f295f70812019403e8285020a3c640598e07083622643fd8071090a07046d9805102b7080493b855117b6068c2af96a282b3002c7ba4143a7ba3b92096cf191ee502ee44887ff2262487409180ba81e7014c9d440dba646366205dc3e30886486cbaf84c680471984011866d2e55008e70780231c3102ce705866d1c0d00ce93895310ed20caa004c0091a3a00240198186801b4f34337825a800b001400693a8806700cc0048f328067002405980b107ce00cc05d80212c4a012c88c801b08120194afb95df031e553c07b80db286e0ebc18593b10da2489c98c86f901e6056409b82fb0652418406c40f380ca10241d7943716c25894afb807d0936577c8cb864b0ca605f427b80370a1202d43ee836b0585036e01991192bbe57dc05883e7017600840c780f700360604025807d08ba0e9407982a5138a13bc90493370bce4f4c37593190df2028432b80eb0fbe418409b80da81e702ec22e80332232577cafb80b107ce00840c780f7003601f424d919701e64c4428484d909be482499b85e70c8e4f4c375931906d61f7207bd4532452111c0af93b081e702ec22e80332bee577c8cb931101620f9c010954f031e012c88c801b00fa126c0c083a5026e0a4c04981f101b6565483095050e8603cca43851b0de24cdc3ba847909ce1f8c330841b1122461489884a70c0e05da079c743031e006c24d842b088e4cdc3ba847909ce1f8c251866122e9036e06a80d900620e4422393b12342146205dc49b0162012c1f380332232006c20480652bee01f4aef812d01b62d84a1b83af0176) (q (ReplayFast.packedGroup 6 0x14633b80788083001402880050012006c01f8dc700aa0104002803f191655dc33b8d9080ab006c01f8041002e370c205803f0ae6223419e8433191604141de88a9113a17dc22580c9247501466e380892aa90106abb8d928013010400480052bbe014402a803f24964e8a02acf731eea030401f805500ee026410080b311221ffc43993fd02464c0a059d3d9289e40b203bc055070256dc2af80b300ee080449991f8816700fc28d90a52b124b148cb815721b502667b895871dc901de1fa803f02bd01561fa80552b3a0e0434e8045229e00fc89f84131122224c4399133070e146cb6184cc80ab0fd420988910ffe5314a3c8e9080a30104002803f1b8e004c028803f02a22cb2028d72d28010106b788041000a00fcb17839c80835bc40028dc700270fd4aaa4009800a0024417803f0016382c00983bd2e5a05449a44013905e55547054009800a20bcb17803f073a0014417962f007e500433385d9296e225c46d96b3111e20244489131007e563428e8527233a0dd45f78d8d00ee015407381a50196474ca22961705aa180c1a080e3042e1ca420f4005800a34740028f33000a014404c80090026061ca779119003657dc032840f00fa577c0208069827a012c1f3844324363334855847303b22d84a1b94e90a22142cb3d95130df202d4a2c947120c25ae2020d119003657dc03e95df0053121c2c58c330bce521c98c967a801302640288005001253bc00b8041005257dc90b81a7020a3f0477c80691f7900a62f69217005216dc77d81711f7d002604c8051000a00247da83e7002e3e7405982f31f6219b405d8fb3041a154493b92bf08360414449913324d201c205dcfb50166005c7ce83e705e63ec4a5b8899104a224c44591330cda1024032810500e2297cb748213232e04fc13c816e81673ed40598fb103ae3bd2059c0171f3a0ec42a990631f66146ca8d9306813300140584051800a02ba020cfa50b6e3e8c62081a68027002479c80058026001468f401dab6e0eec0969474802b0074b864013800a005400280090082004c6924041800a0024aef8d25016603bc11491970082014436695f700ca01f420383e30886486c045853f23c2142c99b845b084e063c04c4041abbe3324114919700fa044400d80bb1aee345c0208443182e340c09280830ffe2244a2794891ae635fc5ee826f0bce056a05dd5df0452465cafb807d0222305c05d8677177e33c4092841b11221ffc04381f104ca04ec06d40bb81760fcc1328d7081df34946648ce30222006c1fb8c1701e60fdc69486772db6223c4048cf32702049407740f38c7a340a05dd34b1dd102ceaef80050012349408580b3242e232c05440b382ee338a048ccc30432336a02ec18b006b063c07b4005800a002417c89e91e91004e02582e8800b004c00b8f450152001400b801303d200d4114807d0076006c00480651e92017404881251d5e531405983f31fc501760048035000a02a40098f492bbe02ec074805d077651d400d80f30452465c07c84610842022ca8640f3807645c489e87ff07e62244b1a8fe080bb08a407983f300b903ce7558125012103a6114919700ca103c34b857322d20a0c1d7865702a6118485084212e8102ee01a80050152004c114919700ca103c12083bb0452465c0ab840f00ca0904b12801703d2577c12582c528ea115c4e284ef0996025401d862b16ae2bfc37f8343017624cc14a8ac1162606b413b883d0f02015c08091ed223902ee04881251cfa2efc756405d839a104a009c035015208a4002801700360024aef805d00263ff40488125182e3aea048c03b0175004e11480130122305c0604091802e00ec0748091077a0fcc75b81250486487409f880120ce44ccaad4091802e00ec2098891227a1ffc0fc921d024a0432009c03b0026055c2499067004a014c08e91cd02464bea009c091077e01f400b80e907c6062c00980f30246049460e804f23de110c90d92cd022e0ee2079c13f02f1004e24383e300fa062c20780170036419c8b680250032018c1458c332e3e0e4c1cc91710772506c2dc9203100a195c21488d309be004a074c0170076051405dc19f2439024601d809102ae03cc8334091812201f45ee85d707c6121c0c58017007602ec074813f02f2048c0928eb9183a013c221921b259a045e05c920281d3121c2078017003645b414581288123005c0a2953a80bb577c0048035000a02a4114801b232e04fc02e809101d20fcc8178179024a305c76940e9803608a48cb8091007644f420981f111221ffc90e80e9182e3dca074c1232d8e036eafb8065009e110c14f92cf215607b41a580b9286e53a41954091827e57dc03e801b02ae02441de826500765b1c1218ecc8123006c033c72d1d2d017601a80a90452465caef8009000a019c02e8091182e0fcc1de813f0076036c7494091abbe305c1f195f72232103c03e80910cee2efc20a88910ffe48740918125078a39e202ed5f7223203a433b841b11221ffc90e81171d920fcc02e41178ac6050a074d1191ee1019e11491972bee01f40ab806707c630cc0c580e90cee2efc08b943b1cf1045e0929173243902ee33b80bb082903a6114919702ae04fc88c8091077a00ec74a80db824a090a048c72d1d29019e114919702ae04fc88c803b00ba0ef40488677177e08a48cb8157027e) (ReplayFast.packedGroup 6 0x34b402180151991010e02180010ce60fd400a946929d656348ce889103e6146c21587ff27fa048cbb38d06808b005c00d8f5e802b319400a4033847602ba00ad181001100060208009000a00040068cc92dfe33243b9820500361824448944f2ac635d2006c00919920014004804100020034044943f000900360548503002a334c2198cd50036336c102800d030651f466e874302460db434f8032802b010c00d80451ace35b40068014808b010c9e8812b07ea011200acd671ade48d4ad040018082002400295df00f2005403396f119b2330c1fb945f1122223c4398809212a2a247c08001012e4e0409f80b480cf00540488405070257dc03296250452419c03b83bb28ea52e4125836902760a4c033409181520254048882f013222443ff94792b8e33ca00ac381002a5bc466440b5aaea331203cc009000a010403c808907020fbc05a80bb2de2330c0d5938b0692331205dc4050996010400283812bbe01f4afb80652c4a08a48338077077656dca3a824b09d2115c27789c506d20a4c1be8b2b16ae2c4c32180bd16a502d604480bb09265314963813f016902ee05480950122010c5b38b2c816b5bc49c58cc280f302a4a62807916ce334c0938cc480f3006c03c80448167005c6a99565199d02b6667882f1ab10266ab18d7c8113334c4178d6a80f30fd420988910ffe4ff466440519a52452c690404599b6010c5968d6c8083002468e40238816115c2b9885880270fa42468131044655b2004c009000a2e446328012803b1e1c34a8654802702c4004c013014e004c0048005007e577c020801b003a008c471841311221ffc4398385070e10ac28d823702924ff2011c01d0036008c028804500f2022489f841303e25dac448407980f24f3444882052ed501e601f80791122513c9ec904080f31ffc43993fd070a0e1c091842b0a365c3a022d5f707021a74022801b00f20fa4283841311221ffc13d944707b64d849454051803601441fa808987e63dea011c409003a0fa400d807d07025cb40448099015a008cb7b850707760acc5a9827104e62fec5608b55029e166470c4099803a1a7c00d972d007e104c4488873070e146caf8408987021a740228dd100365cb401f87670826224444c8873104a0e141c3842b0a360c5cbb68b59024618048f4407987ea0fcc82240518ece104cba7913e803b0074028801b2b8e005c7af83f502fe12e42094051803a005c1f4807d081a121c1be85e3003600fc1c08be71bea01441db8df10afa561c9ec95891b5e224c28d82012266580c100976d05621034aec819326165d649f54051802e006c00e8df507ea2f9c1f4807d081a121c1be85e3007e0e0434e83b5020a104c4488893007221cc8998515070e01c46fb851b038219bc2e78a652596161200ec381002b57dc00a801c8083001401f8041002e014403c90051be60fcca278891227e1ffc43981f127fa048c981971e80a3577c00280090026010402880891ef22aa4a278891112644cc445803f10e63e0404c8ee907020eeca3a81052372112c2cc84748133565c7bf40899b9a3de4a2788910ffe4ff40918893226621cc1f9913f155217fcafb80e903de02240068f84811307c4044848d2aea48dc0a990552d863cc40508f1081135b0c7434051905e0144074808907e630a46e54089905e3a647074051801620bc6e74041800a010403c81e4808302240098041001202cc02880050012004c05a95df1266571cafb840d01323b648239479024a20043ff92c5226622448dc8597083502d603b8f8480a3571c02840b39b9a0226009800b000a20bcaef8041126657dc20680891b9e026611493e52c4a0a848cb84cb012a00141c08105077651d427084ef14c62b0457f8b5705da46ac0d6814f0f010226005882f00ee373a020c017000a01047ae8079802e20bc6e140418012004cae3840d000a0e04aef95f700ca04ec0208dcd00a23e1411480772c32465cadb85790af60a8414983692cda019e27084ef08ae0854a74865b04d60cba028c3f500cd0106aef800500260194afb840d012a0e04417800b1b9e08a403b9619232e56dc6878559027e15ec15082c5000a00fc1c3887b0ff621dc8c38381020a566c1dd8e9902e6016402b8b0117fa2fe492740138152080c05493b900130024053801300a201040664055839e5a42020c0510082004c002805500f202242908e42811300fc1c395a110ea58dc7384079800a01e401f801b0702322c59686770246049c1178e2680f3001401f8381003638d41c38875112603b202ac0171c7a101c2b99365241e0224acd805329b5004e020800500a2004c7234051800a2234020c00518ea3902004c009000a0104b78819d00365c52020c0050012577c020801b007e015403c809900a257047084051807e01446e54099846e103c0328573075e112c044c03f2cc901e600b8229003600fc1c08bf51c1237b47028065232e0fccad094ad0a36548c70381e10d2e15cc1418269242a173432b822d0bd21c643cb4055802e08a400d805500f237cc8cb813f02ae164a03cc05500f2005c0448e991be1022602a80790452465c0ab83812b6e01f400d83ef007e0eeca3a84e109d248243218b2d0536436a03cc077002e00fc31c4077881e08a40328241232d015600b840f0452006c01f8e091bda01948cb82411c0e)))) (q (q (ReplayFast.packedGroup 6 0x406a054c0011925028e0008f36813700047aa409980023d1a04bc0011ec902560008f66812300047b6408f800238fa03dc0011ed501e60008ff880ef00047f9407380023542034c0011e11019e0008ff480bb00046f5405180023202025c0011ff501260008f16808b0004779404380023c7a020c0011dc500de0008f14806b00046d84033800237f2014c0011a45005e0008f62801300046e24005881e055c16493728007141c3ce80108003001400080031a3d001600080050baa002400b80031a4100260198035006e00240018cc880130104a77800900820194204807d00060004002867f296a224444b9131108a1fa468381f50a46072c014824f0b3e175c109856127e216c48cb40418002001400183e7001219fc2818d271a4a0a9c3a196e10b0e08ec2f681eb0302341c0fa852303962b5455b8391011e29f201bc0350006332401b8001000a52d44489131112e21143f4804100ca23341f395f700fa000c02e8d068083161c0048001000a19fc11d81f50a46072c014859f049e175c04d403780020014a5a88910012000c89883e71a5a176401496e11a0d00a600080050052002201ac0350762000c694403580ca0e6c0018051000600d4664804b015611c201ac001000a08ec05880031a5251d403288cd20c6012c03e83ad291a06841f3840909220df439e83d708ae0acc0048001000a19fc11d93550aee169498f803529ad000e000800500064602011c3e308c20a940cb401da462093a001c023000600047a6852f003900a60fa83328047000484d8004803b00240018001000a19fc11f400380060102006c0730319000e0198001002e00747a2800d000601940e2844b00020014004801d0cfe106c44788931112222c0118f4b07e65844761842b000215a2011c045003b0f9cb70801c8007000ca7780450006485c01440038002003401194c1000a002433f9413111e224c89980370bb23d240018f4a806f00047a84023801a02ac46c8001000a002433f801d082a226441288932266223c1f38001000a005c0049777001a19fc0118f571eb2000e23d800309a5008e00b90071ffe4cac6108ebc803b0034055801c801b010401194ef001200040028043001a485c011c033001a0194afb811b009215cc8a59625038a066401b81db03520b0c8de8457041256c414b85b9004500de01b8044809300dc000804500923d24ab188911126461489980010b9501260008005001219fc7ee841b1122224c8c291332a9e047c75840458012000400280438cfe095a01bc00d023657dc032807b080a000400280090cfe08ec02583e700920ec41c982f3072a063c1d483ab0a6e480c2bb85a509220f5c0be837d006e1cf401ac0c7018a0ca45759197138a2d4a006c00d002e370c00080171e8a00040028017001219fc297826c805300040028017001219fc0fd826c803b00040028017001219fc136400d81020102004c017001a0024690400d802e00247ae8c65001a00740048017189206d200ec009008a00040028009002e370c00b8ee10ce60fd40f990c2801b00240008288801300340048d2a801b319402040098066007408d95f708120104006802900120932014c043003a01040068065006a22e420495f700fa046c034807d023600a201ac01d00820034021806729de000400280790476485c95081eb0d4a033c2628ad6801b0074020852f00860004002800900f2019400e800d117208fa006c0430002001411d801d0082002403c800d254207ac35281e68013007402083e72bee046c0048067004200d2033c043003a01041f3800905e6000400292511efe0744a3b40098002001400e80430082002403288b92d3e08fa004c00924a208fa004c04b07ce019420495f700fa046c11d83b120c60acca3a948d031e14dc9018577263e169422e849107ae00dc1be80c5018e1cf41948aeb232e4c2c270800916a5010e00e811b0086010403395f7034d019e00080050476006c2a9804b07ca019420495f700fa028c0844043803a0f9403284092bee01f408d82850082012c0219277257e03141134043808200742a984092bee01f408d8001000a4a84021806728ee006c33086870d0a2c1481a81950a29019e950867328ed010e00e80410002001408d8553254251dc24d84092bee01f4330810500e21fcc11c918507b611e49a2828e80670004019800480471b443c68022803b00047a7804300820004002801d257e08340008123000a019c84d8f4c80cf151420d8105113220940ba83612e4e3d4a021c0011e9e00040028257003b006c00e404180024604002401d8ce63d42006c04b0469002608d86610d0e19cc826916106d61c6414684df0fb900060218009002e3484020800d13d20002006c0091a4a010c033807707ee0024209889110e600340488d290a4219dc1c191df01e10036033807707ee0024209889110e64254020801d0019024603380770012517c4488873212a341a00ec1af1a0d0056205801c801b00340488014801b01dc1fb8009001a02ca048c67f00ee0fdc004841511221ffca508cc8802b01dc004801519b255e46b54077802a01dc00480410b12005c0048041000200540564089a39607141dd40798476198434380ce80ef08ec004833a80cf005469580098012010e11d8b91002b005c02180151a41010e632801b002a) (ReplayFast.packedGroup 6 0x1568898c4f0131014e01a836d00e61a641bd813f030e00a417095ab03e207f4026803381ce0524019404d801200ec0428801226604148dc8087039e00da01ac08f00ae305c04c8035091a0014aef836d014e04d43b580c12aea4bd491b8497105e054c9e7812d00a6013435080592d1d01360478029077604042388055009a03e202cc08f00ca102482a8719058608842bb8275075e06fc182801f041d015e34f80c9036100fe047807900a500d660b808f014e00140148099007e02a406d803525fe017201ac08f000a029c11d95df0d3208a4178840f009202640548029020a02ac00d8119023604a401f862b0f3a01948cb8089027e112c230889d0d761b2c21b808b006a1574295909510ee21ec8c3889f0ff605cc23a959b00e20b3c02c8057039e042c0a28b0a8157023c01480db007e10ac935889d089a484c02e40a9811e0264aef869904520bc42078049003612340028029105e03c498b80f72aea04c491b8065011249ac04580f9017601548b4810080eb023c06580f080cf023c36891a10ade47f2024c08f055a0ae40a9815c801f023c07f82290036103c06495df005204341b780e903e20474004808f0c5600a403a800f22e21ff4401887d2132019c024803700d2552402d83f90742175c17f406790fa00ec03a81cf0386039c054813b0156019c0958179106e552402d83f90742500c3a4841d0199047608c810101ee4a0c07c40e9811e08a400d802904ea0704074800f00ba016c08e400f8052050c8b888012266479c033800f00d103a608c80e901ee4a9c9d2411d801245948ed8162821b023c8f1815c81ff023c15b88f9031e0622064c08f00a2040c2c8810c80df0144081810c80a703240474025820a00a2002c08f0926055c2068197032a009400c806500c2048400e8229000a445402983b902da1a5c0368353023901b632d8657079616a41cc4053811e065c0ca806100ca124c00e800522fe1b2c35d9115081a055c11480a700360094ba6812300c6014c00c916d050206742c082530a121c6c478815d00da045c8f5803280db023c00e822904a61c6c014840d0076020c0cc8801013244cc1c9839700de01b41e59533038203fc32c827305dd06760478197003a1a5c0ca849302ae08a4012812105ee04720ccc82f11fe10cc074411d811e055c249840d22da0a040ee811c832f571c0474195811e0964114807282db023c03283b480ab0154acb416982d205b2007c52303f200ec9ee906f001e20020a4c12b0291064e33e95a6831f179c2c0418d831a2cd416c8a5c831b0b441698a7283171ba43ba4187814e023a0c1c01b09b601ca0c0c34f05f60d44052417f8b5205420bed4fb114a4caa0bcc5392bd100562b7801482ef0afc36040038b72000a028d5f700a101f603e855482c30ffc26583af07521584a68863b0ef20042085c10b249d056e085821e82b3042c10e4073821601ca089c787022903d607a811322fd02ee3b5956d2d060582047c10b011d02b605d81030159052623593a480f3002c03c40cb8016032a08fc02500320352067c10b003601ca066c5db0bba4f2a039c08f003b005c00e80a700e503260a0810301ed03060ac811880e70074039807b001603ca039c0c1019201cc095890500764e94400913323ca033402888032132577c03e814903aa10ac21f815b094a4ac458180768183002401480c1007604ac08293a51006461c0b7813f23d2325c96384792c5a57e2064c11f02060172060c0090256030406780738192040c03940cf80764e944008803120a44cc84c91e5015a03340ff94fa818300a4afb812b019e1034aef807d040a05dc9d28105100624148c380c102de08e409f8c9726cd05deafb840d2bbe01f423e93a5293a200c84c94fb085659d404c40cf8012033c01440778196040c03b40cf80764e8c4019187012e4cac05e401d802e028c6d58177016204dc528801d2a9e140c01480cf02f2010404d934d012d05e602780650b924c7c15983b10d4a4a840f58ad6803b007409380bc803b451c0f8807b005200740798041007a02f404d8179239d007608280f3008219a40e480bd02f2207c420801d02dd05e68c2913129f6329c83e41779b56037c04c400f801e44d2006c1c9007a44cc414800c82eb53a4b0441718d765b7a043c12b010d042e085823b0b8505b65208aa302da29e2085c0a302e227a4085417182e2005c623802882e3028c04c82f90215021e8748086823b0474090837305ad058e0a1917082bf158cb0682c1055e041a0add25d24bd039631580e4819f198487e80ce81b3429c06c40cf8476033a016c4cb005905461ed81de829f1254a4a414d87ae1dd20a4c54d088e550a06cc8e72a960362000c0010845051600088de82870004a8841418002409a09ec001204504ee0008c948267000460f412d8002326a094c00117d1047e0008e00823700045f54119800237fa08bc0011c0504460008c9e821b000464e410980021a2a080c001204103e60008f1a81ef00047fb40f380023da2078c001203903be000902881db00046fc40e980024052073c0012025038e000901881b700046fd40cd80023f0a065c001203d03260008d62818f000481540c580023132060c0011d4d02f60008e8e8177000476240b580023a02059c0011d7d02be0008ec6815b000475940ab8002)) (q (ReplayFast.packedGroup 6 0x176a8e80d6804300840474059a232023a02bc005157d0156a8e847280a700145a4404daa3a0992025d30b011d0126047800501bd0116aa7808e807f465c047403baa3a482201cd51d07ad00d600280b080670294047402f813e023a016c40f011d00ae00280ea804b54741be40238456023a00fc00506e1007600280a2803700140f54019800a0112009c0a1011d003e204808e8017019404740058016006c002803300e6577c04783e900fa00e45774005800a02f400c80968017003c04780f300260204005807a801f003c04d808f0052041400982290076007c09280831006461c8cb813f02dd003e04795df01e6004c0028029073620bc04c801d0266003ca4f974301660a2c05a401d8052004c01d801c803f001405e401d824a4c0200cc013024a00a401d8481236e051c0874013830e0022007c08f015a001604780a70012023c002800f026a571c00e400f811e007c00282290026003caef80230032018c030809d011e04bca6280b7081e4b1ca9a83c907b650d486982f70cbe0b0c2c090d701861ae48ff89288047023c00794c5092e001411687970a0a04bc00f82290036103c00995df07722a14b45809902be01fc02781770372152432f401f811e0014114801b0026003c0328259003e1414097802301320eec41796811509008e04795df0452103cafb804900ca09640af818500fd007e0028135011e08a40328259003b003c283801b0026305c06c8099077620bc08091eb01dd00160408013001e01cc09a800500461a8c00e8075003e141c072813d0e1e03645c1402380e600140078262803f49b40a0866b0201004e00f801300461a740478029000a01dc0c3802b007d008e047801f0026008c0078029000a141c03b8187005a0094015d3170181008e047800f009a031a00ec08f001e00bc0634013811e0194204801f0066007400795df005200142838187004658a4a3a83af076215c42bb85b3013200d43cc802b0096004c060882f026210f4222963b01de1b440db810505ca0232009d51d0025012ea8e80332bbe12f425d80e08057001400785070066577c0a781748047023c00e800f000a141c0c3801f00561a7464b80c102a604d40118099105e03ca015c08f000a43fc00e802b0096014c050848d02420c3c85f404b811e43fc9358153026a42fa015c08f000a43fc204801f00660074aef8049232e1184935815520aa012c2bb81e300a600aca49404baa3a023c00f80332bbe1024024919702aa415436586bb003a123415983b10096014c23f808b0ab9014e00780050a0e5822025c6bb003a003c00285070b9a1c7c17382752c1200ae1869396803f023c00782290d2e007c0328573232e07148508656803f007497a808f00561a5c114800f003a12340028053003e029c01483030a0e0b74025402b811e1a5c114840f001e0074246800500a6007c32d83cb0cae0bc4aef86e90b6a468405f8135272e06441868274803f434c015801e80a7023c00282290d2e103c00e800f00aa001400e80532d61012e7be8117262e012a02ac3cb0cb6434c97a4053801e141a00fd5fb011d0076002808f003e0072019c06f011d007e047801f2bbe103c114869705e2012401986570aea0da4aef8365058500ce04782290d2e0bc4007955f06d200ca026c103009500d604795df055208940f14033811e1cdcaef840f23fa1e3c2ba810c805f002c0774025801e012c016803e803f023c00785050b0e08ecaef80730c56103c00d82290d2e0bc40248033003e00949fc8a71149a29740178a74803f023c207818b0e5e007a017c3350f5e00ba019c08f2bbe01cc34b822905e2103c024801b001e14142c38029006a04140268033058a041c0c6404d811e577c34b822905e2103c0248587170629c408382df167e2c5a01ac3d905ba05c484b872f08c251c43ba86f314d100ce04780730452006c315800f0a0a00a411d80e31efa03bc084847b020a237441c8033028a1d2421a84a3115646349d280a7022d00ce11d8a73166a2c2427d833524662b6200fc5e90cb5003e04795df006a01cc34c822905e2103c024836d003e465c00796e303c203fcb8b400f811e00d40398229003e419c0319197030e1a640028033009a161c007404d811e00d4039840f0452001411d95df0d320bc4024836d0c56140c3ce804d15fa2ccc1a0810911ba20e40ac404d84760cdc0268b070212239486f816b06c6014c526404d866e08ec017804d02b620e4433816b0c8a29c4029c2c5020d01360d68ad709f605ac5384033811e007c1b68005006a01cc34c82290c56140c3ce823b155a2a8c54c8335006600be08488dd11ca20e486f815b054600ba019c08f006a01cc114801f232e0db40c386990b0e014c074401f811e00a401a8187027e007c019815500e6577c34c822905e2103c024801b00a65bf40e09717009a00240a181052d021fda029c02903e207f4026401f811e007c3b2875902aa577c01a80730d3208a4178840f009241547888067061a0c8c05f8306803f023c0aa836d2bbe00d4039869904520bc42078049000a140c1bd87e10f06014c82a8f11013a023c01a80730d3208a417895df081e01240aa90550e320b0c8be801f0e26019c05f810703e200140c38055038a49acb8c4055892a02fc365813f005211940a7842b00aa03b406d974500b9) (q (ReplayFast.packedGroup 5 0x485c0394001806a001c63280490132110c241921b0a364ee40f8802907d604e4023800300a200140168055033600040068ee9001203e40348679001646ec3fc88450fd23ad42cf80430ac2018485583ae801b007404a80070006014402381392772319402480992436110c24183eb000a00b402a819b000247bc28d8ccd03e200a400688431d6a003c128835b00260044015876b077242ac005943700ea155c37c83288027001c63280490132110c24191ef0006014402683b8801f012404c84430906198433c801100be03ba002c007000a53bc0204009a9de0062002c00718ca012404c84430906486c28d93b903e200a409c804700060144079807b0136007493085d9001e002c026800d2156025c46b8004800f033c00e80f3012a04dc03e8a510002451c0f883e70052000c33c809b0082003c005852300e600348dd88cf10861fe4ab8824f0fd2175c10980fd007600fc2b085b0800700741cd80070052020401a83e72dc2000409b83b9003629ec0018041002e049c9a680bd008a025a003c003010200d4039802d07ce060c02780290736001c09b8093078600242848015003e1ae436285e70ade14dc03394870a3200c4013817b0042004c068943928e20ca403a804500ba0d1c021934d1ef9004e016816901aa004c149865f009601e2010c0570622418406a401f8006020401a818307ce0e6c03980070052013c09b83c3001200542848093005a007c01080390bd2125c03b80250e72008c2158033007a015c0298b63005e41841738a8f071203ec0e48167006e03e43a38a74807b0ca494c8346806700a407180af02fa3df2017c05700c60c44abf8107023e00ca011d48d290e16e40bf4021803e013c1e1830b276210c4a4690ab017216e42d481510851007e02783c307ce00849d8843100d602e497c40158a1201cc01682af05761ad438287070222007c03383468013060c032869500de0054004922d00260bc200ac5e7002900261f38021005a013c9d88431291a01b4247806b252e00bc0118070800f02042978034800701fc0048081073607ec02093b903e204e40408443249247bc90d851b07c6013c014805b073607248a687f3104e001c14380dd0172000c03d80c5005a01540d94003a77207c4040921b0a3600a401e81c923de003442188cf0272110cb4b818301e60254334814b0326000c27f8090810302640248c65006901fe040803480fb012404c4079aa3a0d5203bd51d01a50016002816080a301440474003800a000a03ac181011d01c6a8e80f480df00140894067aa3a0532032c0050229018e00290f6802300140084001800a0002030d51d02c9) (ReplayFast.packedGroup 0 0xc04d80010132012400284f9006900160008099019e0122000c00100b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36247 : (runProg 6 (evenMask 217) (s36247,get4 s36247 0) p36247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h68 h72 h74 h80 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7786,(R u1 Z3 1)⟩,⟨Z1134,Z4608,Z1134,Z1134⟩,⟨(R u37 Z1973 37),Z6090,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2776 u38 38),(R Z7014 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5098,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6572 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2876,(R Z7312 u104 104),Z2876,Z2876⟩⟩,⟨⟨(R u16 Z570 16),Z3868,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u94 Z1529 94),(R Z5545 u36 36),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6775 u68 68),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7525,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z894,Z4304,Z894,Z894⟩,⟨Z1712,(R Z5843 u48 48),Z1712,Z1712⟩,⟨Z2644,(R Z6883 u68 68),Z2644,Z2644⟩,⟨Z3236,(R (R Z7628 u21 21) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3471,(R Z7812 u104 104),(R u65 Z23 65)⟩,⟨Z1180,Z4680,Z1180,Z1180⟩,⟨(R u121 Z2093 121),Z6270,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2801,Z7054,Z2801,Z2801⟩⟩,⟨⟨(R u72 Z334 72),Z3729,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1363 27),Z5255,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2348,Z6654,Z2348,Z2348⟩,⟨Z2903,Z7339,Z2903,Z2903⟩⟩,⟨⟨Z670,Z4052,Z670,Z670⟩,⟨(R u94 Z1545 94),(R Z5689 u48 48),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2553,(R (R (R Z6809 u21 21) u68 68) u85 85),Z2553,Z2553⟩,⟨(R Z3102 u108 108),Z7552,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z931,(R Z4396 u48 48),Z931,Z931⟩,⟨(R Z1788 u36 36),(R Z5956 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2672 u36 36),Z6927,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3266,Z7656,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,Z7845,(R u1 Z41 1)⟩,⟨Z1206,(R Z4930 u48 48),Z1206,Z1206⟩,⟨Z2160,(R (R Z6404 u21 21) u85 85),Z2160,Z2160⟩,⟨Z2831,(R (R Z7101 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨(R u74 Z486 74),Z3786,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1392 91),(R (R Z5375 u36 36) u48 48),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2377,Z6712,Z2377,Z2377⟩,⟨(R u121 Z2936 121),(R Z7372 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4120,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1570 27),Z5750,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2578,(R Z6839 u68 68),Z2578,Z2578⟩,⟨Z3155,(R (R Z7576 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z989,(R Z4476 u36 36),Z989,Z989⟩,⟨(R u37 Z1885 37),(R Z6006 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2689,(R (R Z6961 u21 21) u85 85),Z2689,Z2689⟩,⟨Z3296,Z7685,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1236,Z5011,Z1236,Z1236⟩,⟨(R Z2219 u108 108),Z6488,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2859,Z7136,Z2859,Z2859⟩⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,⟨(R u91 Z1424 91),Z5404,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,(R Z6734 u68 68),Z2415,Z2415⟩,⟨(R u57 Z2953 57),(R (R Z7492 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4244,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1626 16),(R Z5779 u36 36),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2594,(R (R Z6859 u68 68) u104 104),Z2594,Z2594⟩,⟨Z3195,(R (R Z7604 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z1028,Z4552,Z1028,Z1028⟩,⟨(R u101 Z1904 101),Z6062,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2729 101),Z6996,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3314,Z7759,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7790,(R u1 Z7 1)⟩,⟨(R u94 Z1138 94),Z4632,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1997 101),Z6098,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2781,Z7024,Z2781,Z2781⟩⟩,⟨⟨(R Z272 u38 38),Z3663,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1329 u30 30),(R Z5173 u48 48),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2307 101),Z6588,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2881,Z7318,Z2881,Z2881⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨(R u94 Z1533 94),(R Z5569 u48 48),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z6794 u68 68),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7531 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z904,Z4320,Z904,Z904⟩,⟨(R Z1737 u38 38),(R Z5850 u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2648,Z6892,Z2648,Z2648⟩,⟨Z3246,(R (R Z7632 u21 21) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7816 u104 104),(R u65 Z27 65)⟩,⟨Z1184,Z4696,Z1184,Z1184⟩,⟨Z2112,Z6354,Z2112,Z2112⟩,⟨Z2805,Z7065,Z2805,Z2805⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z3746,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1379 91),(R Z5292 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6664,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R Z2910 u104 104),Z7356,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z680,Z4074,Z680,Z680⟩,⟨(R u94 Z1549 94),Z5705,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2559,(R (R (R Z6814 u21 21) u68 68) u85 85),Z2559,Z2559⟩,⟨(R u57 Z3111 57),Z7558,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z935,Z4412,Z935,Z935⟩,⟨Z1813,(R (R (R Z5977 u21 21) u68 68) u85 85),Z1813,Z1813⟩,⟨Z2676,(R (R Z6946 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3273,(R Z7661 u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,Z7850,(R u65 Z67 65)⟩,⟨Z1214,(R Z4959 u48 48),Z1214,Z1214⟩,⟨(R Z2164 u108 108),(R (R Z6416 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2837,(R (R Z7106 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z496 74),Z3799,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1396 27),(R Z5379 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,(R (R (R Z6718 u21 21) u68 68) u85 85),Z2381,Z2381⟩,⟨(R u121 Z2941 121),Z7383,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4150 u36 36),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1584 91),(R Z5760 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,(R Z6844 u68 68),Z2582,Z2582⟩,⟨Z3175,(R (R Z7591 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z1001,Z4502,Z1001,Z1001⟩,⟨(R u101 Z1891 101),(R Z6026 u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2693,(R (R Z6966 u21 21) u85 85),Z2693,Z2693⟩,⟨Z3300,Z7737,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1241 72),(R Z5022 u48 48),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2226 44),(R Z6538 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2863,Z7158,Z2863,Z2863⟩⟩,⟨⟨Z534,Z3835,Z534,Z534⟩,⟨(R u91 Z1428 91),Z5412,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,(R Z6742 u68 68),Z2421,Z2421⟩,⟨(R u121 Z2973 121),(R (R Z7497 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4260,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u94 Z1643 94),(R Z5785 u36 36),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2616,(R Z6870 u68 68),Z2616,Z2616⟩,⟨(R u94 Z3199 94),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z1037,(R (R Z4563 u36 36) u48 48),Z1037,Z1037⟩,⟨(R u101 Z1939 101),(R Z6069 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2740 101),Z7000,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3326,Z7764,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R Z7803 u104 104),(R u1 Z11 1)⟩,⟨(R Z1144 u85 85),(R Z4656 u48 48),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u48 48),Z6115,(R (R (R Z2032 u36 36) u38 38) u48 48),(R (R (R Z2032 u36 36) u38 38) u48 48)⟩,⟨Z2792,Z7028,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z289 72),Z3690,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u94 Z1344 94),(R Z5177 u48 48),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2316 101),(R Z6608 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2887,(R (R Z7326 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨Z642,Z3881,Z642,Z642⟩,⟨(R u94 Z1537 94),(R Z5601 u48 48),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u121 Z2523 121),(R Z6800 u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3074,Z7537,Z3074,Z3074⟩⟩,⟨⟨Z909,Z4348,Z909,Z909⟩,⟨Z1752,Z5854,Z1752,Z1752⟩,⟨Z2654,Z6897,Z2654,Z2654⟩,⟨Z3257,Z7647,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3510,Z7835,(R u65 Z31 65)⟩,⟨(R Z1196 u85 85),Z4712,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2122,Z6368,Z2122,Z2122⟩,⟨Z2811,Z7086,Z2811,Z2811⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z3754,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1383 91),(R Z5296 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,Z6692,Z2362,Z2362⟩,⟨(R u57 Z2923 57),Z7360,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4093 u48 48),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1553,(R Z5732 u48 48),Z1553,Z1553⟩,⟨Z2564,(R Z6819 u68 68),Z2564,Z2564⟩,⟨(R u121 Z3136 121),Z7565,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u27 Z954 27),(R Z4432 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1847,(R Z5984 u68 68),Z1847,Z1847⟩,⟨Z2680,(R Z6951 u104 104),Z2680,Z2680⟩,⟨Z3282,Z7674,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1227 u8 8),Z4983,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2179 44),(R (R Z6434 u21 21) u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2845,Z7112,Z2845,Z2845⟩⟩,⟨⟨(R u74 Z501 74),Z3814,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1400 27),(R Z5390 u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2403 u48 48),(R (R Z6723 u68 68) u104 104),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R u121 Z2945 121),Z7387,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z750,(R Z4163 u48 48),Z750,Z750⟩,⟨(R u91 Z1591 91),(R (R Z5769 u36 36) u48 48),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2586,(R (R Z6848 u68 68) u104 104),Z2586,Z2586⟩,⟨(R Z3182 u30 30),(R (R Z7595 u21 21) u85 85),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z1008,Z4524,Z1008,Z1008⟩,⟨(R u101 Z1895 101),Z6038,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2697,(R (R Z6970 u21 21) u85 85),Z2697,Z2697⟩,⟨Z3304,(R Z7743 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3632,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u72 Z1246 72),(R Z5038 u48 48),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z6554,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨Z2868,Z7163,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z548 91),Z3854,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1447,(R Z5472 u36 36),Z1447,Z1447⟩,⟨Z2428,(R Z6765 u68 68),Z2428,Z2428⟩,⟨(R u121 Z2977 121),Z7503,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R Z4274 u36 36),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R Z1657 u80 80),(R Z5799 u48 48),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2623,(R Z6874 u68 68),Z2623,Z2623⟩,⟨(R u94 Z3203 94),(R (R Z7619 u21 21) u85 85),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z1095,(R Z4572 u36 36),Z1095,Z1095⟩,⟨(R u37 Z1959 37),Z6078,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2758,Z7005,Z2758,Z2758⟩,⟨Z3351,(R Z7770 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R Z7807 u104 104),(R u65 Z19 65)⟩,⟨(R Z1169 u21 21),(R Z4664 u48 48),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u48 48),Z6254,(R (R (R Z2036 u8 8) u36 36) u48 48),(R (R (R Z2036 u8 8) u36 36) u48 48)⟩,⟨Z2796,Z7033,Z2796,Z2796⟩⟩,⟨⟨(R Z323 u8 8),Z3696,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R Z5228 u48 48),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2325,(R Z6618 u104 104),Z2325,Z2325⟩,⟨Z2894,(R (R Z7330 u21 21) u85 85),Z2894,Z2894⟩⟩,⟨⟨Z656,Z3886,Z656,Z656⟩,⟨(R u94 Z1541 94),(R Z5637 u48 48),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2537,(R Z6804 u68 68),Z2537,Z2537⟩,⟨Z3096,(R Z7542 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z925,Z4368,Z925,Z925⟩,⟨Z1763,Z5870,Z1763,Z1763⟩,⟨Z2662,(R (R Z6919 u21 21) u85 85),Z2662,Z2662⟩,⟨Z3262,Z7651,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z7840,Z35⟩,⟨(R Z1200 u85 85),Z4728,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2134,Z6384,Z2134,Z2134⟩,⟨Z2824,Z7093,Z2824,Z2824⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3778,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1388 91),Z5323,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,Z6698,Z2369,Z2369⟩,⟨(R u121 Z2932 121),Z7366,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4107,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1560 27),(R Z5737 u48 48),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2571,(R Z6824 u68 68),Z2571,Z2571⟩,⟨(R u121 Z3143 121),(R (R Z7572 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4460,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5992 u68 68),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2685,Z6956,Z2685,Z2685⟩,⟨Z3292,Z7678,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1232,(R Z4995 u48 48),Z1232,Z1232⟩,⟨Z2209,Z6454,Z2209,Z2209⟩,⟨Z2855,Z7132,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z508 74),Z3823,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1404 27),(R Z5400 u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,(R Z6728 u68 68),Z2409,Z2409⟩,⟨(R u57 Z2949 57),Z7395,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z768,Z4188,Z768,Z768⟩,⟨(R u91 Z1598 91),(R Z5774 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2590,(R Z6853 u68 68),Z2590,Z2590⟩,⟨(R u94 Z3188 94),(R (R Z7600 u21 21) u85 85),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z1016,Z4539,Z1016,Z1016⟩,⟨(R u101 Z1899 101),Z6048,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2703 37),Z6979,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3309,Z7755,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3639,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5066 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,Z6562,Z2276,Z2276⟩,⟨Z2872,(R (R Z7307 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨(R u91 Z557 91),Z3861,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1483 94),Z5527,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2432,(R Z6770 u68 68),Z2432,Z2432⟩,⟨(R u121 Z2981 121),Z7509,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4288 u48 48),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5829,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2632,(R Z6879 u68 68),Z2632,Z2632⟩,⟨Z3219,(R (R Z7624 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z1114,(R Z4580 u36 36),Z1114,Z1114⟩,⟨(R u37 Z1969 37),Z6085,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2766,(R Z7010 u104 104),Z2766,Z2766⟩,⟨Z3357,(R Z7774 u104 104),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,Z7787,(R u1 Z4 1)⟩,⟨(R u94 Z1135 94),Z4612,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1974 37),Z6092,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2777 u38 38),(R Z7015 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3647,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5141 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2294 37),Z6578,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2877,Z7314,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z582 16),Z3873,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u94 Z1530 94),(R Z5546 u36 36),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6776 u68 68),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7526,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z896,Z4308,Z896,Z896⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5847 u48 48),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2645,Z6885,Z2645,Z2645⟩,⟨Z3239,(R (R Z7629 u21 21) u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3472,(R Z7813 u104 104),(R u65 Z24 65)⟩,⟨Z1181,Z4684,Z1181,Z1181⟩,⟨(R u121 Z2096 121),Z6282,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2802,Z7058,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z335 72),Z3742,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1364 27),(R Z5261 u48 48),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6658,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R Z2906 u104 104),Z7340,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z671,Z4060,Z671,Z671⟩,⟨(R u94 Z1546 94),(R Z5690 u48 48),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2554,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),Z2554,Z2554⟩,⟨(R Z3103 u108 108),Z7554,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z932,Z4400,Z932,Z932⟩,⟨Z1791,(R Z5966 u68 68),Z1791,Z1791⟩,⟨(R Z2673 u36 36),Z6928,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3268,Z7657,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,Z7846,(R u1 Z42 1)⟩,⟨Z1208,Z4933,Z1208,Z1208⟩,⟨(R u74 Z2161 74),(R (R Z6410 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2833,(R (R Z7103 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u74 Z489 74),Z3789,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1393 91),(R Z5376 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,(R Z6713 u68 68),Z2378,Z2378⟩,⟨(R u121 Z2938 121),(R Z7373 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4124,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1571 27),Z5751,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2579,(R (R Z6840 u68 68) u104 104),Z2579,Z2579⟩,⟨Z3158,(R (R Z7577 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z992,Z4484,Z992,Z992⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6008 u68 68),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2690,(R (R Z6962 u21 21) u85 85),Z2690,Z2690⟩,⟨Z3297,(R Z7733 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1237 72),(R (R Z5014 u36 36) u48 48),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2220 u108 108),Z6490,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2860,Z7141,Z2860,Z2860⟩⟩,⟨⟨(R u27 Z518 27),Z3830,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z5405,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2416,(R (R (R Z6735 u21 21) u68 68) u85 85),Z2416,Z2416⟩,⟨(R u57 Z2954 57),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4248,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1628 u30 30),(R Z5780 u36 36),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2600,(R (R Z6861 u68 68) u104 104),Z2600,Z2600⟩,⟨Z3196,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z1030,(R Z4556 u36 36),Z1030,Z1030⟩,⟨(R u101 Z1936 101),Z6063,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2732 101),Z6997,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3315,Z7760,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3384,Z7791,(R u1 Z8 1)⟩,⟨(R u94 Z1139 94),Z4636,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1998 101),Z6100,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2784,Z7025,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z284 72),Z3665,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z5174 u48 48),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u101 Z2310 101),Z6592,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2884,(R (R Z7322 u21 21) u85 85),Z2884,Z2884⟩⟩,⟨⟨Z621,Z3877,Z621,Z621⟩,⟨(R u94 Z1534 94),Z5573,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u57 Z2490 57),(R Z6796 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7533,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z905,Z4328,Z905,Z905⟩,⟨Z1749,(R Z5851 u48 48),Z1749,Z1749⟩,⟨Z2649,(R Z6893 u104 104),Z2649,Z2649⟩,⟨Z3247,Z7643,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7817 u104 104),(R u65 Z28 65)⟩,⟨Z1193,Z4700,Z1193,Z1193⟩,⟨Z2117,Z6362,Z2117,Z2117⟩,⟨Z2806,(R (R Z7082 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z3749,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R u91 Z1380 91),(R Z5293 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,Z6666,Z2356,Z2356⟩,⟨(R Z2911 u104 104),Z7357,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u16 Z686 16),Z4076,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u94 Z1550 94),(R (R Z5710 u36 36) u48 48),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2560,(R (R (R Z6815 u21 21) u68 68) u85 85),Z2560,Z2560⟩,⟨(R u57 Z3112 57),Z7559,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z936,Z4416,Z936,Z936⟩,⟨Z1814,(R (R (R Z5978 u21 21) u68 68) u85 85),Z1814,Z1814⟩,⟨Z2677,Z6947,Z2677,Z2677⟩,⟨Z3275,(R Z7663 u104 104),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7851,(R u65 Z68 65)⟩,⟨Z1216,Z4962,Z1216,Z1216⟩,⟨Z2170,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2170,Z2170⟩,⟨Z2839,Z7108,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z497 74),Z3810,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1397 27),(R Z5381 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,(R Z6719 u68 68),Z2382,Z2382⟩,⟨(R u121 Z2942 121),Z7384,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4152 u36 36),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1585 91),(R (R Z5761 u36 36) u48 48),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2583,(R Z6845 u68 68),Z2583,Z2583⟩,⟨Z3179,(R (R Z7592 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z1002,Z4504,Z1002,Z1002⟩,⟨(R u101 Z1892 101),(R Z6028 u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2694,(R (R Z6967 u21 21) u85 85),Z2694,Z2694⟩,⟨Z3301,Z7738,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3616,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u72 Z1243 72),(R Z5029 u48 48),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u44 Z2227 44),Z6546,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2864,Z7159,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z541 91),Z3837,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1429 91),(R Z5436 u48 48),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,(R Z6743 u68 68),Z2424,Z2424⟩,⟨(R u121 Z2974 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4264,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u94 Z1645 94),(R Z5788 u36 36),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2618,(R Z6871 u68 68),Z2618,Z2618⟩,⟨(R u94 Z3200 94),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R Z1038 u68 68),(R (R Z4564 u36 36) u48 48),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1940 101),(R Z6071 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2748 u85 85),(R Z7001 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3327,Z7765,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R Z7804 u104 104),(R u1 Z15 1)⟩,⟨Z1148,(R Z4657 u48 48),Z1148,Z1148⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R Z6118 u21 21) u85 85),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2793,Z7029,Z2793,Z2793⟩⟩,⟨⟨Z298,Z3691,Z298,Z298⟩,⟨(R u94 (R u74 Z1345 74) 94),Z5189,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨(R u101 Z2317 101),(R Z6613 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2889,(R (R Z7327 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨Z643,Z3882,Z643,Z643⟩,⟨(R u94 Z1538 94),(R (R Z5610 u36 36) u48 48),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2525 121),(R Z6801 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3089,Z7538,Z3089,Z3089⟩⟩,⟨⟨Z913,Z4356,Z913,Z913⟩,⟨Z1760,Z5857,Z1760,Z1760⟩,⟨Z2656,Z6898,Z2656,Z2656⟩,⟨Z3258,Z7648,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,Z7837,(R u65 Z32 65)⟩,⟨(R Z1197 u85 85),Z4716,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2128 44),(R Z6371 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2813,Z7090,Z2813,Z2813⟩⟩,⟨⟨Z406,Z3756,Z406,Z406⟩,⟨(R u91 Z1384 91),(R Z5297 u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2366,Z6693,Z2366,Z2366⟩,⟨(R u57 Z2929 57),(R Z7362 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4095 u48 48),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1554 27),(R Z5734 u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2567,(R Z6820 u68 68),Z2567,Z2567⟩,⟨(R u121 Z3137 121),(R (R Z7568 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z967 91),(R Z4444 u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5989 u68 68),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2681,Z6953,Z2681,Z2681⟩,⟨(R Z3285 u48 48),Z7675,(R Z3285 u48 48),(R Z3285 u48 48)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z1228,(R Z4984 u48 48),Z1228,Z1228⟩,⟨Z2181,(R (R Z6436 u21 21) u85 85),Z2181,Z2181⟩,⟨Z2850,Z7115,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z504 74),Z3816,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1401 27),Z5393,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2404 u48 48),(R Z6725 u68 68),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z2946,Z7389,Z2946,Z2946⟩⟩,⟨⟨Z761,(R Z4164 u48 48),Z761,Z761⟩,⟨(R u91 Z1592 91),(R (R Z5770 u36 36) u48 48),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2587,(R Z6850 u68 68),Z2587,Z2587⟩,⟨(R Z3183 u30 30),(R (R Z7596 u21 21) u85 85),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z1009,(R Z4528 u48 48),Z1009,Z1009⟩,⟨(R u101 Z1896 101),Z6040,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2698,Z6972,Z2698,Z2698⟩,⟨Z3306,(R Z7746 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3633,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u72 Z1247 72),(R Z5039 u48 48),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R u44 Z2246 44) u48 48),Z6556,(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,⟨Z2869,Z7167,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z550 91),Z3858,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5490 u48 48),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2429,(R (R (R Z6766 u21 21) u68 68) u85 85),Z2429,Z2429⟩,⟨(R u121 Z2978 121),(R Z7504 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R Z4276 u36 36),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1659,(R Z5817 u48 48),Z1659,Z1659⟩,⟨Z2626,(R Z6875 u68 68),Z2626,Z2626⟩,⟨(R u94 Z3204 94),(R (R Z7620 u21 21) u85 85),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z1107,(R Z4574 u36 36),Z1107,Z1107⟩,⟨(R u37 Z1960 37),Z6079,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2760,Z7006,Z2760,Z2760⟩,⟨Z3352,(R Z7771 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7808 u104 104),(R u65 Z20 65)⟩,⟨(R Z1170 u21 21),(R Z4668 u48 48),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),Z6258,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2797,Z7034,Z2797,Z2797⟩⟩,⟨⟨(R Z324 u8 8),Z3724,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u94 Z1351 94),(R Z5240 u48 48),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2329,(R Z6620 u104 104),Z2329,Z2329⟩,⟨Z2896,Z7333,Z2896,Z2896⟩⟩,⟨⟨Z665,Z3888,Z665,Z665⟩,⟨(R u94 Z1542 94),(R Z5671 u36 36),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,(R Z6805 u68 68),Z2541,Z2541⟩,⟨(R Z3099 u108 108),(R Z7543 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z927,Z4380,Z927,Z927⟩,⟨Z1765,Z5871,Z1765,Z1765⟩,⟨Z2665,Z6922,Z2665,Z2665⟩,⟨Z3263,(R Z7652 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,Z7841,(R u1 Z36 1)⟩,⟨Z1201,Z4732,Z1201,Z1201⟩,⟨Z2148,Z6388,Z2148,Z2148⟩,⟨Z2827,(R (R Z7097 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),Z5328,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2372,Z6700,Z2372,Z2372⟩,⟨(R u121 Z2933 121),Z7367,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4108,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u27 Z1564 27),Z5747,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2573,(R Z6825 u68 68),Z2573,Z2573⟩,⟨(R u121 Z3144 121),(R (R Z7573 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4464,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z5994 u68 68),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2686,Z6957,Z2686,Z2686⟩,⟨Z3293,Z7680,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u72 Z1233 72),Z4999,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2211,Z6456,Z2211,Z2211⟩,⟨Z2856,Z7133,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z509 74),Z3824,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1421 91),(R Z5401 u48 48),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,(R Z6729 u68 68),Z2411,Z2411⟩,⟨(R u57 Z2950 57),Z7396,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z770,Z4212,Z770,Z770⟩,⟨Z1606,(R Z5775 u36 36),Z1606,Z1606⟩,⟨Z2591,(R Z6855 u68 68),Z2591,Z2591⟩,⟨Z3192,(R (R Z7601 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z1019,Z4540,Z1019,Z1019⟩,⟨(R u101 Z1901 101),(R (R Z6050 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2706 37),Z6980,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3310,Z7756,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3641,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5078 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2278 37),Z6564,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2873,Z7308,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z558 91),Z3862,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),Z5529,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2433,(R (R Z6771 u68 68) u104 104),Z2433,Z2433⟩,⟨(R u121 Z2982 121),Z7510,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4292,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5839 u48 48),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2639,(R Z6880 u68 68),Z2639,Z2639⟩,⟨Z3232,(R (R Z7625 u21 21) u85 85),Z3232,Z3232⟩⟩,⟨⟨(R (R Z1117 u21 21) u30 30),(R Z4584 u36 36),(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u37 Z1970 37),Z6086,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2768,(R Z7011 u104 104),Z2768,Z2768⟩,⟨Z3359,(R Z7775 u104 104),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z7788,(R u1 Z5 1)⟩,⟨(R u94 Z1136 94),Z4616,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1995 101),Z6094,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2778 u38 38),Z7022,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3651,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5150 u36 36) u48 48),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2296 37),Z6582,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2878,Z7315,Z2878,Z2878⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3874,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u94 Z1531 94),(R Z5550 u36 36),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6777 u68 68),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7528,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z898,Z4312,Z898,Z898⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5848 u48 48),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2646,(R (R Z6888 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3240,(R (R Z7630 u21 21) u85 85),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3475,(R Z7814 u104 104),(R u65 Z25 65)⟩,⟨Z1182,Z4688,Z1182,Z1182⟩,⟨(R u121 Z2102 121),(R (R Z6350 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2803,Z7059,Z2803,Z2803⟩⟩,⟨⟨Z352,Z3743,Z352,Z352⟩,⟨(R u27 Z1377 27),(R (R Z5270 u36 36) u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6660,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R Z2908 u104 104),Z7353,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u16 Z673 16),Z4068,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1547 94),(R Z5691 u48 48),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2557,(R (R (R Z6812 u21 21) u68 68) u85 85),Z2557,Z2557⟩,⟨Z3105,Z7555,Z3105,Z3105⟩⟩,⟨⟨Z933,Z4404,Z933,Z933⟩,⟨Z1799,(R Z5968 u68 68),Z1799,Z1799⟩,⟨Z2674,Z6929,Z2674,Z2674⟩,⟨Z3269,Z7658,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,Z7848,(R u1 Z45 1)⟩,⟨Z1210,(R Z4945 u48 48),Z1210,Z1210⟩,⟨(R u74 Z2162 74),(R (R Z6412 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2834,(R (R Z7104 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z492 74),Z3792,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1394,(R Z5377 u36 36),Z1394,Z1394⟩,⟨Z2379,(R Z6715 u68 68),Z2379,Z2379⟩,⟨(R u121 Z2939 121),(R Z7375 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z727 16),Z4128,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1572 27),Z5752,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2580,(R Z6842 u68 68),Z2580,Z2580⟩,⟨Z3160,(R (R Z7588 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨Z995,(R Z4486 u48 48),Z995,Z995⟩,⟨(R u101 Z1889 101),(R Z6010 u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2691,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2691,Z2691⟩,⟨Z3298,Z7735,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1238,(R Z5017 u36 36),Z1238,Z1238⟩,⟨(R Z2221 u108 108),Z6534,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2861,Z7142,Z2861,Z2861⟩⟩,⟨⟨(R u27 Z522 27),Z3832,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),Z5408,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,(R Z6736 u68 68),Z2418,Z2418⟩,⟨(R u57 Z2955 57),(R (R Z7495 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4252,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u94 Z1634 94),(R Z5782 u36 36),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2604,(R (R Z6862 u68 68) u104 104),Z2604,Z2604⟩,⟨(R u94 Z3197 94),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z1033,(R Z4560 u36 36),Z1033,Z1033⟩,⟨(R u101 Z1937 101),Z6066,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2734 101),Z6998,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3316,Z7761,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3385,Z7792,(R u1 Z9 1)⟩,⟨Z1140,Z4640,Z1140,Z1140⟩,⟨(R u101 Z1999 101),Z6106,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2790,Z7026,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z285 72),Z3670,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1331 u10 10),(R Z5175 u48 48),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2311 101),Z6598,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2885,(R (R Z7323 u21 21) u85 85),Z2885,Z2885⟩⟩,⟨⟨Z622,Z3879,Z622,Z622⟩,⟨(R u94 Z1535 94),(R Z5591 u48 48),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u121 Z2516 121),(R Z6797 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3052,Z7534,Z3052,Z3052⟩⟩,⟨⟨Z906,(R Z4332 u36 36),Z906,Z906⟩,⟨Z1750,(R Z5852 u48 48),Z1750,Z1750⟩,⟨Z2651,Z6895,Z2651,Z2651⟩,⟨Z3251,(R Z7644 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3508,Z7833,(R u65 Z29 65)⟩,⟨Z1194,Z4704,Z1194,Z1194⟩,⟨(R u44 Z2118 44),Z6364,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2808,Z7083,Z2808,Z2808⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3750,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u91 Z1381 91),(R Z5294 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,Z6670,Z2358,Z2358⟩,⟨(R u57 Z2915 57),Z7358,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4080,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u94 Z1551 94),(R Z5712 u36 36),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2562,(R (R (R Z6816 u21 21) u68 68) u85 85),Z2562,Z2562⟩,⟨(R u57 Z3118 57),Z7561,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4420,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1815,(R (R (R Z5979 u21 21) u68 68) u85 85),Z1815,Z1815⟩,⟨Z2678,Z6949,Z2678,Z2678⟩,⟨Z3277,(R Z7665 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3568,Z7852,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1219,(R Z4972 u48 48),Z1219,Z1219⟩,⟨(R u44 Z2175 44),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2840,Z7109,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z498 74),Z3811,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1398 27),(R Z5383 u48 48),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2394,(R Z6721 u68 68),Z2394,Z2394⟩,⟨(R u121 Z2943 121),Z7385,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4156,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1586 91),(R Z5767 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2584,(R Z6846 u68 68),Z2584,Z2584⟩,⟨(R Z3180 u30 30),(R (R Z7593 u21 21) u85 85),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z1003,(R Z4516 u36 36),Z1003,Z1003⟩,⟨(R u101 Z1893 101),Z6030,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2695,(R (R Z6968 u21 21) u85 85),Z2695,Z2695⟩,⟨Z3302,Z7739,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3619,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u72 Z1244 72),(R Z5036 u48 48),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 Z2233 44),Z6550,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2865,Z7160,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z544 91),Z3839,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),(R Z5457 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2425,(R Z6744 u68 68),Z2425,Z2425⟩,⟨(R u121 Z2975 121),(R (R Z7499 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4268,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u94 Z1647 94),(R Z5789 u48 48),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2619,(R Z6872 u68 68),Z2619,Z2619⟩,⟨Z3201,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z1040 u68 68),(R Z4568 u36 36),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1941 101),(R Z6072 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,Z7003,Z2753,Z2753⟩,⟨Z3339,Z7766,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R Z7805 u104 104),(R u1 Z16 1)⟩,⟨Z1158,(R Z4659 u48 48),Z1158,Z1158⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6148,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2794,Z7031,Z2794,Z2794⟩⟩,⟨⟨Z300,Z3692,Z300,Z300⟩,⟨(R u74 Z1347 74),Z5196,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2320 101),(R Z6615 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2890,(R (R Z7328 u21 21) u85 85),Z2890,Z2890⟩⟩,⟨⟨Z644,Z3883,Z644,Z644⟩,⟨(R u94 Z1539 94),(R Z5616 u36 36),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u121 Z2529 121),(R Z6802 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3091,(R Z7540 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z918,Z4360,Z918,Z918⟩,⟨Z1761,Z5863,Z1761,Z1761⟩,⟨Z2658,Z6899,Z2658,Z2658⟩,⟨Z3259,Z7649,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3515,Z7838,(R u65 Z33 65)⟩,⟨(R Z1198 u85 85),Z4720,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2129 44),Z6380,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2815,Z7091,Z2815,Z2815⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3757,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1385 91),Z5309,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z6695,Z2367,Z2367⟩,⟨(R u121 Z2930 121),Z7364,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4104,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1558 27),(R Z5735 u48 48),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2568,(R (R Z6821 u68 68) u104 104),Z2568,Z2568⟩,⟨(R u121 Z3138 121),(R (R Z7569 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z971 91),Z4448,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5990 u68 68),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2682,Z6954,Z2682,Z2682⟩,⟨(R Z3288 u48 48),Z7676,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z1230 72),Z4988,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2196,(R (R Z6438 u21 21) u85 85),Z2196,Z2196⟩,⟨Z2853,Z7128,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z506 74),Z3817,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1402 27),(R Z5397 u48 48),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2406 u48 48),(R Z6726 u68 68),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R u57 Z2947 57),Z7392,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z764,Z4180,Z764,Z764⟩,⟨(R u91 Z1596 91),(R (R Z5771 u36 36) u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2588,(R Z6851 u68 68),Z2588,Z2588⟩,⟨(R Z3184 u30 30),(R (R (R Z7597 u21 21) u85 85) u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z1010,Z4532,Z1010,Z1010⟩,⟨(R u101 Z1897 101),Z6045,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2699,Z6973,Z2699,Z2699⟩,⟨Z3307,(R Z7747 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3635,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1249,(R Z5040 u48 48),Z1249,Z1249⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6558,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨Z2870,Z7168,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z554 91),Z3859,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1470 u30 30),(R Z5493 u48 48),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2430,(R Z6767 u68 68),Z2430,Z2430⟩,⟨(R u121 Z2979 121),Z7506,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4280,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5819 u48 48),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2627,(R Z6876 u68 68),Z2627,Z2627⟩,⟨Z3205,(R (R Z7621 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z1108,(R Z4576 u36 36),Z1108,Z1108⟩,⟨(R u37 Z1961 37),Z6080,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2762,Z7007,Z2762,Z2762⟩,⟨Z3353,(R Z7772 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R Z7809 u104 104),(R u65 Z21 65)⟩,⟨(R Z1172 u21 21),(R Z4672 u48 48),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u57 Z2067 57),Z6260,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2798,Z7035,Z2798,Z2798⟩⟩,⟨⟨(R u72 Z331 72),Z3726,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z5251 u48 48),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2336,(R Z6624 u104 104),Z2336,Z2336⟩,⟨Z2898,Z7334,Z2898,Z2898⟩⟩,⟨⟨Z666,Z3891,Z666,Z666⟩,⟨(R u94 Z1543 94),(R Z5680 u48 48),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2547,(R (R (R Z6806 u21 21) u68 68) u85 85),Z2547,Z2547⟩,⟨Z3100,(R Z7544 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z929,(R Z4384 u36 36),Z929,Z929⟩,⟨(R Z1786 u36 36),Z5872,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6923,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3264,Z7654,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3539,Z7843,(R u1 Z38 1)⟩,⟨Z1202,(R Z4914 u48 48),Z1202,Z1202⟩,⟨(R u74 Z2150 74),Z6392,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2829,(R (R Z7098 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z447 65),Z3783,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),(R Z5356 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z6701,Z2374,Z2374⟩,⟨(R u121 Z2934 121),Z7368,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4112,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1565 27),Z5748,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,(R Z6826 u68 68),Z2574,Z2574⟩,⟨(R u121 Z3149 121),(R (R Z7574 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4468,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),(R Z5996 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2687,Z6958,Z2687,Z2687⟩,⟨Z3294,Z7682,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1234,(R Z5005 u48 48),Z1234,Z1234⟩,⟨Z2214,Z6460,Z2214,Z2214⟩,⟨Z2857,Z7134,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z510 74),Z3826,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1422 91),(R Z5402 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,(R Z6730 u68 68),Z2412,Z2412⟩,⟨(R u57 Z2951 57),(R (R Z7489 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4216 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1616 16),(R Z5776 u36 36),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2592,(R (R Z6857 u68 68) u104 104),Z2592,Z2592⟩,⟨(R u94 Z3193 94),(R (R Z7602 u21 21) u85 85),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z1022,Z4544,Z1022,Z1022⟩,⟨(R u101 Z1902 101),(R (R Z6052 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2708 37),Z6992,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3312,Z7757,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3642,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5081 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),Z6566,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2874,Z7310,Z2874,Z2874⟩⟩,⟨⟨Z560,Z3864,Z560,Z560⟩,⟨(R u94 Z1527 94),(R Z5535 u48 48),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2434,(R Z6773 u68 68),Z2434,Z2434⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7522,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4296,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5840 u48 48),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2641,(R Z6881 u68 68),Z2641,Z2641⟩,⟨Z3233,(R (R Z7626 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u94 Z1132 94),(R Z4588 u36 36),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1971 37),Z6087,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2771,(R Z7012 u104 104),Z2771,Z2771⟩,⟨Z3372,Z7784,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,Z7789,(R u1 Z6 1)⟩,⟨Z1137,(R Z4621 u48 48),Z1137,Z1137⟩,⟨(R u101 Z1996 101),Z6096,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2779 u38 38),Z7023,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3661,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1307,(R Z5156 u36 36),Z1307,Z1307⟩,⟨(R u101 Z2304 101),Z6584,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2879,Z7317,Z2879,Z2879⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z3875,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u94 Z1532 94),(R Z5568 u48 48),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z6793 u21 21) u68 68) u85 85),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7529,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z901,Z4316,Z901,Z901⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5849 u48 48),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,Z6891,Z2647,Z2647⟩,⟨Z3245,(R (R Z7631 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7815 u104 104),(R u65 Z26 65)⟩,⟨Z1183,Z4692,Z1183,Z1183⟩,⟨(R u121 Z2106 121),(R (R Z6352 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2804,Z7064,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z382 72),Z3745,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1378 91),(R Z5276 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6662,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R Z2909 u104 104),(R Z7354 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u16 Z675 16),Z4072,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1548 94),Z5699,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2558,(R (R (R Z6813 u21 21) u68 68) u85 85),Z2558,Z2558⟩,⟨(R u57 Z3106 57),Z7556,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z934,Z4408,Z934,Z934⟩,⟨Z1812,(R Z5976 u68 68),Z1812,Z1812⟩,⟨Z2675,Z6930,Z2675,Z2675⟩,⟨Z3271,Z7659,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3563,Z7849,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1212,Z4948,Z1212,Z1212⟩,⟨(R u74 Z2163 74),(R (R Z6414 u21 21) u85 85),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2836,(R (R Z7105 u21 21) u85 85),Z2836,Z2836⟩⟩,⟨⟨(R u74 Z495 74),Z3793,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1395 27),(R Z5378 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,(R Z6717 u68 68),Z2380,Z2380⟩,⟨(R u121 Z2940 121),(R Z7376 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4148,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1580 91),(R (R Z5754 u36 36) u48 48),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2581,(R Z6843 u68 68),Z2581,Z2581⟩,⟨Z3172,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z999,(R Z4488 u48 48),Z999,Z999⟩,⟨(R u101 Z1890 101),(R Z6020 u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2692,(R (R Z6965 u21 21) u85 85),Z2692,Z2692⟩,⟨Z3299,Z7736,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1239 72),(R Z5020 u36 36),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2222,Z6536,Z2222,Z2222⟩,⟨Z2862,(R Z7146 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u27 Z531 27),Z3833,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),Z5409,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,(R Z6738 u68 68),Z2420,Z2420⟩,⟨(R u57 Z2956 57),(R (R Z7496 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z778 16),Z4256,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1641,(R Z5783 u36 36),Z1641,Z1641⟩,⟨Z2613,(R Z6869 u68 68),Z2613,Z2613⟩,⟨Z3198,(R (R (R Z7608 u21 21) u85 85) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z1036 u68 68),(R (R Z4561 u36 36) u48 48),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1938 101),Z6068,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 Z2738 101),Z6999,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3322,Z7763,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3386,Z7793,(R u1 Z10 1)⟩,⟨(R u94 Z1141 94),(R Z4652 u48 48),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z2000 101),Z6113,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2791,Z7027,Z2791,Z2791⟩⟩,⟨⟨(R u72 Z287 72),Z3689,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1332 u10 10) u30 30),(R Z5176 u48 48),(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨(R u101 Z2313 101),Z6600,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2886,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2886,Z2886⟩⟩,⟨⟨Z640,Z3880,Z640,Z640⟩,⟨(R u94 Z1536 94),Z5595,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2519 121),(R (R Z6798 u68 68) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u44 Z3069 44),Z7536,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z908,(R Z4344 u48 48),Z908,Z908⟩,⟨Z1751,Z5853,Z1751,Z1751⟩,⟨Z2652,Z6896,Z2652,Z2652⟩,⟨Z3252,Z7646,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3509,Z7834,(R u65 Z30 65)⟩,⟨(R Z1195 u85 85),Z4708,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2119 44),Z6366,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2810,Z7085,Z2810,Z2810⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z3752,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1382 91),(R Z5295 u48 48),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,Z6684,Z2361,Z2361⟩,⟨(R u57 Z2916 57),Z7359,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R Z4084 u36 36),(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 Z1552 94),(R Z5716 u36 36),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2563,(R (R (R Z6817 u21 21) u68 68) u85 85),Z2563,Z2563⟩,⟨(R u121 Z3132 121),Z7564,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4428,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1817,(R (R (R Z5980 u21 21) u68 68) u85 85),Z1817,Z1817⟩,⟨Z2679,Z6950,Z2679,Z2679⟩,⟨Z3279,Z7673,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3570,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1224 u8 8),Z4979,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2177 44),(R (R Z6426 u21 21) u85 85),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2841,(R Z7110 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z500 74),Z3813,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1399 27),Z5386,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R Z6722 u68 68),Z2401,Z2401⟩,⟨(R u121 Z2944 121),Z7386,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z739,Z4160,Z739,Z739⟩,⟨(R u91 Z1590 91),(R (R Z5768 u36 36) u48 48),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,(R Z6847 u68 68),Z2585,Z2585⟩,⟨(R Z3181 u30 30),(R (R Z7594 u21 21) u85 85),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z1005,Z4520,Z1005,Z1005⟩,⟨(R u101 Z1894 101),Z6032,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2696,(R (R Z6969 u21 21) u85 85),Z2696,Z2696⟩,⟨Z3303,(R Z7742 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3620,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1245,(R Z5037 u48 48),Z1245,Z1245⟩,⟨(R u44 Z2239 44),Z6552,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2867,Z7161,Z2867,Z2867⟩⟩,⟨⟨(R u91 Z546 91),Z3841,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1446,(R Z5468 u36 36),Z1446,Z1446⟩,⟨Z2427,(R Z6745 u68 68),Z2427,Z2427⟩,⟨(R u121 Z2976 121),Z7502,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4272,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1650,(R Z5798 u48 48),Z1650,Z1650⟩,⟨Z2621,(R Z6873 u68 68),Z2621,Z2621⟩,⟨(R u94 Z3202 94),(R (R Z7618 u21 21) u85 85),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R Z1041 u68 68),(R Z4570 u36 36),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1957 u104 104),Z6077,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2755,Z7004,Z2755,Z2755⟩,⟨Z3341,Z7767,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R Z7806 u104 104),(R u1 Z18 1)⟩,⟨Z1167,(R Z4660 u48 48),Z1167,Z1167⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R Z6242 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨Z2795,Z7032,Z2795,Z2795⟩⟩,⟨⟨(R Z322 u8 8),Z3694,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1348,(R Z5201 u48 48),Z1348,Z1348⟩,⟨(R u101 Z2322 101),(R Z6616 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2892,(R (R Z7329 u21 21) u85 85),Z2892,Z2892⟩⟩,⟨⟨Z647,Z3884,Z647,Z647⟩,⟨(R u94 Z1540 94),(R Z5634 u48 48),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u121 Z2532 121),(R Z6803 u68 68),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3093,(R Z7541 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z922,Z4364,Z922,Z922⟩,⟨Z1762,Z5869,Z1762,Z1762⟩,⟨Z2660,Z6918,Z2660,Z2660⟩,⟨Z3260,Z7650,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,Z7839,(R u65 Z34 65)⟩,⟨Z1199,Z4724,Z1199,Z1199⟩,⟨(R u44 Z2131 44),Z6382,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2819,Z7092,Z2819,Z2819⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3776,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1387 91),(R Z5320 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z6696,Z2368,Z2368⟩,⟨(R u121 Z2931 121),Z7365,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4105,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u27 Z1559 27),(R Z5736 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2570,(R Z6823 u68 68),Z2570,Z2570⟩,⟨(R u121 Z3142 121),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z973 91),Z4456,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5991 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2684,Z6955,Z2684,Z2684⟩,⟨Z3291,Z7677,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3577,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1231,(R Z4992 u36 36),Z1231,Z1231⟩,⟨Z2207,(R (R Z6442 u21 21) u85 85),Z2207,Z2207⟩,⟨Z2854,Z7131,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z507 74),Z3821,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1403 27),(R Z5399 u48 48),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2407 u48 48),(R Z6727 u68 68),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R u57 Z2948 57),Z7393,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z765,Z4184,Z765,Z765⟩,⟨(R u91 Z1597 91),(R (R Z5773 u36 36) u48 48),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2589,(R Z6852 u68 68),Z2589,Z2589⟩,⟨Z3187,(R (R Z7599 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z1011,Z4536,Z1011,Z1011⟩,⟨(R u101 Z1898 101),Z6046,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2700,Z6978,Z2700,Z2700⟩,⟨Z3308,Z7754,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3637,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5041 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z6560,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨Z2871,Z7170,Z2871,Z2871⟩⟩,⟨⟨(R u91 Z555 91),Z3860,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1476 94),(R Z5525 u48 48),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2431,(R Z6769 u68 68),Z2431,Z2431⟩,⟨(R u121 Z2980 121),Z7507,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4284,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5820 u48 48),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2630,(R Z6878 u68 68),Z2630,Z2630⟩,⟨Z3211,(R (R Z7623 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z1111,(R Z4578 u36 36),Z1111,Z1111⟩,⟨(R u37 Z1962 37),Z6082,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2764,Z7008,Z2764,Z2764⟩,⟨Z3355,(R Z7773 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R Z7810 u104 104),(R u65 Z22 65)⟩,⟨Z1173,Z4676,Z1173,Z1173⟩,⟨(R u57 Z2070 57),(R Z6264 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2800,Z7036,Z2800,Z2800⟩⟩,⟨⟨(R u72 Z332 72),Z3727,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u74 Z1353 74),Z5253,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2339,(R Z6628 u104 104),Z2339,Z2339⟩,⟨Z2900,(R Z7335 u104 104),Z2900,Z2900⟩⟩,⟨⟨Z669,(R Z3934 u36 36),Z669,Z669⟩,⟨(R u94 Z1544 94),(R Z5688 u48 48),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2548,(R (R (R Z6808 u21 21) u68 68) u85 85),Z2548,Z2548⟩,⟨(R Z3101 u108 108),(R Z7545 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z930,Z4392,Z930,Z930⟩,⟨(R Z1787 u36 36),(R Z5954 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),Z6926,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3265,Z7655,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,Z7844,(R u1 Z39 1)⟩,⟨Z1203,Z4917,Z1203,Z1203⟩,⟨(R u74 Z2152 74),(R (R Z6402 u21 21) u85 85),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2830,(R (R (R Z7099 u21 21) u85 85) u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z450 65),Z3784,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),Z5358,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2376,Z6708,Z2376,Z2376⟩,⟨(R u121 Z2935 121),(R Z7371 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,Z4116,Z724,Z724⟩,⟨(R u27 Z1566 27),Z5749,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2577,(R Z6827 u68 68),Z2577,Z2577⟩,⟨(R u121 Z3150 121),(R (R Z7575 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z985,Z4472,Z985,Z985⟩,⟨(R u37 Z1880 37),(R (R Z5998 u68 68) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2688,(R (R Z6959 u21 21) u85 85),Z2688,Z2688⟩,⟨Z3295,Z7683,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u72 Z1235 72),Z5008,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2217 u108 108),Z6484,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2858,Z7135,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z511 74),Z3828,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1423 91),Z5403,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R Z6732 u68 68),Z2414,Z2414⟩,⟨(R u57 Z2952 57),(R (R Z7491 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4240,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1625 16),(R Z5778 u36 36),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2593,(R (R Z6858 u68 68) u104 104),Z2593,Z2593⟩,⟨(R u94 Z3194 94),(R (R Z7603 u21 21) u85 85),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z1026,Z4548,Z1026,Z1026⟩,⟨(R u101 Z1903 101),Z6061,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2714 37),Z6995,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3313,Z7758,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3644,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5084,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2290 37),(R Z6570 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2875,Z7311,Z2875,Z2875⟩⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,⟨(R u94 Z1528 94),(R (R Z5544 u36 36) u48 48),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2464,(R Z6774 u68 68),Z2464,Z2464⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7523 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z883,Z4300,Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5842 u48 48),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2642,(R Z6882 u68 68),Z2642,Z2642⟩,⟨Z3234,(R (R Z7627 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z1133,Z4604,Z1133,Z1133⟩,⟨(R u37 Z1972 37),Z6088,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2774 u38 38),(R Z7013 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3373,Z7785,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36247 ok36247)
