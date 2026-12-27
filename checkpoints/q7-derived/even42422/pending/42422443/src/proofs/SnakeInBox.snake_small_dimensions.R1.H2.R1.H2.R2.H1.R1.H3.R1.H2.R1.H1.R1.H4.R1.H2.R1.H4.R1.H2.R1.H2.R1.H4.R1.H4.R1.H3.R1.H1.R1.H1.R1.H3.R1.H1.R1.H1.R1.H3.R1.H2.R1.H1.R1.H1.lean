import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s19098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117018065000661092) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 1117018065336205412) (lf 11745435815) (lf 11745435815)) (lf 1794139) (lf 1139548161054703836)) (node (node (lf 774704907479523460) (lf 1117018061578109028) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403519221927) (lf 127552744914956) (lf 131403519221927) (lf 131403519221927)) (lf 1153045214564941984) (lf 3359031)) (node (node (lf 31338296188937) (lf 1080959578549895196) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416622761) (lf 140747824168986) (lf 12416622761) (lf 12416622761)) (lf 1941739) (lf 138551552508028)) (node (node (lf 18144022421519) (lf 8412490009113151242280) (lf 18144022421519) (lf 18144022421519)) (lf 141300197695649) (lf 137455329886418) (lf 878307492130979886))) (node (node (node (lf 873787397950718084) (lf 783712106733486108) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582280) (lf 78074452492296) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 68725987057749) (lf 1148555359906676926)) (node (node (lf 79724190736521) (lf 8486313005409049673752) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524526737) (lf 8781442890692871716878) (lf 97318524526737) (lf 97318524526737)) (lf 134155989721314) (lf 3473751)) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389140539) (lf 127555160834096) (lf 8389140539) (lf 8389140539)) (lf 9298240007368016167084) (lf 878294296783290396)) (node (node (lf 8191210140627843104918) (lf 1117002670025932840) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15570903176) (lf 16980549845) (lf 1116999922052169780))) (node (node (node (lf 319495) (lf 1134993977180651550) (lf 319495) (lf 319495)) (node (lf 128654538801314) (lf 120955406614536) (lf 128654538801314) (lf 128654538801314)) (lf 9298167940976811278492) (lf 141304359002305)) (node (node (lf 10134659219) (lf 6346391615862070296604) (lf 10134659219) (lf 10134659219)) (node (lf 132503030800529) (lf 8781343814799604269076) (lf 132503030800529) (lf 132503030800529)) (lf 66527500755045) (lf 3375481)) (node (node (lf 51129505521691) (lf 9298167905236374257692) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564735) (lf 2097280) (lf 1564735) (lf 1564735)) (lf 140203773485231) (lf 963877533244899358)) (node (node (lf 106113677910161) (lf 8486529189186280128556) (lf 106113677910161) (lf 106113677910161)) (lf 15906611405) (lf 140754200363192) (lf 1008913531800387648))) (node (node (node (lf 110512261243017) (lf 1135012668878323776) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218125) (lf 8117261023746805940236) (lf 15906218125) (lf 15906218125)) (lf 9371954918371161129118) (lf 9482770506747171700960)) (node (node (lf 6641530511650192507012) (lf 8486258964412544385052) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1396149973103722518) (lf 8707863083279293595668) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 128108474212521) (lf 107212853870620)) (node (node (lf 121506840682651) (lf 6862945487022662680606) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819226783) (lf 129757136912476) (lf 12819226783) (lf 12819226783)) (lf 132507057856689) (lf 131954482937896)) (node (node (lf 1335331) (lf 7822284277342989189172) (lf 1335331) (lf 1335331)) (lf 1531287650685304852) (lf 70926889607277) (lf 131955624009812)))) (node (node (node (node (lf 286739) (lf 1117019164512288870) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 136355549610104) (lf 11745419399) (lf 11745419399)) (lf 6376087579) (lf 14093889002893577404510)) (node (node (lf 918828892453707908) (lf 6862891440528599253016) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452263) (lf 9445777877827245113356) (lf 16040452263) (lf 16040452263)) (lf 7181492323) (lf 3506487)) (node (node (lf 84122774184073) (lf 7896017197248293535772) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 8707655924293503942688) (lf 12953526425) (lf 12953526425)) (lf 1941613) (lf 878294296514854936)) (node (node (lf 52228882915343) (lf 6862999535715749363752) (lf 52228882915343) (lf 52228882915343)) (lf 1153027620231119008) (lf 8121131093) (lf 1035935128356700206))) (node (node (node (lf 73733) (lf 954848892573876252) (lf 73733) (lf 73733)) (node (lf 101716705222793) (lf 6493920521460625080328) (lf 101716705222793) (lf 101716705222793)) (lf 558499136593936468) (lf 70927023841345)) (node (node (lf 97316511015049) (lf 8412553050711841521688) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030849705) (lf 127552879132686) (lf 132503030849705) (lf 132503030849705)) (lf 7449944167) (lf 3514795)) (node (node (lf 120407194837147) (lf 131954818383900) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389091373) (lf 122057602613296) (lf 8389091373) (lf 8389091373)) (lf 9298240007367613317292) (lf 109964250284060)) (node (node (lf 35736342749209) (lf 1080990365681238056) (lf 35736342749209) (lf 35736342749209)) (lf 7114276874) (lf 16443416757) (lf 109964250529850))) (node (node (node (lf 10134610055) (lf 1026913083681701928) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 130851011411976) (lf 1417261) (lf 1417261)) (lf 53332690034775) (lf 141304358904001)) (node (node (lf 1220629) (lf 7895918118056491204636) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 8191147083631627206676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 57731206381608) (lf 3473785)) (node (node (lf 6241361947) (lf 9150611967044938924060) (lf 6241361947) (lf 6241361947)) (node (lf 4228341791) (lf 130856648556636) (lf 4228341791) (lf 4228341791)) (lf 9372026984762366017710) (lf 1144021518340046878)) (node (node (lf 106113677893785) (lf 9372080991117006307372) (lf 106113677893785) (lf 106113677893785)) (lf 16040845519) (lf 8523833403) (lf 1116999922857476160))) (node (node (node (lf 7379454317793767399558) (lf 125357748519012) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941189316623) (lf 87970325725196) (lf 26941189316623) (lf 26941189316623)) (lf 53332690051105) (lf 9482761497348356702400)) (node (node (lf 2080579607) (lf 6420241642551826022428) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 8117288053041151606810) (lf 1564839) (lf 1564839)) (lf 136904835670185) (lf 107214061830190)) (node (node (lf 88521223348365) (lf 9371720695450234617886) (lf 88521223348365) (lf 88521223348365)) (lf 4362592305) (lf 1153054011731837104) (lf 878300894926897196)) (node (node (lf 6778363945) (lf 1117002671233892410) (lf 6778363945) (lf 6778363945)) (lf 134155184283858) (lf 8389501021) (lf 1008923977362178134)))) (node (node (node (node (lf 1335429) (lf 138554572824700) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1080990369707769956) (lf 1384489) (lf 1384489)) (lf 16846135515) (lf 141304358985951)) (node (node (lf 25290780827658) (lf 9297861658262689251352) (lf 25290780827658) (lf 25290780827658)) (node (lf 8781505959783715618958) (lf 84671925010446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1876069) (lf 3440961)) (node (node (lf 101715094446217) (lf 900822190524940316) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 120957017227296) (lf 1531963) (lf 1531963)) (lf 558506284292014124) (lf 878307490654584856)) (node (node (lf 122606352326811) (lf 8264979106917989695528) (lf 122606352326811) (lf 122606352326811)) (lf 1728707) (lf 8389566517) (lf 878304193998700596))) (node (node (node (lf 9463472261) (lf 1116978479159509020) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802173576) (lf 8781316786604770230280) (lf 828759099802173576) (lf 828759099802173576)) (lf 139103322218709) (lf 70926889590881)) (node (node (lf 97317584773261) (lf 7822284261949826400280) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751766697) (lf 120955809267726) (lf 106114751766697) (lf 106114751766697)) (lf 13208364209916567371814) (lf 3424615)) (node (node (lf 981871590655615122) (lf 8412670146501176623132) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8389140533) (lf 140749300564016) (lf 8389140533) (lf 8389140533)) (lf 69276682502246) (lf 1035935127148740636)) (node (node (lf 53330676293661) (lf 9150449846254446313516) (lf 53330676293661) (lf 53330676293661)) (lf 1925325) (lf 1693423836756607080) (lf 1035935129162006586))) (node (node (node (lf 21990836584452) (lf 1135001673762045996) (lf 21990836584452) (lf 21990836584452)) (node (lf 3288702989) (lf 129751499767816) (lf 3288702989) (lf 3288702989)) (lf 69825364418591) (lf 141304224751809)) (node (node (lf 46732801187861) (lf 9150296715071022415900) (lf 46732801187861) (lf 46732801187861)) (node (lf 434197) (lf 122055723565076) (lf 434197) (lf 434197)) (lf 132506789404841) (lf 3416479)) (node (node (lf 51129505521677) (lf 9298194926834138529820) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341855) (lf 130856782774366) (lf 8523341855) (lf 8523341855)) (lf 9372022478413690945710) (lf 878304193193394216)) (node (node (lf 106113677861009) (lf 8486529190285791756334) (lf 106113677861009) (lf 106113677861009)) (lf 5839167571) (lf 16980599003) (lf 117661167542358))) (node (node (node (lf 221195) (lf 139651399680126) (lf 221195) (lf 221195)) (node (lf 61027123585039) (lf 96766418878476) (lf 61027123585039) (lf 61027123585039)) (lf 6510321697) (lf 3375385)) (node (node (lf 14429659287) (lf 8264916049926136627228) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 1261594) (lf 4362543157) (lf 4362543157)) (lf 1925227) (lf 13423370384)) (node (node (lf 720662262378037388) (lf 9150395795362336374814) (lf 720662262378037388) (lf 720662262378037388)) (lf 8657575969) (lf 1007699) (lf 1008913530458210348)) (node (node (lf 450388552724004868) (lf 9150620990736868098106) (lf 450388552724004868) (lf 450388552724004868)) (lf 134155184283796) (lf 139105067180253) (lf 1026943873429831776)))) (node (node (node (node (lf 1597575) (lf 1144052856904466556) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 76974940848136) (lf 3825541129) (lf 3825541129)) (lf 14967070875) (lf 1153061709118554334)) (node (node (lf 927828394321764486) (lf 6862999526919656341528) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941122248744) (lf 96766553096206) (lf 26941122248744) (lf 26941122248744)) (lf 130307766132963) (lf 3391829)) (node (node (lf 828750302635278484) (lf 8412553052910864777244) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 137451705688218) (lf 9445777888822361391136) (lf 137451705688218) (lf 137451705688218)) (lf 139104396091565) (lf 131954482806808)) (node (node (lf 87421577519247) (lf 9297996775047603634216) (lf 87421577519247) (lf 87421577519247)) (lf 835590) (lf 16712114405) (lf 1008913530995081268))) (node (node (node (lf 73735) (lf 954849992085504030) (lf 73735) (lf 73735)) (node (lf 1044936280432255112) (lf 96766150443016) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 139103053717661) (lf 581033629485629504)) (node (node (lf 792721505079378060) (lf 8412679151501408124952) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132504104607917) (lf 84672327663636) (lf 132504104607917) (lf 132504104607917)) (lf 127558852821158) (lf 3441003)) (node (node (lf 1286173) (lf 9371909845535072895004) (lf 1286173) (lf 1286173)) (node (lf 8389042221) (lf 1818718) (lf 8389042221) (lf 8389042221)) (lf 140203907735783) (lf 1144021518205829148)) (node (node (lf 88521357631633) (lf 1117002670294368300) (lf 88521357631633) (lf 88521357631633)) (lf 1794243) (lf 140754200461544) (lf 1144021520219095098))) (node (node (node (lf 110511187370117) (lf 131953878761530) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 81373255860236) (lf 7315234829) (lf 7315234829)) (lf 140202699579551) (lf 141303956250849)) (node (node (lf 117108525703317) (lf 6641584557038233780252) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152768102548) (lf 140747421515796) (lf 134152768102548) (lf 134152768102548)) (lf 132506789388489) (lf 3441023)) (node (node (lf 6241361941) (lf 9298275991627431346204) (lf 6241361941) (lf 6241361941)) (node (lf 17114341567) (lf 140753058660456) (lf 17114341567) (lf 17114341567)) (lf 141303419363561) (lf 963877533915988008)) (node (node (lf 7084274890716363292816) (lf 8412553066105004310580) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1744981) (lf 17114816699) (lf 16107765955))) (node (node (node (lf 24191134965770) (lf 1144031962760986710) (lf 24191134965770) (lf 24191134965770)) (node (lf 12819243183) (lf 122055186694156) (lf 12819243183) (lf 12819243183)) (lf 141302345490593) (lf 3440927)) (node (node (lf 1253401) (lf 9297933718055750565916) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 130852219371546) (lf 8120705081) (lf 8120705081)) (lf 13355992209000642732130) (lf 125357412974692)) (node (node (lf 990879889489035404) (lf 9297996769550045495326) (lf 990879889489035404) (lf 990879889489035404)) (lf 141300197744817) (lf 2007267) (lf 1116999921515298860)) (node (node (lf 3154452519) (lf 1144024269400817728) (lf 3154452519) (lf 3154452519)) (lf 1540282755446358038) (lf 139104664527069) (lf 1135030264486920288))))) (node (node (node (node (node (lf 286725) (lf 1135032463510175844) (lf 286725) (lf 286725)) (node (lf 11342766215) (lf 1144039663100477540) (lf 11342766215) (lf 11342766215)) (lf 6376104027) (lf 1153060609204256988)) (node (node (lf 918820095555379332) (lf 1144052853481914492) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105015240155279) (lf 140746884644876) (lf 105015240155279) (lf 105015240155279)) (lf 140752589668512) (lf 3408183)) (node (node (lf 10330428900450345598996) (lf 9297942725255005323292) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 8191345245313766752282) (lf 12416622745) (lf 12416622745)) (lf 1958123) (lf 139651064135806)) (node (node (lf 34636831121423) (lf 8486276985408123666472) (lf 34636831121423) (lf 34636831121423)) (lf 141300197630113) (lf 2007157) (lf 109964250431534))) (node (node (node (lf 1089541) (lf 810733704497758236) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 8707502788712033533960) (lf 97318121824393) (lf 97318121824393)) (lf 53332555767837) (lf 2105473)) (node (node (lf 88520417992845) (lf 9297969744653746339864) (lf 88520417992845) (lf 88520417992845)) (node (lf 132503030849709) (lf 1163278) (lf 132503030849709) (lf 132503030849709)) (lf 134156258156770) (lf 3490135)) (node (node (lf 3320549056651515281418) (lf 9371783744745506291740) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 3959857181) (lf 129754184122416) (lf 3959857181) (lf 3959857181)) (lf 8855504637150434525356) (lf 878300893853155356)) (node (node (lf 8191210140627843072142) (lf 1135017068535447592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 15570903176) (lf 16980549813) (lf 1135014320561684532))) (node (node (node (lf 9597689991) (lf 1144001176435408926) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124076) (lf 122054918258696) (lf 128655344124076) (lf 128655344124076)) (lf 9298154428528259072156) (lf 141304358969585)) (node (node (lf 10403094675) (lf 6641539521041959993372) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 87970862596116) (lf 132504104607889) (lf 132504104607889)) (lf 57731273498665) (lf 3408249)) (node (node (lf 1946378261) (lf 9371954881531346681884) (lf 1946378261) (lf 1946378261)) (node (lf 4362592315) (lf 122060555403356) (lf 4362592315) (lf 4362592315)) (lf 140203773452463) (lf 1008913529518686238)) (node (node (lf 123705863954577) (lf 9150611975841031946284) (lf 123705863954577) (lf 123705863954577)) (lf 14832738445) (lf 2056315) (lf 1026927930309902400))) (node (node (node (lf 6198790635083801870468) (lf 116561655496788) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 8191048000041778364428) (lf 130304007577741) (lf 130304007577741)) (lf 9371954918370892693662) (lf 9482770506747171700928)) (node (node (lf 7822122132367603810436) (lf 1080956280014962716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 8781713109969049321492) (lf 1564857) (lf 1564857)) (lf 136905372803273) (lf 107212988088350)) (node (node (lf 86322065875085) (lf 8486258965512056012830) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325167) (lf 140752253354076) (lf 17114325167) (lf 17114325167)) (lf 141303419347121) (lf 1116999921246863400)) (node (node (lf 1368227) (lf 1144024268595511348) (lf 1368227) (lf 1368227)) (lf 1531287651155091476) (lf 70926889492573) (lf 1117009268907638868)))) (node (node (node (node (lf 153132283606384644) (lf 1135033563021803622) (lf 153132283606384644) (lf 153132283606384644)) (node (lf 15503581351) (lf 139654084493438) (lf 15503581351) (lf 15503581351)) (lf 6107586587) (lf 14093889002893577404478)) (node (node (lf 1171471) (lf 7084252369413516525592) (lf 1171471) (lf 1171471)) (node (lf 16040452239) (lf 81373390077966) (lf 16040452239) (lf 16040452239)) (lf 15504023779) (lf 3522871)) (node (node (lf 88520954929289) (lf 8412526031313100505116) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688377) (lf 1310752) (lf 16711688377) (lf 16711688377)) (lf 68726792429613) (lf 878296495538143256)) (node (node (lf 86441664369572614550798358) (lf 8486313014205142695976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1153027620231053472) (lf 8121131061) (lf 131954482987054))) (node (node (node (lf 1409392645) (lf 1008892088102420508) (lf 1409392645) (lf 1409392645)) (node (lf 128105521225897) (lf 81372987424776) (lf 128105521225897) (lf 128105521225897)) (lf 432396697558745116) (lf 70927023808609)) (node (node (lf 97317584773263) (lf 8486340027006813945880) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751783057) (lf 129751902421006) (lf 106114751783057) (lf 106114751783057)) (lf 7047274535) (lf 3391845)) (node (node (lf 102815008776339) (lf 1117002669220626460) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389091357) (lf 127555160834096) (lf 8389091357) (lf 8389091357)) (lf 1957999) (lf 954870333855924252)) (node (node (lf 53328528793625) (lf 9298194933431208296488) (lf 53328528793625) (lf 53328528793625)) (lf 1695949) (lf 9298276040562678857908) (lf 954870335869190202))) (node (node (node (lf 11208351879) (lf 810742500590780460) (lf 11208351879) (lf 11208351879)) (node (lf 401453) (lf 140746616209416) (lf 401453) (lf 401453)) (lf 69825498701911) (lf 141304358772929)) (node (node (lf 29139004497941) (lf 8264852999531353325596) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497320592) (lf 8781442893991406600212) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128108608659657) (lf 3506553)) (node (node (lf 18143888187405) (lf 9298185919634883772444) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341883) (lf 140752253354076) (lf 8523341883) (lf 8523341883)) (lf 8855513644349823500462) (lf 878296496611885096)) (node (node (lf 106113677893777) (lf 8486313017503677579310) (lf 106113677893777) (lf 106113677893777)) (lf 14966972559) (lf 8255266875) (lf 1135014321366990912))) (node (node (node (lf 7379454317793767399556) (lf 126457260146790) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61027123601455) (lf 87970325725196) (lf 61027123601455) (lf 61027123601455)) (lf 8657838175) (lf 3514795)) (node (node (lf 5838675991) (lf 6862963500321660567580) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 8560009910810986151962) (lf 1564823) (lf 1564823)) (lf 9150666052579048063144) (lf 107214464483380)) (node (node (lf 121506840682645) (lf 6862999530218191224862) (lf 121506840682645) (lf 121506840682645)) (lf 4362543153) (lf 1153054011731804336) (lf 878307491996762156)) (node (node (lf 6778429481) (lf 8486511182484352008250) (lf 6778429481) (lf 6778429481)) (lf 120960574963860) (lf 114852675792889672658419804) (lf 131955758227542)))) (node (node (node (node (lf 1597573) (lf 139654084452478) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 9150621013826612281444) (lf 2751782921) (lf 2751782921)) (lf 14832853147) (lf 141304358887647)) (node (node (lf 87420906365063) (lf 6641584554839210524696) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 84671925010446) (lf 1450033) (lf 1450033)) (lf 7315693667) (lf 3522881)) (node (node (lf 101715631349897) (lf 7822257242551085383708) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414197357364863002) (lf 122056528871456) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 68177036607532) (lf 109964250251288)) (node (node (lf 88521357582479) (lf 8412553059507934543912) (lf 88521357582479) (lf 88521357582479)) (lf 1859779) (lf 7852564565) (lf 878307492533633076))) (node (node (node (lf 10000343173) (lf 1134992877669023772) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432255142) (lf 84671522357256) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 123709890928797) (lf 70926889590849)) (node (node (lf 97317584773257) (lf 131954818351128) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318390276241) (lf 122055320911886) (lf 97318390276241) (lf 97318390276241)) (lf 131407277777063) (lf 3457383)) (node (node (lf 981886983952629915) (lf 9150539909450900865052) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362444829) (lf 8707854091473201627184) (lf 4362444829) (lf 4362444829)) (lf 61030009716782) (lf 131954482839580)) (node (node (lf 53330676293657) (lf 9298023798844391161900) (lf 53330676293657) (lf 53330676293657)) (lf 1695939) (lf 13872528070710125199416) (lf 131954483085370))) (node (node (node (lf 21991843241990) (lf 109963243552820) (lf 21991843241990) (lf 21991843241990)) (node (lf 7315267629) (lf 8781695088973470040072) (lf 7315267629) (lf 7315267629)) (lf 140202833862871) (lf 141304224686305)) (node (node (lf 3099287204759376904196) (lf 9297870667660967264284) (lf 3099287204759376904196) (lf 3099287204759376904196)) (node (lf 12349513876) (lf 127553281785876) (lf 12349513876) (lf 12349513876)) (lf 136904835915977) (lf 3359103)) (node (node (lf 6241394717) (lf 1117024659453181980) (lf 6241394717) (lf 6241394717)) (node (lf 12953575611) (lf 140752387571806) (lf 12953575611) (lf 12953575611)) (lf 132507192107241) (lf 878307491728326696)) (node (node (lf 123705863905425) (lf 9298194936729743179822) (lf 123705863905425) (lf 123705863905425)) (lf 6107619411) (lf 16980598971) (lf 123158725681248))) (node (node (node (lf 1155085) (lf 1008922874427998292) (lf 1155085) (lf 1155085)) (node (lf 11142112670088899641358) (lf 8707655913298387664908) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 12987084341976450695200) (lf 3408153)) (node (node (lf 10671546515) (lf 8412490002516081475612) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 120956614574106) (lf 8120639541) (lf 8120639541)) (lf 7449976939) (lf 116561319952468)) (node (node (lf 990879889489084564) (lf 9297969747952281223198) (lf 990879889489084564) (lf 990879889489084564)) (lf 70922862469153) (lf 811091) (lf 1026927928967725100)) (node (node (lf 450388552992440324) (lf 9298194943326812946490) (lf 450388552992440324) (lf 450388552992440324)) (lf 1761367) (lf 141304224719085) (lf 1035951072684589152)))) (node (node (node (node (lf 1335443) (lf 711654512695427100) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 76974940848136) (lf 7046897705) (lf 7046897705)) (lf 14698569883) (lf 1153061709118554302)) (node (node (lf 927837190414786694) (lf 7084360455804573614104) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 35187660800044) (lf 96766553096206) (lf 35187660800044) (lf 35187660800044)) (lf 134706081112293) (lf 3359063)) (node (node (lf 828750302635278472) (lf 8486340029205837201436) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362559541) (lf 1441840) (lf 4362559541) (lf 4362559541)) (lf 132507057627309) (lf 1116999920173121560)) (node (node (lf 105014032031887) (lf 1026930677478359080) (lf 105014032031887) (lf 105014032031887)) (lf 1900745) (lf 16712114389) (lf 1026927929504596020))) (node (node (node (lf 1543626759) (lf 963857191340261406) (lf 1543626759) (lf 1543626759)) (node (lf 12550791341) (lf 8191147077034557440008) (lf 12550791341) (lf 12550791341)) (lf 9298167940976811344076) (lf 141304359002361)) (node (node (lf 792721505079378056) (lf 8486529178191163850776) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132503030833297) (lf 8117261028144852451348) (lf 132503030833297) (lf 132503030833297)) (lf 130857454854310) (lf 3482023)) (node (node (lf 18143888236565) (lf 8412724189696705167388) (lf 18143888236565) (lf 18143888236565)) (node (lf 8389042205) (lf 1900648) (lf 8389042205) (lf 8389042205)) (lf 132507192058031) (lf 878294296917508126)) (node (node (lf 106113677910173) (lf 8265105209906579554348) (lf 106113677910173) (lf 106113677910173)) (lf 1925315) (lf 1153058410180968632) (lf 109964250579008))) (node (node (node (lf 92919001391241) (lf 1116994971833925690) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315234829) (lf 8117234002149041668108) (lf 7315234829) (lf 7315234829)) (lf 9371954918371161194702) (lf 141303956250817)) (node (node (lf 99516071190661) (lf 6862945485923151052828) (lf 99516071190661) (lf 99516071190661)) (node (lf 16376045716) (lf 120956211920916) (lf 16376045716) (lf 16376045716)) (lf 132506789388457) (lf 3473791)) (node (node (lf 6241361933) (lf 9372062967922403770396) (lf 6241361933) (lf 6241361933)) (node (lf 12819325103) (lf 130857722298476) (lf 12819325103) (lf 12819325103)) (lf 132507192074417) (lf 1008913530189774888)) (node (node (lf 8264866511433774596240) (lf 8486340042399976734772) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1531287651155091538) (lf 16846119099) (lf 136352865214584))) (node (node (node (lf 198173777639587844) (lf 1135030261064368224) (lf 198173777639587844) (lf 198173777639587844)) (node (lf 11879702671) (lf 127552744914956) (lf 11879702671) (lf 11879702671)) (lf 141302345474209) (lf 3490079)) (node (node (lf 18143619768329) (lf 9371720694350722990108) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639529) (lf 120956614574106) (lf 8120639529) (lf 8120639529)) (lf 16040960235) (lf 126456924602470)) (node (node (lf 1302559) (lf 8486529181489698734110) (lf 1302559) (lf 1302559)) (lf 141300197744801) (lf 2007251) (lf 1135014320024813612)) (node (node (lf 6912548903) (lf 1144037464077221984) (lf 6912548903) (lf 6912548903)) (lf 14899929298) (lf 1153060609606975724) (lf 1144037463741677664))))) (node (node (node (node (node (lf 155655) (lf 1144039662764933220) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 131956832010342) (lf 15503532199) (lf 15503532199)) (lf 6241869907) (lf 2089087)) (node (node (lf 918828891648401540) (lf 6198808653873847435288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458762415) (lf 8191345237617185357836) (lf 131404458762415) (lf 131404458762415)) (lf 140752589652128) (lf 3424567)) (node (node (lf 10330428896601853558792) (lf 6862999529118679597084) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 8560280126788628873242) (lf 16711622837) (lf 16711622837)) (lf 1925347) (lf 878287699444989976)) (node (node (lf 52229017165839) (lf 6641611585233067819048) (lf 52229017165839) (lf 52229017165839)) (lf 869299194036617376) (lf 8389599349) (lf 1008913530592428078))) (node (node (node (lf 872488965) (lf 837755302262030364) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 8781289765007005958152) (lf 128104984289447) (lf 128104984289447)) (lf 68725987057693) (lf 70927023841401)) (node (node (lf 97316511015053) (lf 7896044216647034552344) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783081) (lf 120955809267726) (lf 106114751783081) (lf 106114751783081)) (lf 134156258181349) (lf 3539287)) (node (node (lf 3320675157441081655306) (lf 7822284264148849655836) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 8389091381) (lf 130853695766576) (lf 8389091381) (lf 8389091381)) (lf 9298240007368015970476) (lf 878304192388087836)) (node (node (lf 1318945) (lf 1144024267790204968) (lf 1318945) (lf 1318945)) (lf 15570903176) (lf 16443547861) (lf 1144021519816441908))) (node (node (node (lf 10134560903) (lf 837761899331797032) (lf 10134560903) (lf 10134560903)) (node (lf 128655344107682) (lf 127552476479496) (lf 128655344107682) (lf 128655344107682)) (lf 9298167940976408625308) (lf 141304358969537)) (node (node (lf 10403111059) (lf 6862900449926877265948) (lf 10403111059) (lf 10403111059)) (node (lf 7084346957107568115856) (lf 96766955749396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 66527500754985) (lf 3424633)) (node (node (lf 51129237069845) (lf 8486529180390187106332) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592287) (lf 127558113624156) (lf 4362592287) (lf 4362592287)) (lf 140203773255855) (lf 1035935127282958366)) (node (node (lf 123708011454623) (lf 9298276000423524368428) (lf 123708011454623) (lf 123708011454623)) (lf 15906480269) (lf 8523849851) (lf 1035935129564659776))) (node (node (node (lf 7379382255801213173892) (lf 117661167124566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754184654988) (lf 8559982881516640485388) (lf 129754184654988) (lf 129754184654988)) (lf 9371950412022486253726) (lf 9482770506747171569856)) (node (node (lf 7822230218758660702340) (lf 9150341751067296202780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 87971265249306) (lf 1515687) (lf 1515687)) (lf 136905372803241) (lf 107213659177000)) (node (node (lf 121506572230805) (lf 7895981169550786134046) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325151) (lf 140752387571806) (lf 17114325151) (lf 17114325151)) (lf 141303419314353) (lf 1135014319756378152)) (node (node (lf 1859747) (lf 9150620987438333214772) (lf 1859747) (lf 1859747)) (lf 121510330785941) (lf 8658067565) (lf 1135023667417153620)))) (node (node (node (node (lf 1106053) (lf 1144040762276560998) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 1135043458961997944) (lf 15503515783) (lf 15503515783)) (lf 14967087323) (lf 14093889002893577273406)) (node (node (lf 16493681131526) (lf 7895909108658213191704) (lf 16493681131526) (lf 16493681131526)) (node (lf 131403384938639) (lf 8707529813608332689422) (lf 131403384938639) (lf 131403384938639)) (lf 15504007331) (lf 3359035)) (node (node (lf 88520954912905) (lf 8486313007608072929308) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622825) (lf 120957017227296) (lf 16711622825) (lf 16711622825)) (lf 59930498072620) (lf 878300893584719896)) (node (node (lf 88521357615255) (lf 9150395800859894513704) (lf 88521357615255) (lf 88521357615255)) (lf 9445602264933327044768) (lf 8389566565) (lf 1116999921649516590))) (node (node (node (lf 106501) (lf 1026906486611935260) (lf 106501) (lf 106501)) (node (lf 128104984289417) (lf 81372987424776) (lf 128104984289417) (lf 128104984289417)) (lf 558499136593936412) (lf 70927023808577)) (node (node (lf 88520417976457) (lf 9150422813661565763608) (lf 88520417976457) (lf 88520417976457)) (node (lf 132504104607919) (lf 130851414065166) (lf 132504104607919) (lf 132504104607919)) (lf 7449927779) (lf 3457381)) (node (node (lf 120409073901723) (lf 1135017067730141212) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362510381) (lf 129754184122416) (lf 4362510381) (lf 4362510381)) (lf 61030076833839) (lf 963877533110681628)) (node (node (lf 53330676293663) (lf 1117024660258488360) (lf 53330676293663) (lf 53330676293663)) (lf 1679555) (lf 2039929) (lf 963877535123947578))) (node (node (node (lf 1122313) (lf 1026915282704957484) (lf 1122313) (lf 1122313)) (node (lf 3288702989) (lf 120955406614536) (lf 3288702989) (lf 3288702989)) (lf 53332690001951) (lf 141304224751857)) (node (node (lf 46731190542357) (lf 8412426952121298173980) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497287824) (lf 1212436) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128108608659625) (lf 3539321)) (node (node (lf 51129505521685) (lf 9371972895929856196636) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228243487) (lf 127558247841886) (lf 4228243487) (lf 4228243487)) (lf 9372026984762365821102) (lf 878297596123529256)) (node (node (lf 123705863938193) (lf 8412553062806469427246) (lf 123705863938193) (lf 123705863938193)) (lf 16040714383) (lf 17114833147) (lf 1144021520621748288))) (node (node (node (lf 106507) (lf 16107765904) (lf 106507) (lf 106507)) (node (lf 61026184060943) (lf 8117288045344570212364) (lf 61026184060943) (lf 61026184060943)) (lf 6510338081) (lf 3547567)) (node (node (lf 5838725143) (lf 900814493943431196) (lf 5838725143) (lf 5838725143)) (node (lf 104465954029718) (lf 96767358402586) (lf 104465954029718) (lf 104465954029718)) (lf 9150634525732254580904) (lf 107214867136570)) (node (node (lf 121506840682637) (lf 8412526032412612132894) (lf 121506840682637) (lf 121506840682637)) (lf 4362477601) (lf 1153054011597586608) (lf 109964250415148)) (node (node (lf 6778429485) (lf 8486529196882861523002) (lf 6778429485) (lf 6778429485)) (lf 134154714497172) (lf 141304224768237) (lf 1135024766928781398)))) (node (node (node (node (lf 1204359) (lf 1135043458626453624) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 1117024664285020260) (lf 3288670217) (lf 3288670217)) (lf 14967070931) (lf 140204578824415)) (node (node (lf 96217938927759) (lf 6862945483724127797272) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365801) (lf 8191048001141289992206) (lf 26941189365801) (lf 26941189365801)) (lf 7315726437) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 7896044218846057807900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325083) (lf 129753110380576) (lf 12819325083) (lf 12819325083)) (lf 139104396091621) (lf 954870333587488792)) (node (node (lf 105014166282383) (lf 8486340035802906968104) (lf 105014166282383) (lf 105014166282383)) (lf 835670) (lf 7852433461) (lf 109964250480692))) (node (node (node (lf 10000375941) (lf 1144000076923781148) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915957384) (lf 84671522357256) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 139103322218701) (lf 70926889394241)) (node (node (lf 6493974569610265067656) (lf 7896161310237346398232) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 132503030833321) (lf 129751902421006) (lf 132503030833321) (lf 132503030833321)) (lf 130857454854370) (lf 3506535)) (node (node (lf 981886983818403986) (lf 9298113862040845713436) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8389140525) (lf 8781650074967428808752) (lf 8389140525) (lf 8389140525)) (lf 69276682502190) (lf 1116999920441557020)) (node (node (lf 432380750814494748) (lf 9371810775139363586092) (lf 432380750814494748) (lf 432380750814494748)) (lf 1794255) (lf 1693423836756607032) (lf 1116999922454822970))) (node (node (node (lf 21991843241988) (lf 954865385248292922) (lf 21991843241988) (lf 21991843241988)) (node (lf 368653) (lf 9445777875628221857800) (lf 368653) (lf 368653)) (lf 140202833862815) (lf 141304224686273)) (node (node (lf 99516071190675) (lf 9371657643955939688476) (lf 99516071190675) (lf 99516071190675)) (node (lf 16376070325) (lf 129752305074196) (lf 16376070325) (lf 16376070325)) (lf 128108608430249) (lf 3383707)) (node (node (lf 1946329101) (lf 1135039057962696732) (lf 1946329101) (lf 1946329101)) (node (lf 12953575599) (lf 129757942218856) (lf 12953575599) (lf 12953575599)) (lf 141303419363565) (lf 109964250382376)) (node (node (lf 123708011454617) (lf 900822192135553076) (lf 123708011454617) (lf 123708011454617)) (lf 14430150867) (lf 17114816747) (lf 125357748936804))) (node (node (node (lf 15394035286020) (lf 1135023663994601556) (lf 15394035286020) (lf 15394035286020)) (node (lf 11142328850567662002214) (lf 1146892) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 141302345490653) (lf 3490073)) (node (node (lf 14429708439) (lf 1080958479038251036) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 127553684439066) (lf 4362543145) (lf 4362543145)) (lf 7315742819) (lf 117660831580246)) (node (node (lf 990879889489084556) (lf 8412553054010376405022) (lf 990879889489084556) (lf 990879889489084556)) (lf 96718788228421268019740704) (lf 1666398940121808978) (lf 1035935128222482476)) (node (node (lf 450388552992489476) (lf 9298276008120105762874) (lf 450388552992489476) (lf 450388552992489476)) (lf 6376054867) (lf 141304224719069) (lf 131956429316192)))) (node (node (node (node (lf 1597587) (lf 756690508969213980) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 5460875831733246869512) (lf 7046766601) (lf 7046766601)) (lf 16846119067) (lf 1153061709118423230)) (node (node (lf 927837191354318991) (lf 7896017195049270280216) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 35187660783656) (lf 8191147080333092323342) (lf 35187660783656) (lf 35187660783656)) (lf 1099008067021611234) (lf 3408215)) (node (node (lf 828750302635262088) (lf 1080966175619760156) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362559533) (lf 120958090969136) (lf 4362559533) (lf 4362559533)) (lf 139104127590573) (lf 1135014318682636312)) (node (node (lf 122606218043535) (lf 1035937876733116456) (lf 122606218043535) (lf 122606218043535)) (lf 1646728) (lf 16712114357) (lf 1035935128759353396))) (node (node (node (lf 122887) (lf 1008893187614048286) (lf 122887) (lf 122887)) (node (lf 15772016813) (lf 8781442887394336833544) (lf 15772016813) (lf 15772016813)) (lf 8265136760400524181660) (lf 141304359002353)) (node (node (lf 792721505079361672) (lf 9298194924635115274264) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751733905) (lf 8191048004439824875540) (lf 106114751733905) (lf 106114751733905)) (lf 130857387704486) (lf 3359091)) (node (node (lf 18143888236557) (lf 1080987066340999196) (lf 18143888236557) (lf 18143888236557)) (node (lf 8388976669) (lf 1933420) (lf 8388976669) (lf 8388976669)) (lf 140203907735759) (lf 878307491057238046)) (node (node (lf 88521357598865) (lf 9371909854331165917228) (lf 88521357598865) (lf 88521357598865)) (lf 1925339) (lf 140754200461496) (lf 954870336271843392))) (node (node (node (lf 110511187435657) (lf 1135009370343440442) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 5903651734897633214476) (lf 11879686285) (lf 11879686285)) (lf 8265145767599913156766) (lf 141303956119745)) (node (node (lf 117110136316053) (lf 900812294920142876) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 129752305074196) (lf 466967) (lf 466967)) (lf 136904835899593) (lf 13423370251)) (node (node (lf 88521223397525) (lf 9372080982320913285148) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 122060555403356) (lf 12819325087) (lf 12819325087)) (lf 141303419363505) (lf 1026927928699289640)) (node (node (lf 8265006124671624773776) (lf 9150422829054728552500) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1531274456545771540) (lf 9372081034554964132026) (lf 138551888470140))) (node (node (node (lf 95118293082253) (lf 1144037460319125600) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 129751768203276) (lf 16040468655) (lf 16040468655)) (lf 140752589668572) (lf 3457321)) (node (node (lf 18143619751945) (lf 6862972507520915324956) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639513) (lf 122056126218266) (lf 8120639513) (lf 8120639513)) (lf 15906726115) (lf 16107724944)) (node (node (lf 18144022454287) (lf 9298194927933650157598) (lf 18144022454287) (lf 18144022454287)) (lf 106115288670369) (lf 2056419) (lf 1144021519279570988)) (node (node (lf 6912598055) (lf 1035953272043389028) (lf 6912598055) (lf 6912598055)) (lf 122060220809366) (lf 1153060609606975708) (lf 1035953271707844708))))) (node (node (node (node (node (lf 286727) (lf 131956831969382) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 1117019164847833190) (lf 15503515811) (lf 15503515811)) (lf 6241869851) (lf 70927023726687)) (node (node (lf 918828892453732493) (lf 6641530511643681980440) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 131403519221903) (lf 8707854071681992327180) (lf 131403519221903) (lf 131403519221903)) (lf 6913040483) (lf 3473719)) (node (node (lf 10330428900450345598984) (lf 7084360458003596869660) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526441) (lf 96767761055776) (lf 12953526441) (lf 12953526441)) (lf 2056427) (lf 878288798956634136)) (node (node (lf 52228882915351) (lf 6862972514117985091624) (lf 52228882915351) (lf 52228882915351)) (lf 1153027620231119024) (lf 8121131109) (lf 1026927929101942830))) (node (node (node (lf 1409359877) (lf 109961632940060) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 5682263782215928414216) (lf 128104447402121) (lf 128104447402121)) (lf 68725718556701) (lf 70927023841377)) (node (node (lf 88520417992841) (lf 8264979098121896673304) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318524493969) (lf 122055320911886) (lf 97318524493969) (lf 97318524493969)) (lf 1892455) (lf 3490145)) (node (node (lf 102815008792731) (lf 1026930676673052700) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959791645) (lf 120958090969136) (lf 3959791645) (lf 3959791645)) (lf 9298226494919463764140) (lf 878307490923020316)) (node (node (lf 18144022470681) (lf 1080989266169593896) (lf 18144022470681) (lf 18144022470681)) (lf 876635) (lf 16443547829) (lf 878307492936286266))) (node (node (node (lf 11208302727) (lf 109962438246440) (lf 11208302727) (lf 11208302727)) (node (lf 128655344124066) (lf 129751499767816) (lf 128655344124066) (lf 128655344124066)) (lf 1826911) (lf 141304358904033)) (node (node (lf 945840594210685075) (lf 7822131141761518780444) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8855301943827497320616) (lf 96766955749396) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 66527500738601) (lf 3449251)) (node (node (lf 1946378253) (lf 1080989265364287516) (lf 1946378253) (lf 1946378253)) (node (lf 8523358271) (lf 129757136912476) (lf 8523358271) (lf 8523358271)) (lf 9372026984762366017742) (lf 131954482855966)) (node (node (lf 88521223381137) (lf 9372062976718496792620) (lf 88521223381137) (lf 88521223381137)) (lf 129757137707148) (lf 8389615675) (lf 131954483134528))) (node (node (node (lf 7379454313395251101828) (lf 123158725263456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 6493974566855176880140) (lf 1433647) (lf 1433647)) (lf 6510338141) (lf 9482770504547611443392)) (node (node (lf 7822230220957683957892) (lf 9297915703657241051164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 87971265249306) (lf 1515671) (lf 1515671)) (lf 132506789159081) (lf 107213927612460)) (node (node (lf 121506572230797) (lf 8264916051025648255006) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 9445777921807710224476) (lf 1581121) (lf 1581121)) (lf 1085498367919587504) (lf 1144021519011135528)) (node (node (lf 3557138473) (lf 9298276004821570879540) (lf 3557138473) (lf 3557138473)) (lf 134705007206549) (lf 8658067549) (lf 1144030866671910996)))) (node (node (node (node (lf 1204357) (lf 136355549569144) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1144052857240010876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832853203) (lf 141304358985967)) (node (node (lf 25289774153734) (lf 8412417942723020161048) (lf 25289774153734) (lf 25289774153734)) (node (lf 131404458745999) (lf 8781316789903305113614) (lf 131404458745999) (lf 131404458745999)) (lf 8634112179769926238370) (lf 3391803)) (node (node (lf 101715631349909) (lf 9150395794262824747036) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622809) (lf 127554087092256) (lf 16711622809) (lf 16711622809)) (lf 68177036656684) (lf 878304192119652376)) (node (node (lf 88521357615247) (lf 900822191330246696) (lf 88521357615247) (lf 88521357615247)) (lf 1153027619828400288) (lf 8389566549) (lf 1135014320159031342))) (node (node (node (lf 172037) (lf 131951865495580) (lf 172037) (lf 172037)) (node (lf 128105521160329) (lf 8191020976244990836744) (lf 128105521160329) (lf 128105521160329)) (lf 558497487125119004) (lf 70927023611969)) (node (node (lf 97316510998665) (lf 9297996766251510611992) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849681) (lf 140747018862606) (lf 132503030849681) (lf 132503030849681)) (lf 7449927719) (lf 3359079)) (node (node (lf 837756402579759250) (lf 1144024266984898588) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362510365) (lf 130853695766576) (lf 4362510365) (lf 4362510365)) (lf 69826438291503) (lf 1008913529384468508)) (node (node (lf 35736342732825) (lf 9150422824656682041388) (lf 35736342732825) (lf 35736342732825)) (lf 1794253) (lf 70926621024313) (lf 1008913531397734458))) (node (node (node (lf 13194743562244) (lf 131952939237420) (lf 13194743562244) (lf 13194743562244)) (node (lf 7315267629) (lf 127552476479496) (lf 7315267629) (lf 7315267629)) (lf 69825498701855) (lf 141304224751841)) (node (node (lf 46732801155093) (lf 1080950782456741916) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639445) (lf 120956211920916) (lf 3825639445) (lf 3825639445)) (lf 132506789404873) (lf 3391869)) (node (node (lf 2214830093) (lf 9150620974244193681436) (lf 2214830093) (lf 2214830093)) (node (lf 8523341871) (lf 129757271130206) (lf 8523341871) (lf 8523341871)) (lf 9372026984762097385646) (lf 878300894658461736)) (node (node (lf 123708011454621) (lf 9150422825756193669166) (lf 123708011454621) (lf 123708011454621)) (lf 1728595) (lf 16980599019) (lf 116561655914580))) (node (node (node (lf 122891) (lf 136352864796792) (lf 122891) (lf 122891)) (node (lf 61026049777679) (lf 8560009903114404757516) (lf 61026049777679) (lf 61026049777679)) (lf 8657838173) (lf 3383707)) (node (node (lf 10671562903) (lf 7822194192156302082076) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 8781442897289941483546) (lf 1515577) (lf 1515577)) (lf 9150666052578913616040) (lf 107215269789760)) (node (node (lf 121506572181645) (lf 8486313008707584557086) (lf 121506572181645) (lf 121506572181645)) (lf 8657575985) (lf 958547) (lf 954870334929666092)) (node (node (lf 450388552992489506) (lf 9150611983537613340730) (lf 450388552992489506) (lf 450388552992489506)) (lf 1098999269653364884) (lf 141304224768221) (lf 1144031966183538774)))) (node (node (node (node (lf 1335431) (lf 1144050657881211000) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 1117024664419237990) (lf 7046832169) (lf 7046832169)) (lf 16846151899) (lf 140203773386943)) (node (node (lf 783713206245908614) (lf 6862972505321892069400) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622121) (lf 87970459942926) (lf 35737416622121) (lf 35737416622121)) (lf 13134604257418583777378) (lf 3375445)) (node (node (lf 720660063086346376) (lf 8264979100320919928860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16845856923) (lf 8560280130087163756576) (lf 16845856923) (lf 16845856923)) (lf 132507057823917) (lf 1008913529116033048)) (node (node (lf 122606352326799) (lf 9150422822457658785832) (lf 122606352326799) (lf 122606352326799)) (lf 704518) (lf 16980582645) (lf 954870335466537012))) (node (node (node (lf 1006706695) (lf 837756401773658142) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 87970057289736) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 139103322218653) (lf 70926620958785)) (node (node (lf 720655664502898824) (lf 8265105198911463276568) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106114751766673) (lf 6493947549655459119124) (lf 106114751766673) (lf 106114751766673)) (lf 1071984270166999206) (lf 3539303)) (node (node (lf 981886983952621714) (lf 8265105201110486532124) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389140509) (lf 1802332) (lf 8389140509) (lf 8389140509)) (lf 140203907735787) (lf 1135014318951071772)) (node (node (lf 88521357631641) (lf 131954818514988) (lf 88521357631641) (lf 88521357631641)) (lf 1925327) (lf 1693419988130267192) (lf 1135014320964337722))) (node (node (node (lf 110511187370119) (lf 1008908580776837178) (lf 110511187370119) (lf 110511187370119)) (node (lf 892973) (lf 5682263784414951669772) (lf 892973) (lf 892973)) (lf 140202699612375) (lf 141304224555201)) (node (node (lf 99516339658901) (lf 6420223628153316507676) (lf 99516339658901) (lf 99516339658901)) (node (lf 134152768102548) (lf 130851816718356) (lf 134152768102548) (lf 134152768102548)) (lf 136905372803301) (lf 3408255)) (node (node (lf 51129237020685) (lf 1144046257217454108) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575583) (lf 130857453863016) (lf 12953575583) (lf 12953575583)) (lf 132507192107185) (lf 954870334661230632)) (node (node (lf 123708011454609) (lf 8264979113515059462196) (lf 123708011454609) (lf 123708011454609)) (lf 8043744303020015894674) (lf 17114816731) (lf 126457260564582))) (node (node (node (lf 24190128308228) (lf 1008923973939626070) (lf 24190128308228) (lf 24190128308228)) (node (lf 11879702695) (lf 120955675049996) (lf 11879702695) (lf 11879702695)) (lf 123710025212065) (lf 3522841)) (node (node (lf 7895918115861830975622) (lf 9150359765465805717532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 129752707727386) (lf 4362543129) (lf 4362543129)) (lf 8255283307) (lf 123158389719136)) (node (node (lf 990878240020267148) (lf 8486340030305348829214) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691323553) (lf 2056437) (lf 131954482970668)) (node (node (lf 1368103) (lf 1008916280579457088) (lf 1368103) (lf 1368103)) (lf 6376054807) (lf 141304224653533) (lf 1117015865977405536)))) (node (node (node (node (lf 1597603) (lf 774704907478728732) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 78074452492296) (lf 57727649128457) (lf 57727649128457)) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 927837191354310790) (lf 8412526029114077249560) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751783085) (lf 8707655914397899292686) (lf 106114751783085) (lf 106114751783085)) (lf 129757943210210) (lf 3424599)) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 4362559517) (lf 122057602613296) (lf 4362559517) (lf 4362559517)) (lf 9298240007368016167116) (lf 878288799225069596)) (node (node (lf 7010483411371519295630) (lf 131954818482216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 15570903176) (lf 16980549861) (lf 131954483036212))) (node (node (node (lf 188423) (lf 1116979578671136798) (lf 188423) (lf 188423)) (node (lf 102266259734690) (lf 1114120) (lf 102266259734690) (lf 102266259734690)) (lf 9298167940976811344028) (lf 141304359002337)) (node (node (lf 1812111379) (lf 6198817663272125448220) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607913) (lf 8707556838504631844884) (lf 132504104607913) (lf 132504104607913)) (lf 1908841) (lf 3391859)) (node (node (lf 2214830107) (lf 9150593952646429409308) (lf 2214830107) (lf 2214830107)) (node (lf 288262265478938652) (lf 1949806) (lf 288262265478938652) (lf 288262265478938652)) (lf 140203907735727) (lf 109964250300446)) (node (node (lf 106113677910169) (lf 9371954890327439704108) (lf 106113677910169) (lf 106113677910169)) (lf 1053962173398220994) (lf 136905574121656) (lf 963877535526600768))) (node (node (node (lf 110512261177481) (lf 1144016569598197818) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906250925) (lf 84671790792716) (lf 15906250925) (lf 15906250925)) (lf 9371954918371161194654) (lf 141303419248833)) (node (node (lf 117110136348821) (lf 8412471988117571960860) (lf 117110136348821) (lf 117110136348821)) (node (lf 319511) (lf 140747421515796) (lf 319511) (lf 319511)) (lf 136904835899561) (lf 107212585435160)) (node (node (lf 88521223397517) (lf 6641584558137745408030) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325179) (lf 127558113624156) (lf 17114325179) (lf 17114325179)) (lf 141303419347177) (lf 1035935127954047016)) (node (node (lf 8265006124671624741008) (lf 9297996781644673400884) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12544308438262509879316) (lf 2072701) (lf 139651400097918))) (node (node (node (lf 112711552868493) (lf 131956697333860) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 120955675049996) (lf 97318524477583) (lf 97318524477583)) (lf 123709958095008) (lf 3440943)) (node (node (lf 31338296188949) (lf 900815593455075356) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526453) (lf 127553684439066) (lf 12953526453) (lf 12953526453)) (lf 16846266603) (lf 136352529252472)) (node (node (lf 52229017165851) (lf 900814494748737576) (lf 52229017165851) (lf 52229017165851)) (lf 141300197695665) (lf 2056403) (lf 878300895061114926)) (node (node (lf 11342766243) (lf 131956697792612) (lf 11342766243) (lf 11342766243)) (lf 14430126230) (lf 1153060609606910172) (lf 131956697751652))))))
set_option maxRecDepth 524288 in
private def p19098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99c253854a97572eac2a5441d883a0c5c09a4c7d860a16f263dc50104be090263cc3c10a3e30be2fc85f1081e30bc2c04c77831201d263ac3c5006202b4639c261010931c61e68c06836f097c11685610591064e0538043036e06540c98c6f8d52018a636c3c10bee147a310c35f0bb218825e5c49b179531ae1d583b70a4531a6359868698cf099c14c4c65813201241764c63863215dc2be85d30227044c2924c6189f6154c29141138ac23182085c11302153186250852686b70d6c18c4c5f817e051404845db8bb6298262ec3ed0885316e058825d18ae00440404c59802a019262bc25d0d052e161e48b8498ab09040f0800a98a7169c628c30305a930261e48c08989f0eac0414c4d84ba0202625c037170d11f623e81da989305745d0415782ae00ac03d4c478a1e2f7e1d3842c972700441204125880e02fc09246d189520e62035c06b16ed1b3e01b8074896712cc27546c7876e090235dc4b3041d001600280748d7311dc20683c908c11aa6111822905d919ee1e6867a87e3069c1f846958b522e4a092c0710249048e2608a08812301c4091408d80de024203ac06f011901b6036807480f301b403c407b80da01ea33bc6950ced1a1636386848d471aa435146ad8d761ab234cc6d10d311aae36886ce8d1f1b4435546898da21a3a27cc6b909f10b8634482e08d0f1a1c17046858d0a0b825bbc06f16ed2f1632d8bde97870c345e24bc18c922f021ebc39107ad123e1c9848e851b0f3414644118c9a2f0a207c411081d310e055810d15d208a41118beb18860762622c27f05d92fd61e68bf498872fac0558377054a0bb40248096987b02c41e18c3c9883174c1224047808a011a61fc0b1078605b461ec25d010d2de60368b78986f02b461b4047808e0bb25fcc3c317f130ee17086850d8e19fc13a4c398792103423b845c986f0f0c0b68c358062020a5bcc02500e905860b084a480d7099c120406980d2003403546838a0609f4120457585c215d45bc8682851b012c146809a98670c04070440f881e1602618c22f05d91a2e17086950d15307e2828c1e985f0e441df4b0396e2091a542c7c10f9a18ac3e44a6396062a140a48a629607051c0ad8b0296df17a4287423d847a0efa574c0430066018a530c35d0631297652e814f027e054c5304a6d85162dba52eca6d02b6052452e4a6d94da051c5744c0b86da0a6a604cc0b18111ac636386b0985b140c12146bf83ba076c18483868d331afc2ba467b8516140c34c40558d5219ea029c0550002014a615c2eb07091a7e363869e98530e4c28283be984f005c11f4c258086028404d4be3881a2f8a611c0a1172d1a661238017013d19ce3398698984310640994c1f83ca091a60ec3930b0130660af8c190105306e183838698330ebc0984c17808602845f84c158a06304e1328242982308540284c0f8a06091c00f83be981b028c5fd800d0131302e206861308ea1182604c477078605b42068461087a110430a85a10bf5301e02180a1013130160a9842c9807030c2524c018086029c04c4bff8a06091a5fec41902612fee1e180a317f305b40414bf7804a01da5fac28701352fce2ae854c87030dec1c082ec97e30a2c04d4bef801e2fb61e28088829701b4015814b00e92fae0c9819505d9118e0fd8b6888bf118c1da845e97d314f429b83be97530d7c5d44be78ba617ea5f2c0d705af0c0c16b4be388ee11025f0c359070d2f7e1858bb589c61702369cbb50da52f761878b7e97b313945ec4bdb86b219241c646d58daa1b4a5ecc30d0b752f5e175838c97ab073c1c54bd383960e2a5e8c4e907d52f3e1ea83fe8d1b1b5434644d189a22f3610284b8979712642c04bc983122d325e3c30d174d2f1626f85ba87e30d2409082fd01d20fc25e1c30d0b2e13942dd46938b3e1a4a5e0c30706b20afc1c34bbf8b122dcc2db869b976a1a6a1f8c18b05c20fc433c4bbd82b229825ddc6d10d312ee60a28ae4976f0bfc2d182d6976b1b54360422185f608825d9c519093d2ec6068842302422aea362c6c70d892ebe33586ca975b13642b6467d8b9a17ea110c2210b6e19f435d86c88d2714542fd466d8cda1a4a350c6a10d671aec35946bd8b3a0c142dd46738da219ca337c66f0d7a15d25d5c48b09712ea62ec861c8d0319bc34082e08d5f1b543574ba78b2e16ea33ac5a705b119ae3358674974b17642c046038daa1a6a2ffc5cd0c3512962098130893f180c2bb85fe871f1684300411d893e15e42524117823a0b9c08b438b871e0b8c1c54ba383222e8606181308c97192c5cfc3590c392e760b48b9b806a020a1bfc37f06f20bb25ccc2e9070d2e5e1e1803502de020a5cac30b0b810fc6363868487d70c342e0423987d615ec1f84235846a0b9411c4b9381ba0fb25c8c5990b710936016824d00ed2e3e13e854a971b13ec1df4b8b882a16025c4c03d170f09b40474b8588320efa03bc06d00ed2e0e10a8b81807201425bfc5970b79023e037808e96fb09ec04d4b7b86120e325bcc6d10d7d2dde01e808e8c7f0d942e6863e8217042c1764b75892a1432353c6a90d4d2dce1e883f88c7f115431f861c96e30d7c2ec831896df0f3404f4345868a06b41ba4b6d8612074408d45438a86285e10584bc935b285c26189ac96d701f4132422b81e20ff2112c22b044a0bb25b4c4870961) (ReplayFast.packedGroup 6 0x24c0414d6783c61aea6b2c413088535760388d5c82570d7409581a0993f104c64f42cb850602741ab82ca8837010c20d40c382f2030c0ba419d809206726b1c39f0de135860258574832b02ac1418195012d2ba60868ae89abf0e6c0334d538756354a6aec409075132e61e58043015232e26adc50104f6090a6acc5a507d90d6e122835b0481065e1e581970139030e061813698cb15dc2be84a097d72fac6324d578b3e12826aac10915d134960778118883702a404d415d82ba106a684c0a71a11153e1ab854e98ff00cc63f4d1d8146347266fc3471a4917261a585c8989f02846274cd185e6337a147c3cd051d04960a2812488c7130c231450587863342247c505091d2f962d18be4978716645e14d53876e14926a8c25500ed353e1aa8290980705946014bdd8c9e2f726a6c30f0b79352e2d18be69a93007c1204d478062097405780809a8b04c41da80989a87028c1308d009a8303540104d3f880610b260ec391183932762d18c50827704ec64e4d3d814a2fd269dc029170534e622a861c974710645d14d378a0209022edc21d19e104b609685da9a6b010c0548bf48a9f06fc68245498a9e0edc2a44545818604ba2a0c5410a8a0efa699c44d18350b5e2d480dd05ad34c62c384c71a5f0bec2d94d2d85fa33fa695c0eb02050fae27283ea9a530bfc693c5a305a91946328830b16fd05c606b817093c3162c4f04d258c522c4e2e2860c95fb134c2a345c98b921832559c18515f919d618086748b7f16742df4a97860a0b622dfc3050b7d05fe5898a9702fe2aca589c18902fa2c4a691c3911a05348637b80209a3f0c2c3228be09a3b063c0af8c19010600541d580989a37179c31c45d18516174268cc25114f9345e03284e700c534565b8845e8d1f1a3c24b4d138d8616da688c1631735343e1258cea9a1b0eec2a84c0d8796065c60642d386060b4a685c03d0da1207e12e881e9853136408e45078776008225dc25d0a0d00ee01d818100e9106e0618c490836129464183e901c50c6625a84bb0afa307c61482e908320c62245c48b09693426021822904462fac04b418d8786059c61a40c5818a06340984d0786020b4a63fc0c102120392631c3490d152e4e0c186ce8d8f00f463f808e8a0f029413d8507010a003400886c70135141e13d83ab07622e4c28342798482091413c8c6299d70db414e4091880e05040484cc5807a33a403a83f319d511d601c839887c7103423a8cc487bb0f8c2b783dc983703b45b946098b8a18224f0c2f30b69241e2ce830505a900ae015806c8bf317e459e41bd837a11720e3c05d038e045a458c2bd1835226e15582409117241c44580cd01962782445c88b113603444584d0586120e22681c0f107fd0bae17582e302351a3e2db868f0d85249615b838a920f222c48380cf124934061e1816d010d33fe2c485b499fb11541b2861e99f72aac24a8aa899f3018427383a294e70954539469d889a1a72436c39d10d933de02f823483e70b440f94cf588962dca4cdc495133526761d2899c811b02345764cf3877a0ebc2aa851e9967162c6594cf1805200de01b8050811b2c7c0468a9899df234c4618325118928264cf89ff098e2822676c4f307512fce3098bf299d705ec22e444588060ea221fc03d07310c5e21f83af08890c5618a83170c3532be0188cae99d300f41cb4c5f8bd210ba1bec40718bd02ce086803306ee0df46408047018202ca637c3c5173502ce0598c6e99cf00e41cb4ce580ca019c07786a8989f00c46278c24995f0f1465745d1879a3092294c5770b79148629083b10a51173e2e785d1077d338e1a7860a99c313045b4428f851e065404e4cdf8b1616da503c353063128062e2860a93fb18f41b1853f0bfd26860938a60933b27f44d0899d0982266a4feca01098e13144fe4a01940e130c5004cdd89f6149266dc5cd0c393366058808699af10341e483be99ab13c42ef852499a70ef421e4cd1806a05bc0444c8f804e323a667c419199b058c5d04151804a05440364ba382ba2e8a665c0b1173933260148c94998f00e40128c8e998b17dc21d4bab89f6155c14383cd051a2eac2914cc3880e0ea2660c419034532fe27d854c997b169c16a4cbb8bbe149a639c3c518e5141e052825d0a0d32e62ba819d833a0262283c27b010a026c1d880170481105e20b8506996f1a2c3664cb5807a01d2603cc0706c23092651c031194532ce17985b2993b02fc64e4cb18bb20d7c30d4caf815e32b61318084995700e436845078a0e0efa654c027006e323a653c17d0d9d329612e8088994702bc12e80848223010c05485750d520442650c19903361aa4622c2ed02230444574450d89e614325bec04316f930c61138c30836f02a413d81b68aeb0264622809a87ef0fdc2ba4c4586c231125bec0a916f9327e0b280c3026932760bf840901211a761e883f907be2eec34e4c9b8d161a941fc8b73080a10aa64cc111008d325e0c28074970b13ec5c24c95843a2e02649c3030235324601b804e991f03f40274c8d8a062e12643c3c5190d322e01880ad010532260518846990f09840444c85878a02c41318086891f07942474c7d8b3a31f2046c1890119320e07085a901c530062e98a6097e3065c1e58c0089ff0f345f8439589520e5227ec4ff09fa1602640c0e101c616a416a4c7f8732)) (q (ReplayFast.packedGroup 6 0x2ce6a281e304ee035c06a80db10e607440df80b318322e841dc83bd137a0d84120820d04920ae42758a4f17ee2a02439c0d70606046c0238065137a068c1dc8ba081e708344de404b83c6012c0794425884e1094439498391c2260c19e89aa9347268c43584c5125626e419e8a0c934723744d1833d12fd267e4cf84c314092df62c282210dc92de63f28765102a162411047218e421cac39b87350b1e088249cc9bd07722e8457d48c9919224e449b8451128524e6227844d1271232646588c9089623525b2cb5d105610844144b5d906621d4211887a8d771aec6af4ae78d821b2c30186a7183620f440d842308e529a61298d18937b036c6a04361840626f2147c201012a0d82034c06914d230cc1474ab38a0611aa535c03d14d516e62dc8b910b2e147a549c01118ad284601880a1010926fe13e8c2c937b07fc01049bb8abe07ba4d4c2010521269e1e68b8c89fb0ec4669417f82fe2b9c5598a9283eb140412141ef83de13f42f9849b0a4107be291852509361264635400383ea000c0f74969892a2d12171c2e3134e13044d442e3898e1314508423185d20b8c118496784c21412027c039009d0c061808d2692cb25944dd896708a226fa4b2c9bd12ca112c4b449bd889a113c4de42c5814230d2144c2891acd030618582c4808b01140604093801a024a574c0a715d129f60388c5494f3183c2a34a6f816205a401a8c4c8c2700f430983c914d7151c2538398851f29a4640428d879a028c146828f17d513261e48bf28597085c24a84c8850f00a4608418f8cf2062a096c21519e101265fa8049050e156c165818e813b0f3427f85030516005c00c83bf013a04b45ff4a69801e3162299c4a909e614ca52fc53f06c6186a51bc0cf15990d861b0829094370a941838d80927b0aa46c145f9878a1232288c18906f90636050818c8857119c201842a891b057c645446b879215442a586130ad910a601a8c86881f00d41f2c169190d05860c8816087c70214008835a87af0f041f143d5840e123425c417d82fa32d21aecbdf0a210b1632d84d70b750a0e18585990cba16f213fc1d51a0a0e2c1aa82eb00ba0b2213dc95712a618ac49e422988d6119c5b141f396ca11bc5ae41e582d2322a0dbc25d19b106d62cd85bc83430f140518b9c833b13ec1e08cd6833710342214027804e066610f8b80821300bc0f940f98786328a03dc5df0859009625d8065004a28dc03d825517ed01ee5358025897600940328a1b04aa053c03c4025897600946558b3a804b01ec01280f9029e2de207cc5610072066453b847102a6339c1f9827b021229bc12f801b002e078c014804f00a203e410882c706ce06d40bd809f01ee2e3c6a9837f0936174c2fe41998ac214241e08a6f04be140400d81e50a4a17e42f8840f0b020f941eb83f319cd009653a8b3d004a10a203dc4bb00f5052e1818d8481570b9425e407b829629d455d80ab00f62b0a0cac039191d064e1e28cac80f7095403d414b80ca28fa088c5a305b502ae6638acc80cb019469a8b3e80cb12ec03240a9892a21fa032c0ab01520192084c25f1ab501b6016806c815304240198043015206545748c430d5208a40c983d4821302a41e5819d19720b8c088406594ea02ac02180a904f6025c01980f303c604245be83b700ca0d741218249198104260548ca080cb02a4021806501360f2c04b803319ca06841cd822d1aa901960198043015209fc1418c45045a1aa41cd8064815704240db827b1a1202aa084c4bb14ea09546ab814b14b229f413d80a90086026c1e58a79012e29a409d8a5f0336066435480430152025c0cd825f14de0b2416280110ac604220a5c1b71b26052a6abc2571aad364e03b80010da1355e0db8d57092a14326abca81198300b403b414b94f62b4c0a58b0e84b31da40f58772836f12ec53a81b704b22aec03d8acc836f06dc59e4abb805a00bc52c4a6f84f631ea4e1c393075a0eec2928d570a45270609f8a6e930327044c084c51385056e0a3815b157531166aa8c4482133414031406582120192570ccc1026902460c48ae0800b05f400280909b2331041ad4d8f8b2e17f269fc3bd0885326615a82a9048131fe0f1824698d717b42c04b8f8ac231aa0c2c18519691a860198067193201a22a4c4a70a910b3621f8ce9196a2ddc0fe8b690d4234ca140c2ed05020b341ac854c850b241c275428185020a12530c503171d0a1614282ec8837156c13e82c8831f089416440ab8156010c04b818f08360edc0ca8d351abe00441238a610afa31fc25a820e98ff042c1cd80688853096403b41e1874e10a203dc15500f504f60f0824680db04f403643d581820fec2bd83d505aa31fa633c21118cd11a62348d3e9b1b167c2514d4585fe0bb268ecd1d001a003c051818f02be35126c5c3ff08c936260858c3100c5065e051828b032d132625484c89b0f03ac5b94d8585ae0b642d183169b0708041194d8186aa0e1a6bfc5a507d135f632f838a9af70d6430f454984ce15226b6c0711ad935e61298d778bd235d6279850e988f054c6234d739a621b2635986c89ae31abc6b7c6c10b6d35b62038cec9ad702846b4c87f0ba2159a605c4f31ab904ae1298c0a8183042406080f681e7026c1d983b707960084123809701e604aa19fc2d1067d2dbe1298b6e812700541e18167094a) (ReplayFast.packedGroup 6 0x3414681835904860edc1de887d08ca121411288c903e624fc4a082858c4a250a0d1c30305a6035406d8151008e068c13bc38306fe046c02b81e384ee078c28382468347153c18182d50af60b5c694819f01e60a140d182bd05920ddc68182250337120c0cd8484859303cc0cf8d29050a068c15e854f06060b542bd8d0503aa0ffc112c8c908be2d4a0d1c30305aa15dc1698cbd120e05441ac84b70c3634140d1822509650af64aa862512ad0a160a88223120e067c0798830845b13ac1d0419f81ae0b4a0a7c04706060b4c06a80d70a8a06fc0978065023504560328aa881e70b4c079819f0272054402380d50a8a06fc0978065073d03ce0cf80f3027205440918303029e08fc0e8805d10d21aa408a414f8246067c0a781d5045a05440d1814e845b04e40a58154833f03cc09c804705ae0c0c0cf82c30aca153c11f8579045a0a140ea8326850b04e4079819f058608fc02385650a9e15e411682ad05ae0a1427e8242850b067c2b28d0506b204e407982c3047e011c2a78579045a0b5c1818483081a0b54694857b1092340c232423f8102036c169422d808e067c15680f314ba0ddc6a281e3047d067e1168303197a067a116c0f30272011c16b8303057a0c0411682d3046e036c18b808105c608920cfc28501e605440cf8223059103ce079815105a604341ce45798a8a0b4a079c139008e0c0c07983af0af204d406a81188af315e412e8a5c8af303cc1d883ad075604e409182d706060f0c0a78281064f349c18b428185720ac415b81510606218c08c89bd197a0b54483857909d6078c14084bc81e70adc09c82d7193a0c9c3508a5d01e6110a350cb9b05a503ce1dc82b7193a0c9c15c82b10272048c16b8303062e103411b8119186a053c65e8907090603cc275432782720b5c6b28303023204e4023830301aa2e6c17188671a8903ce079837e82a30c0c16a81510b4616742d3888105a6036c15c82c301ae020406a85770af60afc023830310ca0b8c6a2886714ba1a840ea81bf0706156c276861b01e6340c22f8a630452259419387ae90cf151409a81bf10ce04ba350c1510b4622041698123008e035c15c86a110c9220616982d70b46054415682b9008e035c121887d876234fa439c25716790546091804705ae0c0c62885a30b3a169c16980d702a2327c3548873125121de4778913065224d2439c31703aa053c277822d023521c62288c1a8d532e5c15b850482a331442d382d301ae03542ce8123008e05440e882bd056e0aac27786a910d204d41de82428d53251c47a81e911c5054662885a705a6035c2ce8123008e05441bb81bf0a8a1aa435088268d53089427746a196be0de60a48afe82a321c416980d701aa036c62885a70b3a048c023830302a20de4350811a82a3341443982b109de0974682835905c609ec354815090e331442d382d301b6035c2ce804710e213bc158822510e70204171882690e30b4c06b80db189a048c0ea82d301ae0354023830302361aa6032812f0a8a053c41346a18d521a8241ec87d10ee114441e46518ca2197418b414f829e2704532414f828e053c575486f95ea051c53d486b8bce17945a3486990d22bac0a48b1682a32c645b38a5502a22a22434c153027e2c12433c3b51ac121964968911065223b2097c357025d218e02b823690930eac1da87218886121225bc3591a89067e1aa820b1a8904be097819e85c70d5c1bb854514b908de0ea811a844701745b6404b8096203a0adc303023105560aa815b14ae052452d415b82862ef20aac15502b5082646e84c71255031e16c857b018d068e08683a482470c0c16a857905a6035c6948907197a12fc02381a30e4209240918209137e12da104c20905860b8c11189ed064e2512111c2231101048e18182d50af2241c65e84bf057e0af411b84b900c227fc091886a8e430c0c25f8721057e0ac411b8061136d1c8616980d706060b542bc8d29120e32f425f84b904120ae4390898083470c0c16980d501b6241c65e804703460d84079820905720ab461382d3060632f448380470346078c4de47218e42130426389828e43271447b832b135d13264a784c311c90c6648b891f0c56248a171c2e306520cf446d84c7123d0b8e171832711ce131c4ac42e393e6130c4cc4223898a2122097cae1025d081e4a58919065223ca079c20701e5068e00f83bb034607de15282468347007c00c81a3041e0ab410441a384160eec059c01f048d012e2638760808f0c0c1a982d3197a0b544838d2901b6035c2bb8d45140e078c05984bf03ee09dc02383b300320eb41dc83bb174209042a781bf056e0ac4025820f0346132418c4047897e078c06b80d501b60c0c4de8361008e083410482c305720e7c4d1420985c626b450a41f7897e0b4c18180d7120e32f41c281bf021a2e8411a83b9137a08344ce40b386a60b4c18182d51a8a15dc0f18a070af6035c06a80db1a52241c65e82d701660e141c381a503aa07440df810d1746188c60c8ba11a060ee41d783bd137a0d84104824104ca33cc28f86210abe0e7c433887110d2218c423886510de112c5738d3081670d4c18182d51a8a15dc0f18277052607dc50382d301ae34a44838cbd05ae02cc5d184190236013411180471a8e26f41d683bb0e422de42218241056e21cc2138b7d0fc521ce53b814f1619))) (q (q (ReplayFast.packedGroup 6 0xba41c281c903a20b5c414830300ae016417483850392075404b8907018e0e1c0df81d1008e0464324882e823320ac41885df02e2046204bc907018e015c02c804706060ba41c281d1037e0e1c0e481d505ae20cc320882b012e056a063c4bf0b7e314c181805700b20ba41c281c903a2082202cc059097e16fc02c8057018e12fc181823281af1ca401040c780b2048c06b814b018e015c629813f0412017408d419b833613244a4419b8336237c26088e083371314263894482af0ecc686411b83a202f202cc3031a4e016204bc8290b1220c2021c043012d04660d1811b1049016616b8047096e35141ab80c70246035c0a58303197a01644838119123223344a68931129224ec22781710335046648380590246035c0a580c71a8a0d5c25b804705ae078c08c831902ae07dc142893e83c7161c2c9893282b720940d188310237066c41a4119920e12dc06b815b00b2015c08d8119021a09941c58661030f157c59d4157830e257208cc12301ae052c16b8059062e056c1248d45060604641bd8156830f08b44a0819b12b1055e5418adf02ae2d8a08dc12301ae052c16b8317018e3514181811b16da0dec5b28b6280b3048c06b814b018e35141ab8059096e015c02381d503c60e2c311865d12020c0c65e8947068225542c68953123a233c4ab818711c608c402d882e82b7048c06b814b018e35141ab8059096e015c02382070922056c11181e30a42255447a850b14e5088e16b88770b260c5c1128223084208dc46088fb11d6113c0cd890711ed08de28581f51665088e490895d045a066c483895882b7011c02c80c70246035c0a5805704460b5c43b815b04a6094414a823703c60c5c112823f0842239c41981d100b602f20cdc62b033508fe0fa8a86846f2554194891c82b7081c16b8047018e048c06b814b00ae12dc43b85931a8a0d5c1a088c1120e08dc0ad88f103c623d20adc8f911f61894227815a840f048c06b814b018e011c1818cbd040d08de48f8959065223da111c8fd12060ca447441718b12163c4ac415b91f223ec13b88f6829707240b840d7833e035c0ad81d503a22e5c0a5415b81ae015c16b838b044619440ad42238caa078c18b415b8606035c0ad8cbd172e046c111805b141213bc59d420d85f633fa06bc3031a4e031c25b805701ae0e2c0e481d105ae20a41c581c903a207544198c7d105610845b181f78c62189c4ad40d78246031c6a28357068212dc02b82d70c460e0406b81f70192083411b88c711a6163c11f85b1120e234211fc58f11aa1b0436186d517762c4c467844703c62324465822b08420f3c1ef423782460e0406b823700b2031c11f882100ba23fa11fc4b7018e048c6a2838101ae083411b804706820d5c311823f04f609fc030882684ff035c311830305aa241c2c18833103a20d441881878b8e07e417d8d2f0d821a3436a86810626061c589427b896e031c0918d450702035c1068237008e0d041ab8623047e016c02e80d706060b54483857b0b0624bc13d844708a2113c23f822b126d09ee2e486d90d8a09ec2d888e484f734bc495423f918a248416b89130b1e248c18182d5120e15ec48f823f04ef2c4c36c86c50b6108fe22384510456245211bc381192508b64a088d3089e2572112c91705c62502106c3030702046c25f830302460e0406b80c700ae16fc65e8233027e0174104c82d1062131c40e41f78702056a06bc0d702e5048e0cf812283c707546be41a39056206c2278834833716c40a8c6d30b9104fe10489268247011c6a283570af1031e6a28357008e04e42bc830305ae011c02b8059018e07541c5865f0cae048c32e8d45029e0c0c65e813907860bac61a805d00b613bc5048b0f027e2bfa091c13914ba21f46098cbd18d9031e09c82d7193a011c6a28357024615140638139062e053e0a78b0d027e2bca0a7c15302922b92091c15b018f031c16940f3827210945ae40c7808e12dc6a2835703a20dec0798c7d05ae048c063412f827221745ae812115f5048e22f83030246340a063c1390a8a031c5318c6f093e07cc0a740c7818e08ac2bd857f0bfa04bc0a7c857065621ea097c12f089e217c1958882825f20e441f8843084618ac5b140c7907a031c421844b107503ce09c82d706060c9a063c44d089e21e202cc3551a89015e0cd83b1008e031c00b81f702a2067c0cd80590446031c079830300ae046c1c18c7d06ee32f46a2820d045903ce02b82d706060ae411f832701e5031e18180c705a903ce1e385610749031e1698047033e053c063830303360eac0a882230aea04bc02c859d0af6036c1d883af01e608a411581e3096e0dfc6a2822506aa068c13d422987fe1172063c30301aa031a0f9c22903e504be0df812e824715ec16a405982460c0c0a8886303aa046406a8047046e01640f1837e8247066c1d6830302a20754023819f046e018411183b1075603cc0918c7d1a0a12141ac8355086a068c13f828116b20af441841a38572090a0cdc19f05ae34a40d1827703aa197c0cd427786060b4c06a80db02a2011c13b82c903460ab415c830305aa15ec169819f01e6048c023854f09660434682824306b20edc1de8461045623245a644b385920e840a842e3865223c2164c19f02a2011c07982d303460ae41568565073a153c18182d50af60b5c6948907021a) (ReplayFast.packedGroup 6 0x13144cc413f93ba247c19d89f480ff01542eb82c306b219241818bc117a624940e083171a3e04fc0df807f1af506fe2e686150ad2145c0df88e5129207ac48741bf86560c8c4f3413f81b60b0c1ac864917820c0c1c382e500aa175c2e6857f17a624940e881c1062e0bbc17381d7027e35ec2238317034a08a41e585690ad60a4428b84bf037e0b7c195832311450b7e442888f03d6221a0dfc1bf19de0d2407482df0d021b042db8cd10b0e242a16fc1fb03fa235a0dfc1bf07e20c8c1bf41bf85be07ec0fe81bf130904fe2eb807f8a7e14f403f8c0e81b70b0c1ac864917820c0c1c382e500aa15f42eb85d5064e17345e9892503a2070418b82ef03ae069468f8319027e14fc29e807f01b60efa09fc2c306b219241818d1f17822f4c49281a503ae07440e0838705de0c5c17280550afa175c2ea8327063217346bd84470ad2146c06d83bf07960a4409f896f0682262a193c5390979036e398832b1015015616183590c920c0c5e08bd3124a07440e08317070e0bbc0eb81a51a3e187452f861b088e14e402a831906f6124434980db064e04fc4f24327864e0cac192890c864f25444be89d3064e22f209fc323064a254206dc3811315015616183590c920c0c5e08bd3124a07440e0831714be186c03f861d070e0bbc0d28d1f00aa036c28b8693175a263c09089e903f613144ea813f11120d8619d88ae827f03a4668819b0d82032c09f88fc837f032c0cdccd1175e040a090c96b118a0cec4bc40db8242036c4b581eb12e9036e06d81fb0a56066c4f788ad139e118c0748360833714ac0cd89d908c6161c6b8419b8a56066c0df4361869a31a20dfc1fb0a5622a444b870f08c60d345f486b708ae1a2c07688a4833707ec66886c10d5e04fc23189cc8243258444a8997132626244c3858b098207f409f8d6e81b7131426189ee80ab0b0c1ac864906062f045e9892503a2070418b8a5f0c3601fc29c852b0c3a111c1c382ef03ae347c0df83610242145c02a8c1d17d2123c06d40558c3a0c5c52f861b00fe14645f181a50a5606fc29b8c21048e004428b851903f614e429584470036007c0708be904c2055422b819b07060e1402a4121858619241ac83031a3e2f045e9892503ae07441c382ef14be186c30e844703820c5c29581bf06c201fc090405580aa227a090c1fb0a6e14ac61083c9088e0d64324838705de069468f8303048e307c60a8c0f00360044604845701b603842b6849f097e0e0c1c28055110e0cac4514055869203a434582e10d6e1a9402a84b1031615cc09083f912110e161a4838501d21a2c17086cd00aa062c090832519a225621c2c349070a03b41708055031604841928890870b22dc45c888d0b4a2ec445a438383f6118c35b8c6301d203b40f5889c80ff01fc28d8c1486c30e0c1c08361064623921b0c34909820c8c44288d701d207f41b0438391b2224c4c6898503fa0fc21c0c323064a239c34988de837f06fc45f832312bd06fe0df8381064623343498cee870325b4461869306ff0cac4b941bf8986118c35786c103d606fc4b8437b8c3614e430e844714be0c641bd896312de07ac4bd437b86f62384191898a86f70d040f58a1311762744193894486c332dc66843419396279448688a1064f07e41f843198632276c45589f1123626544f580e9044618c44f985cd0d2607ac4f643178bb22ea45b8861b17fa106400e831717d10c663a289770bb22ea45b8861b191a0c5e03f851b04c90c0e17f838685d713641cd420b8a8e082c2a6402d805a3542010c3d509720e4c01042c992d22d1a15ec2c905790b8e2a98cdc85930b244d9862513610b26316862913890af64e489b50c66271a14ac23b0bb90a162f685f318390a061e2803502c6344413b80ba84ff0f0c044427b87523354216427784c62fb2128c25d083501ee03d8526847f3644292423782c610a2118c6450c3508b61308d36844b0f141308a1080930f3402442238196040c5d789e0841b1624438869b0b69082618585ba840f16241e886988407166c6a641ff839a07de03e817883c7167454b41bf8b0e16da082c0eb0209068e21983e882e310c41f4415b838a02620a5c5190c4a1f2a0a3c7030c5a1bfa09fc34d01d21a02097c54b0c35046e1c983bb0942128c2af811a8247177460e411b875a149425140f386aa0ab41c640db8bae2e2a06ac0d517722b0a06ac141029a2ae2063c0310101025e32f856c80b30ab463d405783aa197c1c6404780ae0c0c02c82e9070a07540e881bf0392011c64e82d305ae0c5c0ff82030192036c06a8907012e03cc01083ad173629fc0a38938812f0d84691872b0e3e1cdc397872d02e21084076869c808f0c0c69389070606015c02c82e9070a074402380c702362174181805700b20ba41c281d1008e216c04b830300ae0164174838503a2011c422830300ae0164174838503a207540238857008e015c181805905d20e1c1c281a503a206fc21388370c46083436586a708e6113c181805700b20ba41c3838503a2011c42f864910b1046e04b832b0606015c02c82e9070a06fc0e88841012e011c02b830300b20ba41c281d1037e07240ea82d7062e0b4c2a2812e818f0c0c02b805905d20e140e882d710ea025c181805700b20ba41c2804705ae031a08cc6c50b69031e0e8832b10a9025e181805700b2)) (q (ReplayFast.packedGroup 6 0x18dc3fa8cd10c7e114c36087470fd6180c60d454d96821f2c3e486250c621f3467e87c08a8b0eec1d684e509be147a29ec36f06e22c1a28dc0590776007c28d830704a913361dd83ad0766154c2a584cd0a3d146e28d87610a3214543a5875d1a5207b43a7453780c60e7228dc16100b22d043b287610aa6141c3b186250ece0d6430d85d90ea22f8417f83250e9d141e02c830b05d113be31986350fed0ba61dd801f04ab36040828386840300641d9809b0382027a0b0c0c11675055e0608b410776007c00e824716e22ea40b085e7168904161a98246818301641c984bf020a080406084ef0a32145412a82e902ae131c3eb8bcd0ea909561c9880910021de45e681e90ec5055e10084ef0a32041425f805907260ba4263815704aa13f629c84b484ab0eb4009875f0eea08d412a805f0109055e5a085070c5a13f428d875f0a6e055c2b54537860e24f228dc39309720b961728b988a0f0e4c4068bcd0ecd13f61c987c5179a1d4a174c51516820e4c3fe84b5097214e417282e9100a0e1c31687c289df03041008105097e01645a0839309de084427e84b5097214ec29c8507074a0e7c28d84c710061894402451b85d20b945a0801f0026006440a88170c52189c3e487f7071a075c35d45078776007c25f8393020a080406084ef09fa12d429d8517048113f640484c70ffa0bac3eb44ef8182080408284bf00b22d04277880908be202c3af86250c620c1c40687f317b6075c37d44ef872612d41c98bcd0a721d8c3b286250ecd030625f8393018212e417285c0896f1d943148766818312fc35e8201020a1e740608519178e1dd40f3875e818312fc0828b41101603044068629172a1f12060c1051016080425f83bb075a12dc3e280c10a4e015437d44b78d7a0cc43ce423388a60fea100c4bf020a01641c98807179a12e417282e9096e012c27e83870f8d04be0eb86fc820b041428d85370a0e12fc082851b0a6e132425380590ffe203c3e3830709de2d041dd83b310221894632823310260ba4100812e899313244074537897e12dc18587c68a37041425f83bb075a16e428d452189861d8228dc10509fa141e260880e89fb0d9c5a084fd097e106c277880089fb0d9c25f8b410b5a106c3ff84ef8a3a270a242c5cd18390af63e484c10f85041602c84bf057a08d408284850966017c37c84c10dfd12ce27e87d4890b0fac15ec105097e141a082c4bf057a0aa41948517094e0af425f82a9091e14541c984a118ca160c2d385a5020a13140f387a0820b12fc5a087650ec611943a787570c4a18c42d787670eb612141ac861d08a60e7c02e8759009a1c240678104879f13143ed42ef80be0e7a15ec059097e08d41778bc30a2a145c2538b4107760eb400983b3079e154450d82bd04aa021402f83a484ab09541258a70879f0eec00f853f04810e963ed87dd0c4a1f7a177c4bf00b215aa12fc2ef0f0106ae2548b2480b313bc12f85150a2e0e945a082a900b206ac1e784b30ed618cc3bd44b387260e4428d87b70f960cb431687a30966206228dc39307220ce419a86250f261e9c3e684b38b4e2e921e7c3cf0ef111962328764879f205419a87c886530f3c3724059803e0162154c3930651097e27783a5072612cc25a825f05520e6c3eb425f803e097c1578c7a84bf004c0c98a7b04be095437342a987760eb4154825f0a4d0aa61d284ef0776007c28c82410552141e283839b0fa9141e261839b0ea913f626087da89df0e9412f89c2899313143b044b787760eb45d385bb0b32147a259c3a50aae0e6c3ec445f88be202a247c7790eea13143a541158776007c0358114890b1db43aa847f83ce1e52232c7530c661d8a22fc8090c661f1222bc7bb0fb618cc3ee4435856e1bf2212c761084707ac3cf441b9022203c31987c687e31fd44088631101d0f86409862d101d0f7e3cc862f0f490e962b0825f07760eb400f839107490f561fd86f4879f131437f43cd87720ecc6918464835306a43a181b30e790ca62cc84a0854700641d982a30576026a18ec3250f4d06ae0d5831d06421dea0d5c76b06521f2a0d4c1ab03521f021c0c3bb0701067e0cf86ea878f0904133808e87831bac37c81eb0dc90ef66b98462876f092c3b543a58a4614946208bca86f70ee42bb837a871f167c24e43858e4e1e9c19587ca87070b9c5eb4381803e09121bfc5a50edd0dee1e0857f0be231721b0c99f13fd0d0628c864d093d0c9e2e685970c7617ea18cc307057e2f6a18bc5d30c010bbe3c786330f1903c631e85fe81df03c4077846485bf16242db410587a2041433983e0854b161431885b484530d54152838c837f06fc06d859d13c6165c5078229066227e2114c1bf0b3a278c2cc8a0314160fac0f589a484471464132412788720e3a034c127180100ce0198068837f196c50540c18b32030209fc1d70cbe2492075c0eb1a5619c433b86030d9a0fe42b785b4819b0344066870c8243006c5ff4103819a2b6a06dc30b0b7901fe0e88b7a80ab0b0c1ac8649060624941c38d1f17822f4c0d281d703a20704177831700aa175c2e6813301b601fc09f81210206275c48b8991114e032c26280e90335040e08189051112236c07484c505a2066a081c10306c22262081c0e9037e26244ef84c50b0a18c42db86cb0cd6040c0a18b00837f032c111819b0c62) (ReplayFast.packedGroup 6 0x724046816b03c61fd43a387190fc21e7c40980cf089e2b4203fc08d01e204fc0e481bb034a01fc25f805916820fc424f816b08722edc3a38719101e1f843cf80e905e6033c0cd41c181e20164193830b075a04fc0e58b41077206d421d886b0e0104fe04686fd027e03c4009801d03a2038464182ff05a904fe02c83b9075a0e4409f849f087a056e2d083ec827f2d0404683f103c60dea078c3bb003e03c4120808d07160aac37e40f18716023421a40db803e1a0a046c08d02c20e2a046c0db011a0c2c15c82e881b70eec00f815b011a007c18583bb1b020902046c08d038201645a08209040204fc156835501b61de43b8862b01e214fc3be4209811a0eec00f815b041103c631586310efa03c43bd4209811a070402c8b4105ca08246a7853f01b61b9c3bc877d03ae18ac3b84209811a07ce1dd8d4883830eb40098314811b01640f9849f0572004c0468bfb04c9023615c80590ad207cc24f825504920d9c1dd83b9075a007c00e82090396070402a843d02621ae42d08be7048e099c14d808c84130ae402c81f3093e004c10442558572004c0eb820997f209920f9c2b900b22d041dd83ad003e004c2b481f30296015429f82650106057c58141f3967a075c2f28700820b11545d4407f80fe04140b0c2b90776007c0adc2ad0481050e1c984fc820b01642b6807e81130ca437d407f8dfa0164044892502860414056807e820b0e4c04482b705ca12e402c8143100e2f4c399801d077224940e081310776007c437815b14360414458415b8a4213243ff85990411050e15b856c8113016404482c30ad902261dd801f113601641d6801317a61ddc04480db94d229c412d8b2281831d9440181eb0f4502e63bb87ff0a162042025c04b0ffd01fe1cf87d880b32d0406080db00b202e412a835502c201fc0ad83b9002600741c58d8117a607040eb830b05fe03840988ad315ea050c39987350e5e14fc315873882c3036c0b0821103e5095605c80590716030406d80b902c208441dc83b3003a080455481f3039607040eb813115ea33145e48cb483e7004c00c8d5f1ac5056e06d851b018201645ab815b03e62aa4136856b0f1507ce0ad80b900b208041c5415b82b6036c05c851b02c208440608059002600641c58d81042a0c2452280a700c5056e05c835500b20b94148414b8296056c3fd86250ff1056e31586311031052e40a88170c4e1fda09fc0190766075c0ad40db817201641dd801f01b60bfc12a40db827e126c06d85170606052c28d8b4107760e4c00f8391048a2e94125877b0ef218943be413f81b6154c1c9805901720b9425e814b02c20844276830307760eb4293838b0772007c009839100320ecc00e82610692091c1a9838705ce0c241ce8d8907fe2f4c02a813f03820384220845b026207cc0aa872e8693036c2a9805901720b940b0830307760eb429382490716146c1aa8d8105220b9c10a8349198228621a4c0130032029c6c4430381b602e40b085190a2a34a412c414b8a0e02e206dc0b907760eb40a5851f0936036c1dd83ad0296147c24d80b900b20e441a48bcb16820fc41c582d503aa0c0a1bdc8110f3e0cec39943498172016418482ff183a0c0e5a083f107720eb4009801d07162f540eb81c502620384041837b02aa1cca0a5c14b06050c5604481cb01090c0e05c8d2902c21ddc0abc1e70f3d052e05c80590776007c0a5830b04a9052e02c80b905ca0584108851d07260ecc2758157097a32fc1aa814a82af058428e80b900b20d640a5c30308461ffa05cc3e10a360edc2a78579120e02e41f08b410f961f2431887c10b0a058417d85450f86052c20d80c10a1208ec29d83630a7e1e9c3e2861f0a9a07ec24384530e7a125c3df83490d5a03b434340b987c22d042bc87cb0a9e241c3e486310f82052c20d826100b20eec00f8019048e2dc45d4831508aa1bbc2a98a6d02ae02e229dc3930a76285a2bcc3e10af1153e1f0879307c205842a281eb0f8515161f085170f8d096612c81e703d21e6a291c1fb0441146e02c8b1a89df1eec27784dd083513be26c84d708ad137e31a86371029133627788150c6e1fe21f0c05916820dbc58d430d8c5e1d844fe876682c315140b0851b16fe31f4186874f09be0c6c3a841618a36151426680c116820e440b089fd06c6336c223880f05f218dc3fa863f08a61d1c3f580ed177e05c43f041619682142406081610a360f842918393099a154c50b854f0ec6139c3ed454f85f218b4402880d0b0e121c347452387760eb4291854f101d0f8628d8545168214541f085450a3a058424d83bb0726007c1c88ba50489146e28d81610ea61f1c27387ba8af314643e3456f861a2dfa0b8c5a102e1151628d8161168215bc2a2841b09ce115a2bac8170c5220522b7c51b02c22d04232876109c61d52266c51b02c213343a983bb003e0904123856f0a321d822b7cb41096e2dc43b085530629137e1dd83ad07260ecc2e98c2f1b1d13360b083bb0726007c1d98247099a139426f854518f2174c6c744cd8776007c12382410a3605845a084cd02962dc418a85530f8d052e3e487cd02961f1a266c1610776007c1208b41099a153c40b880f0c52146440a454f8c6618b440c8519102513361dd801f048e03045a0839307222dc45d48ba5062a111c2a984cd060216843cf880f0fc2)))) (q (q (q (ReplayFast.packedGroup 6 0x7f45b4413f8b4a1282073c4dd073502360098391003a080c2cd81b501ce0c14046413589ae0aa2097c3210f65039e1c88433037503461c987d709a21d52066c3651a71032e26e84e309d2026e21287fe813316a41f7407f819a1e5c065871480b32d0402c80990272026c0f1813501ce04bc0e98b3d00fe20642f18acf047204fa03fcb41025e01fc04c81350c52056a03fc0990272026c09780e703a604d403f805916821f2c3c98b3d0bc62b3c06580d10e22080c3de412f826a078c04d809900fe01645a083bb003e165c0978201183a174c1558411048e0abc14881e706190abe3d383230f250aae16a87c6840304d404c807f0f820cbc3cc412f825e026c2cb80e7026a026403f8bdd086230742e98acd0272222c18f879101961c3a073c1350136026409c8013003a039a0f1c1350136026409c8013003a078c073c0e7040603820f1c07f03c6066c3e5809b013204e402c8b4103a621aa0f1c09b0383165c242419b8382066a0e9c3b9075a0e44221859b07d9070619b80988337026409a815b865e1e8a09acc7d013503c61748a84813701fc04d8b4101e21f2c02c85e51679026e04c8139168203c4266815b026a2dc404c8b4101e2066c319809a83370c7c3db41358772007409a81050261056e2ba86330c5a2062078c0f102b6044402c809900fe2d0424f85a3090a007409c801303821f34315819b0f8107460e986ee8383168c242801d0272004c174819b88623144071415b813204e403f8b41002600740ad80e70b42066c21881c1090a0ba20e0c7c10c5612143e6419b813204e4009801d01ce16841c883e882b701fc02c815b0f26127c5a0807f0132066c3e6862b0f8210c43de80d11599066e2e6813907720eb400e8c1d0b4210f431f813106462dc43d3415b96820e44316815b025e026409c8b4107720eb421e819b06e20cbc18f8ac30f4a1e4423b8ba8833704e41dc801d027e18fc0988b71063e1e4406887aa827f1f9c06887a481e3026403f87c901e20cbc3d040f1813201fc3e480591a96026e18f87b4813302644838099038204fc078807f00b22d041dd801f033618cc31681d10836078c04d881883a307445a0419b8132070409f80f100b22d040cd81d1886e168c33e82e883372d0402c807f0836070426680f10776007c37f81cd040214f415782408133070409f80f100fe01645a083930722066c24881d1057a106c2668b3d086616ac15a88150f4215d42858ba50ef2080404c81eb08ca0eec00f82aa856b07440cd82bd01e204fc5a081c100fe106c02c8633062a1e8a155c2b50556091a18ac1eb03da1d9418a877a857b07440e0813f01e22d0421b82bd06071fd431b880e857b2d040e081d101e204fc21b819b00b20c0c31b87a103d607b415e8779062b0ad4132816d0a790c0e5a082e90f321fdc18181eb0eb50c0e4fe87850b9a30742c18059072613443f981fd072613443f984c105e216dc36086af19c207b42958771056a15a2174c2e90ff618b43fb42e98c6e18bc40b42bd8eb618dc3b141d1838204fc07880591682074421b8597057a0c9c1748bd90eb618bc3b342e98ade1d8216ac8130c5e1fd215ec1d101e204fc21b819b038201645a081e7864e07ac1ef41d1833612440f381d10181079e0cd81e70846016459e819b0a1603c40f5876904021baa0f3c1c103ce0cc43cf41e7833616340e08b410c6a04fc20f80f100b22cf42f083eb0eb612dc21982330eae1d641e883db0d2e124c337419b838204fc078807f00b22d0415e81e705aa066c3ff82e584121f5216ac41b08ca0b54401863310010b5626d811c857b0e4c21b82911b1a1fc431b88008523066c3f8862f064e20120f3c0f100b2079c3ff86f904020962104c4e30735079e078807f00b22d040cd841b04121e840f3877904021bfa104cb4100b207040cd80f10c661e8c10481e70ef5070603f805916820e4c0e084a3023a167c27741c1827e107c078807f0726070415687cb086e10e43e087bd05221d4c26884110f8a1f2415e82d50f2633443618bbb05a20f72148c07f0f8601fc078813f055a1f2c21b87c105220b5603f80591682168c48385fb0f92173431587cc855b016459e85e516810aae1b1853f13510a460f58792838301fc3e3413f838201fc09f812f0f9507065a0805910d60702119c3910465070609781c101e22d0440a862d103201fc20d83bb003e082404dc09b048109562d384a281370eec00f8a5f0bb2091204cc0190766026404d853f19f908265a0807f08360164380820180fa0aec13241e389be1fe420d81e3039a1c020f1c53d05761c020e0c12f120e07040e8cbd10fb907063d180590336200c0f587648377166c1f4419b87261664251412f80b2127a078c0f100b204bc078813f80b221ac5a0412f893e1cda078c07f0e4e2d041dc801d01e204bc39a86370c5a1cbc39c863f0b9a04c460e8b710b461c9418d8722825f01fc39380f100b22d04097872f0c5e0c9c39c412f80fe1c9c0788bdd0e0a10c4395801d0026038c63e8a370e4503c65a083b9075a004c1c8801d0e6e110c3198735040631f42cd808d81c20fb203fc08d01e204bc03f40e9901e204c312881080ff02345a0813f00fe07040cd80e90fea204c21c86271021066e04680591682127c435881081d303c409f81bb07720ecc03f81c108c2) (ReplayFast.packedGroup 6 0x80602281e787260e442d1858083bb079c0da804503ba300437686ef063e1b820fdc7bf08961f320f3ca5d0dc106d602281b500b105c6022839102e1036606c81e38b42075e1c8843907dd07561c980210969074e2cb86fe83a3167c28a84a28393082437841b58caa1bf2091c1c903690416409852f100d03be40084c50ff9019e267839a808b1bf40828013003203bc0338045024606fe2af839a8247048c08286fd01de007c00e801300323484380806300ce0ee41d6839118520f0434a86f30876108459b4123820a004c00c80ef008a019c37e865f05d606fc3778701020a004c00c80ef00c61be419b81eb024506ae0d58b20839f1d8c260875c8393111c225817f0de907161dd83ad197a147a0dfc1050dc906ee408879f06621f1a0dac44f0dc500861dd801300320ecc00e820b0042151a0cfc39304a9066e407880709821ffa082c1050df9064610284d5097103d61dc839107660fec1ff80f508c105fe1c880f507f9058617e85b482b716442c287a0820b04141cd86f082ab12cc3eb414b8b4e128209ac52f19c5041e00f8013003200740834123833e1b82083c6ef1a4206cc36f410589ce1bc2081c19b055a1f2a030c061074103ce1dd801f193103be1ce86f0811316b437282930726157425a8d630df60224026852281d30e4c0fc81fb0dd2150c37d40db889a1fba059c39f0ea9026e1cf87d503d21db202bc30900ad026617e82de811b0a9c1474047802231ca022c70101322d04059804507e2036c161801f0026006400e86ff0c623482022c099011a03a407783090906011415c8bdb00ae0d5c1e6404581d2026404680ef061203cc04d8cf90032007c1cd84cf041e0e7402e848305d60e4468180470e060d645ed845505da156c022861b0aee0b6412c86e481df026c0748099011a004c00c80ef06320e2c161853681df03a404c804701b60b0c38140e9808e204c04c808d06b20e2404c808d05fe1e7c19c8777124a1bf204dc09b0fb1036e04c808d0715026e04c808d008e0ee41c880190766007404d8307057e0c641148383071a0d5c1a98749013e04dc6c5817e8137026404680db01d2026c1c540e98de20b0c02a8bdb0eda0bfc23f40db968202cc1d240cd84b21d743a781ed0e9502ce04c830b011a011c06680b31025033604c808d008e03345e281be819b0c2c5ed82c3178a1bc2059c3590711026e16186e4813306d40cd809916821f2431887c1011a120a04cc19b16821f2431887c101321e4c17980470f9a111c22984550f7e1cf418e80ed03361f245a0841b008e1f341c983910bb22e946588a5f0a5614e412f845f069a07f434382e10d661a8c6708b730f8616943de4099808e066c3e68b4107260e4463e87c90b0a18c43e0809901362e941c2409b8336023463e87c90b0a2d0431887c101320ee41d685a90e4102660cd8b41008e1f3404c87bd08ae08cc3df809b0aee169c06687c30e7a03b41cd819b0f922d0420d80470f9a12fc273846505f616dc5df86c1088e1abc0ad861881371f2422b82330f7e106c60e85c3073612fc27784e7099e1f0c232845f090e0bec1038d1281330e4406f8433013102360cd80b301361f1c04686bd09c61eea046c19b013602cc04687c10f8e03bc3c980e901b503be1878bb50f75036e3c987c70026007438880db0f7a039421080cf15b5036e09a80db0f8503a60cd80b3013602343e381350f860ee41d6843b01b7166c5ec81eb0ea502360cd80b3029602cc0cd809b011a1ef41dc83ad0e4e110c21381d10e4e1ef4009801d0e22038c08140b38136011c059835906a6048c3dc859d064a1e92059c0b301360c2c1c340b3808e0584409837701360c2c0598529046102ce1dd80db053e02cc02381611026026c1dc801f002600641d9801d16e22ea4658819114c21a0c09882b70562072403187d909a60e7a04dcb41013618c40d28047033603a420d87cd0f8203bc2ec8ba91962041452f84530a721cf412f87bf08be0d3407681fd02aa041c0e88710820f0bf408386810ce10556026839d08ad03be0cd80e91682026c31887c101de052e0e686ee81df066c1c240e99682026c3188047003e004c00c801d01d203bc0a583f11a42015419e877081df2d0431880e902720ee400e81c503ae04c4381832b16e21bb2074c0e9039e075c37040e9803e004c00c801d0e5e072c69040c189b6145c08e409b808e066c3e4881706b2026c17f838703361f245a080c102aa0fc204dc7a103361f2419d873503961bfa023c19b1682181404d814b01d2011c31287c901de05560eb86fe81df2d04312838b01830b0c37f40479682026c302814b03360ee41d68013003a1f2c06081bb008e03bc0eb81c5039e020c09884430e6e038c0aa40ef9682026c30280e90296066c3e580ef03a62f52077cb41013618140a581bb07720eb4390404787720ecc0ea804701de120a0ddc09b03361f2c5a0860501d206ec0e9c2c30e0106ee3028b410136066c3e580c10b52048c0a582ff03760e32091c3bb07720d4c09141bb83ae1c02060cb410136181407480c10fba139c1cd40c19682026c30280e901820bac1d2409b98fa2d040dd81d3036a0a0c3ec8bd10135074e40886270fe906ee09a82e5036a2f140da8b9509ca1d5463e81eb0f2906d60cd87c704121eea0adc41b0a5614fc29c825f08be)) (q (ReplayFast.packedGroup 6 0x2ce459d82318fb201642af8b3d0ab21b743e9844919da2cfa115c65b020603aa0bfcb0b045605fc59c422b8fb2016402283910ca6197c0e683fb0fda1cb419b87be82ff1f6402c817f167608a62ac8b3e844701645a285591691088602c85650aba2d5a107c05916421564592417f8a561f640bf805907220fec06d86490c4218f43df87ad06421fb20bfc17f0fa108362f78c1c84170e4c1c883470686204c5d287b2840f1ffc290880684070be42d986d319bd03860b080e083f707ec0224201872211641fd41fb856e2daa0f6c72b00fe1c14067872283d7047406641df808a0eec1d682c3056e14920eec2e71855012e1c9819b179a012a0ebc393071d074e3e2831f0f6107461c984dd093904d602283bb003e04d40ba41c98ba6068a077c0ef098e130c40440f18b3e03c20e0c04509ce0bba078c39301e106d621b81fe836701141cd839d00be13aa0d1c597183906461c98d8c82eb2dac022417182e21c8c18f879082e30cbc18d872482c3011402e839c82a31dbc3b480cf0e15051e3ad8759089a1cea09ac2a1048d049e2b285630239048e0ba86671681036e09187fb01b61d22091c1230e86112c3a04123889e11443f44105820a1e2a08cc3b9076603d422d4107872235fa06cc5430481035e3ee87bb003e004c00c801d036206b406b873f06421ea4064c5d9134101a63dd87d301ba1f6c31b8b41003e004c00c801d0cca03240d881ad0366035c39f871317ca01a43ca831b0f5103263ef83470fa61f6c31b82f906ea1a443628cff0f9e036406440dd8f76040c06e87de8207190c0e0810281e71f6c3dd87d30c6e2d0431e87dd0b0a01141dc83ad003e004c1c88019003a1c4c0d981610d961a9c07987cf0876108419b84731622035c22381b907f61cfc22687d081e71eec3e987db0c6e2d0431e87dd07260e4419883210f2a1ea42d48ba481d71eec3e987df0c5e2d0406e86650fa61f7c06e87db05f218bc1dc839107660db406480d90f9e33fc360860301d62f943ca831b0f5201a4230873f07f621c43e840eb87720eb400f80130032007406b843d065e0ccc18f87950eda1ea42d18519062d036600f80130032007406c82d701ae0cbc3ca40c98fb60be43e987df0c5e1c4c07985a10fbe1f4c1c880f507da1f44064844b01d503ce38987db0fbe1f4c3e78d2d01ea1b043e886030896361a06ec62f168219343ee8331120e1e52046c0f50fb6161415686230fa2112c04686d90d8a1a7c15285b113c2058416e84b30f2a1c4c67a867501ba1f3a046c5c5055a188c022813501e618243c1873f0a560232079c35108a22c4a061c0e9026a030c3c140e9855a188c2c281190db1030e1a385c5055a188c022839119be182c223852b07f602343e884510e7d02161c885a50345011637e81c9010a0114378408582e20212022c6fd07360e7402684e7097e081c37f86f301861b942c4804501d20a5c1104045808a1bf424285a313fa0e6c27382eb0efe1e1c0f5874c8187081c0618147168103c628a84d90939037e1c981908187011404286530df902160da86ef003e004c00c801d1a42021402282030c6e074a042cb41008a02142f785f51839022622587ea810b011400983ad0112021404183b9003e0e4400c83b3003a348437e851906822ecc37f86230c7a030c375812313c2174c03486c1024e1b8c23086030de634cc1ea40c381121bf402283ad0026020c0428bb30c7a1c0c0da86ef06821bfc3118519003e007400c8d210b462f9406f86010dbe1bcc2e181ed1a59022602280c30112165c0788b410c9a1bf2044c01f003a004c00c8d21036a1bbc149804507261bfc31b8b41020e1bac2d184850cce158c2b2849d0df203cc2c38088820f06d437786ff05f218dc02289e10d9a19b41a2831b0dc61bb4034832f0dc1026e03282a30135030e37e81071682030c0ee80450c9a18f410381d103ae06d402283b907220ecc091806903be118406c822b0dfe1c0c37186f303f61bd2091c01f0026006400e8d210dfe1c0c37681230dd605444f041d7860201120e8c1d7008a030c0ee81b50776007c0e88be503be01a412241d183ae01141c981d1019907ee17c820c83af088c02240df81be075a0f6c3470d821b54091860c820f06d408386ef04021bda0bac3030f8d041e022859701e1030e0f680c301e3080c37b40c39682030c02286fd0c9a1bfa061c1ed036a01142d680f11682041c24286670416030c1118770818707b40788b41020e011410586e703ba05e40ba811f03da03c45a08107036a16b402284850cce07ec1dc8519062e180406185c3041e1a2437683430625083e17c86d70d8633fc10787b9068e1834223844b02fe1eb2107c6d70636083c09185c8841f1e9406f87e683f701142428b41036a0ee43e68175023e082c3b58519062e180406187a70b860d2c18986890dae1724223817f03f5082e1058a67050a096c584420b850a094c58a40f18b5a03c2083c04503ba06d40838be50dee1bbc02281ad0dd61b8c034831b0dd907b6022859703da1bfc37b8b41036a18dc37741ed83da01142d186ea83db01142f9859f036a09940f68773065a1f0a0f6c1ed0dcd081e0da86ee840b161c26085b281e306d4022848501e1080e0da86ef008a18bc2428702840318dc37f41dd836a00740ee841d0dde1b84100832f0dd5) (ReplayFast.packedGroup 6 0xac00c805907760eb41c983910a3e169c0e282ff0cc62e94408812f0f8d00ae02c8285015500660558019003b0a1402c401980fe04e40348059008a00ac03e80ab00b600642af807914f50066022807f005602ac00c805507760eb41c98013003a147c036808500ba04fc072408587420152036c05500260074036808502c20392042c3ad0776147c1c8808517960eb41dd851f00aa138424d804500fa01641c9801f072219a433081df039607745d28611016a2f3c123809516722c6c51f8215028d01b61d683bb0a3e011403e80550026007402e80e5020e05ac0b28a75161601b4578402b803202ac02a8059008a0eec1d68013003a026c29284d9073e017408d85a501c9006603f813900d2015402c80450156016c00c855f00560e7c569807d00ba0a143b4809b0e16046c067837e803302ac02d807f00d2016402283ad0722006456981ef00fa02da00cc0ab00b601fc00c8059008a0eec1dc83ad072202f428f8525013219a40e581f71ab210ea04cc085008a073402a816100b2188c06087a30f421c343cb815b01321b0c5dd86ab018607dc02240c1808a073402c862301821f8c3f2858b19661b0c35581f700b2188c20f83d70bd60cc42e185c50f7a192c3f340c180aa058402c86230b2a033c38e871b19661b0c5dd86ab0182030e20f85eb0ae20f6a060c1ff008902f603f806900aa01140f180bd02c206d40a840bd80fe078c05580590be617dc0348055008a02f403e87690ede033c0e3870a817b01141dc8393072200740bc8177039606e40918ba5026d02ae00c8b3c80ff02f403f405b815601a4253805500b6070428b848e80b712fc02a804500b613241598cf6817b0154009801d01c101fe00c8069013e01fc56a83ad00b20e444dd8261016f2aec03b8a5880ff006459e80590722157c05b807f07da0eec1d685a10b4a147a03fc07f03d902de0b08054813f0e6c02a401980aa0064175809e80572b4c0158a7a813f006428480690eee067c0c888110f3e01140dd833b056e2dac3994019817a03a458d805901ba01a406084f30186006429a86050cca35d42f48059166e0a6c23d836d1615006602a81c101ba0164297826d016e191c00c85e90eca0a5c3e5401984ce016433283bb07720eb400f801907662a8c59b8247013e032422040c38a1201641dc83ad06ce197c3248d75053617a42978b370efa07ec22040c1818208a402c40c181d201540e080450156142403484a7164203041cf85670a56030c14d836d16ee2c3c0538aa881d3015402280ab01d20aec08a839e81bb02ac03485df01ba02f46ba822081d301a42538059008a15943bb82b309d5037606e85df015601a402a80590c4602f40e0863d0caa083c061829b06d60da42878513053213dc23186af0d661b0436d82050c16205a06ec5df00d235d205ec4a70179035e02a82ef0089034602c83910b4208341f440c38156030c0de87628187016431180c30f860ef43a940c383fa0164311829705f21d7410286c916d1030602c8649008a0b0c1b3850907760ecc2b38b210aa2099c14d40bd8366015205bc767052e1f32059cc4103cd01a60348249013621ca055c4a700aa066c07781c1039d026e02c83bb075a0a1429340698492015402c83bb075a01a404d806900b217b402a80f104920e445e589c2813706fc2924069811a01a40cf8156811b30a402a406980d2015404684e10239023603481910eca0ce40cf874e80d3092402c83bb075a01a4142852480d301540df805880b712fc4e140558fb2016402d80550cb601a202ac7d90726026c2688055097e0554046851503ad023604d87d9042201541c984d102aa03043ed805b0fbe034402c86230fba02ac2e2879505e6023432f80c30f75023604d82110fb21f7402d87df01a202343e9405b8fb2026c02282c100aa12fc02c86490c86191c079805b046902ae02c85a70235026e04d8055097e1f6402c86230eaa1f6c1e782fb098e1f5c3ea853b0286122c3c187df0a5615541a781d70fba03a4500409b8fb2016432d810300d31964075806880ab02ac0bf81a50fb201640228055016e02f42b281270582026c059405582fe015423687d900b201143e986530cbe1f743dd8335066e1db403e872880ab1f6402c8055030e2cf202ac0d702fe1f6402283b9075a01540d687d3025611c4111844100fa094c3b640d78fb201640d680dd00d218f406b40dd8fb201141618b1a81af06b43e9817f0fb2037406b81a880ab1f6402c81ad02561f7402a822b0fb504ae3ec80590c7a1954075405582fe1f6402c8623008a16142d886c10daa0db4129812b0f761db4135805516261f7a0d6c7d9035a0162055c0ab02fe2ce459d839107f61f443ec80590aca070c58d41ad8ca6196432381ac83871f6402c82310cbe0db43dd41bd852e1f22055c7d900b22cec223817f015604643298659035b197c0d4c0590c4606f2055c7d900b2069402283b90766192432186470c2218f460e81a908ba1f4c079805b015611c459b40ab8fb201642ac83b9075a0e4c21d85a507ce13b40558d2483530e441008d03035206b438341bd8fbe1f743ed87bb0b0a080a0d6c717035a1c420bfcb0b02fe016423c87d9008a0ee41c883b30232192432180f31a0606f20bfcb0b0fb20164022817f0466191c0e18b390e7e11443ef423382fe))) (q (q (ReplayFast.packedGroup 6 0xec5c483c3147e328c58d40d1967e2c2c06880d7147e2a8c566818d15e204ec02c8b3881af035c6118aa281af28fc068cd3b1546009458d40cd967a00640668b3f01a2035c6578a3e81af2e2458d40d19616013406782630a0a045c026839d159a2cec07e85611165033e0968b1a819b2cf40668aa3044a28fa066c03915460a1c25d8b1a81970db41b88b308193009452440c384ae17a40a9835c818332d45bb817b04ce048409b401980322cf459b8b0b04ae17a42388c46817b2aac0328b22806f2ddc23a81fd19ce1b3c0c08183007a325c2388029006e324410c81a7193502ee12b8d76817317a460240a789762a2a01dc03d192e00a40378b7700762e4c23a8ce7006e07f410c868b0d6e1a941fc857307a633b4258409f949a023669d8b2680a312ec511404589762ac200cc019008a32bc53a404580322cdc53a80511616011451f4051961601440468a4e80a32c2c2b084bb04c6014451f4045878a155c1318cdd0bbe007c27d84710072323c014804515160a0404f408d811a00a402780fd15522b4c653828115e902360128b5680a30f14238803919ce323c014804f00a2040407d8213011a01bc03a8c971726069c345827b0d4a10141fc408d95160a040a780a680ff0f24046807e803f0f1413180a5003e2eaa00cc01914ea2c2c05b83c50ba22a8c0c28b39000205f457840b7947e02ae69d8b1a80332cdc53a80ab003102d61128a9881572c6c59f8b89044a2a8a00cc01901562caa00cc019163501fe1e48b8b00fd02ce07e804e815734ec52240a784c20f1411b8a9100e2101c13d805f0abe2aba042caad000a2ddc57c826704c208dc64381f515ae04e41b6824b06220cfa03dcb49163a2e241128aa480332c2c00c8d3b010a11c41e28d3b0a02098403d85251486177c2348139029a10a45154019803234ec042ca491712287a00ccb0b0abe11c41e28d3b1492292c1b9850104c201ec52184810c0e006431c84d9197501ee28083cb010a01fc2008419082a28cc5e5814100f5027e0a9842d0802101c03f83c908d22a5204dc0bb18e502660388cc2812b20cc0888822808713cc01e806f1ada023c222827119da101465a839701da010a000c0011709023600085ce8113000466b40858002105a03fc001077d01e6000819c80ef140413c406d9b2215dc2be811280d31254289406189f60182033c42f085a0b3428940618aaa184a02fc5e708de10b202ec3d90855000e24a82170005016e0008c71078a269c0948c3480b300041e18a110796103411e8c2480ab140411f404980de00a45bb8cb508ea339c5c0826f0a5a09c4076821907521114024404b80de00a401c8b77196a11d4673805103fa0d3407682190d0a1a2c33c86b7096212241d48445080e062a022c00100721b1c02283b5079215042e6805104220b1c3208b9e80931a14203818e808b00e4047854908e9010e0c5867900571a7c1fc402180520662001c51300060cc414e401f814a012200ec0a7008500664fd8d7b13ed004e01d8cb516ee060c61d400180aa000410480130b06000402a80190a12074401587fe8033000402a805907760ecc00c804b0c762bf4010401987260114025801f096a006400e404b808a0eec1d6851f1679011602a80e7000100ae009858d0b26204406887e08033000402a804500be13a41d040138026000402a8059013e138c3e3865d0c8a1fd408c80f51026022459c401380aa004c17a82f705e2012c00c802b0001012e000805509d2138c3b0402b8b7e1d3a00cc1c100c21c62009c013000201641428019003e07242df813502e1007e02c80010c9e193431d8055008a0eec1d984d3023203d42a3828503462ce459f8b3d0bde036c0828b37012a100c551806f19d9006600081c90701004e00080550032004c27185be80270064000859d183a015402c83bb07720eb400f84dd09a6147c59e801301722cfc0158b390c220a54082402b8722111c1fd80010b3a30742e1880704161fac25784ad07ea0fda00fc5bf0001006600c809e803b081c59d40198002032c02a401380b20eec1d98a78800301541dd83ad0002004c00c801d0a3e132c1cd401d8032000402c83930aaa157c25a40198002015402c81bf0095004e00e800180aa00640338019008a004c00f8775057600ac23a8a39087e0e6454c8001014201dc538402b80262024015880b0b0a006400f805503821d7c17d80590c46016c1b38649101a0a6c1cc85b503f20d3c01f8cb680b7004c015880b0032007c3ba805503821d7c3e282970f1208ec19087b08057011400c8013003e1dd415d880900aa07043af82fb00b2188c078863d0caa194c3fe880d0fe634c4366866d005605d4398402b8f8a0d1c02c862303620dd40e9829704761e2200fc05503821d7c04681e90ff9006600980550032037c40340198032004c02a801f0996201a00fc01900560eec1c983b309d6016c05c801f03e6285c535828b1555007e1dd8393003e036202dc02b003e0eec059802b0199006601580590726035c08e8019009607ac05c84b503aa183c0f3404b8026201a015c01300aa01141ce802b014210fc551402b8492004c1cc800100ee29d200cc04b16a9004e055802b003201541dd83ad0726004c04d852509b2052a009c05b00b201742aa85630abe06ac0228013049a29ec03e8c8680bb) (ReplayFast.packedGroup 6 0x35b4047826d156d025e0198ac680ff01fc024804a80ff00cc516405d89762a32029c03d18ed010e0198c7515b900d60568c72806700cc0b783c3006a32940218b1a809b01cc6648028808700cc282824902de01cc0218c0302f632d4029804d006a2fec5514053806a00cc0218c0302f632d402e805e809b2c2c0268293005212fc10f823500a60a740d783a311b9010e69d804280df13c404440438066010c037805f80e6017a037c03500bb30dc5fd8a1e8087010c02e80330a0a0924039800300510176019803d011e09b465a817b19d20fcc61b806500ba290a032cc39149101760c48a348087010c019807300ba017e58580cd0051017661b8a508087259c019403980e600a401980430146347402f8039078a0a1c57682610a02101c0a4805c80bf34740518a2b147228cc0ac84070496017c52582610abe213a02ec3e300be15fc4dd8b3080872a8c1308501019e28ac51c804317122922021c06f078a154c63082e30932126c03f8a4308ce100c0ac827a8067010c04b803300ba029c0578065195e013414980b304ba047467d82571099029e25d80619992287a02ec0970066010c039802900c205a4058805d073e2aa44138d1d06f1025e04b8b1d014e2d1c0308033154a093c06c80dd01da2c2a053c097163a00cc55281a1161603340304097812e00cc02180e7023a029c07580bd153212546b540eb81de03ac076c0a1006a05a45748c4f01da0202077c0e31555029e0658235042e34ec05340e7812e00cc07381691616036c06680b481d7033458540e7878a039c0f282c5161603a60668a9881cf31bc01080a301b72c2c06680ca80432a640108a1e812f00cc0218073005205a401a840f16aa2aa45908d1d014634ec57a8083148a35b41d58c1716ad00ce07480db012e00cc01e80eb0da2010c08e82c91692332452080af10fe157412b80e700d103a6019809701b603a2075c0db00662d82074cb47163a038e127800281b7025c01980db195e176c52040db812e00cc58e8035042e321c0b480c79a1e2c2a04bc03300c3010c5a24033818e00cc030804301c6025c53780da81c7018459e40dd842e33aa04bcb3d196a05ec04b80db961602a623884950185025e08e8169021a02b40ed81d9012e02a2063c0c7007a29bc5858c9700ea001401b817b1486333c51940c7808608d401980c70197332451c40c78066018402182170bb6029e1cf8a47023a266a019c04300e600a40538169015a043401940a780e600a40b4803501b601cc01480431656029c5c4812d14a5029e29581a50137012c5274061813600f406386d1078a32bc0f28b0b08e2325c03a800502f62ddc21f8267094e033405384fb16520f24030855101962cc43028d1a819b085c687409b878a00d404d82771996058c5858005006e28ca04dc08b006a321c0b4809a818f00d403980cc80bb05a46a34033873600ca021c073097e00a402181e5078a017459e404380e612fc01480c7008605a462d40c780e612fc0148169006a321c063805d008601cc25f802901c6037452840e380ba2d82063c05d00e612fc01480c703422cf2063c05d00e612fc0148169006a321c54f8d3b144501760638073097e00a402e8043015a05a40868035006607941d883ab0d8e03a45bb8d17099e2e8c13380e281d31b1c65a855902f611f2071c01716061542063c073097e00a402e81e50756010c60b8aa280bb010c03984bf005205a462d805d013e031c51c804300e612fc01480dd834a12fc295804a818f34ec51f405d813e01cc25f80290086031c0b4803515323474051828d032e2bb427f810f163e0054071814900b9031e04f8073097e00a40218d3b01ba05a401a8a1f1486028c146846709fe043c00a80c701c503760cb8a1e818f0f6406340d99a762902063c5e903c22dba021c073097e00a406381e500860f1459e40c78086037406c8a468087010c01a8073097e00a40b480da8087010c06e8073097e00a406380a3173a29241d58ae9180e08bc1138bea818f01cc25f802901ba010c5a48169155a12fc01a8a49164a043405680c7049232d40bd85e916de05741d380e115f1010e03984bf005205a401a80db01ba03a403984bf005205a401a8d6d008603ac68e80a3146602045768ae9189e03b61248c668087069402140eb9af22a62074c0dd00e612fc01484f301d22a9468e8af3148235745f88b4281d32e2458e40dd80e612fc0148169006a036c06e40e580e612fc01480b1009a35d407285e91aea039e4358b4a81cb159443640dd897e037406f80730052039468e808d1ada34ec57640e580e600a40728d6d1af22a6c0378cb519da05ec5768401189103965528c4b163903860a4806681bf34ec59740dd81b201cc25f802902d200d469d8b2d01b702c462640d9806a01cc25f80cd87ca00a2055ca33032a2ae2053caef199e2cd204ec03d14922be43678c9702f62d4420c8c8f199a2b5a01dc3c5168d00a653a801980322c2c01d80cd005200f464b8b3880532c2c06683c3154600a404e8a3e805302ac0538028813b028404e40b3817a291a053c0a5172d013e0578c34805334ec01480a70166024c02740b381662a2a049c0931a79029e0598ac4809f00a406b804f01fa029a06bcac515da04ec58f40d1954e04ec54840cd8786140c044403b80322c2c0668b3f01a2)) (q (ReplayFast.packedGroup 6 0xc40568c19002a03145a28c3105123622006c0090066093c0068031002628aa006c009049e000c21f84a7007a023c133800d002700f45c38066801b140c65a817b0a12057c0198a2b15a6123405685e907560ebc60c854b0aa2030400a85591a2e0d7c24f86bf15b2015c1b788608013000c0af8b3d190e004400d822c800f14ac58e81a500950016017849504ea004c33f80ff059e086c34f81f100122dcc0694003800601340024003803e30fc0014005803e001407c8002800b28cc0028023034a0132002c00d004e008c00e80030786328c0d28073003200cc25d825d000a02fc0178257092a14340848a25000e00e2006c00d0046007401a813b004e0694038800300e60064021804700a213cc3688ced0a6612a41ca8041007e102c298834f04e600ac33f40519542016459a4047947a13cc12b8b7480870f0c28180891476174454e402782fa008e00183c3161605b40db801f801a2c6a00ec0030786009c6518023003a007c0be8027032a014200fc01d004e008c019817d00b900760218027003a008c0be801f097605f4023805399562ab2023ccaf02fa288200fc003003e01e40684043804e32bc00e80330086011c25d8a1d19562a3a023c01f1515010e0be8022806b003404b4027801a2c8c011800d004e05f405a4027804600740068b23006600340018a391956035c03c8b24803b008c0d2801c8047000c585816d0786008c0db800d1646000c00682611532028c6804023800605b41e18053036e0034591800302da00341e1850104c2321c58f80111b222f8a00ec0730051003602f8003186e024469d8071003a000c61b8023143e2fec60680a3001a290c27f840919da2922011c03d170e32d46748c7702f60fcc0328a42803b2cf40018d43000605b461b8c87004600745c18a1e803b1404001816d190e0984008806a8037099c5bb401784920372001c003006601cc5678af3002e2c2c01481951482006c09d817d16862a941e58c2504ce14cc2e88b488037000c0198acf15e6005c5858195148200ec0be80271549005e0018033003a00d400d8031015a2b3c12e8ca307620b4412b884b05a6341c16d80630aee005c1ad401b80062bcc00e8035015a00c400d8aa517e217445a18c0b1691006e58e850915e600f45c38053011e32d421f8ce916922d0c133817b094e0fcc00d4035815a00c46398b46803b000c520801d006a02c46648b4504ba14240198acf05a2095c42580e51a0e09445a440358006027a00ec003168e00ec00e80b103260044131850100da0f8a00ec003011900166648a1c800700740018033006a2c2c00280ab02e6351a002c471080e001425d80b9155500d6001801d04ba00d40588033167a095c2f482d110960444428403984fa140c53e403580662b3200ec003006a098c65783c500662ae45198195161602c40c9801105a200741cf8af510a608746838846806b101c038800304c632bc1e28033007200d458580d508e2001413d85571992032450f4035897e098c1e280b1032600442808d91006a0d6a01cc00304c60f1403980290162064c0088076806b3194293401d8ac20152005c25700d1000e0018aed000600e4021801d005e032c05f8071164635b459285030ba2049454c8311001500760218003007200cc017801d006200d41e28b0b000a2a64013c1730589007664a8a38800700e40218047004e000c0718af680070df40928099062205ec27880bf00e200bc10b800b018e085c125829904ce00740018aaa801700f45bb800b04ce04f2023c0390086009c0198c75006205cc6434027897e08d40138a33028a12fc1cf8217108e237403e824b12fd00e658d8af1008e010c01c809b15462cf42e88d6d167d026e03f837d024a34ec0bd8311148e19ec6b68a4880ff34ec50f4039808e01cc0148c7500e600a401c8a45155208d41cf82151911011e021807f008e00f45c38af7049e019e0ac85e916de0e9c03340919a7628ca023c073005231d4023407f808601fc01e8b87013204942e5809080ff05142888407007a2e1c03f409196ee10fc134848909621ac427c407f811e09a404c837d09ea10fc67484b10d6a1a8c60d8c5e808f00f45c380730052069401c809a808700cc0398043008e2c2c0148091158a00cc03980291516089403f409180660334053407f95aa0b2c04840478086011c63a803300fe2ae46b6809195ae1744545407f80662b52023c033158e00cc69d8a2a808700cc0398043161600a400280cd156d010e0198043008e2b12034c5e900d1011e023803d0da212fc5bb839904ce129c0718cb5015a00c4019807f18ea2acc571407f98e6024455f40478066011c03f80a7999228a203fc03d0732129c0478267196a142436884bf00fe062404c80a709e211ac69d8a30808f00cc02385db1451011e01e86d1097e00cc6748b7707320fcc13384a7196a05ec03f809918ee13c4053804708d62b8a023c261045a090c0088047190e073468a40a78bb628ba03fc12d144d010e01e803300fe010c0538033158a33a41f9843f094e2ddc1338cb502f6010c28480ad006200cc05780b31582006e281801a816700c40568509013213c456b801b88d60f242a88b710c2e091c63f801b002e042c07b8d88815f32d401980af157a092c20385e901c102be0198189157101fe0d2807e814f) (ReplayFast.packedGroup 5 0x168a7500160024003800500020f0c001800d014a0094043826316b500360018033000200140058007161601cc01483c3009e00340298a1e800700cc00080050016001c585807300520f0c0278003001a024c030400d8786013c0068d0b15ae32a4524400d87862a4c652400b8002059c001400980e6001c0148509097e04740048003000a00041e1804f00c2024c0128cc9149100260008003082600141e1804f097e0e7c65a843f02f6129c098800f04fe020c15d82b306c1001e0028c3d00010016003800500060004004818d153500260038a39009a001400380031a3a2a6a002c0050006000401e816704c22fbc252817b00e9001600280071659001600080b7186e01cc014803d073212ac6748b0b196a06045bb834d192e1b440018167006209fc12483c30066001c0028acb159201bc5ba4007800202dc0018167186e01cc0148b0b0062005c13f40018002001c02280030002001c0048aa5001602840068b4700b601ea006c0a1097e142424a811d1ad1002e003800919922902004c00300e600a468e800700022a92003c001000e002c25f8009161611c466484bb143e32bc67d80c31555002600380010011002e003800100e600a4004c00302be321468e8aab00063474058815f00662a2c12b8159103d001e0008003000e00240068b0b01d2002c06682251645003625f80331a3a057c2fc80ad023a33ec41681591515002600180211a3a036a003c001000601cc0148d1d000e17e455a800300e600a40af80ad0bf234740198aa91516002405d8aac801317a40ac8833105e156424f4007800601cc0148d1d000201fc54c400180e6001c5858029001200345a38001002232bc5a48cab1481004658e8b8916910006039800700520024585800d007a000c01d8b470002325c5a1400d807a000c08f86d1001a004404e8caf16b50046006803d192e000c01b8b3d078a00046578a42801b00f4368808b0006047c006809d16b600c40428b24801b10fc2538b7704ce00f464b8003001a0f1400080cd163d003625f8ab3169d0026039800700522c2c01e8033196a325c368808f19d20e640c1818104ce129c25580a916922d0c567800905260012004c509097e2aca003c007000600f40af80b104ba336404083b100220f1a003c0071992004c00380e30011001e00a800d000e2c9c0d2804901bd001e00a80070019005669d800d801a004e0048b1d0006057c01985e9158a0b440ac8a39015a0252006c00d007a00245c38b49006600f45c3824f00262b5a006c43f094e32d40bd803d011e099c001800d01b2057c24683af02660ec41d5855106be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19098 : (runProg 6 (evenMask 217) (s19098,get4 s19098 0) p19098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h18 h30 h34 h36 h38 h44 h56 h82 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6541 u34 34) u44 44) u98 98) u108 108)
  have u89 := (R (R (R (R Z6542 u34 34) u44 44) u98 98) u108 108)
  have u59 := (R (R (R (R Z6543 u34 34) u44 44) u98 98) u108 108)
  have u123 := (R (R (R (R Z6544 u34 34) u44 44) u98 98) u108 108)
  have u35 := (R (R (R (R (R Z7734 u34 34) u44 44) u98 98) u99 99) u108 108)
  have u40 := (R (R (R (R (R Z7741 u34 34) u44 44) u98 98) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u39 := (R u40 (R u37 (R u35 Z1959 35) 37) 40)
  have u168 := (R (R u40 (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) 40) u56 56)
  have u194 := (R u168 Z3689 168)
  have u196 := (R u168 Z3690 168)
  have u198 := (R u168 Z3691 168)
  have u199 := (R u168 Z3692 168)
  have u201 := (R u168 Z3694 168)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u195 := (R u196 Z3868 196)
  have u192 := (R Z3890 u200 200)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3353 u197 197)
  have u134 := (R Z3373 u195 195)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3413 u195 195)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3472 u200 200)
  have u146 := (R Z3489 u195 195)
  have u152 := (R Z3550 u202 202)
  have u158 := (R Z3599 u195 195)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u174 := (R Z3743 u195 195)
  have good : Claims4 f s19098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R Z5776 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2276,(R Z3209 u94 94)⟩,⟨⟨(R Z294 u69 69),(R Z4891 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1181,(R (R Z7018 u44 44) u108 108),Z1181,Z1181⟩,(R Z2485 u104 104),Z3572⟩,⟨⟨Z582,(R Z5111 u56 56),Z582,Z582⟩,⟨(R u91 Z1422 91),(R (R Z7382 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 (R u85 Z2736 85) 101),(R Z4044 u8 8)⟩,⟨⟨Z729,Z5321,Z729,Z729⟩,Z1651,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4380⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4754 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1014,(R (R Z6741 u44 44) u108 108),Z1014,Z1014⟩,Z2341,(R Z3263 u123 123)⟩,⟨⟨Z380,Z4986,Z380,Z380⟩,⟨Z1230,Z7116,Z1230,Z1230⟩,(R (R Z2591 u82 82) u98 98),Z3721⟩,⟨⟨Z621,Z5136,Z621,Z621⟩,⟨(R u30 Z1504 30),(R (R Z7648 u34 34) u98 98),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2801,Z4128⟩,⟨⟨Z773,(R Z5379 u36 36),Z773,Z773⟩,(R (R (R Z1868 u98 98) u99 99) u108 108),(R u121 Z2978 121),Z4460⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4782 u8 8),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6842 u34 34) u98 98),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2379,Z3294⟩,⟨⟨(R u65 Z434 65),Z5058,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1246,Z7186,Z1246,Z1246⟩,Z2649,Z3858⟩,⟨⟨Z675,Z5176,Z675,Z675⟩,⟨Z1553,(R (R (R (R Z7753 u34 34) u44 44) u98 98) u108 108),Z1553,Z1553⟩,Z2847,Z4224⟩,⟨⟨Z811,Z5494,Z811,Z811⟩,(R u101 Z1939 101),(R (R Z3103 u108 108) u123 123),Z4528⟩⟩,⟨⟨⟨Z187,(R Z4857 u8 8),Z187,Z187⟩,⟨(R u85 Z1131 85),Z6926,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2432,Z3311⟩,⟨⟨Z506,Z5083,Z506,Z506⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7284,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2689,(R Z3980 u8 8)⟩,⟨⟨Z701,Z5196,Z701,Z701⟩,⟨(R u91 Z1596 91),(R (R Z7820 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2898,(R Z4300 u56 56)⟩,⟨⟨Z830,Z5599,Z830,Z830⟩,(R (R Z2141 u34 34) u44 44),Z3160,(R Z4608 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4700,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),(R (R Z5783 u36 36) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z2291 37),(R Z3232 u59 59)⟩,⟨⟨(R Z298 u69 69),Z4909,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1187 85),Z7033,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u57 Z2499 57),Z3578⟩,⟨⟨Z593,Z5119,Z593,Z593⟩,⟨(R u91 Z1426 91),Z7431,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2753,Z4060⟩,⟨⟨Z739,Z5340,Z739,Z739⟩,(R Z1655 u94 94),(R u57 Z2949 57),Z4404⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4759 u8 8),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1032,Z6752,Z1032,Z1032⟩,(R (R Z2350 u38 38) u174 174),Z3268⟩,⟨⟨Z385,Z4996,Z385,Z385⟩,⟨Z1234,(R (R Z7133 u34 34) u98 98),Z1234,Z1234⟩,(R u35 Z2600 35),Z3763⟩,⟨⟨Z648,(R (R Z5153 u36 36) u56 56),Z648,Z648⟩,⟨(R u30 Z1509 30),(R (R Z7668 u44 44) u108 108),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2805,(R Z4152 u36 36)⟩,⟨⟨Z783,(R Z5408 u56 56),Z783,Z783⟩,(R (R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39) u165 165),(R u121 Z2982 121),(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4793 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z6846 u34 34) u98 98),Z1095,Z1095⟩,Z2383,Z3299⟩,⟨⟨Z459,Z5065,Z459,Z459⟩,⟨Z1250,Z7233,Z1250,Z1250⟩,(R (R (R Z2670 u36 36) u56 56) u180 180),Z3862⟩,⟨⟨(R u30 Z681 30),Z5180,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1565 27),(R (R Z7757 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2854,Z4252⟩,⟨⟨Z815,Z5508,Z815,Z815⟩,(R u101 Z1998 101),(R u57 Z3118 57),Z4544⟩⟩,⟨⟨⟨Z192,(R (R Z4862 u8 8) u36 36),Z192,Z192⟩,⟨Z1154,(R (R Z6936 u34 34) u98 98),Z1154,Z1154⟩,Z2439,Z3316⟩,⟨⟨(R u27 Z518 27),Z5088,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),Z7301,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2693,(R Z3996 u8 8)⟩,⟨⟨Z708,Z5221,Z708,Z708⟩,(R u30 Z1608 30),(R Z2909 u104 104),Z4320⟩,⟨⟨(R u18 Z896 18),(R Z5669 u36 36),(R u18 Z896 18),(R u18 Z896 18)⟩,(R (R Z2164 u98 98) u108 108),(R u30 Z3178 30),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4716 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5853 u56 56),Z989,Z989⟩,(R u101 Z2310 101),Z3240⟩,⟨⟨(R (R (R Z324 u8 8) u39 39) u135 135),Z4919,(R (R (R Z324 u8 8) u39 39) u135 135),(R (R (R Z324 u8 8) u39 39) u135 135)⟩,⟨Z1199,(R (R Z7058 u34 34) u98 98),Z1199,Z1199⟩,Z2541,Z3616⟩,⟨⟨Z605,(R Z5128 u36 36),Z605,Z605⟩,⟨Z1447,(R (R Z7468 u44 44) u108 108),Z1447,Z1447⟩,(R (R Z2778 u38 38) u182 182),Z4080⟩,⟨⟨Z754,Z5356,Z754,Z754⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2953 57),Z4424⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4765 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u82 82),Z6762,(R Z1036 u82 82),(R Z1036 u82 82)⟩,Z2367,Z3276⟩,⟨⟨Z393,Z5003,Z393,Z393⟩,⟨Z1238,(R (R Z7152 u44 44) u108 108),Z1238,Z1238⟩,(R Z2616 u59 59),Z3787⟩,⟨⟨(R Z666 u69 69),Z5159,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1513 30),(R (R Z7672 u44 44) u108 108),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R (R (R Z2827 u39 39) u56 56) u183 183),Z4172⟩,⟨⟨Z793,Z5461,Z793,Z793⟩,(R u101 Z1892 101),(R (R Z3073 u44 44) u59 59),Z4496⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),(R Z4811 u8 8),(R (R (R Z164 u8 8) u36 36) u132 132),(R (R (R Z164 u8 8) u36 36) u132 132)⟩,⟨(R u30 Z1109 30),(R (R Z6866 u44 44) u108 108),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2401,Z3303⟩,⟨⟨Z478,Z5070,Z478,Z478⟩,⟨(R u30 (R u18 Z1324 18) 30),(R (R Z7252 u34 34) u98 98),(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,Z2680,Z3875⟩,⟨⟨Z686,Z5185,Z686,Z686⟩,⟨(R u27 Z1572 27),(R (R Z7761 u34 34) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2858,Z4268⟩,⟨⟨Z820,Z5572,Z820,Z820⟩,(R u57 Z2067 57),(R u121 Z3137 121),(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4867 u8 8) u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1168,(R (R Z6972 u34 34) u98 98),Z1168,Z1168⟩,(R u40 Z2450 40),Z3432⟩,⟨⟨(R u91 Z548 91),Z5095,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),(R (R (R (R Z7355 u34 34) u44 44) u98 98) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2700,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R Z718 u94 94),Z5244,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u30 Z1622 30),(R u57 Z2924 57),Z4344⟩,⟨⟨(R (R u18 Z907 18) u146 146),Z5699,(R (R u18 Z907 18) u146 146),(R (R u18 Z907 18) u146 146)⟩,(R (R Z2169 u98 98) u108 108),Z3192,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1003 18),(R (R Z6721 u34 34) u98 98),(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u101 Z2317 101),(R Z3258 u123 123)⟩,⟨⟨(R Z348 u69 69),Z4979,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R Z7108 u34 34) u98 98),(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,Z2568,Z3708⟩,⟨⟨(R Z614 u108 108),Z5132,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1496 u89 89) u94 94),Z7485,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2794,(R Z4108 u56 56)⟩,⟨⟨Z761,Z5361,Z761,Z761⟩,(R (R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39) u163 163),(R u121 Z2974 121),Z4444⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z4775 u8 8),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1041 u82 82),(R (R Z6819 u34 34) u98 98),(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2374,(R (R Z3288 u56 56) u192 192)⟩,⟨⟨(R Z403 u104 104),Z5030,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1242,(R (R Z7178 u34 34) u98 98),Z1242,Z1242⟩,(R (R Z2644 u99 99) u123 123),Z3805⟩,⟨⟨Z671,Z5171,Z671,Z671⟩,⟨(R u30 Z1518 30),(R (R (R (R Z7749 u34 34) u44 44) u98 98) u108 108),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2837,Z4188⟩,⟨⟨Z805,(R Z5470 u36 36),Z805,Z805⟩,(R u101 Z1898 101),(R (R Z3099 u108 108) u123 123),Z4512⟩⟩,⟨⟨⟨Z182,(R (R Z4845 u8 8) u56 56),Z182,Z182⟩,⟨(R u18 Z1114 18),(R (R Z6907 u34 34) u98 98),(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2427,Z3307⟩,⟨⟨Z498,Z5075,Z498,Z498⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z7256 u34 34) u98 98),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2685,Z3883⟩,⟨⟨(R u30 Z690 30),Z5190,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1586 91),(R (R Z7765 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2890,Z4284⟩,⟨⟨Z824,Z5592,Z824,Z824⟩,Z2117,(R u121 Z3144 121),(R (R Z4576 u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),(R Z4882 u8 8),(R (R (R Z271 u8 8) u38 38) u134 134),(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1176 85),(R (R Z6996 u34 34) u98 98),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2471,Z3463⟩,⟨⟨Z565,Z5100,Z565,Z565⟩,⟨(R u27 Z1401 27),(R (R Z7360 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2722 u21 21),(R Z4028 u8 8)⟩,⟨⟨(R Z723 u94 94),Z5256,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1641,(R u121 Z2932 121),Z4360⟩,⟨⟨(R u27 Z941 27),(R Z5716 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2193 u44 44) u59 59),Z3201,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4688,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),(R Z5778 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z2278 37),(R Z3210 u94 94)⟩,⟨⟨(R Z295 u69 69),(R Z4903 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1182,(R (R Z7021 u44 44) u108 108),Z1182,Z1182⟩,(R (R Z2486 u104 104) u108 108),Z3574⟩,⟨⟨(R Z588 u44 44),Z5113,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1423 91),Z7383,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 (R u85 Z2742 85) 101),(R Z4048 u8 8)⟩,⟨⟨Z732,Z5322,Z732,Z732⟩,Z1652,Z2946,(R Z4384 u36 36)⟩⟩,⟨⟨⟨Z35,(R Z4755 u8 8),Z35,Z35⟩,⟨Z1021,Z6745,Z1021,Z1021⟩,Z2342,Z3264⟩,⟨⟨Z381,Z4989,Z381,Z381⟩,⟨Z1231,(R (R (R (R Z7130 u34 34) u44 44) u98 98) u108 108),Z1231,Z1231⟩,(R (R Z2592 u82 82) u98 98),Z3722⟩,⟨⟨(R Z640 u141 141),Z5137,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u30 Z1506 30),(R (R Z7649 u34 34) u98 98),(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2802,Z4140⟩,⟨⟨Z775,(R Z5380 u36 36),Z775,Z775⟩,(R (R (R Z1869 u99 99) u104 104) u108 108),(R u121 Z2979 121),Z4464⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4783 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6843 u34 34) u98 98),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2380,Z3295⟩,⟨⟨(R u65 Z437 65),Z5060,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1247,(R (R Z7192 u34 34) u98 98),Z1247,Z1247⟩,Z2651,Z3859⟩,⟨⟨(R u30 Z677 30),Z5177,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1554 27),(R (R Z7754 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2850,Z4228⟩,⟨⟨Z812,Z5496,Z812,Z812⟩,(R u101 Z1940 101),Z3105,Z4532⟩⟩,⟨⟨⟨Z188,(R (R Z4859 u8 8) u36 36),Z188,Z188⟩,⟨Z1137,Z6927,Z1137,Z1137⟩,Z2433,Z3312⟩,⟨⟨Z507,(R Z5084 u56 56),Z507,Z507⟩,⟨(R u91 Z1379 91),Z7290,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2690,(R Z3984 u8 8)⟩,⟨⟨Z702,Z5203,Z702,Z702⟩,⟨(R u91 Z1597 91),(R (R Z7822 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2900,Z4304⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5616 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z2143 u34 34) u44 44),Z3172,Z4612⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u33 33) u129 129),Z4704,(R (R (R u1 Z18 1) u33 33) u129 129),(R (R (R u1 Z18 1) u33 33) u129 129)⟩,⟨(R u91 Z980 91),(R (R Z5785 u36 36) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z2294 37),(R Z3233 u59 59)⟩,⟨⟨Z300,Z4910,Z300,Z300⟩,⟨(R u85 Z1190 85),(R (R Z7043 u34 34) u98 98),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u121 Z2516 121),Z3579⟩,⟨⟨Z596,Z5121,Z596,Z596⟩,⟨(R u91 Z1427 91),(R (R (R (R Z7446 u34 34) u44 44) u98 98) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2771,Z4064⟩,⟨⟨Z747,Z5347,Z747,Z747⟩,(R Z1656 u94 94),(R u57 Z2950 57),(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4761 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1033,(R (R Z6754 u34 34) u98 98),Z1033,Z1033⟩,(R (R Z2351 u38 38) u174 174),Z3270⟩,⟨⟨Z387,Z4997,Z387,Z387⟩,⟨Z1235,(R (R Z7134 u34 34) u98 98),Z1235,Z1235⟩,(R u35 Z2604 35),Z3776⟩,⟨⟨Z656,(R Z5154 u36 36),Z656,Z656⟩,⟨(R u30 Z1510 30),(R (R Z7669 u44 44) u108 108),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2806,Z4156⟩,⟨⟨Z784,Z5410,Z784,Z784⟩,(R u101 Z1889 101),Z2998,Z4480⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4800 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u18 Z1106 18) 30),(R (R Z6847 u34 34) u98 98),(R u30 (R u18 Z1106 18) 30),(R u30 (R u18 Z1106 18) 30)⟩,Z2388,Z3300⟩,⟨⟨Z471,Z5066,Z471,Z471⟩,⟨Z1251,Z7236,Z1251,Z1251⟩,Z2676,Z3863⟩,⟨⟨Z682,Z5181,Z682,Z682⟩,⟨(R u27 Z1566 27),(R (R Z7758 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2855,Z4256⟩,⟨⟨Z817,Z5516,Z817,Z817⟩,(R u101 Z1999 101),(R u57 Z3123 57),Z4548⟩⟩,⟨⟨⟨Z193,(R (R Z4863 u8 8) u36 36),Z193,Z193⟩,⟨Z1157,(R (R Z6939 u44 44) u108 108),Z1157,Z1157⟩,(R u40 Z2443 40),Z3337⟩,⟨⟨(R u27 Z522 27),Z5090,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),Z7303,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2695,(R Z4000 u8 8)⟩,⟨⟨Z710,Z5235,Z710,Z710⟩,(R u30 Z1617 30),(R Z2910 u104 104),Z4328⟩,⟨⟨(R u18 Z898 18),Z5688,(R u18 Z898 18),(R u18 Z898 18)⟩,(R (R Z2165 u98 98) u108 108),Z3179,(R Z4636 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4720 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z992 18),Z5854,(R u18 Z992 18),(R u18 Z992 18)⟩,(R u101 Z2311 101),Z3245⟩,⟨⟨Z331,Z4939,Z331,Z331⟩,⟨Z1201,(R (R Z7061 u44 44) u108 108),Z1201,Z1201⟩,(R u18 Z2548 18),Z3619⟩,⟨⟨Z608,Z5129,Z608,Z608⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z7469 u44 44) u108 108),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R (R (R Z2779 u38 38) u56 56) u182 182),(R Z4084 u36 36)⟩,⟨⟨Z755,Z5357,Z755,Z755⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2954 57),Z4428⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4766 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u82 82),(R (R Z6769 u34 34) u98 98),(R Z1037 u82 82),(R Z1037 u82 82)⟩,Z2368,Z3277⟩,⟨⟨Z396,(R (R Z5017 u36 36) u56 56),Z396,Z396⟩,⟨Z1239,(R (R Z7153 u44 44) u108 108),Z1239,Z1239⟩,Z2627,Z3789⟩,⟨⟨(R Z668 u69 69),Z5162,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1514 30),Z7675,(R u30 Z1514 30),(R u30 Z1514 30)⟩,(R (R (R Z2829 u39 39) u56 56) u183 183),(R Z4176 u56 56)⟩,⟨⟨Z796,Z5462,Z796,Z796⟩,(R u101 Z1894 101),(R Z3074 u59 59),(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),(R (R Z4828 u8 8) u36 36),(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,⟨(R u30 Z1110 30),Z6879,(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2414,Z3304⟩,⟨⟨(R Z483 u138 138),Z5071,(R Z483 u138 138),(R Z483 u138 138)⟩,⟨(R (R (R Z1354 u82 82) u89 89) u94 94),(R (R Z7253 u34 34) u98 98),(R (R (R Z1354 u82 82) u89 89) u94 94),(R (R (R Z1354 u82 82) u89 89) u94 94)⟩,Z2681,Z3880⟩,⟨⟨(R u30 Z687 30),(R Z5187 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1580 91),(R (R Z7762 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2886,Z4272⟩,⟨⟨Z821,Z5579,Z821,Z821⟩,(R u57 Z2076 57),(R u121 Z3138 121),(R Z4564 u36 36)⟩⟩,⟨⟨⟨Z247,(R Z4869 u8 8),Z247,Z247⟩,⟨(R Z1169 u21 21),Z6979,(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R Z2458 u44 44),Z3433⟩,⟨⟨(R u91 Z550 91),Z5096,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R (R Z7356 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 Z2703 37),(R Z4016 u8 8)⟩,⟨⟨(R Z720 u94 94),Z5245,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1626,(R u57 Z2926 57),Z4348⟩,⟨⟨(R (R u18 Z908 18) u146 146),Z5700,(R (R u18 Z908 18) u146 146),(R (R u18 Z908 18) u146 146)⟩,Z2170,Z3195,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4751 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1004 18),(R (R Z6724 u44 44) u108 108),(R u18 Z1004 18),(R u18 Z1004 18)⟩,(R u101 Z2320 101),(R Z3259 u123 123)⟩,⟨⟨(R Z349 u69 69),Z4980,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R Z7111 u44 44) u108 108),(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,Z2578,Z3716⟩,⟨⟨(R Z616 u108 108),Z5133,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u30 Z1501 30),(R (R (R (R Z7645 u34 34) u44 44) u98 98) u108 108),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2795,Z4112⟩,⟨⟨Z764,(R Z5376 u36 36),Z764,Z764⟩,(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),(R u121 Z2975 121),Z4448⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4776 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1070 85),Z6824,(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2376,Z3291⟩,⟨⟨(R Z404 u104 104),Z5042,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1243,Z7182,Z1243,Z1243⟩,(R (R Z2645 u99 99) u123 123),Z3830⟩,⟨⟨Z672,Z5172,Z672,Z672⟩,⟨(R u30 Z1519 30),(R (R (R (R Z7750 u34 34) u44 44) u98 98) u108 108),(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2839,Z4192⟩,⟨⟨Z806,Z5481,Z806,Z806⟩,(R u101 Z1899 101),(R Z3100 u123 123),(R Z4516 u36 36)⟩⟩,⟨⟨⟨Z184,(R Z4846 u8 8),Z184,Z184⟩,⟨(R u30 Z1115 30),Z6911,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2429,Z3308⟩,⟨⟨Z499,Z5076,Z499,Z499⟩,⟨(R (R (R Z1358 u82 82) u89 89) u94 94),(R (R Z7272 u44 44) u108 108),(R (R (R Z1358 u82 82) u89 89) u94 94),(R (R (R Z1358 u82 82) u89 89) u94 94)⟩,Z2686,Z3884⟩,⟨⟨(R u30 Z691 30),Z5191,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1590 91),(R (R Z7766 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2892,Z4288⟩,⟨⟨Z825,Z5593,Z825,Z825⟩,(R (R Z2138 u34 34) u44 44),(R u121 Z3150 121),(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R (R Z272 u38 38) u134 134),(R Z4887 u8 8),(R (R Z272 u38 38) u134 134),(R (R Z272 u38 38) u134 134)⟩,⟨(R u85 Z1177 85),(R (R Z6997 u34 34) u98 98),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2477,Z3465⟩,⟨⟨Z570,Z5101,Z570,Z570⟩,⟨(R u27 Z1403 27),(R (R Z7377 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2729 101),(R Z4032 u8 8)⟩,⟨⟨Z724,Z5298,Z724,Z724⟩,Z1642,(R u121 Z2933 121),Z4364⟩,⟨⟨(R u27 Z945 27),(R Z5773 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R Z2217 u99 99) u108 108) u123 123),(R Z3206 u94 94),Z4672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),(R (R Z5779 u36 36) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z2281 37),Z3211⟩,⟨⟨(R Z296 u69 69),Z4905,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1183,Z7022,Z1183,Z1183⟩,(R (R Z2487 u104 104) u108 108),Z3575⟩,⟨⟨(R Z589 u44 44),Z5115,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1424 91),Z7384,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 (R u85 Z2745 85) 101),Z4052⟩,⟨⟨Z733,Z5327,Z733,Z733⟩,(R Z1653 u94 94),(R u57 Z2947 57),Z4396⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4756 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1022,Z6746,Z1022,Z1022⟩,Z2345,Z3265⟩,⟨⟨Z382,Z4994,Z382,Z382⟩,⟨Z1232,(R (R Z7131 u34 34) u98 98),Z1232,Z1232⟩,(R (R Z2593 u82 82) u98 98),Z3724⟩,⟨⟨(R Z643 u141 141),Z5139,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u30 Z1507 30),(R (R Z7650 u34 34) u98 98),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2803,Z4144⟩,⟨⟨Z777,(R Z5381 u36 36),Z777,Z777⟩,(R (R (R Z1870 u98 98) u104 104) u108 108),(R u121 Z2980 121),Z4468⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4787 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6844 u34 34) u98 98),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2381,Z3297⟩,⟨⟨(R u65 Z443 65),Z5061,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1248,(R (R Z7228 u34 34) u98 98),Z1248,Z1248⟩,Z2656,Z3860⟩,⟨⟨Z678,Z5178,Z678,Z678⟩,⟨(R u27 Z1559 27),(R (R Z7755 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2852,Z4236⟩,⟨⟨Z813,Z5506,Z813,Z813⟩,(R u101 Z1941 101),(R u57 Z3106 57),Z4536⟩⟩,⟨⟨⟨Z189,(R (R Z4860 u8 8) u36 36),Z189,Z189⟩,⟨(R (R Z1147 u82 82) u94 94),Z6928,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,Z2434,Z3313⟩,⟨⟨Z509,Z5085,Z509,Z509⟩,⟨(R u91 Z1380 91),(R (R Z7297 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2691,(R Z3988 u8 8)⟩,⟨⟨Z704,Z5214,Z704,Z704⟩,⟨(R u91 Z1598 91),(R (R Z7826 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2903,Z4308⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5644,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z2150,(R u30 Z3173 30),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),(R Z5786 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z2304 101),(R Z3234 u59 59)⟩,⟨⟨(R (R (R Z322 u8 8) u39 39) u135 135),Z4913,(R (R (R Z322 u8 8) u39 39) u135 135),(R (R (R Z322 u8 8) u39 39) u135 135)⟩,⟨Z1193,Z7050,Z1193,Z1193⟩,(R u121 Z2529 121),Z3589⟩,⟨⟨Z602,Z5122,Z602,Z602⟩,⟨(R u91 Z1429 91),(R (R Z7447 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R (R Z2776 u38 38) u56 56) u182 182),Z4072⟩,⟨⟨Z751,Z5349,Z751,Z751⟩,Z1657,(R u57 Z2951 57),Z4412⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4762 u8 8),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1034,(R (R Z6757 u44 44) u108 108),Z1034,Z1034⟩,(R (R Z2353 u38 38) u174 174),Z3271⟩,⟨⟨Z390,Z4999,Z390,Z390⟩,⟨Z1236,(R (R Z7135 u34 34) u98 98),Z1236,Z1236⟩,(R u35 Z2606 35),Z3780⟩,⟨⟨Z660,(R Z5155 u36 36),Z660,Z660⟩,⟨(R u30 Z1511 30),(R (R Z7670 u44 44) u108 108),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2819,Z4160⟩,⟨⟨Z787,(R Z5412 u56 56),Z787,Z787⟩,(R u101 Z1890 101),Z3052,Z4484⟩⟩,⟨⟨⟨Z141,(R Z4807 u8 8),Z141,Z141⟩,⟨(R u18 Z1107 18),(R (R Z6863 u44 44) u108 108),(R u18 Z1107 18),(R u18 Z1107 18)⟩,Z2389,Z3301⟩,⟨⟨Z472,Z5067,Z472,Z472⟩,⟨Z1252,(R (R (R (R Z7250 u34 34) u44 44) u98 98) u108 108),Z1252,Z1252⟩,Z2677,Z3864⟩,⟨⟨Z684,Z5182,Z684,Z684⟩,⟨(R u27 Z1570 27),(R (R Z7759 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2856,Z4260⟩,⟨⟨Z818,Z5526,Z818,Z818⟩,(R u101 Z2000 101),(R u121 Z3132 121),Z4552⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z6940,Z1158,Z1158⟩,(R u40 Z2444 40),Z3339⟩,⟨⟨(R u27 Z531 27),(R Z5092 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7333 u34 34) u98 98),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2697,(R Z4004 u8 8)⟩,⟨⟨Z712,Z5241,Z712,Z712⟩,(R u30 Z1620 30),(R Z2911 u104 104),(R Z4332 u36 36)⟩,⟨⟨(R u18 Z901 18),Z5693,(R u18 Z901 18),(R u18 Z901 18)⟩,(R (R Z2167 u98 98) u108 108),Z3186,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1001 18),(R Z5857 u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u101 Z2313 101),Z3251⟩,⟨⟨Z334,Z4940,Z334,Z334⟩,⟨Z1202,Z7063,Z1202,Z1202⟩,(R u18 Z2554 18),Z3620⟩,⟨⟨Z612,Z5130,Z612,Z612⟩,⟨(R u85 Z1487 85),(R (R Z7471 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2790,Z4088⟩,⟨⟨Z758,Z5358,Z758,Z758⟩,(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u163 163),(R u57 Z2956 57),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4767 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u82 82),(R (R Z6772 u44 44) u108 108),(R Z1038 u82 82),(R Z1038 u82 82)⟩,Z2369,Z3280⟩,⟨⟨Z400,Z5021,Z400,Z400⟩,⟨Z1240,(R (R Z7155 u44 44) u108 108),Z1240,Z1240⟩,(R (R Z2641 u99 99) u123 123),Z3791⟩,⟨⟨(R Z669 u69 69),Z5163,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1515 30),Z7680,(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R (R (R Z2830 u39 39) u56 56) u183 183),Z4180⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z5463,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,(R u101 Z1895 101),(R (R Z3075 u44 44) u59 59),Z4504⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u36 36) u132 132),(R Z4840 u8 8),(R (R (R Z167 u8 8) u36 36) u132 132),(R (R (R Z167 u8 8) u36 36) u132 132)⟩,⟨(R u30 (R u18 Z1112 18) 30),Z6880,(R u30 (R u18 Z1112 18) 30),(R u30 (R u18 Z1112 18) 30)⟩,Z2418,Z3305⟩,⟨⟨Z488,Z5072,Z488,Z488⟩,⟨(R (R (R Z1355 u82 82) u89 89) u94 94),(R (R Z7254 u34 34) u98 98),(R (R (R Z1355 u82 82) u89 89) u94 94),(R (R (R Z1355 u82 82) u89 89) u94 94)⟩,Z2683,Z3881⟩,⟨⟨(R u30 Z688 30),(R Z5188 u56 56),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1584 91),(R (R Z7763 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2887,(R Z4276 u36 36)⟩,⟨⟨Z822,(R Z5588 u36 36),Z822,Z822⟩,(R u121 Z2093 121),(R u121 Z3142 121),(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u38 38) u134 134),(R Z4874 u8 8),(R (R (R Z269 u8 8) u38 38) u134 134),(R (R (R Z269 u8 8) u38 38) u134 134)⟩,⟨(R Z1170 u21 21),(R (R (R (R Z6994 u34 34) u44 44) u98 98) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2464,Z3437⟩,⟨⟨(R u91 Z557 91),(R Z5098 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R (R Z7358 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u37 Z2706 37),(R Z4020 u8 8)⟩,⟨⟨(R Z721 u94 94),Z5252,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1631,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4352⟩,⟨⟨(R (R u18 Z909 18) u146 146),Z5705,(R (R u18 Z909 18) u146 146),(R (R u18 Z909 18) u146 146)⟩,(R u35 Z2181 35),Z3196,(R Z4660 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4752 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1005 18),Z6731,(R u18 Z1005 18),(R u18 Z1005 18)⟩,(R u101 Z2322 101),(R Z3260 u123 123)⟩,⟨⟨(R Z350 u69 69),Z4983,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),Z7113,(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,(R Z2588 u98 98),Z3718⟩,⟨⟨(R Z617 u108 108),(R Z5134 u56 56),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u30 Z1502 30),(R (R Z7646 u34 34) u98 98),(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2797,Z4116⟩,⟨⟨Z768,(R Z5377 u36 36),Z768,Z768⟩,(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108),(R u121 Z2976 121),Z4452⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R Z4777 u8 8),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 Z1072 85),Z6827,(R u85 Z1072 85),(R u85 Z1072 85)⟩,Z2377,Z3292⟩,⟨⟨(R Z405 u104 104),Z5049,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1244,Z7183,Z1244,Z1244⟩,(R (R Z2646 u99 99) u123 123),Z3833⟩,⟨⟨Z673,(R Z5174 u56 56),Z673,Z673⟩,⟨(R u30 Z1520 30),(R (R (R (R Z7751 u34 34) u44 44) u98 98) u108 108),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2840,Z4212⟩,⟨⟨Z808,Z5487,Z808,Z808⟩,(R u101 Z1901 101),(R (R Z3101 u108 108) u123 123),Z4520⟩⟩,⟨⟨⟨Z185,(R Z4847 u8 8),Z185,Z185⟩,⟨(R u85 Z1124 85),Z6917,(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2430,Z3309⟩,⟨⟨Z501,(R Z5078 u36 36),Z501,Z501⟩,⟨(R u27 Z1365 27),(R (R Z7275 u44 44) u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2687,(R Z3934 u36 36)⟩,⟨⟨Z698,Z5192,Z698,Z698⟩,⟨(R u91 Z1591 91),(R (R Z7818 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2894,Z4292⟩,⟨⟨Z827,Z5595,Z827,Z827⟩,(R (R Z2139 u34 34) u44 44),Z3155,(R Z4584 u36 36)⟩⟩,⟨⟨⟨Z287,(R Z4888 u8 8),Z287,Z287⟩,⟨(R u85 Z1178 85),(R (R Z6998 u34 34) u98 98),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R (R Z2482 u104 104) u108 108),Z3512⟩,⟨⟨Z576,Z5103,Z576,Z576⟩,⟨(R u27 Z1404 27),(R (R Z7378 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u101 Z2732 101),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z726,Z5305,Z726,Z726⟩,Z1649,(R u121 Z2939 121),Z4368⟩,⟨⟨(R u27 Z954 27),(R Z5774 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2219 u108 108) u123 123),(R Z3207 u94 94),Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4696 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R Z5780 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z2285 37),Z3219⟩,⟨⟨(R Z297 u69 69),Z4908,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1184,Z7024,Z1184,Z1184⟩,(R u57 Z2490 57),Z3577⟩,⟨⟨(R Z590 u44 44),Z5116,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z7424 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 (R u85 Z2746 85) 101),Z4056⟩,⟨⟨Z737,Z5328,Z737,Z737⟩,(R Z1654 u94 94),(R u57 Z2948 57),Z4400⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4758 u8 8) u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z6748,Z1025,Z1025⟩,Z2348,Z3267⟩,⟨⟨Z384,Z4995,Z384,Z384⟩,⟨Z1233,(R (R Z7132 u34 34) u98 98),Z1233,Z1233⟩,Z2594,Z3762⟩,⟨⟨Z647,(R Z5151 u36 36),Z647,Z647⟩,⟨(R u30 Z1508 30),(R (R Z7667 u44 44) u108 108),(R u30 Z1508 30),(R u30 Z1508 30)⟩,Z2804,Z4148⟩,⟨⟨Z778,(R Z5404 u56 56),Z778,Z778⟩,(R u37 Z1885 37),(R u121 Z2981 121),Z4472⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4789 u8 8) u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6845 u34 34) u98 98),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2382,Z3298⟩,⟨⟨(R Z455 u89 89),Z5064,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1249,(R (R Z7231 u44 44) u108 108),Z1249,Z1249⟩,Z2662,Z3861⟩,⟨⟨(R u30 Z679 30),(R Z5179 u56 56),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1560 27),(R (R Z7756 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2853,(R Z4240 u56 56)⟩,⟨⟨Z814,Z5507,Z814,Z814⟩,(R (R Z1957 u98 98) u104 104),(R u57 Z3112 57),(R Z4540 u56 56)⟩⟩,⟨⟨⟨Z190,(R (R Z4861 u8 8) u36 36),Z190,Z190⟩,⟨Z1148,Z6934,Z1148,Z1148⟩,(R u40 Z2437 40),Z3315⟩,⟨⟨Z510,Z5086,Z510,Z510⟩,⟨(R u91 Z1381 91),(R (R Z7300 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2692,(R Z3992 u8 8)⟩,⟨⟨Z706,Z5215,Z706,Z706⟩,⟨Z1606,Z7839,Z1606,Z1606⟩,(R Z2908 u104 104),Z4312⟩,⟨⟨(R u18 Z894 18),Z5650,(R u18 Z894 18),(R u18 Z894 18)⟩,Z2162,(R u30 Z3174 30),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4712 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z5788 u36 36),Z985,Z985⟩,(R u101 Z2307 101),Z3239⟩,⟨⟨(R (R (R Z323 u8 8) u39 39) u135 135),Z4915,(R (R (R Z323 u8 8) u39 39) u135 135),(R (R (R Z323 u8 8) u39 39) u135 135)⟩,⟨Z1194,Z7051,Z1194,Z1194⟩,Z2537,Z3591⟩,⟨⟨Z603,Z5124,Z603,Z603⟩,⟨(R u91 Z1430 91),(R (R Z7449 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2777 u38 38) u56 56) u182 182),Z4076⟩,⟨⟨Z752,(R Z5353 u36 36),Z752,Z752⟩,(R Z1658 u94 94),(R u57 Z2952 57),Z4416⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4764 u8 8) u56 56),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1035,Z6759,Z1035,Z1035⟩,(R (R Z2354 u38 38) u174 174),Z3274⟩,⟨⟨Z391,Z5000,Z391,Z391⟩,⟨Z1237,(R (R Z7136 u34 34) u98 98),Z1237,Z1237⟩,(R u35 Z2613 35),Z3784⟩,⟨⟨(R Z665 u69 69),(R Z5156 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1512 30),(R (R Z7671 u44 44) u108 108),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2824,Z4164⟩,⟨⟨Z789,Z5451,Z789,Z789⟩,(R u101 Z1891 101),Z3070,Z4488⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),(R (R Z4809 u8 8) u56 56),(R (R (R Z163 u8 8) u36 36) u132 132),(R (R (R Z163 u8 8) u36 36) u132 132)⟩,⟨(R u18 Z1108 18),(R (R Z6865 u44 44) u108 108),(R u18 Z1108 18),(R u18 Z1108 18)⟩,Z2392,Z3302⟩,⟨⟨Z475,(R Z5069 u56 56),Z475,Z475⟩,⟨(R u18 Z1321 18),(R (R Z7251 u34 34) u98 98),(R u18 Z1321 18),(R u18 Z1321 18)⟩,Z2679,Z3874⟩,⟨⟨(R u30 Z685 30),Z5184,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1571 27),(R (R Z7760 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2857,Z4264⟩,⟨⟨Z819,Z5529,Z819,Z819⟩,Z2064,(R u121 Z3136 121),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4865 u8 8) u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1167,Z6942,Z1167,Z1167⟩,(R u40 Z2449 40),Z3341⟩,⟨⟨(R u91 Z544 91),Z5093,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,Z7341,Z1394,Z1394⟩,Z2699,(R Z4008 u8 8)⟩,⟨⟨Z715,Z5242,Z715,Z715⟩,(R u30 Z1621 30),(R u57 Z2917 57),Z4336⟩,⟨⟨(R (R u18 Z905 18) u146 146),Z5695,(R (R u18 Z905 18) u146 146),(R (R u18 Z905 18) u146 146)⟩,(R Z2168 u98 98),Z3187,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4728,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1002 18),(R Z5863 u56 56),(R u18 Z1002 18),(R u18 Z1002 18)⟩,(R u101 Z2316 101),Z3257⟩,⟨⟨(R Z347 u69 69),Z4967,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1206,(R (R Z7075 u44 44) u108 108),Z1206,Z1206⟩,(R Z2562 u34 34),Z3707⟩,⟨⟨(R Z613 u108 108),Z5131,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u85 Z1493 85),Z7475,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2792,Z4096⟩,⟨⟨Z759,Z5360,Z759,Z759⟩,(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u163 163),(R u121 Z2973 121),Z4436⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4772 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1039 u82 82),(R (R Z6786 u44 44) u108 108),(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z2371,Z3283⟩,⟨⟨(R Z401 u104 104),Z5029,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1241,Z7176,Z1241,Z1241⟩,(R Z2642 u123 123),Z3792⟩,⟨⟨(R Z670 u69 69),Z5165,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1516 30),(R (R (R (R Z7748 u34 34) u44 44) u98 98) u108 108),(R u30 Z1516 30),(R u30 Z1516 30)⟩,Z2834,Z4184⟩,⟨⟨Z804,(R (R Z5469 u36 36) u56 56),Z804,Z804⟩,(R u101 Z1896 101),(R (R Z3076 u44 44) u59 59),Z4508⟩⟩,⟨⟨⟨Z176,(R Z4842 u8 8),Z176,Z176⟩,⟨(R u30 (R u18 Z1113 18) 30),Z6901,(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,Z2420,Z3306⟩,⟨⟨Z497,Z5074,Z497,Z497⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z7255 u34 34) u98 98),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,Z2684,Z3882⟩,⟨⟨Z689,(R Z5189 u56 56),Z689,Z689⟩,⟨(R u91 Z1585 91),(R (R Z7764 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2889,Z4280⟩,⟨⟨Z823,Z5591,Z823,Z823⟩,Z2112,(R u121 Z3143 121),(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u38 38) u134 134),(R Z4876 u8 8),(R (R (R Z270 u8 8) u38 38) u134 134),(R (R (R Z270 u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1175 85),(R (R Z6995 u34 34) u98 98),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2465,Z3439⟩,⟨⟨Z560,Z5099,Z560,Z560⟩,⟨(R u27 Z1400 27),(R (R Z7359 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u37 Z2708 37),(R Z4024 u8 8)⟩,⟨⟨(R Z722 u94 94),Z5253,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1640,(R u121 Z2931 121),(R Z4356 u56 56)⟩,⟨⟨Z936,(R Z5710 u36 36),Z936,Z936⟩,(R u35 Z2188 35),Z3198,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4753 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1008,(R (R Z6738 u34 34) u98 98),Z1008,Z1008⟩,Z2329,(R Z3262 u123 123)⟩,⟨⟨(R Z352 u69 69),Z4985,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1229,Z7115,Z1229,Z1229⟩,(R (R Z2590 u82 82) u98 98),Z3719⟩,⟨⟨Z618,Z5135,Z618,Z618⟩,⟨(R u30 Z1503 30),(R (R Z7647 u34 34) u98 98),(R u30 Z1503 30),(R u30 Z1503 30)⟩,Z2800,Z4124⟩,⟨⟨Z771,(R (R Z5378 u36 36) u56 56),Z771,Z771⟩,(R (R (R Z1867 u98 98) u99 99) u104 104),(R u121 Z2977 121),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z4781 u8 8),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R (R (R Z6841 u34 34) u44 44) u98 98) u108 108),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2378,Z3293⟩,⟨⟨(R u1 Z411 1),Z5057,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1245,Z7185,Z1245,Z1245⟩,Z2647,Z3835⟩,⟨⟨(R u30 Z674 30),Z5175,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R (R u30 Z1521 30) u158 158),(R (R (R (R Z7752 u34 34) u44 44) u98 98) u108 108),(R (R u30 Z1521 30) u158 158),(R (R u30 Z1521 30) u158 158)⟩,Z2841,(R Z4216 u36 36)⟩,⟨⟨Z809,Z5493,Z809,Z809⟩,(R u101 (R Z1904 u69 69) 101),(R (R Z3102 u108 108) u123 123),Z4524⟩⟩,⟨⟨⟨Z186,(R Z4848 u8 8),Z186,Z186⟩,⟨(R u85 Z1125 85),(R (R Z6922 u34 34) u98 98),(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2431,Z3310⟩,⟨⟨Z504,Z5082,Z504,Z504⟩,⟨(R u27 Z1374 27),(R (R Z7277 u44 44) u108 108),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2688,(R Z3976 u8 8)⟩,⟨⟨Z699,Z5195,Z699,Z699⟩,⟨(R u91 Z1592 91),(R (R Z7819 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2896,Z4296⟩,⟨⟨Z828,Z5596,Z828,Z828⟩,(R Z2140 u44 44),Z3158,(R Z4588 u36 36)⟩⟩,⟨⟨⟨Z289,(R (R Z4890 u8 8) u56 56),Z289,Z289⟩,⟨Z1180,(R (R Z7016 u44 44) u108 108),Z1180,Z1180⟩,(R (R Z2483 u104 104) u108 108),Z3539⟩,⟨⟨Z577,(R Z5105 u36 36),Z577,Z577⟩,⟨(R u91 Z1421 91),(R (R Z7379 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2734 101),(R Z4040 u8 8)⟩,⟨⟨Z728,(R Z5317 u36 36),Z728,Z728⟩,Z1650,(R u121 Z2940 121),Z4372⟩,⟨⟨(R u91 Z964 91),(R (R Z5775 u36 36) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R (R Z2220 u99 99) u108 108) u123 123),(R Z3208 u94 94),(R Z4680 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19098 ok19098)
