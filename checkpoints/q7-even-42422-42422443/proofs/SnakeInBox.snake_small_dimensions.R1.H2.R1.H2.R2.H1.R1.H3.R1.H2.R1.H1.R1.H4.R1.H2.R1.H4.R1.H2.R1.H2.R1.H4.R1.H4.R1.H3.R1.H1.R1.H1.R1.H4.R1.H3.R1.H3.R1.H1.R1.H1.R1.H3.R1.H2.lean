import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 123157785739322) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042054213) (lf 16577200160) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104127590573) (lf 8191246159524894654478) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1206980094170578948) (lf 107214867136570) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61026184060943) (lf 1008901984646184990) (lf 61026184060943) (lf 61026184060943)) (node (lf 22549241928) (lf 1112519962998456388) (lf 22549241928) (lf 22549241928)) (node (lf 16712114405) (lf 891800695740088352) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838725143) (lf 1035935127954047016) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460663054386) (lf 1135030264285593664) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8255168603) (lf 108860778528776) (lf 8255168603) (lf 8255168603)) (node (lf 1148555360443678910) (lf 1071964472044535876) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805813389) (lf 1135017070347386952) (lf 10805813389) (lf 10805813389)) (node (lf 12550840477) (lf 999873890375589896) (lf 12550840477) (lf 12550840477)) (node (lf 61029808136231) (lf 129751768203276) (lf 61029808136231) (lf 61029808136231)) (lf 3375401))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 16107962512) (lf 11342766243) (lf 11342766243)) (node (lf 12027736542807803314182) (lf 1112518861070893088) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203907735783) (lf 122056126218266) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87420906365063) (lf 878287699444989976) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040452263) (lf 1008900885805629480) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 129754385449040) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 108864805060676) (lf 2023655) (lf 2023655))) (node (node (lf 1261038684137005064) (lf 878307492130979886) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1515671) (lf 9372081006510169096264) (lf 1515671) (lf 1515671)) (node (lf 191323345420316) (lf 891787498379329544) (lf 191323345420316) (lf 191323345420316)) (node (lf 3326211) (lf 1071978765695696990) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550765582) (lf 125359359549540) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1135012671697354924) (lf 1112485874379390988) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15504023721) (lf 891789697402585100) (lf 15504023721) (lf 15504023721)) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 11879653543) (lf 7379535382582227583000) (lf 11879653543) (lf 11879653543)) (node (lf 110514274869385) (lf 974928) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507124990128) (lf 8707755000186771390490) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 88520417976457) (lf 878300893853155356) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751783085) (lf 131956429127724) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038103) (lf 8707493781512778776584) (lf 14967038103) (lf 14967038103)) (node (lf 17114833147) (lf 130856782774366) (lf 17114833147) (lf 17114833147))) (node (node (lf 12416393353) (lf 131954483036212) (lf 12416393353) (lf 12416393353)) (node (lf 4362543145) (lf 1135043460572610680) (lf 4362543145) (lf 4362543145)) (node (lf 8265145767599913156766) (lf 78074720927756) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260685)) (node (node (lf 122606218043535) (lf 1117019164512288870) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 98415686975500) (lf 12953575583) (lf 12953575583)) (node (lf 1117019166727536808) (lf 6493947546356924235790) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 164929965760524) (lf 1008905283046899740) (lf 164929965760524) (lf 164929965760524)) (node (lf 1925327) (lf 891809491229130800) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 130852622024736) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 954870333990141982) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320616) (lf 1135039059573309492) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711852185) (lf 7305604282303086018568) (lf 16711852185) (lf 16711852185)) (node (lf 16980549869) (lf 8707863098672456384560) (lf 16980549869) (lf 16980549869))) (node (node (lf 981886983818403986) (lf 123158390112320) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 1112477078017802248) (lf 1531963) (lf 1531963)) (node (lf 64328745918533) (lf 8707556834106585333772) (lf 64328745918533) (lf 64328745918533)) (lf 3162395)) (node (node (lf 1297071879269613592) (lf 123155772473372) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12953575585) (lf 1112518859862933518) (lf 12953575585) (lf 12953575585)) (node (lf 1958123) (lf 108861181181966) (lf 1958123) (lf 1958123)) (lf 3260747)))) (node (node (node (node (lf 90119) (lf 3342685) (lf 90119) (lf 90119)) (node (lf 8264866511433774596240) (lf 123158725263432) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11953940559313576148996) (lf 882793492458659872) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298240007368015970476) (lf 1062927584633421838) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95118293082253) (lf 116561319952468) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567662002214) (lf 8412553054010376405022) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 22549241928) (lf 108859637760070) (lf 22549241928) (lf 22549241928)) (node (lf 16980549845) (lf 87969520812064) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546503) (lf 1144021519011135528) (lf 10671546503) (lf 10671546503)) (node (lf 2007221) (lf 1144046259633373248) (lf 2007221) (lf 2007221)) (node (lf 16846151899) (lf 130851011411976) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841401) (lf 108860241739846) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 34636831121435) (lf 1026937276360065108) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980074653) (lf 1071955126732570632) (lf 16980074653) (lf 16980074653)) (node (lf 13208400242012120989734) (lf 7305703363693911605260) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3440941))) (node (node (node (lf 1089541) (lf 3506535) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 1135032460087623780) (lf 11745419427) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 12013928496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485287) (lf 7231916395095520575514) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 113811198828687) (lf 878300893584719896) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 9150422822457658785832) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007253) (lf 12013535312) (lf 2007253) (lf 2007253)) (node (lf 1693423836756623416) (lf 130855037943876) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 88520954929289) (lf 1026927929101942830) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 1135030265627770964) (lf 1466519) (lf 1466519)) (node (lf 1576329145188302934) (lf 891787501600555016) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3358983)) (node (node (lf 105014166282395) (lf 16107962563) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135012671294636188) (lf 1112497969007476748) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16711999657) (lf 891789700623810572) (lf 16711999657) (lf 16711999657)) (lf 3424567))) (node (node (node (lf 79187223900077411688054791) (lf 3359091) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12416524425) (lf 1080973871932833816) (lf 12416524425) (lf 12416524425)) (node (lf 1646789) (lf 15838576691) (lf 1646789) (lf 1646789)) (node (lf 958515) (lf 1062934181703188506) (lf 958515) (lf 958515))) (node (node (lf 720655664502898824) (lf 963877533110681628) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 132503030849705) (lf 9150422825756193669166) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255893) (lf 5903597689503081414664) (lf 15101255893) (lf 15101255893)) (node (lf 17114816747) (lf 15972958318) (lf 17114816747) (lf 17114816747))) (node (node (lf 50029725442067) (lf 878307492936286266) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120639529) (lf 1144050660901109880) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 639588118269378572) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 138554572243011) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 806232303759261710) (lf 17114325179) (lf 17114325179)) (node (lf 7449976939) (lf 8707556835206096961550) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906250925) (lf 1080969474154692636) (lf 15906250925) (lf 15906250925)) (node (lf 1053962173398220994) (lf 999895880608145456) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2007157) (lf 8191147090228696973344) (lf 2007157) (lf 2007157))) (node (node (lf 14295474329) (lf 1116999920575774750) (lf 14295474329) (lf 14295474329)) (node (lf 8855301943827363070096) (lf 131956429242426) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711753881) (lf 693629117995892744) (lf 16711753881) (lf 16711753881)) (node (lf 70927023726687) (lf 8191246189211708604484) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2214830107) (lf 1116999922857476160) (lf 2214830107) (lf 2214830107)) (node (lf 1564859) (lf 16577003528) (lf 1564859) (lf 1564859)) (node (lf 1603345245797105732) (lf 6493974566855176880140) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3391773)) (node (node (lf 88521357598865) (lf 774706006990356510) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953460897) (lf 10335739930) (lf 12953460897) (lf 12953460897)) (node (lf 68726792478821) (lf 130851414065166) (lf 68726792478821) (lf 68726792478821)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1306097771362959395) (lf 1144024266179592264) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 7822338331541218279556) (lf 891800691847618592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076833839) (lf 8781713106670514438158) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918820095555379332) (lf 126456924602470) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702671) (lf 7822284265248361283614) (lf 11879702671) (lf 11879702671)) (node (lf 14698602707) (lf 1112518863621029958) (lf 14698602707) (lf 14698602707)) (node (lf 16443416757) (lf 1062937481580478496) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 954870334929666092) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 1117015866312949832) (lf 516147) (lf 516147)) (node (lf 1126021967331868826) (lf 792708306576998408) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1729453183866994808) (lf 8781713137456840015942) (lf 1729453183866994808) (lf 1729453183866994808))) (node (node (lf 34636831121423) (lf 1135023667417153620) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953428125) (lf 1112467182681440268) (lf 12953428125) (lf 12953428125)) (node (lf 16040911015) (lf 8781442889593360089100) (lf 16040911015) (lf 16040911015)) (lf 3522863))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 139654084034686) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 13154312260) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855513644349823500462) (lf 8707655920994969059354) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 927837191354318991) (lf 123158389784600) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 26941189365801) (lf 1008901985585709100) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 5239505895649074839560) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523849851) (lf 129755660517446) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416458905) (lf 1135014320159031342) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 1135039061855010902) (lf 2023591) (lf 2023591)) (node (lf 12913288357382577635358) (lf 74775381278728) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3178761)) (node (node (lf 105014166282383) (lf 138553499082876) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 135799081926668) (lf 4362592287) (lf 4362592287)) (node (lf 16711983305) (lf 76974404534284) (lf 16711983305) (lf 16711983305)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (node (lf 12550791331) (lf 1135030261601239064) (lf 12550791331) (lf 12550791331)) (node (lf 876635) (lf 15972810803) (lf 876635) (lf 876635)) (node (lf 811059) (lf 8781650062872800903194) (lf 811059) (lf 811059))) (node (node (lf 792721505079361672) (lf 131951864864796) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751766673) (lf 1008908583192444980) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950551) (lf 7305550239107557474312) (lf 16711950551) (lf 16711950551)) (node (lf 9372081034554964132026) (lf 8707746005082144538672) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 85232590957989897410068490) (lf 1026927929907249210) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 135805524607027) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 639588121490604044) (lf 7181475939) (lf 7181475939)) (lf 3326223)) (node (node (lf 1318945) (lf 1135043458626453624) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 9530433550) (lf 1581121) (lf 1581121)) (node (lf 8255299691) (lf 7231844330904412749838) (lf 8255299691) (lf 8255299691)) (lf 3211591))) (node (node (node (lf 7379454313395251101828) (lf 107212585435160) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686285) (lf 1117015863360159772) (lf 11879686285) (lf 11879686285)) (node (lf 129756131000460) (lf 1071953476324278320) (lf 129756131000460) (lf 129756131000460)) (node (lf 8121131061) (lf 882793493264105504) (lf 8121131061) (lf 8121131061))) (node (node (lf 810733705035399300) (lf 878300894658461736) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 417827) (lf 9150620990736868098106) (lf 417827) (lf 417827)) (node (lf 1117015867253129368) (lf 7305631303900850290696) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 69827243532351) (lf 999906875724660804) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 10805813403) (lf 963880284506996808) (lf 10805813403) (lf 10805813403)) (node (lf 16845856923) (lf 1112496869227397128) (lf 16845856923) (lf 16845856923)) (node (lf 130307497681093) (lf 8707583855704349605900) (lf 130307497681093) (lf 130307497681093)) (lf 3490079)) (node (node (lf 123705863954577) (lf 131952670801960) (lf 123705863954577) (lf 123705863954577)) (node (lf 581699) (lf 891811142845382682) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 8707655914397899292686) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 2751782947) (lf 123159664787542) (lf 2751782947) (lf 2751782947)) (node (lf 1630279) (lf 98417028759584) (lf 1630279) (lf 1630279)) (node (lf 1648378493627318318) (lf 96767358402586) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1215988393071165446) (lf 136349106503691) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 105015240155279) (lf 1008923974879068190) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933445) (lf 135802974634054) (lf 5704933445) (lf 5704933445)) (node (lf 974951) (lf 122057602613296) (lf 974951) (lf 974951))) (node (node (lf 1261025489527685128) (lf 1116999921515298860) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 93696104730989123072213014) (lf 9371972920119112007752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 191323345469524) (lf 8191237149027105013768) (lf 191323345469524) (lf 191323345469524)) (node (lf 3162371) (lf 1071986461069115472) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 131955758227542) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980025517) (lf 9395658764) (lf 16980025517) (lf 16980025517)) (node (lf 9076870067985174806694) (lf 8191237151226128269324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 1080958478769815576) (lf 31339370061833) (lf 31339370061833)) (node (lf 1477224663142154248) (lf 13288529990) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16175194349) (lf 8191237158922709663770) (lf 16175194349) (lf 16175194349))) (node (node (lf 97316511015053) (lf 1135014318682636312) (lf 97316511015053) (lf 97316511015053)) (node (lf 1369121227842879528) (lf 1008916279237083180) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12618104422856248573974) (lf 7231754255613330292744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8523833451) (lf 15838576720) (lf 8523833451) (lf 8523833451))) (node (node (lf 1515673) (lf 900827139937992756) (lf 1515673) (lf 1515673)) (node (lf 4362543157) (lf 131956832206950) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612319) (lf 8781713103371979554824) (lf 140202699612319) (lf 140202699612319)) (lf 3326217)) (node (node (lf 122606218076311) (lf 1117018065000661092) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 1062947927746248716) (lf 8523341883) (lf 8523341883)) (node (lf 16174882985) (lf 8781713105571002810380) (lf 16174882985) (lf 16174882985)) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 128655344107682) (lf 7379472334386467536924) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794253) (lf 1048695) (lf 1794253) (lf 1794253)) (node (lf 2007251) (lf 108862389141536) (lf 2007251) (lf 2007251))) (node (node (lf 10109185075051814371347) (lf 1144021518205829148) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 132504104607913) (lf 1080973873811882036) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101239497) (lf 639585922467348488) (lf 15101239497) (lf 15101239497)) (node (lf 8658067565) (lf 8781541988576371720240) (lf 8658067565) (lf 8658067565))) (node (node (lf 120409073901723) (lf 1144021520219095098) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 693629112828510216) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 7231817308207136849932) (lf 15504007331) (lf 15504007331)) (lf 3424537)) (node (node (lf 35736342732825) (lf 774704907478728732) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862534689) (lf 98415820800014) (lf 70922862534689) (lf 70922862534689)) (node (lf 16846266603) (lf 8781370833098833657870) (lf 16846266603) (lf 16846266603)) (lf 3539273))) (node (node (node (lf 106507) (lf 107213927612460) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1135039057962696732) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 999906881429028932) (lf 16040845519) (lf 16040845519)) (node (lf 7852564565) (lf 882793496485330976) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087519223940) (lf 954870334661230632) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1466531) (lf 1008916280579260480) (lf 1466531) (lf 1466531)) (node (lf 745555) (lf 8781370829800298774536) (lf 745555) (lf 745555)) (node (lf 140204578824383) (lf 8781650085962545086532) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1286299) (lf 1035937878545055816) (lf 1286299) (lf 1286299)) (node (lf 12953542829) (lf 1112497968739041288) (lf 12953542829) (lf 12953542829)) (node (lf 134706081079493) (lf 107761535320076) (lf 134706081079493) (lf 134706081079493)) (lf 3326241)) (node (node (lf 106113677893777) (lf 954857688666898476) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630403) (lf 1112518860668239898) (lf 1630403) (lf 1630403)) (node (lf 139104396091621) (lf 8191237152325639897102) (lf 139104396091621) (lf 139104396091621)) (lf 3408215))))) (node (node (node (node (node (lf 90117) (lf 3178845) (lf 90117) (lf 90117)) (node (lf 123708011454617) (lf 131953878761530) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042021381) (lf 792721498770374688) (lf 55531042021381) (lf 55531042021381)) (node (lf 9298240007368016167116) (lf 8707754993589701623822) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1206988890263601156) (lf 107215269789760) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026049777679) (lf 6862999530218191224862) (lf 61026049777679) (lf 61026049777679)) (node (lf 22549241928) (lf 107764153057348) (lf 22549241928) (lf 22549241928)) (node (lf 16712114389) (lf 999887084515360800) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 131954482937896) (lf 10671562903) (lf 10671562903)) (node (lf 169332575739954) (lf 1144037463540351040) (lf 169332575739954) (lf 169332575739954)) (node (lf 6376087579) (lf 9127460872) (lf 6376087579) (lf 6376087579)) (node (lf 1148555360443547838) (lf 999907975236288582) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1286285) (lf 1144024269602144328) (lf 1286285) (lf 1286285)) (node (lf 16980074677) (lf 999897532694511624) (lf 16980074677) (lf 16980074677)) (node (lf 13208400242012121219142) (lf 130851279847436) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408169))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 136354475409528) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504384708614) (lf 1112519960582537248) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507192058031) (lf 129752707727386) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938927759) (lf 878294296514854936) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819226767) (lf 1008901985317273640) (lf 12819226767) (lf 12819226767)) (node (lf 14295916741) (lf 135805524607056) (lf 14295916741) (lf 14295916741)) (node (lf 2023639) (lf 13153992772) (lf 2023639) (lf 2023639))) (node (node (lf 10805780631) (lf 900827139535339566) (lf 10805780631) (lf 10805780631)) (node (lf 2023609) (lf 1026943874570682452) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 8191246156226359771144) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 86441664369572064459407374) (lf 126458871177318) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1135012671697354908) (lf 882803942651101196) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16712081639) (lf 8191246158425383026700) (lf 16712081639) (lf 16712081639)) (lf 3522869))) (node (node (node (lf 1543626759) (lf 3309935) (lf 1543626759) (lf 1543626759)) (node (lf 11342766217) (lf 1008908581313396760) (lf 11342766217) (lf 11342766217)) (node (lf 1646791) (lf 2023504) (lf 1646791) (lf 1646791)) (node (lf 1007733) (lf 8781541976481743814682) (lf 1007733) (lf 1007733))) (node (node (lf 97316510998665) (lf 878307490923020316) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849709) (lf 1135030262943416364) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430036119) (lf 8781280757807751200776) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 14899216478) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 1116999922052169780) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 1144050659827368056) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194654) (lf 6493893502061884063756) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293453)) (node (node (lf 122608365592719) (lf 1135033563021803622) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 135799082319884) (lf 17114341567) (lf 17114341567)) (node (lf 1117024664419893416) (lf 7231817309306648477710) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3547567))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 164933992316973) (lf 1080966175619760156) (lf 164933992316973) (lf 164933992316973)) (node (lf 1794243) (lf 1112497971423395888) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 10738466848) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 123158389833758) (lf 14161240211) (lf 14161240211)) (node (lf 8855234388183685070992) (lf 8412616119798322495546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711950537) (lf 693629114774667272) (lf 16711950537) (lf 16711950537)) (node (lf 139105000128748) (lf 8781650074967428808752) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 981886983952621714) (lf 1026927930309902400) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414164371814629402) (lf 9127223304) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13134604257418382426180) (lf 8781343810401557757964) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195163)) (node (node (lf 88521357631641) (lf 1026906486611935260) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691323553) (lf 720660606197432346) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925347) (lf 9530114062) (lf 1925347) (lf 1925347)) (lf 3293515)))) (node (node (node (node (lf 155655) (lf 3162463) (lf 155655) (lf 155655)) (node (lf 8265006124671624773784) (lf 1035937875122503752) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11953940565910645915652) (lf 882803943993278496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298226494919463764140) (lf 1071934784022380558) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552868493) (lf 117660831580246) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 8486340030305348829214) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 135802974240838) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 8707863089876363362336) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 878297596391964716) (lf 14429708439) (lf 14429708439)) (node (lf 466995) (lf 1080980472223924296) (lf 466995) (lf 466995)) (node (lf 14967070875) (lf 9127854088) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841345) (lf 8707863110767084290118) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52229017165851) (lf 1035944475614822484) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953493677) (lf 1112519958971924488) (lf 12953493677) (lf 12953493677)) (node (lf 16040911075) (lf 792710505600253964) (lf 16040911075) (lf 16040911075)) (lf 3408175))) (node (node (node (lf 872488965) (lf 3539303) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 131956831551590) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 11812134960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773452463) (lf 7305703371390492999706) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206245908614) (lf 878307490654584856) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458745999) (lf 1008911880922071080) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416773) (lf 16576938064) (lf 16443416773) (lf 16443416773)) (node (lf 2040053) (lf 13154385988) (lf 2040053) (lf 2040053))) (node (node (lf 10805780631) (lf 1035935128356700206) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 1144046260975550548) (lf 1564839) (lf 1564839)) (node (lf 1576312102422495262) (lf 999873890375827464) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3383707)) (node (node (lf 122606352326811) (lf 136354475827320) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 76971183071244) (lf 1564735) (lf 1564735)) (node (lf 16712081637) (lf 999876089399083020) (lf 16712081637) (lf 16712081637)) (lf 3473719))) (node (node (node (lf 9597689991) (lf 3391859) (lf 9597689991) (lf 9597689991)) (node (lf 828759099802173576) (lf 9298059816646293913624) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490495625) (lf 15839158380) (lf 13490495625) (lf 13490495625)) (node (lf 974947) (lf 1071941381092147226) (lf 974947) (lf 974947))) (node (node (lf 792713258540826760) (lf 123158389817372) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 1008911881324724270) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711868629) (lf 78074452492296) (lf 16711868629) (lf 16711868629)) (node (lf 17114816731) (lf 7305793455477668479024) (lf 17114816731) (lf 17114816731))) (node (node (lf 85232590831888008332066826) (lf 900827140340645946) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 1144052859924365436) (lf 8120639513) (lf 8120639513)) (node (lf 15101321377) (lf 8190993956846249820172) (lf 15101321377) (lf 15101321377)) (lf 3244303)) (node (node (lf 8191210140627843104910) (lf 138554572824700) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 1112477078420455438) (lf 12819226783) (lf 12819226783)) (node (lf 7315742819) (lf 8781343811501069385742) (lf 7315742819) (lf 7315742819)) (lf 3260741))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417357) (lf 1080973872201269276) (lf 1417357) (lf 1417357)) (node (lf 15906480325) (lf 999895882286219312) (lf 15906480325) (lf 15906480325)) (node (lf 8389599349) (lf 8707655924293503942688) (lf 8389599349) (lf 8389599349))) (node (node (lf 12147957893) (lf 1135014319085289502) (lf 12147957893) (lf 12147957893)) (node (lf 1466419) (lf 1117015865373425722) (lf 1466419) (lf 1466419)) (node (lf 1008923978503880856) (lf 87970057289736) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023726655) (lf 8707755023276515573828) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1946378253) (lf 1135014321366990912) (lf 1946378253) (lf 1946378253)) (node (lf 12819325083) (lf 792708304630841352) (lf 12819325083) (lf 12819325083)) (node (lf 1603345246266892356) (lf 7231844329804901122060) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3490077)) (node (node (lf 106113677910169) (lf 123155906691102) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288670369) (lf 792718200235491354) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930565189677) (lf 9530507278) (lf 59930565189677) (lf 59930565189677)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 123159530569812) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 891811143248035872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324271) (lf 87971265249306) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891648401540) (lf 16107307019) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468655) (lf 8412580075608140677150) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1071965574978715718) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 107763951239216) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 123158389948460) (lf 18143619768329) (lf 18143619768329)) (node (lf 417831) (lf 1135030264822464584) (lf 417831) (lf 417831)) (node (lf 8389353557) (lf 8707655911099364409352) (lf 8389353557) (lf 8389353557)) (node (lf 1729453183866994752) (lf 1062971565098647632) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 52229017165839) (lf 1144030866671910996) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980123821) (lf 806229005090111500) (lf 16980123821) (lf 16980123821)) (node (lf 15503777959) (lf 792710508821479436) (lf 15503777959) (lf 15503777959)) (lf 3178801))) (node (node (node (lf 1122437) (lf 3195245) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 1008892088638734360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 16577495108) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762365821102) (lf 8781442897289941483546) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 927837191354310790) (lf 1026927927625547800) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416622125) (lf 1080959579623637036) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672326) (lf 5682227753418909384712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615723) (lf 130855172161606) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319065) (lf 1144021519413788718) (lf 1319065) (lf 1319065)) (node (lf 2023575) (lf 1144046261109768278) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 8707863076682223829000) (lf 140202833862871) (lf 140202833862871)) (lf 3211529)) (node (node (lf 122606352326799) (lf 139653010710654) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 999897532962947084) (lf 8523358271) (lf 8523358271)) (node (lf 16711983273) (lf 8707863078881247084556) (lf 16711983273) (lf 16711983273)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 102266259734690) (lf 1135039057694261272) (lf 102266259734690) (lf 102266259734690)) (node (lf 1486246157188874250) (lf 15973376110) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 111830139851395718072385586) (lf 8781713113267584204826) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 131954482839580) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 8486340042399976734772) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101255833) (lf 639585919246123016) (lf 15101255833) (lf 15101255833)) (node (lf 2072701) (lf 8781532981377116962864) (lf 2072701) (lf 2072701))) (node (node (lf 102815008792731) (lf 131954483085370) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 806221308240166920) (lf 16711622837) (lf 16711622837)) (node (lf 6778806307) (lf 5903651734897633214476) (lf 6778806307) (lf 6778806307)) (lf 3358995)) (node (node (lf 18144022470681) (lf 1144050657881211000) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862583857) (lf 16577052686) (lf 70922862583857) (lf 70922862583857)) (node (lf 13355992209000642732130) (lf 7305631307199385174030) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3227975))) (node (node (node (lf 7379454317793297612932) (lf 107212853870620) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906250925) (lf 1135030261869674524) (lf 15906250925) (lf 15906250925)) (node (lf 14966972615) (lf 891820490371940420) (lf 14966972615) (lf 14966972615)) (node (lf 8389566565) (lf 8191237162221244547104) (lf 8389566565) (lf 8389566565))) (node (node (lf 954848893111255172) (lf 878304193193394216) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 417811) (lf 9298194943326812946490) (lf 417811) (lf 417811)) (node (lf 1117015867118911640) (lf 720650712538939400) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 115457138711704186634616894) (lf 1062957271447371844) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521223397517) (lf 123158724673547) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325083) (lf 891787497708085256) (lf 12819325083) (lf 12819325083)) (node (lf 16443613413) (lf 8781370831999322030092) (lf 16443613413) (lf 16443613413)) (lf 3178785)) (node (node (lf 123708011454623) (lf 783720902826508332) (lf 123708011454623) (lf 123708011454623)) (node (lf 680003) (lf 84667764465690) (lf 680003) (lf 680003)) (node (lf 1639370194860933164) (lf 8781442890692871716878) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 131955757809750) (lf 3154452519) (lf 3154452519)) (node (lf 56630687899719) (lf 87968916832288) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648386740300103726) (lf 107762474844186) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1215997189164187654) (lf 136352529252472) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 131404458762415) (lf 131956429013022) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852433477) (lf 122052099571763) (lf 7852433477) (lf 7852433477)) (node (lf 974935) (lf 129754184122416) (lf 974935) (lf 974935))) (node (node (lf 1261038684137005078) (lf 1135014320024813612) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515699) (lf 9371981927318366765128) (lf 1515699) (lf 1515699)) (node (lf 191321063718940) (lf 8707745983091911983112) (lf 191321063718940) (lf 191321063718940)) (node (lf 3195139) (lf 129750962896976) (lf 3195139) (lf 3195139))) (node (node (lf 52228882882575) (lf 1117010368419266646) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980025501) (lf 12013633548) (lf 16980025501) (lf 16980025501)) (node (lf 16175128805) (lf 8707745985290935238668) (lf 16175128805) (lf 16175128805)) (lf 3391797))) (node (node (node (lf 1613957) (lf 3162479) (lf 1613957) (lf 1613957)) (node (lf 1333096279248805926) (lf 6862999526919656341528) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1477224663142137864) (lf 16577511494) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507192107185) (lf 8707745992987516633114) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520417992841) (lf 1144021517937393688) (lf 88520417992841) (lf 88520417992841)) (node (lf 1369129474381430828) (lf 1080973873275011116) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967038163) (lf 7305541231908302716936) (lf 14967038163) (lf 14967038163)) (node (lf 8523833435) (lf 15972810832) (lf 8523833435) (lf 8523833435))) (node (node (lf 101715631349897) (lf 954870335466537012) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639465) (lf 136355549806712) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 1062924287440945160) (lf 140202699579551) (lf 140202699579551)) (lf 3178765)) (node (node (lf 105014032031887) (lf 1135032463510175844) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 1112518859728715788) (lf 4228243487) (lf 4228243487)) (node (lf 1117024664420122824) (lf 1071933685718958092) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 128655344124066) (lf 1008900885000323100) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925325) (lf 2023552) (lf 1925325) (lf 1925325)) (node (lf 2007219) (lf 10738073632) (lf 2007219) (lf 2007219))) (node (node (lf 1237139) (lf 878294296917508126) (lf 1237139) (lf 1237139)) (node (lf 132503030800529) (lf 9371846808334429126708) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950549) (lf 5903651732698609958920) (lf 16711950549) (lf 16711950549)) (node (lf 8389566573) (lf 999895880608383024) (lf 8389566573) (lf 8389566573))) (node (node (lf 837756402579759250) (lf 900827140743299136) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416524441) (lf 806229004821676040) (lf 12416524441) (lf 12416524441)) (node (lf 8634112179769926238370) (lf 7305604284502109274124) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473689)) (node (node (lf 1297054836638056472) (lf 837755302262030364) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 70922862469153) (lf 135799216144398) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941739) (lf 720654014295048206) (lf 1941739) (lf 1941739)) (lf 3162443))) (node (node (node (lf 122891) (lf 95667175669771) (lf 122891) (lf 122891)) (node (lf 26941189316623) (lf 1144046257217454108) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972559) (lf 1112511166905303108) (lf 14966972559) (lf 14966972559)) (node (lf 7852564533) (lf 891800692518862880) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087519273092) (lf 963877533915988008) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466515) (lf 1080973874617188416) (lf 1466515) (lf 1466515)) (node (lf 1007707) (lf 720650715760164872) (lf 1007707) (lf 1007707)) (node (lf 140204578693311) (lf 999906878006476868) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10537361549) (lf 131954817695755) (lf 10537361549) (lf 10537361549)) (node (lf 12953542813) (lf 74772159815688) (lf 12953542813) (lf 12953542813)) (node (lf 1099008066820260036) (lf 108861046964236) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359011)) (node (node (lf 123705863938193) (lf 131952939237420) (lf 123705863938193) (lf 123705863938193)) (node (lf 1728707) (lf 10737836064) (lf 1728707) (lf 1728707)) (node (lf 132507057823917) (lf 8707745986390446866446) (lf 132507057823917) (lf 132507057823917)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 131954281414720) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953940565910847266882) (lf 792721503333777440) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9298240007368016167084) (lf 8781541969884674048014) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1206988891270258698) (lf 109960827043851) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 61027123585039) (lf 1008905283181117470) (lf 61027123585039) (lf 61027123585039)) (node (lf 22549241928) (lf 108857020432435) (lf 22549241928) (lf 22549241928)) (node (lf 16712114357) (lf 1062937480238071840) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546515) (lf 1116999921246863400) (lf 10671546515) (lf 10671546515)) (node (lf 1515701) (lf 1117024661869101120) (lf 1515701) (lf 1515701)) (node (lf 8255135771) (lf 122054918258696) (lf 8255135771) (lf 8255135771)) (node (lf 1148553160883421374) (lf 1062958370958999622) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302559) (lf 963886881576763476) (lf 1302559) (lf 1302559)) (node (lf 12550774941) (lf 1062947927477813256) (lf 12550774941) (lf 12550774941)) (node (lf 13208400242012121219110) (lf 9396289548) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457321))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 11342766215) (lf 138553498665084) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489772093634) (lf 135800424497184) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203907735759) (lf 130852219371546) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124972175) (lf 878296495538143256) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040583343) (lf 8412553059507934543912) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 130853897093200) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 122058944790596) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 954870335063883822) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 131956429455444) (lf 1564851) (lf 1564851)) (node (lf 52232909938719) (lf 8707754990291166740488) (lf 52232909938719) (lf 52232909938719)) (lf 3514795)) (node (node (lf 88521357615255) (lf 16107962379) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671697289372) (lf 1112496869495832588) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16175128777) (lf 8707754992490189996044) (lf 16175128777) (lf 16175128777)) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3342703) (lf 2617368583) (lf 2617368583)) (node (lf 12416589993) (lf 9150422813661565763608) (lf 12416589993) (lf 12416589993)) (node (lf 13490512009) (lf 14899142750) (lf 13490512009) (lf 13490512009)) (node (lf 958563) (lf 891797397205205018) (lf 958563) (lf 958563))) (node (node (lf 97317584773261) (lf 900827138327379996) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783081) (lf 1135039059036438572) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976533143) (lf 630578723212591112) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599003) (lf 130857722298476) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437673631771) (lf 1135014320561684532) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 1144052858850623612) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 7231763265011608305676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326221)) (node (node (lf 7010483411371519295630) (lf 1144040762276560998) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 806229005224329230) (lf 12819325103) (lf 12819325103)) (node (lf 1117024664285675688) (lf 7305604285601620901902) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3178821))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450157) (lf 9150422815860589019164) (lf 1450157) (lf 1450157)) (node (lf 1925315) (lf 96762392371248) (lf 1925315) (lf 1925315)) (node (lf 2056371) (lf 7231916398394055458848) (lf 2056371) (lf 2056371))) (node (node (lf 12147957907) (lf 1026927928028200990) (lf 12147957907) (lf 12147957907)) (node (lf 8855301943827497320592) (lf 8486403096093294919738) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101141145) (lf 8191047997842755108872) (lf 15101141145) (lf 15101141145)) (node (lf 2089087) (lf 8781713125362212110384) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 1035935129564659776) (lf 1286173) (lf 1286173)) (node (lf 1414197357364863026) (lf 12013600776) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1603345246266892386) (lf 693631317019148300) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3277083)) (node (node (lf 88521357631633) (lf 131951865495580) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953526449) (lf 10335182874) (lf 12953526449) (lf 12953526449)) (node (lf 2056427) (lf 122055320911886) (lf 2056427) (lf 2056427)) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3211615) (lf 548871) (lf 548871)) (node (lf 8265006124671624741008) (lf 131954818285640) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377247941) (lf 882793495881351200) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298240007367613317292) (lf 78073916162062) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552966797) (lf 15033983120) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 9150422816960100646942) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 999907980940656710) (lf 6107603027) (lf 6107603027)) (node (lf 16443547861) (lf 8781650066171335786528) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642887) (lf 878307491996762156) (lf 14429642887) (lf 14429642887)) (node (lf 466983) (lf 1035951073020133448) (lf 466983) (lf 466983)) (node (lf 14698569883) (lf 7231916385199915925512) (lf 14698569883) (lf 14698569883)) (node (lf 70927023808577) (lf 8781650087062056714310) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18144022421519) (lf 131955624009812) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953493661) (lf 98415418540040) (lf 12953493661) (lf 12953493661)) (node (lf 15504007367) (lf 8191147079233580695564) (lf 15504007367) (lf 15504007367)) (lf 3440943))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 136355549151352) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 13153894451) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762366017742) (lf 792718202181648410) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927828394321764486) (lf 900827138058944536) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8781505959783715618958) (lf 9371846801737359360040) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 122054381592670) (lf 1761367) (lf 1761367)) (node (lf 2039993) (lf 13288210502) (lf 2039993) (lf 2039993))) (node (node (lf 10268893321) (lf 131954482987054) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 131956429471830) (lf 1564823) (lf 1564823)) (node (lf 1576329145188302878) (lf 1062924286098538504) (lf 1576329145188302878) (lf 1576329145188302878)) (lf 3424519)) (node (node (lf 88521357582479) (lf 138553498501131) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 98415686582284) (lf 4362592315) (lf 4362592315)) (node (lf 16175112393) (lf 1062926485121794060) (lf 16175112393) (lf 16175112393)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3424627) (lf 10134560903) (lf 10134560903)) (node (lf 12550791341) (lf 9371846792941266337816) (lf 12550791341) (lf 12550791341)) (node (lf 13490495625) (lf 15838666860) (lf 13490495625) (lf 13490495625)) (node (lf 1007667) (lf 84670985928730) (lf 1007667) (lf 1007667))) (node (node (lf 792721505079378060) (lf 1026927927893983260) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132504104607919) (lf 9371846805035894243374) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150809) (lf 6493893499862860808200) (lf 14430150809) (lf 14430150809)) (node (lf 17114816699) (lf 882802289357127728) (lf 17114816699) (lf 17114816699))) (node (node (lf 85232590957989897477251082) (lf 954870335869190202) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 135798813253640) (lf 12953526453) (lf 12953526453)) (node (lf 15101313184) (lf 8707502790911056789516) (lf 15101313184) (lf 15101313184)) (lf 3260687)) (node (node (lf 8191210140627843072142) (lf 139654083887115) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 9529876494) (lf 17114325167) (lf 17114325167)) (node (lf 8255283307) (lf 87970459942926) (lf 8255283307) (lf 8255283307)) (lf 3342661))) (node (node (node (lf 6198790635083801870468) (lf 3473791) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1941677) (lf 1026943870812586012) (lf 1941677) (lf 1941677)) (node (lf 13758931085) (lf 1062946276330856496) (lf 13758931085) (lf 13758931085)) (node (lf 8121131109) (lf 8781442900588476366880) (lf 8121131109) (lf 8121131109))) (node (node (lf 14295670937) (lf 1144021518340046878) (lf 14295670937) (lf 14295670937)) (node (lf 434227) (lf 9150611983537613340730) (lf 434227) (lf 434227)) (node (lf 1117015867253227672) (lf 6493974564656153624584) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023595583) (lf 8781541999571487998020) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 2214830093) (lf 1144021520621748288) (lf 2214830093) (lf 2214830093)) (node (lf 1532059) (lf 882780298319126536) (lf 1532059) (lf 1532059)) (node (lf 15906676963) (lf 720652911562194956) (lf 15906676963) (lf 15906676963)) (lf 3359007)) (node (node (lf 123705863954585) (lf 131951999713310) (lf 123705863954585) (lf 123705863954585)) (node (lf 869299194036617376) (lf 882803943590625306) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 68726792478765) (lf 7231916388498450808846) (lf 68726792478765) (lf 68726792478765)) (lf 3260753)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 1026937272937513044) (lf 1859747) (lf 1859747)) (node (lf 8412670170696942895236) (lf 1112497970349654048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291503) (lf 7231844337501482516506) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828892453707908) (lf 16107307075) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318524477583) (lf 1080973872335487006) (lf 97318524477583) (lf 97318524477583)) (node (lf 8043744303020015894674) (lf 1112519963132674118) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 108863462883376) (lf 991351) (lf 991351))) (node (node (lf 31338296188937) (lf 1026927928967725100) (lf 31338296188937) (lf 31338296188937)) (node (lf 417815) (lf 1144037464077221960) (lf 417815) (lf 417815)) (node (lf 6107602973) (lf 7305793433487435923464) (lf 6107602973) (lf 6107602973)) (node (lf 1729453183866961984) (lf 1071978764487606352) (lf 1729453183866961984) (lf 1729453183866961984))) (node (node (lf 17044242358287) (lf 123159665205334) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980123805) (lf 1112473779751305228) (lf 16980123805) (lf 16980123805)) (node (lf 131407143526599) (lf 7305793435686459179020) (lf 131407143526599) (lf 131407143526599)) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3260781) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 1080949682676662296) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 13288128563) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762097385646) (lf 7305793443383040573466) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 79724190736521) (lf 131954482806808) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622121) (lf 1080966176693501996) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672278) (lf 5903588682303826657288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 13288603718) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393353) (lf 878304193998700596) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 131956697989220) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 8781650052977196253192) (lf 123710025162911) (lf 123710025162911)) (lf 3227913)) (node (node (lf 122608365609119) (lf 1035953271707844708) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 999876091076919308) (lf 4228341807) (lf 4228341807)) (node (lf 16712081609) (lf 8781650055176219508748) (lf 16712081609) (lf 16712081609)) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 128654538801314) (lf 1144046256949018648) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695949) (lf 15972884590) (lf 1695949) (lf 1695949)) (node (lf 2023669) (lf 96767761055776) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 1116999920441557020) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 9150422829054728552500) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430052505) (lf 8707502788712033533960) (lf 14430052505) (lf 14430052505)) (node (lf 70926889607277) (lf 891809488611885104) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 120409073885339) (lf 1116999922454822970) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526441) (lf 1112466082901360648) (lf 12953526441) (lf 12953526441)) (node (lf 7181492323) (lf 84671790792716) (lf 7181492323) (lf 7181492323)) (lf 3375385)) (node (node (lf 35736342749213) (lf 1144052856904466556) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862583841) (lf 1112496869630050318) (lf 70922862583841) (lf 70922862583841)) (node (lf 16040960235) (lf 8191075022739054264334) (lf 16040960235) (lf 16040960235)) (lf 3342663))) (node (node (node (lf 7379454317793767399558) (lf 107212988088350) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304007577741) (lf 1144037461124431900) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1112497972765573188) (lf 16040714439) (lf 16040714439)) (node (lf 8389566549) (lf 8707745996286051516448) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087519273106) (lf 878307491728326696) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1482931) (lf 1135039059975962682) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 8191075019440519381000) (lf 1794139) (lf 1794139)) (node (lf 115457101795695841518534718) (lf 1071964470836330564) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805813403) (lf 123158725681224) (lf 10805813403) (lf 10805813403)) (node (lf 16845856923) (lf 891811141637423112) (lf 16845856923) (lf 16845856923)) (node (lf 15906676933) (lf 720652914783420428) (lf 15906676933) (lf 15906676933)) (lf 3211553)) (node (node (lf 88521223381137) (lf 864785696119324716) (lf 88521223381137) (lf 88521223381137)) (node (lf 811075) (lf 135800021450778) (lf 811075) (lf 811075)) (node (lf 1639378441399517228) (lf 7305793436785970806798) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 125359359131748) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504451858498) (lf 135800424103968) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1648386740300070958) (lf 108861986488346) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1215997190170861578) (lf 138551552508028) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 131403519221903) (lf 1117015863494377502) (lf 131403519221903) (lf 131403519221903)) (node (lf 1531287650685304900) (lf 122057803939920) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2040055) (lf 130853695766576) (lf 2040055) (lf 2040055))) (node (node (lf 1261038683667218440) (lf 1144021519279570988) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564857) (lf 1135039060915486792) (lf 1564857) (lf 1564857)) (node (lf 191323345469468) (lf 8781532959386884407304) (lf 191323345469468) (lf 191323345469468)) (node (lf 3227907) (lf 130850474541136) (lf 3227907) (lf 3227907))) (node (node (lf 52231030431759) (lf 1135024766928781398) (lf 52231030431759) (lf 52231030431759)) (node (lf 16979959965) (lf 9396215820) (lf 16979959965) (lf 16979959965)) (node (lf 16711999717) (lf 8781532961585907662860) (lf 16711999717) (lf 16711999717)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 1333096278779019272) (lf 7379508360984463310872) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13490512069) (lf 655411) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 8781532969282489057306) (lf 16175194289) (lf 16175194289))) (node (node (lf 97316511015049) (lf 878288799225069596) (lf 97316511015049) (lf 97316511015049)) (node (lf 1369129474381430824) (lf 9371846803936382615596) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430134471) (lf 630578719991365640) (lf 14430134471) (lf 14430134471)) (node (lf 8523833403) (lf 1048656) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805780617) (lf 123158390014004) (lf 10805780617) (lf 10805780617)) (node (lf 3825639449) (lf 138554573062268) (lf 3825639449) (lf 3825639449)) (node (lf 140202699514015) (lf 5682236762817187397644) (lf 140202699514015) (lf 140202699514015)) (lf 3195149)) (node (node (lf 122606218076303) (lf 1144039662764933220) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 1071955127001006092) (lf 12953575611) (lf 12953575611)) (node (lf 1117024664420122792) (lf 5903651735997144842254) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 1080958479038251036) (lf 1417261) (lf 1417261)) (node (lf 1695939) (lf 1112496871911751728) (lf 1695939) (lf 1695939)) (node (lf 2056439) (lf 122056528871456) (lf 2056439) (lf 2056439))) (node (node (lf 1269907) (lf 878296495940796446) (lf 1269907) (lf 1269907)) (node (lf 132504104607889) (lf 131956429193268) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101239449) (lf 84671522357256) (lf 15101239449) (lf 15101239449)) (node (lf 14020102025499227619436) (lf 1062946276331094064) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 981871590655615122) (lf 954870336271843392) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622825) (lf 720650710592782344) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 693631313797922828) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 1297071879269629980) (lf 900805697045331996) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 11806208975238511067168) (lf 1062927584633184270) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040943843) (lf 96766553096206) (lf 16040943843) (lf 16040943843)) (lf 3195211))) (node (node (node (lf 221195) (lf 107214061830190) (lf 221195) (lf 221195)) (node (lf 34637904994319) (lf 6862945487022662680606) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714383) (lf 1062957276212330564) (lf 16040714383) (lf 16040714383)) (node (lf 7852433461) (lf 8707755003485306273824) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080579607) (lf 123158389915688) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 131956429291584) (lf 1482805) (lf 1482805)) (node (lf 745499) (lf 96766150443016) (lf 745499) (lf 745499)) (node (lf 140203773386943) (lf 8781713136357328388164) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805813389) (lf 131954818703432) (lf 10805813389) (lf 10805813389)) (node (lf 16980123835) (lf 98415418146824) (lf 16980123835) (lf 16980123835)) (node (lf 1892455) (lf 9395896332) (lf 1892455) (lf 1892455)) (lf 3391779)) (node (node (lf 123708011454621) (lf 1135001673762045996) (lf 123708011454621) (lf 123708011454621)) (node (lf 1859779) (lf 12013797408) (lf 1859779) (lf 1859779)) (node (lf 139104396091565) (lf 8781532962685419290638) (lf 139104396091565) (lf 139104396091565)) (lf 3473751))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (node (lf 7084274890716363292816) (lf 963880281084444744) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11953868501719538221060) (lf 1112485875721568288) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8855504637150434525356) (lf 891790800135438350) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887652997285959254020) (lf 109964250185800) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11142112670088899641358) (lf 7379535385880762466334) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 2752593) (lf 108863664291910) (lf 2752593) (lf 2752593)) (node (lf 16980549861) (lf 1071944679627030560) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1135014319756378152) (lf 14429642899) (lf 14429642899)) (node (lf 16443187381) (lf 1135039060378615872) (lf 16443187381) (lf 16443187381)) (node (lf 14967070931) (lf 129751499767816) (lf 14967070931) (lf 14967070931)) (node (lf 9408965512754617893054) (lf 1071965570347958342) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18144022454287) (lf 123159530987604) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980074669) (lf 1112518859460280328) (lf 16980074669) (lf 16980074669)) (node (lf 13208400238163494748198) (lf 7231916387398939181068) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3522857))) (node (node (node (lf 873787397950718084) (lf 3457383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503532199) (lf 139653010292862) (lf 15503532199) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 11811577904) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203907735727) (lf 10335813658) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911367) (lf 878297595049787416) (lf 96217938911367) (lf 96217938911367)) (node (lf 16040452239) (lf 8486340035802906968104) (lf 16040452239) (lf 16040452239)) (node (lf 1745093) (lf 135805658841168) (lf 1745093) (lf 1745093)) (node (lf 1693419988264583224) (lf 129755526299716) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1253527) (lf 123158389964846) (lf 1253527) (lf 1253527)) (node (lf 1466535) (lf 1117015867118256212) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 8781541966586139164680) (lf 69825364418591) (lf 69825364418591)) (lf 3547567)) (node (node (lf 88521357615247) (lf 16107962435) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135009372759752860) (lf 891811141905858572) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 16175128745) (lf 8781541968785162420236) (lf 16175128745) (lf 16175128745)) (lf 3408183))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 11879653513) (lf 1008911879848329240) (lf 11879653513) (lf 11879653513)) (node (lf 13490512009) (lf 16577708126) (lf 13490512009) (lf 13490512009)) (node (lf 958547) (lf 999883785980477466) (lf 958547) (lf 958547))) (node (node (lf 97317584773257) (lf 954870333855924252) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524493969) (lf 1144046258291195948) (lf 97318524493969) (lf 97318524493969)) (node (lf 9076798001593970114710) (lf 5682236760618164142088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 15838740588) (lf 16980598971) (lf 16980598971))) (node (node (lf 50029859676187) (lf 1144021519816441908) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825541145) (lf 1135043461646352504) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918370892693662) (lf 7305550241306580729868) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162383)) (node (node (lf 8191075032088930599054) (lf 136355549569144) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 1112473779885522958) (lf 12819325087) (lf 12819325087)) (node (lf 1925227) (lf 693632413309550606) (lf 1925227) (lf 1925227)) (lf 3195205))) (node (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686285) (lf 1008911880116764700) (lf 11879686285) (lf 11879686285)) (node (lf 1925339) (lf 135801497845808) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 792721500716531744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147990681) (lf 131954482855966) (lf 12147990681) (lf 12147990681)) (node (lf 8855301943827497287824) (lf 9371846811632964010042) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711950489) (lf 8707556831907562078216) (lf 16711950489) (lf 16711950489)) (node (lf 70927023825007) (lf 891820483728162884) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 18143888236557) (lf 131954483134528) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909018) (lf 9127780360) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1603340847750594628) (lf 87970325725196) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3326235)) (node (node (lf 123705863954589) (lf 1134992877669023772) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953526433) (lf 12013748250) (lf 12953526433) (lf 12953526433)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 8265006124671490523280) (lf 1135017066924834888) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8412670172896167502018) (lf 1112496870838009888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 8707863079980758712334) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 125357412974692) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819243183) (lf 7379562407478526738462) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 1062958375723958342) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 8781713116566119088160) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 900827139401121836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466967) (lf 131956429357128) (lf 466967) (lf 466967)) (node (lf 16846119067) (lf 7305703361494888349704) (lf 16846119067) (lf 16846119067)) (node (lf 70926889590849) (lf 999907977518104646) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 52229017165847) (lf 1117009268907638868) (lf 52229017165847) (lf 52229017165847)) (node (lf 16980123829) (lf 806222408020246540) (lf 16980123829) (lf 16980123829)) (node (lf 16040911047) (lf 8707655913298387664908) (lf 16040911047) (lf 16040911047)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3441003) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 138554572406908) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 13154803780) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017710) (lf 8191147086930162090010) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 927837190414786694) (lf 954870333587488792) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450033) (lf 1144046258022760488) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 1112519965682810988) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056315) (lf 122059079008326) (lf 2056315) (lf 2056315))) (node (node (lf 10805780617) (lf 1116999921649516590) (lf 10805780617) (lf 10805780617)) (node (lf 2023615) (lf 9150621006130030886998) (lf 2023615) (lf 2023615)) (node (lf 1576329145188270110) (lf 1071931485487497224) (lf 1576329145188270110) (lf 1576329145188270110)) (lf 3490055)) (node (node (lf 122606352326807) (lf 138553498501187) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 76973800554508) (lf 4362592303) (lf 4362592303)) (node (lf 16175112361) (lf 1071933684510752780) (lf 16175112361) (lf 16175112361)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3473779) (lf 11208302727) (lf 11208302727)) (node (lf 12550774947) (lf 131956428963864) (lf 12550774947) (lf 12550774947)) (node (lf 1646729) (lf 16577822828) (lf 1646729) (lf 1646729)) (node (lf 811091) (lf 8707863086577828479002) (lf 811091) (lf 811091))) (node (node (lf 792721505079378056) (lf 131951864545291) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132503030849681) (lf 131956429144110) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101255881) (lf 7231763262812585050120) (lf 15101255881) (lf 15101255881)) (node (lf 16846250171) (lf 8191237171017337569328) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957988797898440714) (lf 123158390063162) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 2023475) (lf 12416622761) (lf 12416622761)) (node (lf 6913040483) (lf 8781289767206029213708) (lf 6913040483) (lf 6913040483)) (lf 3293455)) (node (node (lf 8191210140077751713934) (lf 139654084452478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 12013649934) (lf 17114325151) (lf 17114325151)) (node (lf 7449960547) (lf 6493974567954688507918) (lf 7449960547) (lf 7449960547)) (lf 3162439))) (node (node (node (lf 7379382255801213173892) (lf 3309953) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218125) (lf 131956428996636) (lf 15906218125) (lf 15906218125)) (node (lf 15906480269) (lf 1062946277069520944) (lf 15906480269) (lf 15906480269)) (node (lf 8121131093) (lf 7305793446681575456800) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295670941) (lf 878296496611885096) (lf 14295670941) (lf 14295670941)) (node (lf 483379) (lf 9298185936127558189114) (lf 483379) (lf 483379)) (node (lf 1117010369560772760) (lf 7231844327605877866504) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 69827243663455) (lf 891820486949388356) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1279039888305635340) (lf 954873085252239432) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 2056379) (lf 882803942382665736) (lf 2056379) (lf 2056379)) (node (lf 15369789637) (lf 8191075021639542636556) (lf 15369789637) (lf 15369789637)) (lf 3440927)) (node (node (lf 106113677910161) (lf 123156577779752) (lf 106113677910161) (lf 106113677910161)) (node (lf 565315) (lf 891797393312735258) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 7305703364793423233038) (lf 68726792429613) (lf 68726792429613)) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1135023663994601556) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 87966299349024) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1648386740300103782) (lf 8707583863400931000346) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1171471) (lf 16107724944) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 9371846796239801221150) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 108863664685126) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 11811815472) (lf 1040503) (lf 1040503))) (node (node (lf 10330428900450345598984) (lf 131954482970668) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 319511) (lf 1080989268317077576) (lf 319511) (lf 319511)) (node (lf 8389304349) (lf 882780299124572168) (lf 8389304349) (lf 8389304349)) (node (lf 1729453183732744256) (lf 122054381387856) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 34636696870927) (lf 1026938375871692886) (lf 34636696870927) (lf 34636696870927)) (node (lf 12148121757) (lf 806232303625043980) (lf 12148121757) (lf 12148121757)) (node (lf 131407143297191) (lf 882782498147827724) (lf 131407143297191) (lf 131407143297191)) (lf 3309873))) (node (node (node (lf 1155205) (lf 3309933) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 1008893188150378520) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 13289021510) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372022478413690945710) (lf 882790194729222170) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520417992845) (lf 1116999920173121560) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737416605737) (lf 1008911881190506540) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419007622332438) (lf 76974940848136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615675) (lf 14898937936) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253513) (lf 878307492533633076) (lf 1253513) (lf 1253513)) (node (lf 1515577) (lf 1135032465456332900) (lf 1515577) (lf 1515577)) (node (lf 140202833862815) (lf 999873892657643528) (lf 140202833862815) (lf 140202833862815)) (lf 3260681)) (node (node (lf 87421577519247) (lf 131956697751652) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 1112511163147206668) (lf 4228341791) (lf 4228341791)) (node (lf 16712081577) (lf 999876091680899084) (lf 16712081577) (lf 16712081577)) (lf 3473723))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 128655344124076) (lf 1008893188418813980) (lf 128655344124076) (lf 128655344124076)) (node (lf 1679555) (lf 1466496) (lf 1679555) (lf 1679555)) (node (lf 2056437) (lf 107762877497376) (lf 2056437) (lf 2056437))) (node (node (lf 5570256915) (lf 1135014318951071772) (lf 5570256915) (lf 5570256915)) (node (lf 106114751733905) (lf 9297996781644673400884) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711868569) (lf 8781289765007005958152) (lf 16711868569) (lf 16711868569)) (node (lf 8389615725) (lf 8707755012281399296048) (lf 8389615725) (lf 8389615725))) (node (node (lf 102815008776339) (lf 1135014320964337722) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526425) (lf 806222407751811080) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 6493947545257412608012) (lf 15504023779) (lf 15504023779)) (lf 3408153)) (node (node (lf 35736342749209) (lf 131951597060120) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862534705) (lf 1112497969141694478) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906726115) (lf 8707583856803861233678) (lf 15906726115) (lf 15906726115)) (lf 3457353))) (node (node (node (lf 7379454317793767399556) (lf 107213659177000) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906218125) (lf 1080990364875931676) (lf 15906218125) (lf 15906218125)) (node (lf 13893165199) (lf 107764152664132) (lf 13893165199) (lf 13893165199)) (node (lf 8389566517) (lf 8781532972581023940640) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087250788484) (lf 900827139132686376) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1532083) (lf 9298276008120105762874) (lf 1532083) (lf 1532083)) (node (lf 778331) (lf 8707583853505326350344) (lf 778331) (lf 778331)) (node (lf 140204578824415) (lf 107760730112068) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10537361549) (lf 1026930679290298440) (lf 10537361549) (lf 10537361549)) (node (lf 12953542837) (lf 891787500996575240) (lf 12953542837) (lf 12953542837)) (node (lf 16443547845) (lf 96766418878476) (lf 16443547845) (lf 16443547845)) (lf 3277089)) (node (node (lf 123705863938201) (lf 900814493138354220) (lf 123705863938201) (lf 123705863938201)) (node (lf 1614019) (lf 1112511164086730778) (lf 1614019) (lf 1614019)) (node (lf 1639378441399468076) (lf 882783597659455502) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 6912598055) (lf 126458870759526) (lf 6912598055) (lf 6912598055)) (node (lf 12027664485213765386246) (lf 1062947929088426016) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 140203907735787) (lf 10335420442) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961448981879698046982) (lf 139651064135806) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11745419407) (lf 1135030262003892254) (lf 11745419407) (lf 11745419407)) (node (lf 14295916741) (lf 135804584968272) (lf 14295916741) (lf 14295916741)) (node (lf 2089207) (lf 11812208688) (lf 2089207) (lf 2089207))) (node (node (lf 10330428900450345598984) (lf 878300895061114926) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515687) (lf 1144046260170244168) (lf 1515687) (lf 1515687)) (node (lf 1567320846086340636) (lf 882780302345797640) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 3252619) (lf 8781713150650979549278) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550798358) (lf 1144031966183538774) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 864793395117523100) (lf 16577036300) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15504023753) (lf 882782501369053196) (lf 15504023753) (lf 15504023753)) (lf 3473717))) (node (node (node (lf 1006706695) (lf 3260783) (lf 1006706695) (lf 1006706695)) (node (lf 10920724719606218145800) (lf 1008905282778464280) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512069) (lf 1466448) (lf 13490512069) (lf 13490512069)) (node (lf 16175177905) (lf 891797393983979546) (lf 16175177905) (lf 16175177905))) (node (node (lf 97317584773263) (lf 878294296783290396) (lf 97317584773263) (lf 97317584773263)) (node (lf 1369129474381414440) (lf 1008922876306948140) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14967038151) (lf 8190984947447971807240) (lf 14967038151) (lf 14967038151)) (node (lf 8255266875) (lf 129757271130206) (lf 8255266875) (lf 8255266875))) (node (node (lf 12416458905) (lf 1026927929504596020) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 139654084690046) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194702) (lf 5903597691702104670220) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244301)) (node (node (lf 122608365592731) (lf 131956831969382) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 1112519959240359948) (lf 12953575599) (lf 12953575599)) (node (lf 1080990369708572840) (lf 84671925010446) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 6862999529118679597084) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794255) (lf 891809487940640816) (lf 1794255) (lf 1794255)) (node (lf 2023651) (lf 129753110380576) (lf 2023651) (lf 2023651))) (node (node (lf 1728659) (lf 878307491057238046) (lf 1728659) (lf 1728659)) (node (lf 7084346957107568115856) (lf 1135030263480287284) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711852233) (lf 7231817306008113594376) (lf 16711852233) (lf 16711852233)) (node (lf 16980599021) (lf 1071953475720052784) (lf 16980599021) (lf 16980599021))) (node (node (lf 981886983952629915) (lf 963877535526600768) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9150449853405299277976) (lf 806232303356608520) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162520133) (lf 8191048000041778364428) (lf 59930162520133) (lf 59930162520133)) (lf 3522841)) (node (node (lf 1297071879269629976) (lf 954848892573876252) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12953575601) (lf 1062927585371848718) (lf 12953575601) (lf 12953575601)) (node (lf 16846282987) (lf 107761669537806) (lf 16846282987) (lf 16846282987)) (lf 3244363))) (node (node (node (lf 1155085) (lf 107214464483380) (lf 1155085) (lf 1155085)) (node (lf 61027123601455) (lf 1080958479172468766) (lf 61027123601455) (lf 61027123601455)) (node (lf 1071978770998018190) (lf 1071964475467087940) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582645) (lf 8781541979780278698016) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 1026927928699289640) (lf 5838675991) (lf 5838675991)) (node (lf 169328549208114) (lf 1117015865776078912) (lf 169328549208114) (lf 169328549208114)) (node (lf 6376087635) (lf 107761266884616) (lf 6376087635) (lf 6376087635)) (node (lf 1148555360443678942) (lf 1062957272789778500) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1319069) (lf 1117002671837872200) (lf 1319069) (lf 1319069)) (node (lf 12550840493) (lf 135798813491208) (lf 12550840493) (lf 12550840493)) (node (lf 61029808365639) (lf 122055186694156) (lf 61029808365639) (lf 61029808365639)) (lf 3457315)) (node (node (lf 106113677861009) (lf 131953073455150) (lf 106113677861009) (lf 106113677861009)) (node (lf 1613893) (lf 10738393120) (lf 1613893) (lf 1613893)) (node (lf 132507057627309) (lf 882783600880680974) (lf 132507057627309) (lf 132507057627309)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p37738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc1dd821b215942be02690aea1670f8c14d82e6a163031c85150a980f242a2857c04f066942b68158063068e3d227c1cf83047542ae0188090a14f10c401790a7090942a601590a88e731ef439c50a9a14a429e3f4873d0101429621a8484a14704f403bc24700eb01d40098076a14317841498254a13f01048154f4b8632194c7a587a6a13b015415480aea1370d340785099869a425e1ab80f0a12b06dc19a5093889e01ba848c24906691ebe18c87c30f5d1d8e4318762a0c7178c8314fb5866a015414f80b2900b3ed4402508f8b8a170c2ab8598a11b142c0de908c900f1ccc39ec8630e791f2e40388410f9542360ae801b0159422e36587028ec300ac3b0508985460cd2486c04b006601b2485c2a71e5d23be477890d056a242a843c2a70bc20952842c5e50ccd420e0be906a904b216441250818bc2095a425c84b0ca541fe01b817701ba03e283ec01b02c541b615385e120d91dc640a8770a0f7146c83cd0550fd140fe0de903e906720cc43187e8a0ef1d043bb81e08ff721643fd50758bca178c3335073809602d40575071854e414a837c04b006202d403847798f7a1de22eec5df0bba199a836c25b003a02ca835c13304113eb61fb80350896104a3f9cfad0fe541a628485df08d1419e08880f2a0cb142c0af5063842a096a830c6fd0a89417e1fe8666a0bb05cc048845902b9416e00a8160a0b3125c28f47458f7a1d1282bc01d015d1dde4208776a0ab218c40250538bc218ca828c5e104b60094234504f8bc211a2826c0b1209702cc824c04b01a1411e02580b50159411608087f6a087012c05d80aca083178412d503f81ba142c0ae503d8056020a81dc6a30d3e152281cc45908aa40de351869f0a7d40d622d829f04260952819c1c3079a02ca3b0c0810e761cf443088630ec21ccc0a5800b00c940c605f902f853a02ba808c1b3202140b622486ad09e610342dd502b80560192814c0f3071a03da3b2c8410ec9409e01a8072a04b01442208428a047405404150218266407e25380f2a03b04cc80dc4a701ba00ec079501988ae405e17d82f9004d405679c85f4a027163c21f8428a0230a9c059500f854e02ba3cbc8110f2d3f9e0178fe6a01b11bc04a500ba012090c19a5009849204d40395007835a06c419a4f23843a3c8a41bc811106d151e23680948a87151c22f8542a00b118423385408c3f189430f84689f4b1a7c1e48fa48e071a7c3815003806a112c20a47478e8e218439847e58fca114a800c7c70fd13ffe0178ffd81063fee2418ff98e8a1ef43f84ff7807e020c39f80650e6b214c39a4ff590c620ca7f9c5b709e10d9e177814506cd3fc6177836690d321ac4344fef8a0606640a54fed865a0fb27f5cfe501051f1e43187c69fd33cf439d4fe78102101c7f2c7450f7a1f327f1c80b10c21f9a7f0c6991e453f7e09b806e8f3b21643ce47b190d61ec266dc16b19b53f767d48f268f3715242a647238e461e6c7934fdb8ada199a7ecc101091612da0e5c1cb1e4d3f5e1ce86069fab1a7c2998703065a131a7e9cfaf1e4d3f4609e806e8f470bbc1db81450d2a0d2c07e87a29f9f12fc2a04fcd827a082a7e5c3c107d90c0634a833f06013f0e09980f09ee70f3431847f78d2a19bc79a86a71f861fda7a4c23b06323d243c047a3833e0c647b9876e8e4f1c9c3d14fc98d3e1b0437f4fc790ca1fca7e2cfc102391e9618c86a70f4a3f0e43588549f7f0d2434a8fbe8f0b211c3c24fc18e4a21727dfc23f0d4e3ef63c2884710b53eee1a48fb98d2a0bb433883018d4e0c040e5cfa710ad071e0e3832d03953ede0ed873d1f6b218c3ba4fb387860fb23acc8590eb13ec63fe8827908e209a7d7cfa902353eb6432875690931d5408d472b8e5621243294fab9f021d527d4c7571f4f21943cd4fa58d9a1c0a7d1c72b0f4a0c62410c86b10413e8608d8f9f86323d243aa4f9d8cca0cd27cdc347047e047c3c288470eb53e662c883348f7f1efc1ee4f9782d6338a7cac13d00e51d762188b748e4b1c943ae4f939a0610c467f4f9185ee1a7c36686669f1f04dc0394f8d876a3e2e35b83649f13113c0394f879f0608f27c2c41b1a293e0e410886b0f013e0643587f69eff1b043804cb9997a32e42188cba968f0c647a487be960b2c145a3870b16913df60d58f7b81ba05727bcc03901213dde0be8f75806e0242796c4bf084d1f2642987c889731a6c25c478d80723cb2145c28b06321e347b9c8590f5110a61fc84289ee300e423680928f1f211c3c7479585721cf443187949edf02b4057807100de042c1e5835b1e613db614986308e3f020c39f871f0f9210227b5c7411ed321044034f67842a199a7b2c26f0c0d3d8e09780f09ec3141c3334f5f86d606a40ad4f5d808e3d6e1408f569eb3142c234408380f2020a7abc07b01353d5614880ae9ea7007400b8f51848e01c27a7c35707d93d3625a86530ff23d2e432884a8f9f21843e74f4990d61e927a3c025003a163c2144f45808e026a7a1c3cf0d823cca7a0c73b1e7f21843a3412982520cd279ec8610ec13cee3b188630e913ce641b88110e853cde1d6836585de0d9279ac48b09693cce34f85370e053cc6350822706693cbe23e80b29e5b11b4209462b8d3e18ac795c22f0b313ca619c8f2785da0c02792c24504820cd2597c6990d362cba791c54f0b09) (ReplayFast.packedGroup 6 0x467e10a855aa33b46347a24077818e01da8cdc28d04a946660cc809ca32f03c434880f2a32b3e8c3aa811ea32706cc23d9042a32302ec23e909d200e410a8c7c0bb0096403e23e900ea06311f48184fe59fca10228c6c7490e7a020a8c5c5d90bae199a8c4c42104f215f431851878da614628c2c5d90bae45128c1c2a704b546063d4880ca2ff0fdc2358468a2fb143c1ba8160a2f709e4830501f8076407a8a6c46b2299433e2ea84750c72433a07dc0df092903d607d801501e945e613c91778bb609a412a5175834e02ca8b9c50d0ccd41b605f906d053a42740d881ad200e3c941f582e6a2e3153c10e85850cf245be411880b0ac945b60d390f2a2d345a4040516b8aca046c3af881ea04300ec81051698e7e1cd40315167833202628b2c46f006203048b1c26f0125458623e9046a2bf11d4791515d84d2091c31f82e2a2b7176c134912ca25300d489451598e921cf404251579fb6182a8aac0af03ca02ca383c3c90d9a1c1a7edc5731fb5454e2b288190fb5454622a84610c0d453e13c82b8a29b15d4253840ea29702b40298334a293175431c8606829f034c0a7514788f615128a2c49f094a199a8a1c4fd029d04ee27b851a825304ec09451418f9a44fe3a28080a27b10bc7e8513b8e76020289cc4c3021d44de3e78420a26b11ac2bc860b0d12105a899c035094e442a898c7d1225f1cf4040512d88d618fc2ba8606a25700dc07c5129888201440374109820a042401351279e7e02623b2c7650e9a0262892c2350571448e36c85f6a2430314133911b002e023a88fc01b00dd44760608f76a237099c85051199f4a18da88bc58f0849445621f878ca227104c2089111893e1a342b786669eb311e47ac510f9eae1d3c3cb82b8a21b129c208510b88961042884c051004d441e36c85f4a20b12fc212510388aa0242880c433080d43f606290fca1ff099c0474f7988da3de287ec2671ee143ee01f8f5aa1f305ac04250f7852618ca87ac811104543ce0b88f7aa1e318dc2a1857d095a108a431c4f710c543be27b87e4a1db11dc02b8279016543ae27e814ca1d3125c07950e782e23fba872c01704a9438e0cd87aea1c3162c7c850df8892103a86ec8430c31435679e84fd21aa052a86dc4f70f51436627b877ea1af3cf427e814f21ab003c3bf50d380560202868c475219f163c31850ad807e0262846c25f2079048e0918131066941c623a8426a0db02fc14e847d0161418601f8f56a027118412a500b88ee015c807500988ee015c0594fef81ba03ca7f3c5910465211641e88450e7a1d447ecc08300023d5a41dc19910763dbe00580989e6b1724140861a9e5b110c2144f238b1e10a2437c0570f8521ae23b80570159219601f873b1e7e3d5a431c3f10efd218623e906c90b300ac85648538066402a428c04b1edd213e03c8fe68e3f00bc38f47a383a61e8a180c671060121360199008909711e483048478d363f6241dc07d1fdd20be34c8f22905b11cc79645878d32161a2c4c6990b11160e34c85828b0b1a642c2440787de101a205c3ef081510161f7840488130fbc204436385de0d8a259c69b096512d634d84b4903b1a6c79a46a98d2a1aa2353c6950d4d12de34d84b68de71a5c37946f58d2e1bd2211c3f10845054603e8150829f01f40a7414d80fa053220ec3f1083910861f88420829701f40a5409d80f60272181c2ed06050bfe17682fe813f01ec04f409980f6026220fc3f1083d020603c8080810b01e4042408780f2021a40dc47d20e1205623d908c8f8711d480947bb8f861eea3c8c7c30f211e1e3e187868ebf1f0c3af47dd90b21f723bdc8590ef51cb642c872c8feb216440d47bd90b21fd2390c7bd0e411d9e3de87668ea31ef43a847a990c61ea2008c86300211c6e40a871a8fff20543ff476b902a1daa108c84704212066423881c8faf211c3eb481190ca212a394c8650e51202e43288188f6721943d9476990ca1da22e9c86b0ba51cbe435872e81b321ac06c404990d601223b6c86b0ed91f8e408886e8e3b214c38e47d390a61f4a3bfc8610efd1c6643087188fc3218441d47df90c2202a329c8510ca51f7642686528fb7213c32945d3905a174a3d6c82f0ba5114e3f084528f571f7c22947a98fba114a3d3c7e308a51dfe3ed845286331eb418c477d8f560c623bdc7a906311d4e3d3831884231dfc108472f8ef60842394c77d042103663a980d880931ca4024472d8e5a012238dc72f0091004638d80108e431c84008471d8e3a004238cc71900213d1603d8f44a19b00d4209500387ee400a7bfc69f1efd10b61fc842c884b0fe421246ff8d3e1bfa383c69f0e0d1c0634f8700892b0fec24a441187ee1042382c69f0e093cae3508f2a8b331a842cc4f298cf63ca2215c3f90855109e1fc84268ab70ff42ad440f87ee103a20bc3f7082d10561fb841488270fdc2094f4788ea3d1a263c6a3098d427623e909c965f1a54597478d87ee1e32865c0bf2193015c23b8f549083186c296883f907e203e420880e849f00841278160a18f111403750c588ea11a2861c1a9034a0cd2851c0c7088a428a7e7c4731f9d430614a83349087204442150bf8ade15dc33350bd8dd2186a85dc47d053a18c2817c47d205d42e613c8618a16f031c85ac44f2145026e023807b07e21ccc3a487d100c6019404c809b083e)) (q (ReplayFast.packedGroup 6 0x6147974f8981ee006c7c449df833242b24eec9dd13be10044f1533d8d121b8a99dc53726730f3c38253378d2a0d2c07e877aa4ff00fc93f8064a66b04f406547918f2220aa999c437005a018a998c02f010544ae17a82fb22554cbe15082a506694cb62b7858b233d4cae3f38484a6531f9c243483b9e7a3cfc41d53278fd21212917c6b7076e48bc42a53258d461a742764fe5805e3f92083c107004d4c8e350869f0c6d4c8601f809ea63f00cc01b80caa63b3bc40cc8df6a63740042424feb805e3fac203531988ce117c98bc6a10d3e18b298ac03f00c94c4e2338459012a4c4600b8258a61f00fc953471f87de1c7a986cf3f1e894c2e8578072a61317243bf5307807e449c39d530582ea4b62981c185095a14ba980c25f0be94bfe0c28540a5fb015c41652fb9ed6146a97cc04708414bde970903c82b3119c0ac825aa5b71cf479f92db01014bd622d825aa5e700bc94152f180de01c411191bea42f00c490b52ef8dd214b280ad015010d4bb61f482e4a5d7011c20f4851806a110442852e984de4b9e2ed8258a5cb11bc7ba52e39ff2121a970c02b007e418404c902b00c60eec07e82b10436216296fc13525bb0c1407852db8002026296cc45b08b20db496bc16125ab008412c52d3870603d22f4c5e90a394b46020841e832f00b41f784fd00fa1fa43f387eb0f8e1ea479f8735080e172c2e6809900c6019424d8499102206540cb834704361d4a967c16b259b00bc04051038062440c83952cb81ba0db40b052c989fa114a90bc46f242d4b1e23e9072a58b3c9c7d4811c8c1b087411e46058c0a116c30652c380c23efa323c0ff067a046c3aa87571f023e9c25a86471e4d4b06013901704520cd2361c6c30d8a11a295fc03b23b710f48ed52bd855606c405852bb888e01448af52b98862120a95bc6c10dc54ad633886a6a567015c23b80aea563014421384d300dd4abe1e686271efd4ab63108704a55703f408d52a989023f8c29452a7890a49b47ab52a58baa1822951c6c10e054a8627b851c8fcb01ec0cc85030fca02628f0c73f0e7a1f248f08408a53f0004040529d8c7611f4318529ba4c6429294cc16d24c34984244518b892a462a94bc77f106217d2327c8250ff6161432784b4a52b1184802853f079e1c028f0c0410e661f44031806508420d1c8f052938e6a419a916c04109ee48b2948c7850f3d486690c8f7aa51b08ec9468564841b02fc0d9820ca0db18f4836528f88ce181a946c80b0f054a2e285928982ee3dea943cffb250b00ac941c16d01014a069328482a4ff449c398527d89fa146a229c45324f73da428c4f7d82e23df293cc69d0b7949de38e873ea4eb15d48a4527388f606cc0565271a24e1f9a937c18724d349a4241526d8ea21fc2935c77f0fcd49a63f38f3f2159499e0c38098a4cb1ce43f852638fa61faa930cff901013ce63f784848be700ac2f98f390105497e27e87a8a4bb1fac24051478366451a92dd1970ccd1e4e15c809d1e7e1e4a92cc1930139495e2c98334a4ab3cfc9195253803601ca928c50b0399493e2369132a49b1f1c203524b8baa18ca3f2c7510fc9029622f80a51ef549262f09182a1bb04e407947a7a1ba1e9a8c0d1810a55424e09b9092a48f1b4c3055245822203da921c57508921e328b1c46f22c548ee05c923a85170ed41455241846a0b8a91dc267247548fe0e080aca47b006c07b523b8522024c057845b2473007412a52118a12484291bc03708da443291ac50908d148ce0238098a463130c2135067805a101c8338062a45b13ec27c802d0866107c03180ff2459419e24b9066a45f1ec41b2522d880e102420f84210936153c7a6522b889e01d2886c449221948262539208a08f411c1e59072a45314ac2568426a44f0a0404e5225888a21423e5c7cb080d214623b805108522144213522380a20fe4222882ca40700c490147cb8f9604ea910c6d90a41487e221915ea43b015c90dc3f9088620b21e4c6cd07921c028e7c163239e152290cc3c702c1485e0618275012547160c991c48ae315c42bc8666a42b04ec8dc92138ea22022908c5e508d1483e30c920d90861d3a905c1872159482621e8410a40f099c04a5205807211b4901c0c32403099c049514f846a453a8ffc1851ef547f6848811100e542461219090a37f05048df515d817a0a448ae50c1815a430405751fb8802258a154c2a905560cd2844c29f211147e605991f78382070c19a50c1879643028fac5c90fc92a8615a8aa0a3e706142a451f18e661cf486951ef89ee14aa8f6c307066947ae08881daa3d317242f947bb8f76194a8f3c18b0a06052a8f2c2ab2099478e0298055066942560dd9094a3c308747c1882ea3bf11ac89951dd80de475403951db88d644328eccf6f0295475e27e81870eca052a8eac2470199474e09a90aea3a33e8c3c0823e9eb317747ac51cf86e60dd438051cd8c66166c31b51cb827247260938334a38f04543d78800a38b46e40ed91c38eee1d328e0c575081d3fbe09b8fee9f1f00cc7c751bf824a0cd28dec05b066946ee0c28098a373064c04c51b7806604dc07951b5897612528d9c047030e059c8d8c0991e8202028d7c03f00c53f967f28080a35b17847ac51ab84aa096411191a9878a0ab28d1c46f2345469e05b8f76a34b163c2df51a384de02528d0c5930855) (q (ReplayFast.packedGroup 6 0x4b725c0c29305c91eae09180f08ca3516c61e8b81288e194495d8bee8ca330f4a238b8100f6194460887aa905b0fe44164c1187de00f4028927702da3042a23c02f07de01ec17982f1008e10c4a2347ab970200cca2b807f012e04dc8ee46519702515c307945d092e194401e804722be30d2328c02f07de01ec179864d0c92194417887190e3a1cec3e2874b0106102c04c818521e613d43d585eb0ba6205c2b24b81987a518ca2d8b8128be2d62a31c02f07de01ec17982f1007e1c643f39340970330f401783ef00f60bcc1788b810e3249dc3f3816d26822d725c0d457007a011c01f8b7316ba0fe423a92f3105a1cec9148b80a8bf515c017945f007a011c01f915f16e5517e0b880dd07de01ec17982f10e3a1d2c9e9c099030a4f4aa2dc16b259e3fa4a2c5457a8ae517c0b58165085e00bc1f7807b05e60bc461e946326fa125c24187e90022011ca2d8fef80663fbaa31c42f263551861499382a8bf10bc01783ef00f60bcc178945f0e321f9c2418c3ca8bf011c01f844316e5515e21783ef00f6515c93b92cd007e1cf49938b7aa8af515c217945f25e61cf43f48489088a3212a2fc42f07de213c96684970e763cf4a2c945b28ba1114608545d806604bc873545b888a2fbaa2cc2f305de450aa2bc3ef00f6011c93bc2f305e200bc93b92cc9ee73dcc316545581ba4f4aa29c2792705514612382e09ecf4b2c1b686090c0e45f428682590d0e3d9aa27c4451f1d51361f7884ea89700d49c784cd00e551261f7807b05e60bc401f8437005a511e24287210fe1151e01c8546a19b11048665445899a409aa21c0412665510621a93769ebf05d47af543f84ca0da41478252a87b176c1b482569fa300cc7e8543ba37e01caa1cc25f286f121c7fc93dca86b012c05d8fd0a86706c48484f51806a11347a85431803603caa17c047285b4f2404c542b804a0952a14c47308d1509e3208a20a84b057422f80aca847039401354219e4a0ba2a0fc4bf0886445aa0ec057243d506e01f91b8a0bf0fec82f541982ee037483352478a3a171c9235417817240baa0ac177207d504e02b936ea48309e492054118bc218f47b6540f9e8e4282a06c0830e7a1fa4852540b8aea129c86f4f7d8a163df286fc46b21bd5026235843d2381501e2ed8254a80b00d42208410a807097412a53ad832613dc9d6540181ba058a31ac4bf09d518be31a84610c5d4ffe06e815aa7fb13042a053fb8e0a3e941e183a4a7f319ec79353f781fe046a9fac7b11f1508fe030823ea7e719dc79353f18d6e3fc29f7c3cd0e091bce38586b10de54fb698390d2a7d749b48cc53e9885e3faa9ccc4fd27323fa404251f1805600fc8f8806490d321a43c0505d911a009a048c1a702e64174048801b08aa02b2978c3cb25e14f9e23392caa7cb00cc7ef53e3845e0ab241fc61d107e14a29d6d3ad0a554f863a88812a7bf04f49eb53dd82da0212963c2a7258d4f6e9ab8f44a7b30ae41a082baa7af01bc2dc806c8f7b1ef43da53d5866a42241b48252a7a70db40ad53d181aa03f40a552cb82f24b2a9a1d3430ac54f3e42b86a6a79b015c0134f7582ee3dd29e5d11920814f2679f932aa78f09ac04a53c588ca18da0a7c361029d4f0e3138640a4cb010421a9264a78311dc02b886b084e0614256852aa4cb499485253bf8bc218da9dec24900e94e5e02b87ef272e210c2288616a20b11cc882474f8e9e3d5a8e7c4bf0a16006c8e753bb86e6094a9dcc4ad08594ede83c851ca76b1194013526ba4d61202809c26720254bf61fc92fca3a3086c1a083af23a1010e021818d01314ece09b8074a7630f0c23d87048e9f1d3c421861aa75f014421453ad90261d4404c53ab804205829d4c03f090a49969328064a74f1fa424353a5886a4294932909ea74713f40c3814ca743058c0108252a73f09ac0c0808ea73b015c8af539b82f240fa9ccc16b0295210605680af030a09e4420539788ee1fbc3f388430fbe14b42948185095a02cc21682790afa18729cac1fb03ce21aa9c9c0b303e202ba9c8c1b3097e02cc216854304f215f4372861ca51f1164947538f806a10529c6c33f1e4d4e2e14880b108c2095a9c4c2ef076e1eba9c3c21d0b0f153c2c3538588b2143c889538386da095a91dc5c90ba2454a8c4c0471e7e1f3c8c48f56a02702e4148923b0126004c00b9013015d48ee148845508b6439491d538189fa05a40a5510b806211b4885537f805a10dc2035073a0e6411c978537d805e101a9bdc54f0b9a43d47f0522989ee1f7c79f91b9032600f491452ff8f9e3cfc02392eb013212b497f537986da09629bbc04108414dd612f8082a6e705b489fc51d227e20229b8c0e309294dbe1fc843d10594db61f282e0a6d74bec0425369867a046a090c10110390466090830f02314d9e0159358a343016c8d051bd80b246f29b2c46d08214d8e1e78162a6c320ec39d535f837a058a9aec85f0d4d4d6e21b803f0e761cfc79f87351eae0264032933301fa0eec10d83471f414d6601f9281a502018a9abd26d090d4d5609b84f2a6a701042198062a6a3008400b80f6a69f08ec7de86a6a69b1004244534b8fda120a862c3f921894d2611b87a48e8f00fc856874726653d2e2a78f4aa3e71b948f9534782ce4b329a2c05708ee109a88bc475222d4d0e353880b10ad4d0621b8482a67f) (ReplayFast.packedGroup 6 0x520a92bd2571af550ee227943aa907113c7c7547f824a036c0874157820a055a92bc447290651fa202c49708094796223884d24ae10a2876c18521d93f7e8f28fdf28b652ac5bf8433191552ae21b843116f1516e23b945a9fbf4794217804b29563f7c5d854ab8d461a84217804b085610c45d480b5182152a60c5816906c243aa0a0c47d054e413402581bb036e42441b6825b002e084c0a054a389fa52a28f2d1e529462eb4a558b7d0866321c1fc8057006e405aa55c42f00963f7e05a80311fbd528e21b843116ca30dca41c04b07f2405c0188b9aa3cb520c8f294a3295552c62198eaca95f20dc89152978b924a5aa56c8370bed52ae1ff8ead08663e4aa54c1690a35528ea4994a2a94f0aac0e18f2e9fcf084c7f354a587b60772a51d1e51af9528600b904082830504039549f806604dca4ec0dd293705e4079549980fa13f4a4bc487292b4c243f340e181c2058a8f2c431086e520c68091e5292702d4a48c04b18215236a4287e6a3cb10c4a418d7a828305048df909523c9520e02b94831afa486c75c948d1d6d1e9e03e87a6a91f062c281852aa91b11dc2178057084e12b49ce83ef1d76172482d8e5b1c3e4c4e03e818b2301416e135836d02f64b64989905b0129522e3d987528f4f140c3d3548981ba05dc079518189ee4602a42c07d17e550062859400a907520c21b842f2909521e1b683a4a90b015c90d939d00ae11dc2148d090afa341424393970dd2342aa41c42f28ff015c90d847720e635fca3f847720e6015c214857d090e4e5ca40c6e91b0951fe23b9073273a360aa3ec84d211151ee844904c82af0f1c0ab81c8a0e7012c05a803120e551e60bb93fea53b175494e4f6b853202c41e082e4810f00bc0b594771ed6021a91fc053247d51de27e816b0a3941f60de907d1e5d51a622c84670c11430605f805710d606b4860545b8d421a8c02b842ca8a302fc14c81b101554d3627e84f719c92436097890ca4ef014c0e084c101b6049c08751ff8d4210b28aec16d02753f4622a945097e7140c3bf4beb89fa13dc723414d8a06062c0a64b4f8bb60a4412b4867a69a1482396c5db05224e0a38dc2fb05ee058236ec16b1c2519460d3904308be45b2326d2e3010519260c286e50a590c5613680498ca201245e6431382f247fa024c04918790c46287917280930c442ae802f200210bc21b804916c60c2e02582eb81763f420d1c02f20010126188915d05d62faca34816d0092516c5f940498aba3f9403c83ef24ee194418a83130bce10dc218872d0092219c3aa802f01021d043bb831506161934324811d034607841ed86dc85d70c4461e855d0ca20c5418582f306261924178802f07de01e4a3b873b0e7e1c643e4803d081210bc21b84310e36012442e87550d4e0c5418582eb05de176c1b69383169e2d8c61a829f054611dc21491bf023a16745225477a5e62fea5f2d31b080d0c465f2831096f7176c5bd54758042056a5f2cc1728b62f925f5d45b17d5305e0bf81a728a90c461888c1728b64bcc0b68bf30e8205e47b4903f193613dc28e86d325962f8e22c89db88ce182a188d45b06222dac5f1431185de05e42ed836d27064ffc05189db02da2fea0d1d46b28b60c54185831306220fbc03c92f302da1d0439e92770eee3da43f4851d257213dc39680490ede1d540d1811d03b54576328915d17993d9e96c8f66a8e74b8c0405471897a199aa37c47b036602c2a36c45508c2182a8a5d0072295518e351810b066949e63509278a53b163c94e515d8bb60a4412a801d0c7e4574057845528c545768ae80bf16c630f45fd946b886e4a1aa34d45b17c5519e0178431200145768ae86511799519643187e69ecf03740bc85db1ecd518e2ed82910c12095c1be82e4a8bf15743698604a58b0cf496251138892444a8ebc16923ad435e03e90d6a1ab01f486a53fb9f924fea9ccc16b27314aae19e92aaa563111495853a382d24e8aa1ec66d0d4d4b7e01992dea53b0a7494e40d985e60362108c2f104211cbe178872e8e530bc4394430185da0c029c6c26d2879024605b80908de70ecc379532d8ce24e322f1c5e32659440e05a9102a21b00ec88652b5867e4ad295ec47d257946d628391b4a41300ec904503388f640ca9b2c03926c9467e2f1919ea8a31184304544f907a186a79dcf3b02a140068008484a88f031c1f482e8a003400420453d38206073296ec051289d47761399450a3ab0f6c15d4c85877e0ab2632c5c90c31184e309852c96f70db496a815a969b13dc30984870e3b3f8c296465196f62d343288c51005e0fbc03d809705e60bc409b91d5190a011c38e92770e9605940b68f5b0132305c632818507d2031c10351d5826e516c5f9803300fe0bac028844516ba47725bdcb4d288e516c61a8051088a3e3c09b803300de01fc04b82eb23aa2f945aec051088a3e3c09b80dd1ebe2d7426181a5021d2d76028884d10a63cc4351842a969b2d745bd8b4d16d74b8c9794b5da8b600bc1f7807b05e60bc401f94630e3a49dc5f9874b02ca03749e94b4da5ba2daca2d8b7b16b22d74a238b7307f22d34a2bc0dd1ebe0fa40b892cb06da099423393ff04b20e7c12b81a5003a005c18292c0a5bb194462883ef005e2d8c03d82f305e200fc87d871d0e952dae632946316d5424e0b59458982300cc8494bef8272)))) (q (q (ReplayFast.packedGroup 6 0x52420a0cfdf0282054413f87371cb51f2e2e490d88e6f340ca468eb7188630fc01687cb0e661cdc3e38777080e125c82d93d51c3e04440c594c28f97310c61f802d20b6387c0c5816929d61f2c088849727a953c6a0e8eaca9db0f1419a54eb82d2018c0ed800b297e1dd2a73c11101e95236a4694151c3d538e1f787cf245a1dfaa46cd031d7201f427e94e30f8a1f3439c8693005a0fbca468183006e09ac04a845b188630fc020930900c63aec08882a727aa095412b84a9042a0dbc33354e389fa310461e807d0a4600b41f784070812125c24d84990abe4874756804129c61ccc39894c70f9e1ea4a70841f0b9a0c5c7a654e39d5a01046218c3f005a018c08893d4a9c30fbc3e7877f26f61082a63c5c90f51523690e8eac9e9b126c24c8f4ca67f110c9e04f8387861c125a8c443298d1a4e250869284ff35f40a8c1411fbe054413f8b511f064cfc1f7905b29194cfe1f78e9d2932505470c4f8384fe4cfca0e8e550c1e4d0474a802d0fd21f1c20487eb0e6a1f9c3e7804126ee510c0328115905e087408a8f82a9bf1f243f590a4a67f09fc67e51718976199a895c18b0a0614b281fd19f0ccd2d4613f8e9a8de3010401687e90fce1fac3e387cf0e6a4dfc204937722e2019213fc3ef267e09fc5a886f11cc2172424287e90fce1fac3e394db0e6a384c0bb80dd006e40fc83394e11cb91bc6378941d1cb11bc63078bfb17fe00b485292650fd21fbc3f387eb047208dc3e387e30f9e1cd49bf840925a24ddca2185610abe122c07f882f104620a4415882110221ffc3d78855096a1bc43538e6307a61c52760d21b1d192d4613f8e5e8d27037c8da427fa67e3b04351869d28b609fc61d90a50fd21fac3e3873526fe510c24b811109da53ac2a6427f99222d44349802d04fe4ae43f487e70fd61f1c3e7873526fe102433c94de9d834cfca71912b090a0fbc3f787e710861f7c76085c9293211dc02b921b0886109c21484ad0afa186413c9009030a47bca54d05b1c413b0623b8057243a487c2218ec1084e416c25694e6a257122499f94e329da1fa43e387eb0e6a1f9c1f794a90b9244ac757948529dd44ae9bf8497288604440c1912b27a952a63f4876329e23abc75985e1054e09ac82d825729523872a78c02d0fd21f1c204937f0cf2125c3f587350fce1f3c3f787e324ca510c9bb8239022220bc41088550d4e1c5c62b93d4a9db538ca75c3ef29d653b4a4c94efa0b63872a76c7e90fde1fac39a802d0f8e4dfc29187e70f9e1f8c1f7926528864b4411c81130fee5264a76871787b61b6438b54eda0b6389aa75c5230fd24154a758183207e387427e81690a3a1b6475a54eb805a1fa43e3840926fe1fac39a87e70f9e4994a2192d126ee044c7d8c81d1f6220baa71c48529d6538a9eac03704d6060c04a80f501e640d4182802101b64f52a75d21d1d7e13dc01b847700ae0fe43f387df0886109c256948f0a56388c0c2817701ba4ffc8048251004d192623e82a71036192405954e9a1120952a73d48f1c4953963748ec6a9c700b43f487c708124dfc33c87eb0e6a1f9c3e78c49189a3ac413f94dea9c3002486c54df80824ddc03294dd846e45ba99fd33f19d551eea3d8544a9b701f4a67533f87de341c24487e9267e3424a4c94d9a0b6337299fc763054e1784135905b04aa095c99f8cdca9af015ca6b533f82d20d8400e933f21d5535e25f842ca97717242fa547b8dca09e430d516f8a9e45bc2c24151973e36047ef83ef29b2360c2e484850fce52ec7ef8d81028232dca6c8d83090a1fa43f587350f8e4dfc24b87e70b922e6c06883ef29ae006c009803d00a60154999811101ee0c140a8947aa9af360c24287e90fde210c01687c7081215743f385c907de02bc0568279053e054430c857d29ae3cb46bd54d7805a535aa6cc1411fbe32dc068847d054e178495980af1af6006c009801d007a429482082550fd21fac3e38735070a419aa6bd265046a1ab432085bca9ab2044411882e8ddf208442a86a684ff00b424287e90f8e102420386790fd61cd43f387cf0fde210ca21937725a215fc2c08565022a044c2458817103e1ebc91d8f810e5609fc30d86ef096953463e3937ea48b076c06992448283524c0a053bf84d653020a0cb9f028141ce23e869f0d420a9c9df414182825344a6a844f20e5535601880b508aa09ac0495073987e41caa69c6e50c6d53460a08d7ca99f13f49845495a92a1202a46ce991d3a386424185c92919533617d94cb85ea03daa64c0052701531623d94c48283524c0a054c78c822832a62c44f20e5530e0b481daa983060c04754bf8ec64e020a0c1411b010496019812501b603caa5ec04b1215495e33b92c4828305046bb4bf38bba18ca0a0cd6724ae4ae43f38141054e360c2e482a3053e2e6c1f7844f237e2fcca4c8d5502f251525f9c0a3277a05420a0d257257205046c185c90fce0fbc5f9904d2977117c23d8d7f290a4b2c6aa4bf3889e4ae46c185c90fce012c1f78f8f109a090c0a8cb9b17e6425403e8d548283012c79781851fbe495c95c87e90f8e17845cd87e70fde1e5c3b183ef089e05046aa807d1f1e213411a824317e61144a5c82bf04ba17ac12b840906c200140a854b987b636125f9cb9b212a35545f991f71afd52de0bc8160a96b1724a424aa3856e0acc55154b38096) (q (ReplayFast.packedGroup 6 0x10cc84f40a7828206dc03f80d1213a029c125835b069e0a9c2f0900f0036004c00e80f1208207061c28254814f050417581b72a3201fc06881c1003a014c37994b11cb6014c01e80130036050401793750e7e1f2439a909d04be3fac815806320ce125c61f8c43022203dc1cb8869014e0aac4f4833503ae0d344fa486993e60ad41c689f48de7050417581b700fe034484e847d16fe2df415385e12082095482683c7066a0c141bc86ad02720d7a0e0c141036e01fc068900e836f05440db82eb02820704a8c4501a12a40220e0c44508ee012c2148593283a109c261922328b630fc0e0802f26ea3adc39d83ef2966092484a81df9d7652d470f41c1a8fa40220dbc1b705d6396a0dbd519038206dc0ef44ff87b607820efc14105d652f401793750e7601e475d8ead0b92218a0dbc13703820504017951926ea1d043bb873b0e861f8c3cb883704be012c1758079036e077c8f495111e39077e0c283ef0ac2157c75d8c3d18824c2428084ff10223af442b83db0dd21c540ef834b0d4d06de0e08141005e54649ba873f0f920bac379840b092e06dc434885382ce387a0dbc04b089e06ec0db90730066520c06e94cb10a521a69ba87410eee0614a528ebc8de7113c01793750e763cf43a1879704be012c1f785610abe30fc61e8c431882520c42682350486425470f81670a620534a4280d70b9a1f7415c87b505770ed41b241c182820baca8c81c100be01fca5e8eb708f6413413c8ebb05763ab20e0c2eb1d6e07040e194b30b0330fc6219090857700bc9ba874310861e5c41b825f0b92186c98093d90576186415c86f30b0221a411e45018ba214043bf55258d56199aa8cc2eb1d7114c60b391e685d714c421b951919fa14c4217804b05d60504a8c92e325e63952a91c16d28e5548624390db0fd154660a08531005e5464a8d95209e4711dc21780571e45548621784312a4210dc6835521805e012c05d813d00ea08d4a90847728b6109c43592b3098606c413c952304be1e563ca9374aa47312c8485521805e547ea8d8eb0aa3b00bca8d5519828200bca8c951ba5c64dd2a88c3db2a2154660a08b6b1cbd545e3f4873d25e5544615f9505846a520a298c1410a62541474d54e5a9ca12127d8c0790082519c2428fb10bd65192a85c57d0c315416017807907de12147ff94e58fd21cf43e3808126fa10242f5916b8a2a1ea2298c141005e5434a85951122d611dc02b95171d8a12143f787e710861f7ca828ebf1e5a110c2be8427095a539430e861704f2114480481850a61545ea0e916b83a2341c758916b0909544e1a68334aa170544a859513244650742228477009610a42be8e9d1d32120c9cb95158dd23a7aa89c141005e5434a88c141090a1fa439e92f31cbd542e0a0950b2a223a547ff807907de519c24290a70bd61f9c3bf84f51caa059c9658e18aa2339aca87c16d005e4982a85c141005e542ca86cffb26e9542e758814100f2429c0b68e5eaa130bdc17c9040aa0f1ab42785425a63240ea13fc30501e90246a128090828309fc01b814129e609faa81c17d01e1540623d81b3016509fe13f8d7ca9ff125c9bf54fd895a06148f754258026005405b81a702e650927d8c02d214a1fa43f387eb0f8e1f3c39a937f1f621022821c0ad003603c41a6820684ff0504821827ea9e702dc9cf53bd816e403c009939ea4bb10843e9925ca6671a8c34f8542a08702dc808c037273d233e182835e8963113ca1a427f828212c413f4737a12204a403a44b1886e10c4258842f07fe1cdc467805708ee10a42be90111986121c9cb86e91989404602b82ea919f0ffc217830b19711cde21788cf00ae11dc214882d197e02ec09e90430b2601d41248736896310bc1ff939d085e32e45d48ba7017604f425848cf9972464c6d14769854e18c213fc27f1aed12c69de919084ff1da402b8d7b028209fc6c0876900ae00f424287eb0e6a4ccc01680650472233ca7f84b0919f35ec24287e90f8e4dfc3f587350fce1f3c0e892d129fa53ca3b4c27f028236041f784850fce4044a8084b11b06172486c8d7b088619044bd44b1805a12143f487c70fd61cd43f387cf03a20fbc020926525a21084a2182390962540c2e494850236218c3ab876902de1904467889303f62692a81c02d10521022a80d01129fe50746bd54ff8c1e00b424287e90f8e10243f587350fce1f3c0e8804124ca4b442109443047212c4414c82f10521c9408d5011890a1fbc421901129fe5404a818d7f2a0b11dc2a59390aa071f9c1f78da329b63df46ad55019b4e48746da54ff890a1fa43e3937f0fd61cd43f387cf005a074493292d1288653cc11c94fd81fe200640094f78ebe046a808c02d090a1fa43e3840926fe1fac39a87e70f9e183ca7d901129ed53ee0208fb0a2d700b43f487c708124dfc33c87eb0e6a1f9c3e7804125a21084a21806501fe153c11c916aa9f3010424287e90fce1fac3e387cf0e6a4dfc20484210cf253cc2a787fd103215927d8c02d1f6153dea0e8da29e5b11dc79654f58d5a0cd2a79d2d1288603fc40e4fb1a4ca4b44210944301fe3ec291dc5cf2475404623d901084ff09fc65b54eb8bc24f2aa2ac17528a90ea61d4824d0745530e0bf83e7060a083ca46c4d901e94f56121844f2122518c7efc69d09e11cde5db8bb3200d09fe0a081518176) (ReplayFast.packedGroup 6 0x321e6438fb0a9570bdc17c825a9f6320547ff8ebc990f097440a82e7017e21a495983e905be08d46858ebd274a3ad2434c29105cd205685b82e7102a21a47d894ab0866432c64354ab9a5e2df45bf906c990f3c1c6458c8720d93ec64348815216e0b9c86584370862349ca558b7520d921a640a90b705ce3ec4434954f259234ac21990cb1e05553e85b921d041a4d3e643843316f9083605f946f0532152c0d9933324e6015423d820c90d34b2421b85c9216e0b9c05f807907de1b64a5d88310fc24c2427a88691a093ec640a90b705ce0974aae90cb2592554a1f5c349269d0836091914b07d6083279ccc6510863ce240ac2e7017e3ec440a802f2a9e558a7d8c6d92ab642dc173807907de09747d885c92aba554c86c87e710061204a3b8c4328ae387aaa7cfff2abd3ec6aad82e72aae3aec7598fb12a9d558e7fe8ebaaaa73abc75b8d052aa6556611a93a4a02b200c95048158db200bc03c83ef0b9252ec80a8831106e05940b590d90fde556424088151c3d5586818801d053a41cc83682f72081557e6218c3f20d9557605f829128dd556e86582e6aab33ffc75b555784ba40c400e90a0aaa702fc1f4829105bd54f60d58fce9f270a4c13282e085cf42dcaa98f9305ce340c219953caaab0994850555385ce10dc2188f93216e51ec6804cd1a8f63342aa7d0b71a1152b6a5687429f27553c7c9802f01061d0c41b90b71a12503c68555518af61702aa7c2e71f2610dc01780830e8620dc75d8ebd281f1b64a5d50b1803a503a7c9c25d05ce3e4c858540f802e01ba7c9d54f085e0ffc85b8f93281e3402aa7c433086e10bca078eacaa8f1b6424388332a8d552e279801b0b3a10a2aa4c051085555160da8540a5931b642e4807907de13dc86c845310621004aa350b185ce5524173842f2162552c6858d090b920fbc5b4945719ba4b24aa294db10614b2603c83ef080217bc964554d8b1a467aaa5c42f07de10dc01f84331d76310c61f8ead0b92515c0998e1f0fca3adc90d854b097e007402c805b09e250fca7a55499bc610dc85b8ccaaa8f17242f855459a12550e2e486d90be152d601f91af2056044411a8207296a0b7aaa0c69f0c5d538627b8518a8af4b2c2319456a1870c1419a42e787de0b9c06390c329c2332c6f1953faa7e539427a92cb09fa36faa9fcde91f6252c2a72c0792929538686182e7018e00bca7294e10fb554dea9b8484aa7b51ec75647db988230f4017807907de49fc39e87c70102102420385610abe17ac3d4848d0fb55396017807907de539468154e187d2538431e848528921fa43f787e70fd61f1c4218f3f0e6a102497085eb209a3152a9bc7e70fd63cfc987c73525c149fe399874925c11f6e01f8c41187a1ea427a92cb1c3e051c0a4850524fe0044108c7db04320842861d53305ce00bc041873f0e6a1c7c2ae80c7055e3ff46818c3d188200fc815952d10b208d43a7c63d234a52cc75642e785ce54dc017807907de42dc1f4874f261e2e042428be51a121fa43f393090e7a1454040474fa16e0fa4157802f188630f46208ebd187e340c5c08ebb10b24b3c099874f02fe387c12082452186081aa9dc2f505ee0e7aa9cc4510a310b9ea9b82af005e3ff4173952d216e340a7fbc26505bd0b9e01795371ffa18f485b813307d205fc103818505ce08d47fb8d0285cf0b9c13c9539207a3d049905539805e3ff46814b8184ca2e02a9bc02f00f20fbc85b953304ba332c6f183e9170237a42e484850fd21cf43e387a92a6b434c28a8406970318f45c055339ffe378aa98c443141954be2ae9000a34b110c8d2474f82fe0fa461f8c41187a310c12e82af005e0ba416f863d04f20a3c1468ebb0e9e048c42c86e9040e3adc0d592cf1c3d532e9658cdca61f00bca65825d261e09e41f482deaa5b00bc81e8c3d1882216475d552ba07a201c8d75529a07a216601f873b0e7e3cfc39a80991eae21640315527a37a20b2a8cc31102c543d635d90f4aa23125c5f2550ba16e334a3a7c03f0b921d3aa70c25d005e4c3c13c82e1299708d49d4524d892e4932a5ac18504f24c8242cc0fd07760a0c42c54b3805e4782a58cde128f711d42c79410a7b304e425484f2a603015c213524582da42e28eac1670316529285cc6d90a394216298818b2489413634b86990c2d402e12d9063210927d67fc90d293d34aec74e42eb8afa17020dbd2bb1d590506285907c814f0bac74b80a700ae0504017951926ea1d0c42189e90b923cb42be90b9014e48740a0802f2a324dd44f4860f0e7606dc17583ef2012069c0ef8eb693d3029c175941d1d7506de05381b705d60504017807f01a24acc13c8eb926ea1d0c42189e90b92015ca858f2c93d3050401782eb036e029c03f80d11d724dd43a1879704be4acc13c89e91d0e475478e49e9828206dc053807f01a2402a434c47b0366152ca3d946e814f0504017951926ea1cfc3e487350e76029c0db82eb00f2340c7568c3d18823aec379c5c929c5029e053847d0c1e5464175886902660a9c2f08ead028200bc9ba873f0f921cd439d825f00f20fbc219804106b61c7c7f58c3d188208dc24b89f513d2006c009801d01ee1bcc83349f58ac2010421987cf08a24b4424594e093e70e3c07a49e9aa0202cc75b81a7290a387a434c1b705d6340a379c39704a90d7e356835e86b7))) (q (ReplayFast.packedGroup 6 0x5fc1f494b5263634b2163c51d06c21b4c1d24149805e10243e487eb029218fc12e8fe5058e2f2c5e4917b251e51a40b5856d0ae61b7c8b98dbc8f5701fc06487ab034700bc2048fe517b618fc1f487cd0e721f1479f825d03462dfc8a88235262a3e5a8a8c2e104f205ac8a84b7f87d205fc3e687390f8a3cfca2b8b7b16fe06149905151a0c2338a643d45719b92f6e3e3905324fd2e060b58e488f573f9403f80c9005e10243e487eb058f12145ed945702d6371a0a4d05323f1012612e82c70f5601240a4863f005e020439e87e91702120472d4b8187d2321a0a4d053005e498475c4049858e1eac0a4863f04ba157494792cb00921b720a4d0531cbe0fa48298c4f055e515c5c081491d891eae3d591510c7e37345f0c17f13c91eae2ae825d0f5618fc9478be122f705ac9658dbc97c309740b2863f0c0a4a3c01794908f57414c5f08dd6858f157412e9053005e01fc06487ab10b245ec16380810e7a49fe6268c4924fe341a163c25d0aba21642ae825d20a60b1c0b58e22a2f709742ae885922a3414c6f348598c7e45423d5c7ab10b1321e01780810e7a1fa464384811a05321e01780810e763cfc8f88235178f45ec170486790ce378a42cc3ef109e125c03f80c907d205fc2ae825d10b2321c9d58bc6990f09742ae807f01920fbc427849702fe414c9d58de690b309742ae807f019200bc040873d0fd20fbc427817f190e125c829802f055e21649d5c63f2756181242ccc4d189221646835321807e4c840328279046a0b8284fcf3f20c11eaea59825d00fe03241f4855d20a60b1c3d58bc70c7e01225f4c6930ccd0126a65855d04ba18140bf825d009200bc9d984070f8e49fc0b58be8978f414c84f47ab82fe0fa4a9d8be10c7e18140b58dcb178e0a4c8509081271a008400b821307061eaa84fcd071d8a18f4a3d85e11f263ac48c482350e62427aa65c16b19b952ce03f80c902fe157412e9053055e52cc16381490c7e09740a4855d0c0a052401793b3080e1f243f5816b0902387a9d9c25d27650b1ea2b88150d421a7416382cf0b7952ce12e807f019205fc2ae9053005e2f8431f8605251e524696593b3080e1f243f5816b0902371a9d9c497275704cc131c5db01ea0e0c12c802104c52f865f0945702d637223fac50303324bba131c01701e5052601783ef00f2098c6268c491c46341c3c4803f24fe1fd43e384070cf215942a985cf002205243d451f9890a382289dc44f27653e2609b8f88852f0a5c89d505383be414c05ec0bd29213dee0bc8f7aa3c31a8434e85c2a0a747841329053005e020c39d8f3f23f2378c9d58ead23663d1470f827910294eae8f681dea3f3414c7ff51ed848e4b728f0c1df05ce0d7a7b6c5e11ed944ee14d8334a0a700bc17381df06be0fbc03c816d01023f9439d873d0bd61fa4242877f09ea13f49658e1e86bf091c6008bfd290604dc00e804f009a50fc19a830507ca0d7a643c4851bc52fce95d8de085c73c94171486984ca2052429c36d2706094c23393aa8f973e9412b476185ea544a3a7c29320a51bce850801d1e5d08461bd80f083bf0844681874f0422077c148802f01061cfc3e487350e763fac3b087cb0de63ada3eac309060a141419a47cb842200bc0ef80830e9e0a443b090091d5a1cec157807907de1f2ca5946f3805e4024756804100c604446218c41187a30fc24b847b24ee1a4c059801b0026015407b86f31d7618f4a08881b10c2162c37e91ed1f211bce03c86f28ec3084401781df01061d3c15787611d764784a7847618faa084401781df01061cec3a783ef0b921d844348eb68ec301e486c41df8faa08443a7802f04ba077c11a8241048a0a443b090091d5a0d6c399873d102a214c0404761988630fc03c8185212a47dc70f8eb702ce140c3b041df84221d3c3ea825d187e310c14881df08fa18f4a0885e12142206c7c9859104ae00741f291f91f49077e148825d005e3aec0ef847b10d240240598ead003a50fc12a825308ce17941b687011c3e15240b384ad01024b443e7873a90d300bc03c83ef037a387c0b38081299e1cea0efc25d005e0fbc75b81df102b4b2c233938283bf387c0ef816722751f5610882e71cb51f461489008842308443ea8fff0fa2205412e80791a021784a308cdd02ce429a40ac8150fa11f5610887d528f6205601783ef00f2321c68447d584221f461738cea8a0b1bf43498bf284233ffc3a78505250e097417382af1cb2010410894b31cc2434c23e9411214205942be8021002e51043e887d50f8e1ce48334211808200bc03c83ef29ca121485494670fd21f9c3f585610abe1f1c39a8211080d141694382e7005e0fbca3d8e6129ca12143f4873d0f8e54d2108c48d09ea2ffc5fd80652596384c0a4850504221c623a7c8150e9e340a3edc44313ed1d3e40a8de30fb600bc01f903d0e7e1cd403282350e3e15741578c3d188254b4a94874e902b00bc40a88691ffa0b9c01783ef04ba33aca658d090bc251eca308d0123663372a65c079190f172424287e90e7a1ea404084f502ce532a434cccb102b00bc7fe881505ce00bc43484850fd21f9c3f5873d1e7e1cd486990ad03a646ba434cbfb17fe54da40acfff07de54fa173d0b705ce02fc43492b3190e2054aa7d54f1e1210cc698554f886210dc6944c87a16e321a7d8c175040d) (q (ReplayFast.packedGroup 6 0x44409c8335053240240c281da8e5b00ac03c85c90bce11c4396816d01021cec3a094df1ed2391c27e90b921d91cb6015872d01060974a59472d8b9201e439d8c9d0a9a015c796859328b611dc221930109861cb435684bd0b1a03741fc93d90cce143c23486cf296d537e79e94df21b1327664e8c7707de4362a6fc3ef001e479c71b50ed9e2e3bdc72683ef29093856971928495673194876852a8f9b1a3c333472da12a0cd414c80b283bf404c5e380bd19d6077c5e3872d2aca503412e87cd0522456c40a873921511f3621a83f129ca42a427a92cb0db91cb65e38d6683bf55945e381df0e5a09743e68291102a2acc70a8d5382d642a2559c25d005610d4ab18e5e8f9b1cb412e84351ae235ac31f802d169e4eac010801729be1f32396c43507e250346b88d6b0c7e09cc01682910e5a2d3c9d58d530042005c03e84fd0f9a1f143e7877f28821844559540d805650320efd565086a2f1c05e8d6703be395aab5c02b1ff9559672d8bc7a0262f1aaabd4db0fcd2f1e5e3956b2aae0fc405e95652ae255cea9985751a0d55c605e957104ba5264148881519b955c69ee8743106e47a4ab7c55d2a6555b68ad8d06aad72f1c05e8cff178e555c9308bc72ac955a6017956788623ff2ab2c0bd196d2fa62189052978f404c5e38be92ab710d49434be997d2456caad555f852221a2aadcbc7086a12143f387e91b022fa4a99855d1fea0fc48f4825d05222054aad55338076129c224841497d354cc5e38435250e35e25e3d533178e456c7514bc79afa557c03c83f117d22f1c1488265250a205439d8e491e7a13f43bf85c7221a47e412b8455003a0d84059818521d52fa62e4803b005601e488684a70892116422d84150ade15dc1488265259652ac12b816d06c20dbc040873b21ae218c5fa8be91c8d557e7519533a02654ccaaf843304e600b4ab1cb4f275618fc010801726361f32aafd26108660fc424487e70522099440a8d812ab7536c6aa51c984ca47e412b8021002e084c1b480f901e60c148e45533886602f46be81df2a663ae29d9c03727654c9e86d9326aaaf02f468155538a8a13242a45551837a02ca2dec04108621fa43f387eb0f8e1f3c39a8409288201942ae857d046a16f2a9fc4811066503a872c40f082a116c872553b852209941b68252aa6f176c8bf5535802a46d282bc36d2706094c2309056a38311ac22491c08f9b10243e6855d071218123e6c409080e157424b87cd0c0954ce1398041086618fc5a793ab0042005c0b68fe5259a157439f86050e6a1f241c49066aa5b1abc3335529837a5002a8bc2730e59544e06e94b6a9cf13f40b490b88e3b1ba438e54e3806a112ca1a54cfa02635caa65c3f7006a405aa60c45f02c552d67bc803300de03a49b254b3852220525a7c269169d52460b39472a88f112c9f253bb906647a29d9c271298148fe23d923ea7570a448bb538188a214b2990cd7d086235ea93fc16d0db93fde1488ff69f63069c7d84c21983e308419a40a988be02a40b15261aa2e4ae2920c383071203c232ac69d0d42195432f9550a3f3099412a4f9d8cba3e7266dc16d19b53e5e92881609f130e5c07b4f6d8afa3db27b7c28f27752f260c38f6f27012f1e0b68e8495734b0411683348de34d0401780790fd21f9c3f587c70e6a1bc4204840729c6296633c8499247527ee27385c493ef05ac41d404993ee2f240248f9693ef2f2431f804900fe27dc064826913f527de5e48f89009249045e3863f005e020c39d873f1e7e1f24204855d13ee3484919818523f218fc3698273251e43cc0438ce293ef00bc041873f0f9210242ae863f088609cc0bf89f7251e2ae452c81f102d643cc6714e17868e00fc83080990436385a5e3d03d0e763cfc39f87350c7e00bc98a823504e60fa45e3524180923ffa8fcc2690c0945ee2218634a2a3091c31f8273288d3e5e7f58497005e020c39f87c908121574123863f04e6181401981372906006c07b839b01e53e2602495328c6b152c31a4553852e18c210cc2190aa64a3270bc0fd07763e825e4c049179136f622184bf140d2f2601790531ffa3ae25bfc0dd10cf05c4078473982d6385a036c2150206496a024c0490e7201b23d5c18727011ce6123803304ba0fbc39c863f0f5605944278fe5092e1574302839b1f111eae31f825d07de05b44278fe5092e15743d586048f9b0e0c07c47ab826e098a39cd0532a1e3ae21f1c447084d01b6036804886bf0a3c9c641a38a164b2a036c24704ba414c0d1806d0c7e511c72d406d80663a146508ca302fe031c09783e905be01b4103801b009e01341e592df0669068e0d1825d048e18fca23835e85d300f4a4141a3805e4984123913b048e097482980c702d6385ca4192cb06da007423382588093012403f81d10192097482981a32a1e3ae431f82e902da4bcc7f287410aba3da4947860525961b4ca3b8ce285d318fc12e802f07de05b47f28081109e47c42ae873f092e08d4302873505d246bc1ca838f29cd068e8298de70c7e0974017816d1fca02042ae87410e7a18147b487e90da6219a0a4c3e305d1012602487ab02922dfc0d1863f005e10243e487eb0f9a1ce43e28f3f04ba120c5e48cf297b716cc3024bc9a62a49048304b7f805e10243e487eb20a62dfc2428e8496ff00bc20487cd0e721f1479f825d20a6) (ReplayFast.packedGroup 6 0xfbc4278b9aa49302f405350498076050c0999564991f02140b28f62990702dc2368f7698fb09e4a844bb38bb62e4e15694aa8287050c15792551726029c5d98c7d07ee320c92a8bb31726050c15780a718fa52fc5c29049007a015c64784352ae12ece0a182af24aa2e4c0538bb3297e30ba5d9c1432092097c15792551726029c17a82fb17661fa439e8085207a020c0b28b6f0052129c07c4bb3890a2ecc0a182af01a2412412f8b93085e49241fc8057256611dc214901704f215f401480830e86210c6328bed18a5492661b90a516c941265d98b9a97db0be417b924897272f3c5c9827902860be417b8bec9fb31fa43f3873d1e7e3f625c9c143055e2e0c12e8b93179e2e5e9ab92e31fb12e4e5d98b97171e2e4c9ab809c97272e3c0c38b929e5f11f4797904901614ba631585c28b7b00b42de52e788d615d430152db84ba494292ac26d24a30be417b92e6991b10dc7ff4bfd84d62e0a5f6c2812082314a5d9c26b02860abc5c18b5f02860abc91b80a7185d2e0e193832505f20bdc12982590bc20ab2523ca4703a6299a5afc2f905ee4ba20a1cc2916be2ff464681428a370fdc01c901682872f3c28d8bb3030e059c0a18bed24a22e0c0408bc580022f12928c25d05f20bdc61b805104a6532c13c8c2f013a44267a092cc97db146c5d98be7808e46cc5e2c00523ad23763f492db0fcd050e28d8bb302ce02145c181870e763cfc04c803d064a0ca40a181c500660be417d88dd178a0b544738026978b21d480b48dd91ba405a5c1cbb3030e146c0b3873b1e7e026401e923310764fb45ba921b17052ee6971808497672f9c5adc1790e35146e28d8bb326522d6c01891091772011c61b4bb99e7e02640c28be705ee0bec0b1845924052d6e28d8bb3177205dc28d8bb3064e0ca45ad8bc517da0fdc01c9017192601728b4c4a726c9324e236920897731c6c5ad8bb917da2f1621b8bc4977309c42a34bb38a362e4c9ab9233215a324a28dc51b177205a427e8bb3100642e45e0512fa6ae026228dc187006e05a427e8bb30ee6200c0ed851b0222125ca665085830e41f69ab90ac99272d4ca728ba6991b304c6144bb39e7e3cf45e44b93830a0bdc17d8b8f1726064c0b1850b17651c6e192832905ee0bec0ad92510e35307e92a873a978b00b45e2848926b200dc3f481110f8e53fca664c1385f20bdc13492e6981709e48204bbd886e01225afcc29177a2d7c8098b9696bf02f45af8c13181610dc17c9053183d304e80980bd16be0bd417d8b9700563234009803d00ae304c21a84a722d25332646c3f719070be417d8bf0983f4eac60f4bbd98524214a9d8c8307ee0be417d8bbd00ae2fc601d8026977b2ef4217912f086a32345d392850e823da48a68c8f0e5a324c14e8bf1248a325a5f8c2f709ea13f483e8bf0977b2ef4897d4912afd2ef6a9483f70076405c01e957105f22f1c8978bbcaae300ec17a82fb0056129c07b916981f204440b29168aa530fdc01d9017007a0bdc5d38c8d005654a45f8816721a61cfc39a80630222559625394cc98e71d745b7843518e51d7621b875ca8d71814369851c990754ec8428c29190651ac5d98ba3243a02f45a98ba72afa498c95c546b817a51ac5b78c79250a1cf43f4921d214a31caa35c0bd28d62e0c930921d16e9320e39680bd05ee55945b78c7917464a14a94816d0e822fb47b484fd2172320aab2c2f905ee55e405e90ed20a649845c4842f273a2dd2a9dd01318514216614953b2109524617c912f85ee5592842c0bd05f20bec8099571210a0fe402b8027007644bc5c98b5b28d62fb2897c3f905f20bec02b8027005202f40b4818b292255dc1fc9287085e44baa48d49116a555c680980bd05f20bdc5e39571178e0be417b8435250e55e2842c2f516ea2e9c5f8928702da434c21b873b0e8231cc79e87770076129c842557f817a2e245e38b74aa7730a417c953aaafb2e9c5dc8bc728822ef42be957b853a11f42ea863b0c6155e6ab28bbcaaef0be417d83f900ae009c01b8b9aaaeb05e407c55719712559614e9040a25f0be417d934500ae12b401391ef005244bc40655638a9a13aa884c2f905f60fe488454e587f20be417d80332211537e25394b6a97f012ca6554b7806604dca6653138f3a3c9a980d1a3014d1cb6980872d03be4c4c6bd54b3a21a11649655313817a3854680530180ae486c396931300ae11dc21f84290afa4c041fc803b202e516c2e484870fd21fbc7fa884318ca185c13c86e52012042c2c9858d0076172490484a72a6612f422c845b0aba15dc2cd85a10be247a433386d304ba1b441708157078e1d840e4815301f14f66a6d8cdca627015c90d872d26264f62a40c54d09e54f6624387ef1086015c796857d0b92185ca408d7ea627015c90d931293eb27d424353139c2a121c3f788430fd21cf43f3807900ae02f4796857d18ca09e49898007005e4c2427b8d18a627020c040825d102a336a876c43720a51cb60ef8ead017a1cb465e921d0b9202f46959313017a11dc21f9301095a43b4aaf8ce2a62702f469585c91a2e0fbc03c90d90e764bca876c18b2626523c00794bf10190dc606e8371296d1cb63968d7c993b436439d472da43a00ac396816d01021d043bb8477087a015c21484a7007610541fc90170b2616740b6854d08ee4c04261945b09e6))))) (q (q (q (ReplayFast.packedGroup 6 0x58fcb0e838f07162f8c1c6837728da080c0ff81eb07c2057c4ed87610d4628645008bf6a8db0e3c1c58605071a03b4a36964705ba5922a36d63f2c3a0e3c1c5860506ee0d44a36964b2c7951b65f1946d0782573ab26d64d07d9573eae7854cac9b0efc9c6563f871e0e2cb1f860506ee592e16695fcac9357dc068564380aa590ab23ca1313c128064f58a01028a2782b21c32b0662590ab22c45708ca182ab21d2c1015d59062358416ac7f0d44195813307d9276ea36963113b61512b1ec20307d90d9e1db8366919b2334013563b80d658ea9e2c45d278958ee0ff80d08157012c0554fbd9f7a58e61a4821b047958de1a49224ac6b0ac4b134b378042096a591cb230a2e2cdaadbd5b7019d58ceb1480949427284c512563188aa11642a245598ab2110c2cc562f83d658b61e081c8ac570efc1168760ac3f07acb0f4dff9bfe01246a8562988b6095ab13c21b07d558960ef8cf0ac4717bc4f356219e4a171250cca271432149c4f5518b8c1251a48c5561f878258623cdc41108aa11643cd561d8d3e0f0c3b0561b877e1a841178760ac3307147cbcf9702b5508e1159422ac2f1194012825aa84708c4a11552b805654aa509c5171425585602a82950155508e075942284430894110478b8f661e2ab09c0b510a158462d79532a45704f491550c780a204f4863560fab7e20c2a5ac44d009652d2b06c6d92541582e0b595f0ac1306148795281807e4eb28c6c02f231a46e2400c02d0866010495c92810fd21f9c3f587c70f9e1cd420392d100ca126407f8347100212d283bd28502da41da88dc0172235581e0919506a25f061c8975605806202d4049500b8f62402a815cf3f0e6a385c815560385264202110c221004d580612589f0abff1b2437f5355894e4d52082cfa5079e071c0e6908b020a0582afec5db04ad57ee72781931b9157e60818537039157de0c19592abeb0cac18e824aabe756342444197890a065c9535545897e11cc099854b0d26110c90d917b220a13c4254858d0d5a199c8de85092a8957c603c90a6abdf48cc936d26d257144c6015913125f14a4e3e39292a18300dc05a90c0a53f12b40b6929e9077059c41d873b268d3ede0c581671f6e4d1aaf6c04d212154f62a5850b2a7957ae01c8f6b08da11e491a53bba776121aaf4c0412501579e97f84672311579622c9234abc700840b155e1a37e423c356930aa46b0fdc91a91129ed7116c7b555df8a1e143485f55ddaa1205ac9b0522584360ac411d434f85ea0d3c19a500b876e3e2a5a5c37520152c169128b0516962c22aedc051088200d48948071099a1684aa455d9890649b48dc55d7a6ae46e2acec4970a3155de02b92b32a020342912c6e52b392c063868b00a183213c9124bc783a22f1a379c2a70de53f9e1508fe696f709b45bd4b5da8b64302433c86716b9486606e92188cfb19f4abb46bd87721af25d9c03317652146a5f8850a84b11e4a12547f809a51fa796c0571e59243605d890ca8c31784a304c1982863062650c4b119414d2634a9348a72311cc9c850f188f243c29bdc56126f557563648468a53f48a49d6873b253d2d365a6809caba7069c05f886aa2e7465c8be821522e518d621e8133094e18d27a8c0c71ea157469ab8f5cab9f134c2a455cd807604cc25390e6ab9703740bb850b030a0572ae4c44527c9571e0c9848724da489a938c03f24e24d02ae2c0c502fa00dc87f55c380f63cfc3bf800d2371570623e80b7257b427495e914aa3cb01448f253c18fbe4f02adfc3f126112f160b5818721aa1cec5e29282ab7b06fc1b99400ab1b1fa4ac687e6ab77061c52b55b98072476aadbc0b9014d3dae2ef911285c740bc029829d0c7a3dac17155b58f86004c8ed5281886a4a02ad9c62d1ee6422a290c1650a4156c62199188ab5f127c20855ad848e44eaa30c26528c156ae12f8eb0a23f005488f55a98dc60e8aad3c3c5074956961bd8258ab47189c1e68700ab43566c753559d960a2d2cace559f87960ab25a5c70d169556763848b0696971c3c5a54b018e122c02acdc25f1d2545060179141081546be0328e17235d20268ae816d242a2024000874525055666135854686e3143c1b85187892e461a9f0d3e10a51565e05380caab2b02fc0ef54298a160fe4a145593806e468aac8c0372b1f05f48d1558d8ec63cfc5e4558b80a210a42d08070ab1300bc1f7807909fa1dfc39d9508ab0f06f42a2558584be4f743a18741106e3da488384512489560e24b915cab0305ac869557f830e48ca7bcc17d1ef155f605e80489ef303047bc535d81fa4e249ae55799e4e4a4411e5577867a3c9aa6ac6990a9e53522ebc5d70ab555c615390ceaacb4f247ad553b815e0f2c05646bd8d7a0d92a94c17d019d430623b90c0aa1305ac0405503828631da94dd29b288153fe02b84770851052e3b1814a90cf00cc43354e5806e05f47b1486785ea0bec0978866896312c48248c2e9ec70bd417d8fc2989700cc7b144b19896304c2584b5f88862d7aa65c2f505f600dca814b5f8b1e170a258c4b118962d9421b802d16be2e6c96d8ffca92311bc8d352e583024b929e6c437090a49b487d484f85f20bec1fc93cc896300cc0a1884f09622f3a5d9c12f2999213e6258b5f028604bca66849705f60bd40788165109e10c461b92bb012e0c9c1928bb2909f) (ReplayFast.packedGroup 6 0x19bc2458810979f0a440534ba78cfa3ea49b4411f8a1214fa086c0ff023d041e0868106971f03fc08e4b6f81fe122c25b8fab02392ca633d9578964f57fc7e486088e6f2c9c027804d0e6d2c9e0378071048604a2536c43300910bee219937685ef0bdc17d850b26bd0be617c865b987e30a41f484b10bce196a2efc013243d0e862248a0c83c707cc056405d83c60e8402e825d0bbe19021d0d2db00b9078e609805d04ba078c17cc143187d078e1f483a080bb29b40f1805d05f24eac65046658056408a0f1c1e3209230fa32dc2650743199432d82f705ea1b8c1d041e394da017405e81e3164e30dc5b7901316512dbe0ef82e720262e6a593ca6d03c6017459390c896cb11dc02b93450b4a10b2594cc7718e62e8cab58b6e964f02e405f872d1831146e432903c80bb30fc02e94e502850176536805d0962050c61782e71735017659381e30962172462b8b6500ba2e6c01586d920450176258805d0aba4eea02ec3270652146c88a805c964f050c85b8a6c83c7078c6294b238e1225b2403c02b0106201c1ad4b138bfa1c244b54abf886e4ea2536cc3f03c629b254ec2f505f6312a536c4b10bce19024fcc281221d278e44f89db8e1a226a2efcbed1705078e31e81e30bbe2fb45fe4833890e3f8c29545df97da177c5d68b7d17b240f401f873b1e7e20ca2efc5df171e2d4c01f935710670be417b8c0b1ead177e17c82f7208209e42ef8b9716ad177e81e873b1e7e41845e741e38c7218f42ef803117fa49240259161297e02d4a81901927ae078c85547619066121a2efc03325760be417b904117da09e461f85df174e4f6c5c745dfa5c6050c17a82fb191d123e29d83cf02161c0c33184c686a31f0c009843f222e116c2ef84110826123c85f422d886e00b401f8485254e4d649d487e704360d1c79f822d2449094e21a803f090a4a9c9ac92650fce086c1a38f3f047608b604c878102bf0eec07e8fa281d710dc9ac40e586a2057c4ed80eb01ca094c11681ff065e0fb2129c25313b604dc0ff80e501d6057c1e88111045a01fc55f425393b60b74076825313c6057c347838b071a0e3c3b0865f0d3e27e45e18a6f14b62d0428b8b2694b72cf43848b3e93bb2bac0a28a9c93b7094c1c6838f01da591a3b0c0eb01ca057c116c68f07160ddc17a822d0ec20efc9c6906304ae15ec2abc45b0bca444a1efc6d120bd094e09b855706a2080c4ed824106a2155c0af820313b60f7c16280eb07160ddc272825309ba1a3c3b0865f14d9094e1c7838b04060d440af85570b5e51a47e8837704a60fb416295fc8aaf0d441c582030aae283c4ee83772bf92776075838b06a2080c26e8557141e057c347837709ca418c536479b8a16544a2abc4e501d6080c26e815f0d1e0d448f089dd07da0f041e18a5b0aae2c4c2bd84d30f352c4e1a8820323c259344eec0e505ea0e3c1c5815f0d1e13741ef84d30ec22774a118a5a958718fc2bd4a6d84ae15ec22d841094b7278c2e14a2990aa27ea50ac3bf05960fb2507c3bf059a0fb24fdc3490d4d27e6afb85470af5278e4f1838b02be03b407284d701d613a41bb9629071e1a3c2d5869d07160ddc17a918b0822418c2bd49e385ea0e3c1c5815f0d1e1a742d580ed01ca135c4ee80eb06a20efcb1592c093bb0fdc1fe8457231615ea4ecc6cb1ec1057e076815e8cab364c36c8d8e844b05a4add415f871a0e2c1a880eb13b208940af81ff06ee0fb41df963282bf0e2c1c680eb044a025422b89d914da10540af82d70caa2b0a129c3c10786573a112c9d914da0e341c7835113f208944f18252844b03ac5368415044a27746bc49e383fe139c09b85c505ba03424eec15f14da27640ff835113f227744f189e705ba27ea4f1c38b071a0e3c52d85ef1626100459449dd844a2e7c1a889d913f207fc1128a6d02be279c1ef82dd0ec216fc2c88593026e36e46d281df0191276653680eb082a0394112815f07160e341bb838f06a20bd40478c2113c62e7c5918a1513b2283c4ee85ef02d2358250acd591b3605a4b1189d893c70e341c789e3142a145c5144c21984203ac1c5838d011e08946b34c21871a0e3c101964696474ffca89961f212a117c2319642958729b41ef82d705ba1d84a1185be940300c4047473982da1ce24fcc1ff00d20b5c4ed49e781a24924066422593ce2b0c536815f07160ddc1a880eb01ca27e403482d7044927e61c5837713f217042e2961b210219024fcc2f507be0b7450049e794da057c1c5838d06ee0e3c1a88b230406276409b84d301d6039420a89e702da49fc9ff83c12c3e4d144fc825f1caa395c67589fd9e6239624fcc22d1841279e4f389e313ba17bc75349d993fa276428b89f89e6310cc8294b23871a0e3cb234ac3871e0e3427396470d3a0e2c1bb80eb01ca2c8c1ef8ac2964704dc0ff807f01a129b61c6838f09ca591c53680eb071603941bb83df05ae0b7493c8ac3845a1d8255fcc0116d241dc5cf4a6d87160e341bb835114da07fc07583ed077e58ccb1d4a6d871e13941c69646942f029c7684253964629b2116ca17042608b412942258496089450b4a5b94b62b0c28b8abe97ef0c44a894a1784264ed412c4a0194021712507ca17145210045074a198b8a17042c5864094033cc42dd49dbabea0fb20f5c3bf07d9057e09b815e80cf033403380b282bf)) (q (ReplayFast.packedGroup 6 0xf9c08b86cb0116568c30f846705ba297c1c8837907164c7c59b80f08ed74fd44ee4759a37a10b2312c69b06321ffc25c461f87861a7c02e816f0c4a4ec22ffc34b2879114e0a290aa876b4244227930a82df478c059411785ba0f0c1c583910726045c04580a1040a297c0b78a3314ae29cc53089dd20161e620b7c0a1040a0744045811705ba0f0c52f839307220de41c580f502de28dc5428a9f15060cf433b89dd0d6e2a043cc87a11f4e0ed43d8872510ae24d47f8416f85ba0f0c52f838b072203d424b80a1040a074408b8393076e05140b78a5115be26bc4d680fd0bfe1dbc3da819f06ce13dc35f84528bff0cf429ec759023505be08b814505ba0f0c52f838b014208140e8856d0f6a1ee43ce876b02de01fc29e8a3f0cee0c0a29ec1170d6e0b741e18a5f07160e4407a80a10a7a074407e90ab0a463e0c30f85ff094e11c24eec33d27e524d608d80ff1532132c35389dc8a7b0b741e18a5f2a050c3e0a29576814309ac16e808b019a29f43138f2e81170e441bc83c305ba07bc1f68321061e0284b0c9077004614e430f808b01990286187862703de0f0c16e83ed0642297c1c8837907161a7c050853d0e0614e449a95030c3d24d604580d129420d5418f805d287514f631386cb0dee2912187c3c305ba297c1c8838b0e02540c187411787860b7408b81ef07da0c7c29e862701460ab229ec53d022e07bc1e182dd07da0cdc190839106f20e2c51d86cb126a3e0c522c1c902c2290e0109040926b0b741e1811703de0fb429e833706f20e2c37b830f1f7224d251dc7030a6e3ee4568453d87860b7408b81ef07da0d641bc853d0e0614dc575453d87860b7408b81ef07da0cdc1ac838b06f22b541c98af70cee297c1c88f270f3220844aa835515520c7c19086610d961b24a728af1061e183c37b861f105e07340e4808b15da02840b080d10b5a0054039430f8d921b2c16e8f830a7a51c208bc39307220de416e83c3071628ec521830f15aa2a345328af705da0cf40e980fd27e61e643d08725022e017c52286610d961b245418ac9062e2bc431092ad29ca0c7c11886411f66540413b80ca95070b743138a7d84da1902522d5a30e022b243108af1062f1a6456b430f94860e4c1bc838b148a16ac2db85b515160c5c18780fd150629f45438a89154b01845944a8b86b216d42db85ab05ba3ecc10281d115a22a945538a8b0cf619dc5774aa7867a2a9c5714aa5867a2a94553cfaf27f12a2e19e821d00c255e2522c5b70b6a168c5538ae515a62a2c579806101fa495a521c37905ba0f0c52f8a3b148a0d647d98205148528ee1e182dd14be28ea56bc21f02bd297e0ff8f4e94770de41c58a5f067e0d2c51d4a5f87260e441bc838b14be2b5c7dc8a3a95af2b5c7dc8a8295af074c07e8fd315ad297e1808a5e9fa719c47e94ad795ae19aca3686a6aaef03f485555038046006407854e58c424ab42cc83f908e651c623485ff0c8151b67e0811aa7eb4fd43cc543383964ad2a11c6a1045e0cd29f5c62d045e18ca9edd58d090d4f5e2ea86390c5945c627984eb0d5645c2907c1032c5d191687d8281241d15ae7f3943a8acf159c322856aa76b13048484fdf8d463f7a9c2c76122454d2e9f58486a4bb13dc14e847d269614b40c280b3007a49729a5c80f26954da60179374a6bf0dbc1d252f18366082a96dc63f0c094b0659d8b3d0e1e2bf22cac4450b2a4eba955d22b254b06b4a19527b8c724a927a0cf3f0b921dfc0068f5a968b1a8c350842496874dd47a08f5a96072d0c5a2870f16053e267c480f2a4f3569404a518b877e096a8b0d1150c1144d61c08258a24b17f44b351158dbe1b8482f510f89ee1b6428c50c984260a7ca03483988de00dc0bb8f751072033a859c21f0c2a3f82855c3b71fe2067c3b8c7710f7141de1e081cca093086c15a823aa07f05d45bd50198dd242f430e84510afa14a42569548907309d480647378c7a091c06390b30e6d1d1612f91e9106220e479f87451eb600049ba4fe380764e148794fdd854e55da7d5c43726353cee06e8177006e4a4a60ac1772b25214605d88508dbb176c23784688adb1adc1b344958332277c2818f3a8297052c3a4441784aa095c10a836f228907ae0f5825f1cbd07ae12e84170aea0abc72b8e5b092a1b740b28c0124a2176c2b9856d0cce0dbc36f8257074e0e941a681ea8dbb4b8c96644958bb6157424a86dd182a3f9421b8cea892b0db428680e304b2058400e8165092930562ae80df0dba3f9424a843100a2396224ac02f259a3f9439f842f08621f2472c840b097a109c24b845f09292f2e5e5945b1829128ea389344882f09742ed84170c1611ac72d8e57005e121c3f4873d0102059496c927e882f097437086df0da6300492885db14ea384c36e84fd094609641b0913f09fa0014014802f2286395c79e846b082e200c82c44a39802005c10a8667227e00bc72b846b0946105a53ac36d04b208545fb4a7194e21c3453a422984520ab27d4c2810dd218726c9d53b0391165e02d85970851323e237826f2c0920d627b91230db249ec41a4c738fde121a629c2812249312e365863285c711f41714c37848e030c89d4c21a5e202b2609c03b0bb644d4235857508265904303860b0946169436f903e981701ec3bf4bfd868a19bc0eb8fdd2555019e03380d097b3) (q (ReplayFast.packedGroup 6 0x2bce483870b12112bc634f86c120bd2bbe2328457222a09b43054aed88ca11743f98355141e18da1d3c7f303f20e9a490c97f13021c244c147a18f422482573cae7120d2b9657289c295d70b3c8fc4ae791ea1c3c4824ae593821c3c4b24ae392b625fc3878980951b070431f8a8d24aa2a22546c46508ae09cc304869d0d3e2a3456fc9cf138e1c344b34a8d86fa2a3256bc2d1112d2b564e589c70e1e259a568c89d03f626c254cc9cf0e1a271a546c465004a09a412c4a8b939e1c2c4e546a980c222e20e0c3f7151607046cf8a8d1a3e2a6456890a91ded070656a8ec715ae2a6454686a91516070456f863f1d3e034443c81eb24c23af256fc4650d52115c3048c5718b6445256ac3f71d562b5c56a8a8d07f2553c8294adb832646c256bca8b1b092b565458d851d3e2a343548a8b0382097c0688878951b0fe475a8ebd151607045468d7500f20fdc73c8c2502862b54709816b214d2a365458d851d7a49845464ad58032008c09b817906e2465c82f4ad386aa0b1251dc0250032007c011905c8d531aa454583f91b522a3400c8023147636c495c8f890fd6044409b87352886331251dc497151a1aa454583f91b522f0c5e081c11b624ae425487e920be41541b88d65147649f2354c6a915a6125c23180190046544c0bc837f01f11aa63548ad504ba2a34998873d0fd24ae472646a98d52125c569ca8d04ba4cc439f87c926fa2b4c1fc954f04da4922354c01900463e24546825d26621d043bb86a915a62b54017873f0e6a04449a981670222118c00f845d03b63edc0c280b315ae40ec09b8b8d024e04e48444ad7826e34da56aca8d0032008c1fc8ad515ae125c7c481372a9d2b5e35483f902da2a34569825d26621d047b4915d1e1e2b5c72284fd26d52b5e0de8a6095ab0fe47848a8d04ba3ffa569c3f915a6381c7848c99192e1aa412e8a8d26621cf43f487410eee1cec79e8f3f0032007c244816d15aa2f24217954f1e1e39145308185037206fc8fe81da95ab1aa40b683f915a6381c12e8a8d26621d043bb80190046064c41d880903b6391424b811129352b4e354825d151a4cc439d8f3f005e2b4c8d99233030a2984ab38e4c95a7097454693310e7a1fa495c8e0c94c3118c53046a984ba07043548e8895a30fdc5458d9f038205b473c4acd844e1662354ca8b03820fdc6ba8e790d523ffa564c38904b12af63a492930e952ab68fd895c94e711945394a9f830a242a545c18308ae00649e346a983820fdc1fc8e81086239e20e0c6a9155a02dc1fc8a8d03822a7c5458dea955b07046c24a9faa9e03046d884311b512a2e0e08d850d5203046858a99151a3af45458a9f1d3e2aa601693a9154f08dc11c802d1f56101c2048047214a512494d92a70fce1fac34c882f04fa3cfc3e7873529f620ac87190ac95172a7c74f8a8b21f63cfc3f384851d792a2e54f8e9f03822a343548a8b1eba3cfc3f392b91a6203046d84a9f83821aa40628d84952f057c3c0823a83832a3435483f9152e025c0e080c72a9e01220e0ca97151a11942318457004a117474f8a99154e2a7c0b292cd0e763cfc7a28f5d04f23c740e09050953f2a9c54f8a971532011c74f8a8d005e11942318457004a11740118aa9259a46c439d81851e7e05747a28f5d1c9a09e478e819920a2095478b854b06f2082a554caa7195232ac54f80190046465c82f816b06e23932553ca9f15322a3400c80232be22a9c0b290e8954f10c40178be4953f01fc54b8097266a1aa254cc3f91d692a5e54b8a8d005e1aa41fc8deb0176029caa78ebd18b6315c7ff825d222a54bcb224a9780fe2a3435483f707f2031c05f954f1bfd2a361fb8eaa8d530fdc3548eaa9513119422b827322c11aa63548e9f08ae006490086a9151a2a2454b8e9f0092361254bc6a91d3e007c22e8f54951b1aa474f801f08ba0fe45468db1152e3d540244a97a16e553a546c6a91d3e115c00c92009517115c1fc8da9223a34a2544c3f707f22a2454646a987ee0fe45458ebd0d522a36aa78eef086a347a354c88703a2009400c801f004604cc4388a9710ee2a341a386a902312a5e2dc8896951b21c444380250032007c011887704722a3407f811b0d531d7c42f86a91136138c82e4a8d910e009400c801f0046222c267905c95172a2422788869513006400f913c950f11ec8344a8586423fb2541c05107c52a060c2903e94e7009412c4a6582ea295a530c02302ba0e140b14a57834e2dea528c36d04da4b5a0d5c17503564192526c02d086e4002522d3c91eb928fe91e8f8e947735940b48d748f2b097c4fc828100021e5251bc2a50bc20da412d49af887e445a4d6cff520aa1b64a9c9106926b32dc8298d068fe70d5416c8fb28f4324c4387892e8f3b142c23d95868f0714dc2a6466f8cde1a9a30fc0fd07623e8a17fc48b171e1fcc24e42c186b21e8417f861f159a0efc16083ec8c3f0bfc3d0879d149a0d6430f8aad068e2c7c2d585a305a62c6458d83ed06f20e2c1e08ae715b62a5c17793f9062e1e6217fc61f05fd0b161df82c507d90bfe1ac87a1157a1e745268aad068e2c7c2d58a0f0b462c645668b1b244a0bfc2a787831642202c33985ef0ac91ee633b87b91e4d0bfe1a3838f15b60bfc3dcd29124491e86508820516291e762738b148c3f16dc58f41178896409a045c3c30142) (ReplayFast.packedGroup 6 0xe5c54c894503c6235c4dd867b120e2b5c27389b095af22e456b84cb133a03fc26f83d325892b5e00c80231f11235e1fe83f711ad2a662db89ca8f3f16ac4e545699142078c1fe83f70f3e15a446bc6810af51e7e2328025226915a646489bb08ca00944a2867b1e521e7c40c89cb04aa188c4e1854f0ad1232645081e308ca009433f86e30d8e0e7412c48a19142235446588c189ce008c00c88bd89b603ca450c37d1186078c0e083450e1e1c3446b88cb11b24adc7a186890d1622f446388c117fa228454c854d0a4614cc82288c89533232c10088728c03271c4e7870913950df6300837d1236119401295a5151a2a643004a8d88ca009445f491b87160e443d1c019004603c410189a88c03119401287a304aa0df430082cb112d1e8e300837d15ad1aa616883308c030064011860107220e2c1bc86a9212e0fb2354c465004a462a300c465004a18041f683bf04a918061a6835708ca009400c8023042209621bec46508ae009400c837d24f209ac1bec37d0032008c5468a0f06ae0d343d1837d151a283c1a6835703c61aa42b981c10c022464591891b0e124f0c48e4b2380322bde0118b22951b0df42b9801f08ba2a3405780b307820fb4191831f06aa2bda591c39501e12bde02e8019003e50ec0684af386f2096a546c37d0d5215cc0e08b1907220e2c1c980cd15191aa61be8465004a0d6450786a905a60952354c37d06b2283c232802515ee0fb2300c3f70c010df65798465004a0df457986a903c60fdc3008879040a244a58cc46528551aa622b80190d512c4e07e8ba695e70e2c1c88a9895df189c12d4a998032008c7e14a8d8032008c44d889d0e12227c47dc0f106ae3eca405c5371f49182600c802301e2137407c4601ab4235e22b9c2d308ca00941bec2cd04a90cc650a8254861b0704232802504aa096450a862706fa0d6447941e3861a2a341fd860900ba18e430081e316320efc156826d11f60cc454c964483c71804405860900ba0c3454681c107fa0fec47d8379077a59142b98f9111e6078c1f6832315330dbc7ed48fb88ca0094136825891e726ac4d987091361078e00f845d040a078a45fc37704b10c3e47188cb129e0c3c458480b8c12017434e911511e6182623284570c0209b430447a3872203c2354c09503f2024a186c26d061a07044b3805d08ca0fdc01282590d5230cc57746a987fa0fec2d585f90ae625a44b58f911645188e1fe83f90c463caa2d8c95b0d5216c456a47538d522b542d8897c8d5316b42d58ae2861b0fdc546830d1d250f4e3548980861b07041fb83db1cae0c3415b86010bce07043d18a8b117e24042da85a30b560f4c2b1c9b10e1626ca1e9c56303e20f4a2b1c89d0e16227a1e9c3d307b60d0411a83f70032007c2b1889d13aa26044e188eb04021a5c10e88b900e6018407e8b6d2329158e1e98341046a0fdc00c801f0e16227c4c189c5137a23b41008699043a19cc2a788bb00e6158c03080fd10162db43a947a3861a18041e8823503821194231845707fa0fdc00c83fb003e008c3d1860315aa225c2b985b11f2225f44d4895303f607c410088d302ba239c45a8073028a018466f47a38c020c3431c87a311e716ac13696448f4707041ed82b507a20ff41fc87a10c56568c9f78ae50d5e1b34291821d0f462cdc3878d290a66226c4aa88e9133607ec080845311a91e8e4e8889d12ae26c40fd81f10402235c47587a31171236e59b89b0917f1c34703891c8c030fdc6178bc8861b179c1fb88db061a1a744799114861b0c3446d8b1907fa0fe430088bf255e18ac1e685bb2546148c4e3834513523d0c29988e7133204043fb84d9131922fe300830d11b62c642f381c107fa0fe445f805d0c723cac47d8905138216e44bf911507ee0fe43518c750836266a47dc3450e1a26f44e2866d0a9e4d0a45fc46508ae181c70389c68c030c3446d81c10bf22a6446d86010ae611941fe802507f63e4412c430d91b622fc47a88fb184a25a42f389670bf216e42d3896112c6256c4b2866d0a9e158c40b880b1042215c33686a7061a0d2c2c388ab0836134c4af48fb917e449446dcb19117e179c0e088db192e31dc56a86390b5e16e42d38ae315ca23ec589896312d632649f786730a9e237c291856312c2205c2998f8112be106c08084b891f7070446d8c77192e23ec703890193a61c2c4e848fb91b6070445f8c7715aa16bc02e869f15dd236e58c88bf0bce07041fe83f911ea241c5738af30c56240c47e89010c7216d42d5933b27de23dc47f88db0a4614cc339854f11f6158c20d8101102e3e0425c4b1392d225b458989669c0f1c3c38689d50bfa273a6ffc3cf1efd34a60e08b370e1e1c2c99d89d2993307044b589690e1225b499d896098ef119422b85b70b66180a45fc8bf18ee09b464bc46508ae18242d7964498ef11940128c5786fa0e4c12c4c2588ca115c2db85b30c0d22fe1fb88bf120601745e4cc33222923ce2588c76917f2a340e08907120618e45e489050e12242447e83c30e021c1499d86af0d9a148c29988db11e623ec08088bf069a23c491792b4917f3ecc0e881fd08a622fa5e4c903120e119422b85ab0c160e4445f851711fa136c47c4b8f92060d544b34b8d83f6226a59bc70f13552c8645b870f11552c6e05781ef01652c66232802504da095257bc3bd04b5)))) (q (q (ReplayFast.packedGroup 6 0xff41fc80ed031a079c0f688cb0ac626a431585ab134626842db88fd068208742da8975164613844588061165203bc49e41ed83ce03b40c681e309b608fc0fb84e30c460b0c26883cd0c4e568c99d87050d5e1b3429184e70b6e0a1c0f683b10a7a23e44c588af130a0b244a6453d880223fc4da88b3132e2544164c341043a03fc20d82ef0c490a1e47b896f12ee22b44b8894b12f20d0410e867501fe1a6c24582ef075a3d2a0fbc23f03c622840fb423f83820f441fe83fb0b661a042ce84e70b562a2c4c68903116a26fc2688f9106821a6410e899912a6122c07f82ef075a0c643ff84b708361d4a0f3c0ed031a07040f181e7047e136c16482871516138c2d582c2850f078c232845d09a2202c99d8c250d5e139c27182870b3a16ac31842878c1e0a1c4be88f712de25dc4b8894b0c4219d424582ef075f53544bc42879142188419c8401125223fc4da88b3132e0a1c4a84339924a23e44c588af130a2534143c2b50d32018407f82868593138c2db8a9912f90b0e4c189bd0802264a11fc1c107f2158c4d48927091e26542db89a911fa0d0410d82b50b4616ac2da89a3134225d4591841b09c2161c458882b0f0e08fa0f3c0ed031a079c4d4892711c616dc47e82b5038226a42b183fd07f6168c2da89a312ea1a6459184e10d0622c47c880fd00c2253c143c2ef23a1079e076818d050e16dc076818d09b60a1c0f385ab09c6078c2d182c3131224a4472897711fe26d426882b30682086c4cb81010916106c25b84e70ffa22cc3c2823e858719cc2f782c308020b22161c8f712460b0c4bc42c9924a23e44c582c385660d0410d854f25190a1e0c681c107fa0fec545892d11ce136c26883af131a266434d8287136e16cc340890309ce3e441a0821b056a22d44a981d705de187c3df428783c610040fbc4e312f9079e076818d03c6009400c801f0046138c0f388c50b56233420084db118d079e076818d09c6007c22e80b303ce0a1c2db81f6850f243c143888683ef136c0f181f7111210042d5888e83ef138c0f181f705aa0aee2d584db122a100448841f78032007c5fe80ce83db239420088e083cf07ec43e81fb10ea03b40c684e303ee07ec0e8888710e203f42db887700c2086c15a8f9a831b070438783d1003e117446a8ad511b624040f3818d12aa1b34ad180b303da24645c6889b050f0b5404480cc83db11940129402831b079c0e083d10e1e1adc0f68b21031a0ce40738942831b07043b688db06c20f44480853d15aa06341438919058629f2143c465004a097412c418d8eda236c0fb82ef11d20ec41e88ad507fa11741fc87a111360b2448c82b305761ed43db87b30f1e1f041ee818d042e087c2cc8ae4831b1dec0c682868edb236c0fb88e9076224041e88ad508ba183c310862715ca1e8410f889b0592246415982bb0f160a22164c2d50112019a0f6c6b705de0f440e0870f11b6240429e81e711d20ec456a834303ae03f40f6877b03430684310862715ca087c3d041a1842e070456a83fd07f21664572821f043a1e8457383cd27de0b2429182ad012e06843b883648a7b070456a83fd07f21a6434d8ae5133618842cc853306561c120f6c1c10e1e079c47483b10f6a3e2a0f3c1c11202236c0f3878281db070438783d10032008c0b28c9715aa236c48080ed01e222dc0798bc9068607644aa82ef075a07b447483cf1a52132429b92ad0c4e266c5728b2f0f4203fc10f8fa083db03f42b6853d0f6903b60b281c1192e236c4808ba707a22b5438781ed11d2075470383b101da13344a18c7713360bb419c93f312aa1a6c08087991f4e1b347d28fa30eda1f04ad1852303420f7413d87a09c0f145c4c74c97992e138427384e9164625d264bc16503820ff400c83fb0046465c07984db09be132c2b189a911623fcc4ca8f910b460d0c0ec88fd0d3603fc4a789a3043a046c17783ad1f3d31de0b280190046250c078833927e61e643d8856d11d207b61e781ed2bf130961e78f3297fb139c0394b2383c62b5e4d489870b562b2620089a09533078c2d985b7114326dc200898c86fb158c4b041e386fa119401281e3072f0e0c450437d86fa0e5c0b288c18032008c1d2c0f909c203c20f1c37d072e05940f181c107ee006400f802307f20e944d485b70b4616d4564807301e6132c46088b9133a26044838a9913852b261be81e30382135c4d888c195ae26544ba841b13450e961be839702ca23021bec37d074a0704591896b03c62b22464c4dd11550e961cb816503822c8c46d8609072e05940e08b2312020df456a81e317920e9446489011792585a577c465004a2bba5e4c3fd07f60c247c84ba788c6008c0b0880b02b92406480870f0e1a2752591cb2307062b425b6c20111052cde34f86c100ba417a591c39702ca006401180f90d120df40f181c10dc6182436085698ad22582568c465004a22861cc82588ad326cc38689aa872f22841cb846506fa2b442b4896a872f2b441cb4ad787ee0fe436c8eea95a3078c0e08ac987ee1b647534a9980c23e121cbc465072e22842b4c39d004a2b221cbc397114207044e8870d13aa0df456a8465004a15a412a8465004a568c366825891930b0c9e1467b803e117405680af0c4e4cea2b4c1c106fa2b540f18465004a2b4444e808905aa0334320838523050e5e45088c90ad2) (q (ReplayFast.packedGroup 6 0x25a40e08ad503c610044b185af15ce27ec42d878503ee039c45541f783822b542d78ae703ee03b44b4834900c208f2101c0ed12ce16d44ad80ed03c616ac4b1840112ba136c4b041fd81da07f41018960861f16ac4b181e309c2257420084e912b5080e07681fd076e07f4076830f09b62db42f741fd861e0e940fe802309b6006410180f2874b0c3c00c8023077e114c1c8838b0749114e0c68465004a096414389b2877f1194012891b04b20dec2328025117e1e8a187c30f0a6a15b41df818d08a628ea2b6c2dd040a26a229ac30f038203b456a85350c7a326229ac0ed077e258429a818d01da18044b6430f831a03b4187896d12c215b4300c54b1f4915b6076830f12c215b40f888828adb03b418783bf12c214d60e881a1076f07ec44141a181da237c4a486b712c2230c1b387b50a2e257446483b705de0634076896d03822b5407e81a1266d0c3e0e083bf03a206340128019003e008c29a816508a623cc4d4905d078607bc52f88e311620a1c4a782ef0d6e0edc2b6830f0f6a148c99b8f83255a189c4d1821f124d114e29a81d103e60814101889710ea227c4388453050e2202229c0fd0786225c17786b7076e0d9c22987b50a464cdc7c192ad0c4e224410f887c8a6b14d40fe820510e514d60128019003e008c46581f920b90efe07689690a6a26aa143c465004a1b341bc81e7ab4609520c6c0ed03821b940c688f30c02079c3848969050e0efc29ac20511350efe0e087090b120efc1de801900460fb41bd9096877f070438489430d621a5c2328463004a008c4aa83b90b1229cc1c888d502c20efc4828355141e096a1dfca850cee0cec1df892f043614d41f683c111d20d9c98987b48a6b0bb418e8357116e4fcc3cc815f0a6a3e8a1dfc33b05da0efc3118a0f13820d5c10e88b727e61e643d88fa306ce14d607f88e9133614d40e44287831a03b40e081e70e1225a4372860111e61194012834d050e283c1bb825a8b130b7444d428783821c240e881f3040607f447488b711aa03f4143837712a90a1e35884530a4e266c28b84c9131d079e0e0818d0dca23cc0768019004625ac143860d09ca079c0fe80f283cf03b44b581e7071a16240e0818d0dca1804076896b03ce0d3450788f30c1a118c00f845d00461534267854907820fb41bb82dd015e58622c4c1c1031a1b9430080ed12d61624542460d850e2644076896b03ce0d340e0818d0dca180402e88f303c60ff41fb8921080226ec3478563071a17bc561963c8bdf006401180f2850f0634076896b03821b9430082870b130b7444e42878dca07040c6860100ba03b44b581e70d22158c479834d050e0fb22b1c46508c60cbc1de83de87a70f04aa94287840a22720f3c18d13a207043728601128a0cfc33881e70b5e072c4dd41e7920e06344a281e713762744338833f0397072ca1e41e783ce26440c689d1128a19c419f82ed03821b9430088f30b3616b44e18921043a1a5c26e84c90d4e22e44ce885501fe106c4108fa30dd616220f3c18d13a22514338833f01da25ac0e086e50c0223cc0f1828713861a9c42a88210ac6241c10e85ef0b5a24840f3843307a622742c483570406285430a89308bdf274419f86710d4e215c7d385c109ca19f445c456383820634372860103c616bc2dc89bb08022482143c18d03821b9430081e30b360a1a1bec20507d90a1e4dd84010b4a26020f3c18d13a219c44fd885b0f0a0cfc306418d831a079c4d4837d09b60a1a1bec1e71352136c4c681e31282134427184e7133225f445a88a1067a16cc2ce8903137e018420d8b6e83cf16d42d581e71376078c4c0840106fa26c20f3c5ab031a079c4d084db050e139c26d83b18032008c07b41e78b6a0704372869708c6006400f845d07f2079c164837d130e138426588b10b6e265429f85a311fa01cc07f89a300c20d1c20d821d270e2dcc691882b0dda1eba1bec4e709b613444c2837d0b6e23e21bec8af0032007c1fc823500c201cc680841b0b46262a164c97509b625ba0f3c18d03c6125c20089750b4616dc4bc88f7050e24e40f384d112e1079e19d81e3080219cc358848b03ce1c9c79342878032008c273823f871a03ca0f3c54f0d2e194c17682ef12720ddc4a5418d8dca03b40f181c106fa136c4b3895d0b56138c4b1840112b503b60f181c107a203b4372870b06fa240454584e309b616ac4c08991080226ea076c0ed13aa07040c683d113a20d140f389bb0cda08fc37781ec847f03b44ea81c1031a236c1e889d1068a079c4dd823f15c6133c4ce866d0d2a4cec1e488eb12ae0ec417781010f4a070456a81f70b722b9a11fc9d103c607042008991287a215442f88211f0207b499d88eb0792255c11f84c9133908fe34a81012712085e0e083fd07f2085c2cc8ae5043e106c3d084b90a464fba0f6cad50c1e189c31087a115ca087c7f041e7847e07041e8818d01da275456a859b15ca236c4e8834503ce07b457381f715c60f3431395a30e0a4cec36685230a6623ac4ab899d07620bbc20d81010c4908fe0e083d1031a03b44ea89d103da2b9c3d0834520920d143c087870f62217c35383fd07f6190c3348f371f22255a0fbcad5043a086c57286230f4107b60e085af15a9079e0c681c107a216b456a418d81da1e7c07689bb03c626c427189810802136c4c840ed8382) (ReplayFast.packedGroup 6 0xc044a3410581de039c0fe818d03c60064011810511da0f041018a8507da0714053909b01ce07f41f6832301de0174232846308ae0fec1c8837b0da2455a101c2dd113d041607780e703fa041414382c12c2d041616e88750c7a4cea077c0e501ce07f40c6801f139e133c16286951332080c15780ef12820ddc1c6895311a62e9c17784e5116a0d2c07f81d311ce4cec29b860f020a025c817829d05ae24b4481821b0515074e0e981451c2503be07280ef09ca22d2077c0ef058908f605380ce81cb039411e82c583da271a11fc2d104a908f6073818d03da03944e783fd07f219ac101823d12060d2435388550f6208fc974892c847f225c16889170f723e344a0837712a508f607381fd031a273c076866b12fa080c157823d08ca009416291f8847b0ff41fc8357171e22d4961821b043a24b431589be8407039c0c689cf078607f41f68357069a22d44a080ef85da4ad2072c1ed01ce07f40c681e300ba03941aa82d90fe6169c16283ed13a6271449983c1077a158c34a866b043e23b44ac85af05861a444a3833f26ba0c3a072c1ed01ce07f411f80e501de2414101866b1f660cdc1ab834d11460c6447840ef81de25fc1a4888705ba022c7d982c1121e0d3449187b9127103be2cd83c30d3e01740f18025003e08f41ab84d3141e3ecc11982af05ba0cd4081889b0cd61374077833b1f0228a219dcfbf0866222c43a8847111108f62cd823d116e0d1c2c48465004a3ecc160834d125e250c3dc8af3123108f600c801f00e611743358349067609e410d83a51f660d341d886a710ae3e9c1db823d019d0ede4ee887e87630d3445487b9114a028443843a5855e0b749618870867719ac19d82af059a229c495821d25850cee1a4866b1f660d34160891f0632229a160cfb3063e119401295a30c4e1b346428259014219ea072c23f03da039c0fe818d0382274c49089090cd60d240728947058224cc507835711760c6635382ed90ae3e9c4ee42c1831a08fc0e081ed12422424072894713a60d2433580e703fa078c10d82c106ae0bb41f682d30f722472176c3490d2a0f041de88ed12b2134c4cf89fb02024e2442f42c19212086c00c801f117601cc96182af0562227c48e80d10bf656da072c18d03da274c335805d01ce07f42328463069a0ddc3478a0f0da2158c499905f07da086c19982af01ca4b0c45d423f83da039c0fe818d03c6070411f89d3058626f449089090582283c49982ed061f137445d42ed8bfe01847de42c1937a274c4848357117617fc030885b0b821e143119639126508fe1608019003e039c0fe81ed047e0d5c03981e305da022c06896452b6d0bb611f834d11360c0443f42c18ae6039a11fca0f1f660b4c16e889b10ee21e443e866b2c6908f63c180b283ef223c4438401111107b60f680e7031a273c0fb84e10d0608f41fd83fd1f2211940128019004603c41c88258847b0fec1fe86831f221194012838b04b107de0f681f712fa07f40738359031a273c7d9869d055e0be454488d71142078a10bcac9130d07de27480e709be07b400c802303ee08fc4a041f785fa0ec20f6c0e703fa063400c802303ee085c17e823d058213a40f6423d86b23ecc16e85b5110d085e0738359042e16d411e41f781ce0d6421781f7042e08f62d5805d0d3a039c0c681e308ca118c16189470d060ddc1ef421781ce07f45078465004a47e47d941f7885e039c1ac81fd141e16ac0c681e303ee125c20082c312523ecc3f982d311fe085c48a41f7885e039c1ac81fd141e16ac0c681e303ee138416189251f661fcc16988f91222085e19d87b883ef039c1ac81fd141e06342db81f71176229c4518fb306761ee416988a483ef0cf4073835903fa283c2d5818d0b6e168c10b81f7137a24a47d987b905a6245210bc9091f66080e16e887683ef0cf40308b2901df086c10e892a81cf03b4073893701de259c2d585a3061e258c4b288ab067a07dc2db88f5043a2a920fbc0ed01de259c18780e70032008c4ad81ed89be03da077c0ed03fa2584077854c8343066470940ef81da07044b080e7126e19dc0c6896d0a4614cc29b895f11be040407788ab03422b8c0fb881d03d907de0768969067e1c8c3fc41ed89b225720d0c0ed12d20bb419f81a1129207b43ff885d256907b6076896902021a540e08ad5031a25b425c841b12ca4d7431082168343040407689690d2a070456a818d12da0ff41fd86cd1f220f24ad1860f0c421e8457283bb043e1df418c88270ffe3f8440e89630d1a2572077c0ed031a25b44b489610a66257c29b88df0202148c0738937067e13743fb895c81cf0634076896d0d3e0ff41fd82f5040625a4335896101ce230c077905f1f221abc4a481ed12be07dc291853711be06841b3810103a61ed445587fb09ba20744ae41f781da07f42a6896083db0fec1fe818d01da25b40778f91040625a4335896101ce230c1fc848f09a6237c0d081d3115503be076820312d219ac4b080e711861a4428b895c81cf03b40e0818d12da03bc4ae80e715c6133c4af81f70cae1a3c612896311be0404076896903822b540c6896d0b722b9c1a486a70fee2154291882103da1bfa0fbc96915c6133c4af869515aa0bd434f83fd07f6417c7c886af12920bbc2d885b90b4a258c5738ae50a9e0d245ec93ce81cf03b4077895d01da))) (q (ReplayFast.packedGroup 6 0xd542d38069134642cc49341f98bfe216c3c2834b0b8223f43118061124e086cb1b8b2912260e2c49e406981ca00640118a0f071e07e407840678bf6022c16480e500ce1a8c3508323065e16ec2e08069048e0d141be8ff2868b039435085c100d21a8c02f811d0381019e045834500ce0ca62b481c080cf0d1416181cb0d120ff41fd83290cce1b1c04580e508c6115c00c845d00460f4c26680e900d207fc1ab853f02c2171490782dd141e165c03343d3858600641c78af6868b017c2fd81cb0592022c0728463003e117426484dd109a3e3c12386210b4e070408e820506fa0f4c2a6411d8c4e0d144e988b71336270422980ff0836153c08e875510423e042c186e909710d1633683450e1a1a9c4cf86151175189e4b4895f115603fc1a58fc50bfd188600f884d01160394232845d03ce18cc3108adf038118861028a148653039400c802305ea0ca4192805d0b8a01a431080f103f6050c2c0462180ba26a22fdc1cb0586022c4dc85fb0381185642e80ff0e4a04722fdc9bd01ca118c00f845d0e1a258c4d089b70bf208142a682dd109a3f2caa945059366238c2938994874f0a049a543019d7610c475942c3811606320e5c08b031a0b2404582c303961194012830118ae2ab2180c70d0381079e2e285050b75022e18081e701160e9c2e280e501da17ec1e182d706f918363ae934e8bf703b41aa85c48b6316c421984311a5916c669284371e09156684885c4874f079c045869f08ca115c36082fd06020e9c30a933c874f079c045834d91420b22180c08b13510bf61fe83fb0c19079e045869f03ce1b042ac82fd0602250217ec08b138d079e05089cb0117039402e85fb05ba028431085b113a2022c4a2834d1f6608144d8408b81ca01742d8808b08ca009417e86cd03cd0bf617e80e5011602841d38fbb120d18862fd80a101ca0b741e18a5f0c4222e44e889bb0bfe215c7d38627265a2512313c0e501162a32310c0e50bf6022c300c465004a4abc12a45fb80ba0b240768af10b2a16c434581cb155a17ec180893a8bf70b241a28669080250cc30045b18d0e2bc22b9c05d0b6203b2164c2c912e908fe165823e85930b244be43af85f20abc1f642c98ae623dc164897f06920704050898103ee25dc33686a710b61e141d785fb0bfa19042e0862113061c341c9895a8bf725fc47b890f2c6e248c31185c0875f039416782d51246489448742c991ee039402e83fd00320fec00f869d09ce16ac26882c9014222b4039897712e219e44c0834701fe1a6c245867f15e2199c4c186af0d8e252c17783b90bf2256c1d782cf1246086ca458f36875f02844c0869d00ba445405089810d3a01741fe83fb0cfe199c363894b05de1abc2d589770c82183c2d183ae8bf3039422b801905ba081406883950b2f0e4c04a45738ae616dc4bf45738b4e039416d805d014226040fb89770ae6256c102835515da0fb4320832f222915ce33680a11302070402e83450e1a1a9c4c1885715e23e9c3458f29127107de34385f8839707dc4c740e5912e22342b981cb1112225c02e80e50d122bc42cb89e3038115ce26d857283ef25fc20089b88397125c0f181cb111a189c27385fb03ed189e0e5888d0c4e134431585fb092e165c0f181c1111e0b0c200870d12fd18ae44680e507f60fe43608fd48bf7165c0e089db112e039434385fa8c4f072c24b8897111a15cc27741cb8b2e223427184e503960d0c1a288b6839703940e586270d0e223a313c597112e0704313870d0b5a26e2313c89700ba039457885ad13791806343868b127d072e44b805d01ca072c44d86270c022bc2313c1c10b2e1c3444f41cb913619e40e546159fae1822306c2f50d16199a1d9c3b3075a25622fcc3fd07ee17e42bd46018d1621fa2cbc597110517ee59b889e8bdf029c6cb45978b2e22322d8c67f15e1165e2cb80e5071e18222cbc39501c916563448af08b1310cc695457383c616ac27181f68ac710cc2b1456d814e37ca2b1c4311a2115661fe83fb05ea1f3229ac0a71de514161fe83f91599134e1fd83f90216131a229c34b068625a21efcc21015d0efe35b8f368447088cacf43b787ee0fe474b8e9508623a4a076c0ed014225aa0c6c0a1031a27521d8c46725290e962ed8a50867f00b49a9433b8d3e276219bc44b26a90c661a593f6861f11d42ca430d869619ba176c3591f650b66115855885a700dca4442d188d649d2166c4750b2d028636980a0858b10c437842c185ea1f5204dc02b01350a2ea5591c8850f0cbc282421184924f52101c02d26b507f611c934883db015c9c841318262410a0e9c5c926f507168f0908e820b074439640ef87e2531a073c1332985039644e80a181ca07040f680a1135223cc07381fd08ca0094077830d07920962077c0a11475039607381c103da028447989a903fa006401182d307220e2c47d40a181ca13940738019004602841bb8210814306340fe80e7020a028445d8a73030a0e441bc8a6111b2074c4ac40a1820a061407780e703fa07141c880a106f22984438888103a621ca0e2c1fd01ce03bc0f681c505822c620e2c7f3055e0b74166889b10ee21f43359626820b03bc0f680e703fa04140e287f3174e0e3410182dd113621dc7dd887e84072e9c160837b2c2d071607781ed01ce07f40c689d311da080c1e083ed069a) (q (ReplayFast.packedGroup 6 0xd1c11d878110421cac41786e70daa1c421a5c76f0ff612d219cc43520022f9495c929b24ca153c33c87eb043a1cd49468347067d0ca627585b509d90c8e8008be50cf245ba17ace5905ea0c8c72a8e5f214a1fa439e908d1acd0c8e72c82f5246e395419183290c1e0ce493243459052400219cc4351cae029c5538dcc864742943f38f3f1cae39840538f5d1b990bd6a058e5906720bd46b48e65180a300c2f382c485eb0ce472c85e705ea00ac0168d6a85eb10d419182f51ad50ce69218326866300b41914327864e0ca60168e56864f395c72c85e7064710d495c926520022f9494d87e70fd619e42a787cf0e6a1594968833f103e03fc1a394f6863710d4a7c42fd803200e47b5846d053a11f417e4301854e178417ec46908da00e422491130f1a1b2c8e642f583d63ff2179c1df1cb10b6616c93aa85e302f4b128cf885db11e43a742dd803203745f842d782e24ffa164c2f105e61c62161cee91ce63bc4023912e857706640b591b0849f07ac998423f951e2a4c2008a908463291c0eb81d51465086e1358f70842f125c9c741ff8032037401b815d24320734127810883f3158c76a84371a1d07de2e4864483eb412c06641e9803208ac118802683cf00641e68ab883cb006484595d50e05078e1a1861f1091072e0b391592afd070601e91b0831b014423a83e2823f11049a2410d86da05d4076d47504b503ae12d837f04a9039682d8e12814305b456d40198032078a00fc0472bad006600f801901d9022695c9263084101ae2de848280cf00b40754025abae499c7104023808e4eb200cc0a1003e26c400c84db09b2019a00cc02301ca1194012823f0786039452f80188047007c0c640198032008c814401f803e01ac044811f021a070208fc3950396007c08f808900d607042b4844f03f1072e00f85b5011226a208fc08900d6007c07281c1023e07fc2748568823f007c044806b023e082c00c8023071e03c208fc1c101ca07bc086c9a90b6a15a2044c0230112007c272801909b203ca044c39b003e139400c802309b203da035c10d0d8201ac99e869f05fa007c00c8023023d01ae4d48601021a039403582d50c820e1c577406b803e0394044806b073a008c00c869f0d820bf40784089821a072c05380e50196022434f86c105fa18244d441cb8d3e1b0417e801f0032008c15782f91352165408fc4e501ed043608685e700e61652086c01f08c6117408684d509ca26a431c8fc91bfe1502086c0230d3e1b0417e801901ed01ce2588c3e803f079c033801f09ce008c0f28019117a019a00fc0670cfe1a740fa905f0d8e007c03989a905920fe416d81e50396019c07285b70b56168c08681ef042d0436086820b09ae1412086c1d101ca07a426988b1132a253c4d188fd136601841a3869b01fe043417783b9043a3e7a039c0670592117408f84cb15ad007e0338019003e0aec03985b70b66086c0fb80668437019c00c801f0576086c03942bb827a072a0fac1cb00ce0b2407283f905f2183405d813d055e0174193832508ca006400f845d00e616a43168b9283cf079403381e70cfe072c34e82c901ca0fe43608af105fa0c9417c860d25460abc05d813d0a46152c5c1839300ba07441fc820b091e266445a86471281079603381cb01ca07ec16181cb01ca07ec0f281f500ce079c33f82c908c6006400f845d07f20aec039860d15e2151416d82178a0a132c10b42bb80ce086e2db89a883cf03b40e580e5040a02844d841cb80ce039405081cb031a03b417682dd1395072e0e5806701ca1194012839d03ce0d6419841e783960e74033867f08ca115c17a81e70d8215cc30386e283cf0bd403382d70032007c10d85b700e6019c17a821b0b6e168c0f3421b8436019a0f3c2f503960e7416480670cfe0b5c34e80e507fa0fec2df805d0cce1b1c1808aad03ce0ecc15d84d10a9a148c29e88f906720adc16783b68603019c17a81cb073a0fe416481c101ca118c22e84db099614fc16d8505063608f42d881830c7a4c84964830086370fe40728457229218fc18080cf076e1ba405188ef12da0adc48442f583960e74033869d11ae494488a42db85b610c421b8d2285b7162478142d780ce138427381e7058716ac4d441e7842e0b220e5c1cb03cd086e4d481f789b60d320f3c8c100cd072e03380e508ca00941a981cb031a03b435482ec8397019c34e82f507fa0fec34286670d8e2b42045c17b2345019e033808b01ca0ff41fb81c1031a1a1c0e58adf135208140f3821b05ae0d541be832f03ed086e04581c103962b7c4d480e5040a079c033818d23c21a1c1fe83f703ef44542bd41e786360c941d741cb80ce022c0fb818c823b0a04074c02f233901a6023825f2319019e045806906520b0c0728465004a019c0fd83970c11019e045806903822b7c02e81cb05861a241fd82c900ce137426485fb07fa03a42e086a10c46199c363961681d32b7c02e83f901ca169c16d811d019e10dc21980a719164452034c0670586022c072846508ba01a410285f90b8a079c569863280d3019c0e580e500d203a40ff81f981ca00644d482dd01a24c040674069859217ec161808b1fbe26a40fc88b700d21704482862300c20d1c497821b16520e3c4a1406981ca0b7402e83550b4e01a49e291150c8107e64d489b3116217fc42a882103f2) (ReplayFast.packedGroup 6 0x10e03d80472bb257cca168f4500864be497581850322087c34c81210bf334149458cdc82430fc401695e926fe0b248e381208a7b1f1c053843107e237746658de717a22f34020802d2bd24dfca2080650812044424b8499046e074c169831b1b7d0ff621883f11bd2332c6f38301005a57a49bf8dbf06e704442fc406b86e601ac29e83fc8ab3005492943fd8286477c90b8ba507f914f695c87e71e7e091c05e92171a82520c7a2801d22f101ae1b9806b0a7a0dcc2ac806b81ca490c809806b0c02121c667958d1072337a300c4351bbe57cc41c8e1a80d710c40358ccb2be620e466e45ff88f2118c2c445fb881215742de45f9892e0b4a09ac0330096037401382130bb609b41fd81790269175e1368c128b7b11bc2ed8f648b77162c2eb4135824a0cd409a827e8b6f0f6c24387f10ef22a7c0ee4597a75a16568e29215095a125c08895628b1311e498b8f6108a50dce1b995f70a7b502c6bc44f9a0b6337a1b9c0e506e614f42ea86392bee13e22c1c04b089e520c4268243084113e621892b90fce13e46a080472bb215ee8c484791afd13e63ef8b9f089e012ca41884d0486108427c8d7e8843050c93b84208ab332dc035c02d00d5100e067916280d74ae43f4806b0fcd0dce21880e5028614f42ac8001089e4ae43f487e720aa1f3c20f84ad2bee360c5cf8d77076e04dc6a0804b2906213412184032946355406e909528fe42448448373298202ca201c497080613bc2db85b3162d156607285590a7915ce227814309e613bc2a686a3276915a62a68a088ab310c495c87e90f8e10242038497093612642ac857325721fa42188d770ad204dcaf982d31c3115ce95c87e907e20edc2b48b9d173200cc09b923b063652746aa456987e204dc1699493179a2f446df8563a4760c6a2acd5f71b0514f62ac802d0a79156695c87e90fce01ac29ed5f7196d0c6e03e925e80d710c43e384070932126c24b84090aba1f3c2f383f100820ce4932929b2bd24b4411a8237063615f434c8111095a0c8c29184f70a7a01ac2df84e3134a0b242a2d23b0f5114f62a683288a73175423c8693249618c437b86fd0b163f6c33386ab0ab1141623c845c81cb039472c44f989ee19221e1c0350c7a113412391e11ed6129c09b8f8f038a006c7c442f186de0962072c2f1078603940a18c010997099426595ac89db2d2c85f44e7848e0b3c146828f2bc1132e12391332906116c00e8aeb03890d2e2e4804700f60fc42428301254e4c9c3f487e7050a03bc79f87cf09f248cc20f810106950fe62258137223e407a11dc18504f243c2072c4cb01ca03341fc82f1047633ac26ac035089244342539533026e511c89d845508b6447c026804f0b5e168407b93171ee60d3a269c4630a211086154842089970bc411d83f919d612e6225804b08fa44cca998f8f08b616bc2d0876880330064543410980320422083c019020d12d600c86dc84430064110448f8032413a234c0192359119600c901688c70064361445d8032484222bc0191eb1114e00c8468804f006401343f99caa0fe42298e6103d60f4c731445385e208ec22991df1cbd114ea058cf687f70da4151825687a71d84a0741e58a720792178c2f107f20fec1e94421828647dc79743fb97d2395a178c23b07f20f4c17883fb1ce90bc672b83f908620f4cabe82f08627142c18942f1886208ec1788049086218ec2ea802f2af60a7423e857d0c661b9492e8cf52736384c95c8ff92a110bc6218823b05e201221fec63f0bb609a40e243fb99ee10c4abe43f981ca359a0e2c247089e3e3c00e804f04aa428414781c50d5a42ba1e9c0e51caa359c1e98e5687c7008406d94e887a707acab44071885e3d4c03880751ede474a180d557090903961e183e301ca030c1e142c3a12215aa072ce550602033c07292371cb2416c1fc826b1c2600c40a18183012a11541ac8431181e04dc9ab85e1008e050c7a2916704f20b0c84082550d260dbc010821524b50d662f08047090a4a9c3f382791e7e1f3c840825524664be497583690042084c0c2857d095a4b7ca3f86370d3e0cd2072d2372bee0d640728e7d20b639fc73783ef2932384a072c3d309fa03921e9c07b07a61d2479f87e7257239d40778e7687a70c041e943598602374c6ec8dd11bae0fc41ac92b887f30c046e643d39eba0f4a1fbc13705a50fae0cc95ee87a7376473b8431148a39821dcc76521d508a612c83cb04510ede9368f5c8603404c1db821b04760ee41db80b500322d84236847d02860c021dcc3b7249e0f4c11d8cf9077233c21dbc3d30bce029c1db823b19de0f8e01893be87a70edc11d83d30072458ca5a8cf687a70f0c64792491ce90f0e11d8cea87730fc4243835986b21f9a1dbc23b016a33aa1d9c01d2aa90ebe13881830a8d0df6350954085c7505c009847d017218f4171809308b64c5a1acd4db01c90d5e2be941085eb01ec1f887e90fce1fac3e38f3f0f9e1cd47a29441245a18443bf423b8476359c72c8bff17f60bd415783571b9a094e015825286af0bd472c82f31cc20d5631e847d1eda4a6a11dd23704750d3694d821f086a49949ac8347152d0d2e1a5819e864f47dc0b7423b864e0bd472c8e5f1cae00b45ff8bfb055e10d4852929b20022f9493287ef0fce1fac10e85610abe1f8c3e7873507d64b4419f8e630916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48cc08081850fde1f8c3f49055008e4a9c13c860f03a20d142f0860d1d4a459c0c8460d8a4611e430686371d5614f627e86e50db21c4c388851907ae1fda098c07f0832009491b85e7026219c421a853c8ce333340538d0c8a7b179c33884810fd21f9c3f587cf0e6a14f2338c03729e637b2098c03700fe1064012817d246e3d8c17a8677085e10c421a867116e204cc23e8091016e570466f808f02621ab427e825d030a06cc68f8d191066121c25687e909de125c4d6467780fe106401292370bce19dc33d80a7199519ee01b94f3199d19de91b82f50c1e01fc20c802502fa074401b83451bbe02dc135808e868b12143f387cf25a24a6c3f58735005a510c93280ff04720d121fed46509010bd603f8419004a19f433d83fd05ea19dc69c467b80fe1064012817d006e19fc03f8419004a19ec33ec0c1202119ee91b83fd05ea19dc68d8d13014e0edc66a43fd87fa00dc03f8419004a05f433f43fd87fa179c17a807f083200940be8037246e3d8c33e867b0862106c68e467d816e029c7bb8d1d1902115448690470492090c8a5467b87fa37a474e807f083200940be83fd05ea12143f787e70f2e3cfc91981851a1204bc0608a01040e09741e882bf046a48aa1fec07f083200940be80370cfe0bd491b807f083200940be803707fa10bc218867d0cf602dc185808f04ba0f4c68f467d806e574420d8d0c8cf700dc338841b81824e7a1fed2370bce01fc20c802502fa00dc1f8848506021fbc3cb841b07fa024405b80a719be023c714890d220609748a7441b83a20d2a1fec3f10602416c6df42f580fe1064012817d006e19fc91b82f50cee0ff420d80a71d51106e33b82f5246e0ff420d8ed31be631c4628834d805a010421a92a7069a57ba20dc4351bd22aa475443fd886a0fc420d80a707f9106e21a807f083200940be81d106960fc421a8301090a1fac39a87e90f8e010401b8ddf20ce03746df42f58cee48dc33d82f52026106a17ac07f083200940be81d1006e19f417a867f818a43fa17ac4351da231bc6368df105ea121233ec435090a1f9c79f8f5d066237ea33dc677246e15cc77e4677806e01fc20c958f004915ce2b9929a8ce711ecaa84671886210d4667466f85622b2a324c46d08d1191624d94dc8c471b6438945959b66477c65f4573805a10d4932821d064513b60c286e50a5d139e23e848e884319ac67f441b814e3a9a038c63f0b7901ae132836d2741009603880e500d60094023912f1aaa575c0d18d7e8147025c0514355848e112401a913b2a663e3c34984e70aee007427640238b2a008a152c13701ba05e480f42a1830a54cc349940106ea42fa12dca4302c5030e8408259054a0a84337407180d600940388d408147033426a4071818652cc07280710146030c03580250972121c3f4905507e235540b484fd293242e46dd40c380d600946a0806b004a028c9248d78814701ac0128d4101ca01c403580250186028c12d8d7706aa039412d8d7708365184659441b81ca4e9c27e816920aa42e4662425b855e121c06887e90ec6106c2f082a7201e3cbc00e818504b60d841b68cb302d243aa20dc4870fce1f3c15780d1086a4b445cf84ad213a11242539533141228342d5854d09de04e421040a381460d5465b40c38836030c06884870fce11241f88cb71b0610d4a4c85c9110a355486c939b1afd106e05180c383be360a051c0a71af101c603580251b0101be1b6938304b2028caf1404387f640d40a191bf287616cc2b940258c4601bc07280430c9200943228e93008e44bc70d8247018630cc01881432406099c22d807108351916023912f086257bcaec81850ce219149458e988ce330dc70c402581ca050c012466fa37e42c21acc4c128fd0096023912f0322121c3f38f3f008e5744897843120b6011c0128e25030609ac23c83588c8b030c322466b9bbe02f47494649890e1924329d05b0ca519a675292491bc919263f490550fce0fc40b484fd217219a4a6d86488cd319a49638dde8cd349246f546539b7e492470d46499d5249246f4406f80de188e927804280df0394311806e8c8b09c40bd8a008c47011c75384312bde5764af98609830a1822037c0430c4603942269365092e11b47d6848700de1fa482a94a30c57416c6e446238c42010a1efc04b07bd18866f392491d4d106e123804702864a9c13c825704aa0b7c1de801d042650ea037c031016a012c837806f0b4216bc2668a2b141a106c50d4607830a2182021c0e50086181c31086228c4f00e4236844922264d942f284168c47011c89794d88c43011c21a926924de57640c292370c1b386c9458ea48c13388c9458ebe8c0f039402186070c1248dc306461f853a0df230ad01319ad107634c869b0839183607293a720aa416c66f816909fa42e468f460981ca010c30392371a35181e0909237214a1f9c3e794410afa10d43f483f11bbe0ff4754847d030600dc82a826b012a116c30382a72232095a303d4151c3605a427e8601a1723aaa1fec3010323416c70d4121a46e3a9a08ac479263240da021c0e508624ae43f487e70f8e3cfc3e7804301ca048495c87eb0e6a1f9c3e787e90f8e0abc0c8860f022a404c66541158862010401695e92882019408a840883234ae43f487c720260ff2090c43125721fa43f387eb0f8e3cfc3e787350a7a) (ReplayFast.packedGroup 6 0x4ddc2be80e28423084420c802502422e6c5cf8d411afe11f4a7181b3196e4a6c2be82a70bc2242c31b801b00aa1bf4091817f203d084620c82110049038e2f082a708fa148c07142118a4604846a0848709ee11f4a7187e7196e1f3c3ef843526ee0a9c2f0857d01c718dc3728fa50c0e14b204dc21101c6026c74991df1d36025c0908e9f0db2121c3f487e720aa3cfc89984d528ee48cc22c80cd2c12386211dc16b0bf5084604d80e305d608441b78097024210647528ea70c7208ec07280cd17ce05b470d817913c908ee75386390baa30cc258805f03a204f42a58487149e1f9c08c823b0d261d6c37b88191fb6159c59a436f8242179c2388ea508d23aac70d86d9090e41e4a3b421186de12c401a91df012e04846278ebf1ed654cc26a856f042203321b7c44d0832097ca1b80e5042e097c24387e90e7a02140b58ec31efa389a175c0e30a46026c023860f08320bac2578405085e0dbc99484af1d4e011c79f923322ce14fe0c2903f1c3512be023825f090e1fa43f38fd90e7a3cfc13c85e1010a48cc8b38165030a386c1dac36d01d90bae291804708321134175836f81ca05b42cb42eb86de477c02384870fce3cfc8b382eb1c450dbe226804704be121c10b87e71e7e459c71382eb894e5172071c09b02421064012836f1b0e038c6c684790242477c2268035174230a409e8f6b0a96195474f84870fde1f9c3f18f3f047648cc37286fd0dee0614388867f0cee1a949fe856f21222862071c12123be113401a8ba11852011c7b58655090e17ec3f381651e7e3d5c91991670bc609e40c280e31aad084623c844d006a011c09e854b246a19dc22c86f72c6214fc0c281af036a084425683b524661ab43a584f30fa61034175842286df026c1b78419004a12bc25880470242121c3f38f3f0f9e3d5c9198279030a16146cd8d990baa18e409e844f08f2152c87886310afa162c21184ad0677150427886ab0675161602f91df006a11342ca8bbb0a9604f47b585e30d0912be2588419004a011c03d860f02420fc4202842f090e1fa43f390db1e7e171c7ab923322ce09e40c284af1b3640fc6ac44afa3be2eec3408d60880b13dc023807b09060ff43f487e720aa3cfc3e78f5725f24bac13d84050aaa12bc32186b30b0a14644118fc709390dbe20c802501360dbc2eb423b808e3cfc3e78f57047648ca1b7c42f0d06178402381210d0e121c3f38f3f1eae09e46bc821704ba2e7c6bf813d0a9652ac2f1825706de19da10bc4870fd24e144d6855d042d1a1e0238121090e1f9c79f87cf1eae48cc13c81851b3e2f045e18db70bc2178c09e854b0d0b43c437b86768d0710bc023807b02420fc424387e90fce415486d8f3f0b8e3d5c919916704f20614341960d02ca2e6c5cf8d791aaa178c0714683890e1f9c79f9233030a011c7ab827922ce0fc403d87e921b6171c21781211b3e2f045e18d650d03178c0ba80e381da0dd48a2803508224e3c22c80e3217d19fe22c8507217e3eb22ebc4850fce3cfc91987cf25d61fbc3f187e920aa1064012809b024212b40c28b9b173e35e401a844d0bc204f46c285271afe11e42a595e50a81149e36c84ad221e149c24b87110d4a13ba0cac46b0aea4b9c8c3840e8137026c0ca84b116d2341c2eb8cfe832b065421a83a1090200ac21a804700f60fc43f487e70fd61cf479f82c90e6a30ac97b4671805610d4023807b07e2429494d8ffd0fce1fac34c8f3f05924c3a1d0c02b086a4e948528ffd0fce0ac498641958136048404b80cb086a04846c08d790c720e8204dc09b032a33f404d81950ce2059412f8bb88cf7048c33bd14522e119c60908cb6832b059485481211aee106401281710329026e04d8cff086a19c4acd956a8ce304846bc409b8136048465b8cfd0c9f097ca998d0b0aba4e120cfd145081d026e21a864f033e00aca8684351856309c70c809b2b01067e0908d77032b10d4023860f02420fc485292a725361fa43f787e71aaa2e745cc827d04f60c6c3f18f3f0b9617344ef92330b0a065441588270f5e21b40cf8d848c9f10d406e910d08b205740c2942e81371cf404d4623a236481a071c0e302b9183637e86328bf713dc9db84868bf302f46f341019e7e1f3c080453d942e37c227cc3612c05106e0c09598880b3cfc3e78f4525f209ec2aa8585104a1eb20cfc3d70dea188a080d2331e8a4be497583bb043e04040cf864f0edd100e3c8858487d71f1c2fd4345806e468c0be8402824300dc03f8419004a106c090413182fa4482090c07f083200940be803723460484098807f0832009468382f583a20cc2090c07f083200940be803723460484098c07f0832009433e813083234644124890c82630bd403f8419004a05f489082f500fe1064012817d246e04c40238191086210d409983451a32121c3f38f3f22ce13e21a2c5e10a96121c02387ef0fce1f8c79f87cf24663d140c28279041643c41e886e50c46347a0c8c13100fe1064012923705ea064467e804700f60fc4749802d090202243f3869905920d320c8c04700f600dc1f88485254e1fa43f787e704f209ec82a87c70fc63cfc3e7923325f24bac0c281010afa1a640c88cff0bc22d8c2028d0507d64c9c257834519b9101629184790bf218dc29e8d0a868b074c099840521cd064624287e70f9e4be42be92eb1e7e)) (q (ReplayFast.packedGroup 6 0x4b8c9ee825d0256121c36c87e920aa3fd4922922108a2125c2f8855d200504ae123844902564784899845b038904ae31e8e2718b60d5207fc01f03a2050c20c80ff16d2332c5e3847b221a54cc3498d0908b615dc2b786670c7a0a7409540ff83a2050c05e8bd30995007e07f801f1a0a2f9c1528e2081ff07440a1807907e203fc27b949704a6332c684863d10364b8c9ee825d1f4a580a129c419017a0f0c6f440ff9bca02f46824023aab60abc2108be71c3633fc227816d0046068c7524023808e074429180228053094c01480fe847734148ef8ebe8053010c15782f90832039411d8671216e34142a590b716d211247be83e919ba16140148557094e04cc0bf84eb09e60a2c10586ad051a0a3ca31423b883203940218671047642dcab9423ba16e00ec253813321ce342c66e86d9047503fe1298043055e0be420c80e501fe42dc18b83031bca3df46a98dbe862f34141068cca81ff106407282af05f20fc418b832304ba03fc015843500f212041fe95e90fd2171c088873d225a434cac081652036388a07fc41901ca0abc17c83f1062e00ac020843500f212041fe95e90fd21f9c2e587cf2536499485492d1043a0d1c07f432387e2503418bd0b700f22da4665906d09ee3424a4b956c84a7010c20c80e5062e30c46168043055e0c8c1298cfe864742dc0214317855e10640728ddf08420c0e05f8302832b13dc0ca430b8bc2178c31e8449055e0be4a12854b08f20bb431886f70dfa164433d430387d255647fb42f588f609041228326858b41cc83642a9848e18fc134829322ee580c170801d002e0ef42b5419f817e0a44976412b8dee18ca080cf3f1c2d022631e82af0cb6091c01a91e10e6d010e0908089008635da04dc7570235010e0448043086210646158c270136179ca87960b01ca386498d937d058a125ca2e8cfc8137010c0178079011210c41f88e9b2ad257c4a3392b917ca17ac8b587e88113010c04d81010242022465b85e708320bd4012408982421064012812b1b06067c6a080470c72017c5cc81d1086204f42278d85090e283452495ef161e02243f38119040a3cfc3aa8afb1e8a0f5c18b419f82422e7c5cd8190825704841db81511a81040604d8043086204840538d41076e04045548cb6820310c40908d8125721f9c3e792eb1e7e48cc1db8d830bc21fbc3f187e920aa1064012812f089e361408085270af504066c286d90f9e4bac2568f3f2466074422785271afe04042a584fd2b3a0ca204dc043013604ac0cf809b008610c4017950d026a55a412e95f128ce15cc0b2855d1a1245240b592d919b9067e0218419033e084693080e4825710c4017950d0255067e0218431005e543404d807907e257c4a338be50cf2074402f85170a2a49ac2a88565102e207c2e987270ebe1afc1818119027a113c5208a3d0706292a095c43125721f9c79f87cf1e8a4be413d83228137010c218802f2a1a01e41db92b92be2519c5f287e90e7a026c09a831525e619e421883f10662126428a8b67025504d60538de68137010c218802f25721fbc3f18be528ce57c41db950d00f20ffc3108315013504ae91d926a813719e4021843107e2126428b851524d648ec34b86950e223162021c121008635dc021809b1d3a04ac02185970256010c8ef8e9b07e252641528e188257010c74940e3827e04ac7da404381c6026c0218ea9033e3a9c1088cff186630bc20c82a901ca50dc0b684872ba20974a3987e91bbe001482a87630096176ca4183fb212249dc752915d0a62125c09a8e1a8553084467f844f061657446ef4211883210d41d084851bbe1fa439e92872b02039460b8e1a833f3aa41b7821119fe377c22784190972546c07280292869010e071809b033e0aa42588419080a0394aad84af0c6e00d48ef804b189e50dc12e8557226654cc2538042880b1014a7185d72ae607441f884350082121485493a525361fa43f387eb046e08e42bf87cf0e6a107c03180ff81fe04440b2807902361d54397801101a6407a202c405095f55cc8ef95d11bcd10161d0940b1bcd0aa612f84190ace0aa4a7184048553084412f83d31bd5084612f8281172d067e0cf940b1d89067e224825f06de342410b8ec881c704846bc940b024235e420c80250136360cae88d4129c632dc21a929b0afa11245cf8b9b07e236041808d5501c60974982916d2bbe143c8cf819e81c735e4a718cb7086a54fc6c2409b895e3a4c04d8211095e038c09084191bbe0aa432180e5009611f40b686070baa18e498b85b70b063bea303c4b902da181a321d19318f231ec0c844ed903613b448542a9883205440728523089e153423e804b02da12e430386390baa4c5c0a18eab07b650dc5378afd04ba0dec542884d055257f2303c5b71dfd12e6acd943681c7377c20c8cff086a4a1c07280e31d4a120c3f48f7d0e7a560470d44af81360844257860723be12e46f346078136084425784190c0e039431bc16d0bae51ca303c5d7090e51cc3f4816b0e7a020c12e82d12b9a388a2ebc02b2ae512be2578597097237722cbc4190b2e0394aad8cfc8b2f33f4015803b094e04cc87385959c3216160b59472895f101412f8419095e159ea1b80e4895f097c22494e3042e37aa202c64f06df10d4175c02b2a19084604d8121042235e2071c43509ee12043f387cf0fbe) (q (ReplayFast.packedGroup 6 0x49ea201c7ed090d0c0e23786390baa11e498b84530a0e09dc18140c3828a179c25880830baa100c5eb844f09e2033413680c306d23044af6913a8807020c0a280e50bce12c48ef85d5187635ec750844f09e203341368403018638741b092f31fd24e8a1dec03101150e0eaf98e2a828b459495d814486b305ac9b092ce828b020c756808323be179c25881451d4230ec97192cf025238720a2c5e7096218e45d48d47089e04f424387e71e7e1f7c1ac8d5b02fe0e0c6d1854b05e21a4c537853904f202740c28145081e082c574837906050e0e27e863903324d2c8b3852d04f200f43729483249618bc13684550b4245221accba90bce12c4094433b89ee41ec24342f1835e0d62154c26d05e106960d29090825309b49828404810757dc00f8d7d0106518404185d50c7609cc16882af05f2007c094833b08f24c5c1548511053a55ec92585910dfa0bd49b683268677020c13982d1003e143a094c3bd0106175431d827305a20abc17c801f22a20cec265852502521cec1c1802b2a12107a292c08307d209cc31d82932c063e4c7d2874f0c5e168442c42a98c76175423c9317055e0be4154450f8a1e144431d82692c063e9440d45119bee29b4669450f855e0be4278c63b048e113c8f082a8899737dc02484332a150e8602383a0867711f498b906c82531f3c79f80830c76175423c9317055e0be4023918924663d14217818504f218c4925857d0b22162c37e8423095a152c091833a80ef04a403b441f9c6e012421990b719c5020eafb8082860714147ed914883431b4cace82628107020c00f8d7c81cf064c0d040af9c3e459c75b40838606007c74b801f281602bc041841f1a06179c3078433003e378c72d816d289a47c47f286452261020e00f8d03281602bc20f8639003e020c13c817f1bc6310c7a2826d0e921cf49678e1f25b230fc202408383a2502c20f8433062a01fc065801f1bc63104041825d280e28344ff821301ce0ac4b004083886600bc04188072a56040439d40afa816007c0578ea317da007c68186390baa11f498b82a70c6618c42be858b09e209743e5813309965402278c433008200bc04191370e7502be2f3807300fe034484e86390baa11f498b82a71e5e02bc318924b079e006c00980530b160cd409c84cb039205e45f744cb80aa004c00d847d0d261bf437b83270cce0c1e254830701ed0c8e0d382d6860712e401991df003e0c0c00d801d007a013419184cb04ba05fc7b18bef18864cbca0344cba3be007c26584f126623a8a278c73b1e7e3d1413c826d280d132e00f8de2864701fc00f80cd2276378c7518e5b0b020ef401780a12b7a3ada181c4b90066477c2ea85e7003e378c0398ea31886011c017830304ba0d5470f92cf05761cec1918eb68607007c8ef8ea3005e011c62185e700e61754998919d0e7609e41918eb705760c0c70f43239e7e48cc0c28f4504f2011c3e786390baa11e4318924b231215f42c886fd085e108c42684ad064512ee0da884a897300cc02584650c72175423e9317032204dc22794830972213412182a70c62492c05985a9079e518c2a684f0897300cc0258465294e12be025948324ee4242210d0912875107e00f8ea2881f11e431c84592c62212c2a093fd0dee12ec8488fdb0b7e17142c894f4880b09b41d291490a1a143c7ed43a582ea0e92201c5d504da0db406143fd9a06387c75b83d780560aea1e1d5092506384a1dec01f1cb62f9c70f43b783320ee21d0c18707710d569658a7506e2142c25483548707338c9678d1686df0f6c57e43558cb20c2428880dd2ae90d3606e8026869713dca4b428788f20a1a0f4c1e90b310ce6253813701e90cc65388a6686531a5c34d92a8864751fc19a43178bb60c0e1369382851335148c98d9884a715c420741c5998602f46a7419d8bf2341a0a5d5cd1c3104aeae68e2481ff386c7be8ea48087299470d4025829648ca00fc0ff0832007c01281d10256148c4008042824312642a240438086048400f82531b0618f40ce812b01fe10d420c80250a960714995425381fe007c090819d1af210d420c802503a2010c1a5915b1b01067609580430832007c01281212aba3502095c0430242007c09580ff033a35045cc8b9d055e0d320cec121003e35fc07f8435025600b45cf8043055e1064012865b07e202fc8368d83005213dc6c09497110a2f949328893179e16d424d887b2c4e2262095c121003e35fc5cf80ff086a010c1578419004a196c0958d8320da350403d848107fa1f9c79f87cf1e8a48cc9bb819d043e155420182888257048400f8d7f01fe1064012804304a602fc0958d4084a7048400f8d791afe03fc21a804307e213dc224915b110a52546c042118aea11ac2248413002e470425285d50b7617fc97341c588f2579a0cfc44909e504ae03d843507e24a6c85287e71e7e1f3c7a2923325a21844292926a81ff106400f80250086048485b8cb6805318fc011c269033d007e02182af003e2fa40178339003e10641088043003e10c4abe804900464b3c9668cdd02ca02fc0d3813307d2081a011c73d0fd24ae200fc0292ab6010c0148023003e03fcab691df17ce0a9471140ff808600a4011801f2ae602f48ef8de6803f007c07f81d102862f9c0958b6919ba54cc34985770ade0dc4333412b97ce05b40e881430832) (ReplayFast.packedGroup 6 0x7cc19a83e32296014c0878fd10992098a18ccb3f03a2015c23b80c3272617fc2be8279169220fc3d38319095a173c2e88757268a171426c467787d60c340398a650dd2020c2ed826d07f61c1459f84e514f6193e0b58e1e8a5b05ac71b44e583f628c2062c30d018a3a5a267c47700ae1ba43f787e7272e210c3ef857d217a10b4228852c861b020c1ac84cf07d61ba4039830d0c9e1ba459f84e50cdf007c68044e58cde121a186c02d086e0c345f244cf80e6020c267870527de06c480484e3803e3a82267c3eb00e61ba459f801f090e19bc750430d83a22cfc58f84e509c6133c52a8b4916660c347e083188ce3007c765466fa72e15f406143fd81760ff2327c0bb14610ff638293ef036202aa1f5c0831d76020c0398ea92922360c00f83eb1a1202ec32c43eb890e1fa439e933104ba1f1c0179473086e10242ae928f02d645b471243dda55621aa062c02300e7031475b959100e50d6638293ef271901ce1ee80c51bc6179c0398d7d188614fc1ac8e1e87bb031475142b581063aea0f1d35721f504061f587e8818b0314080826f25ca0304049419b967e3e0c57e410187fa04042f384b11afe311c017947302d614fc71041018bce12c41fe81011a822f4c017947302d614fc6df4101818a179c25883fd02021ba40e88083056a0d0414084870fde1f9c4218f3f244e3d6c8cc8001008a066c5cf853f1aa9066e0cd83411f521a64374831528e619340b2825d025e4fec0e88b3f1462295410281e316110d066bb802f28e6007c0b58e9510ce386215ac0cb144228c438287071f064fbc99d83ab2bea280c50289ff13da27c415a82ef06820f74141819b18562d1a080c08318a2360c6f48c55020200bc684801f28e63acc0b588671c490ff67528083018a3aa424387e70fbe3cfc1fe453f84da193a1fece931bbe489c3fa853e818b0ff406292e48cdb4c1c81e43fda16e0ff226cc4d9165519662078eb28c77436ca2743fd8c760ff2327c1751ecd0ff66818d7d1bc6310c01f945707f9190ea908be514b2400231dc6430c7519165408cb28c87190c5cf8d41196e35fc27894571aa9190e0178bbd16d251cc0b58c868c77121c3f4873d186635e467f8639ab02515c70d46378886149c2b34425897a1092306c02b005e345a15ac9f1140a0ad44ff4607952a29245858b1315b117fe26884e3084d0aae23e82ab0c191406a2d85008bf311f495e41e588be07922f8c45f2b650e860b483a08bbf142433f45cb8cc6172a083c015020d175e02c91388113113404440c388ee030a154c5e505510b0623c82c08bab01ec7a04417a956105a2e9c69b1e9907f633681fc83db152c0f645cb8cba2d2a0e9c69903a5171634a8bd8839f01ec8fa41098212073a07dc4a101f516ee5888af90e1a2c522dbcaa30cde2aaa1e2cfa5078a18ba249c0e51cf5041e2498107098d0f069dc852883eb0f040fa459780a211147ca45838b0237e473981871c7116060738dd10316370a2bdca5b167515ce68c90d31b3115c626c84268ad728b45188709145d159e8de9231066915569f58f9c885310b426784288a8b12a407a453996062c045a0870b15fd149e35191fe86070f3c1e5863285a32cfc59d870d15f908463708666810757dc0414195a0b638d2094c03f2bb1030e02b94ff099e10b2049c03708de4034a948092810706540418ead05a206546be80c31a06310c0418ead0bce01cc1088de3219e09e4181816d02d6396c0948e1e8607219496642d1ab6a3a8a108c195010653c2101c057256645d406841958186020c0ca8d010406030c0ca8cb70106340423a802f283e341427b853919960c0c6758211085e433c2c7921f222e09e49eb803d095a1b949f08f56842300bc0998b690bce12c42ea84831ffe1fa412e873d17ca4b3c0bf849719ba03d41848a74840756d467f4195810606546bd82031a820844168803f005a10dc7d584f126b257649bf8d550222359c24b85df21cd0b46ada8d788423020c6bd941f1afd080e04181951af614e404181951af6030c6bf929d1fb9065604185d50056080c61c8c350a8a378431c82111d5e040475082d104ba40f47fe8741085e3da40ca4101807e00ac050843726824d9c3f381012751084631c82110a4e3a822a2c20301061514a058ea08a8b020c015843709023ff43f4825d0e7a560415388151c39149e21b950f01ca3df470e84891ff25602101c2032ae2151427b8475219e56d42c782791bbe4f5c29390608a8b56d4a0f8ea4840700ac21b8481250e3ff43f487e704ba1cf43e38f3f21a656049bf840902ca125c2ae8203219e18e413c8605251e41842a242038a7255c4a0f8437062a179c2588c47188a3794a8782031cba56040948e208a8b37346df813325a6544a2a0c03d243d14e627b805708ea163c9ce93d7085a10bc37284ad255114b6256852884ff05fc13f4511a43e016428845278dca1d3479f880f0fce14a42408525895a10bc88b4511a37a3c943568b5e8a1f09cc9b642118bce12c41084507807e0282278c19924e102b66c980ac897310bc24040c389724aec06144cb8eea1dcc3b18f3f23b1107e00591b0881f0144ae4440580660d32181d28325321cec0a2c42f2451030e0418ead01063784061803108de051407285e70962020c2ea83031d5e064c9ab809d04f209bc8d182570712)))) (q (q (ReplayFast.packedGroup 6 0x35c4660941b1a99133e39d842f27810ef691b83bc8007000c0039520877b3af426c83bd098f007c6bd44a3934a269c98443bd898e128c26780cd077a44a2267cec309ee3af4251844100a2136408f94ff095a15f424387e70fbe0e442768d82877b033401a83bd04090eae1d595db099d13662518ebd098e097c24387e90e7a0214152927e899f133426790cc898f3b0c75e84c70945135e00f8da8898f131c6c244cf88aa109a263c01f29c6131c243951b0fce000479f8de122ce129ca2e8e1c898f097c24387e90e7a02140b588671c4d128e6c28ebd1a160fae015951a87b34d14a7e900887ab05fc81043bd89ba4ac422a94048757501422a80350882562c20a43958b9232721c8c7df0fc22aca1c6c5c9112a4362181c63106063e62083c021020d0dee12f8d7c86df09749dd43599df610dc69b432d8f2a08d4140825f0e8a15742df857d108a3192195c54d14410b461408c64856f3a9421b8d04846328dc84841f5a44e07863a881ce83b310f49a2419b805e097ca569374821f502c052d5f700e701cc0528dab00a63a0c0ec8edb07b6020c78a8ef10a9a066c57e816d25e61bac5378741072a0e341bd8777167a2b74574876b03c1029602981d90a9a08c4039810f040a0cac2438a210fd2034439e817901ba029496f92f31b1a0dbc1f68a1503e9043e02981d90a9a08c40398205134e050c7528b6b1b1a2edc6af836f090e05a400f8a21150a1fa45378da301a20c6c1c884770b8e043a131c2a323c908c602981d900e635bc73481c51ce50766afb80731d6e020c03980530a9a08c41318273056e0b440bc8a6f0dca153400f8a2103b2368a168c07300a61534118826316d60caa0ecc1d9059620520eccafd05a20764527813709ae13a49a280c8865736640b6817914dd098e11880530a9a01cc7418a2104c60c368f680e484c7545c064423180a601cc11882731d6e098c5b58d5f02d213f49ed8d4b017a32fc0168437268240043f4855d20aa51aa131cd991c7205b49ed94731bf200ac05e8d18846335bc7418e73018a384a0adc4ad0afa10aa039c07304c6014c2a6830d01060cac0ad86e906b22cfa0adc0831dbe13dcafb8daf02da09d497986d30e821ddc8ea94a509fe392c0c2811102f203747bd823102b60de4a34432b9d9a3bd41ed86e903350c36029854d04c601cc0418273056e1ba477a830d2bee36ba186c4f70dd200bc0b68a6f061a382c05e8d2f250a44fc3a0870b0eee05e40ee818b1c950c3641d81791c950ade0cd8b3f07a23f249f792c117b60b8213bc443268909d6017937284c7014c0398e5a849757fc37f86cb08a5075e24381d58fde1f9c42187df203101ceafb8072838b4b8c12740b98dd20a0451893ef13fd01ce03982af00a6050c041854d040a02e41ed848703ae288457e87e90dd20344542873d1d524bcc13689a7134a54842e3801f1b4e11dc5df810f87f6479205cc0e5043e3982039c07300a6020c2a6810f017207140ea82630619075604181d51cd9071612582630389092e072821f299d02e605c8d871da611bc3748b3f04ee2c9a05cc24b0172098e37481d7967e066c38287071f061bfc7e483d5079e2ba435792c103ae2a6a05cc0b91b39092e73b8d6b0dd211bc13a8b27167d043e13182b70dd22cfc0cd869f0e0a1c1c7c186ff1f924fbc1d583cf15d21abc9608a9b03ae03942218b0f086e043c6b48dcf19da0ef407341d78316075c7f8801f149e1ed426b84e10ff62cb44238b24821f2a6c0a180e508862c3c21b824b021e039a15bc2b7061b57dc6c842b79cc20cac90b830d056d0cae24387e71e7e269c4d28d4f27b654840c9809d04e6358c2e3945284c7050c13186e9167e1a7c38287070dfe4fbc1e786570cc22a6c2c18319aa3200842e541c58286025c18c95f703890c661398a4d0aba181437086df063202e605c8a208633007c5df8da71e5a110c2c684a2861b4d043f38f3f283657dc6a742b7abee330a131d5f71b39087e243818f88ee015c374818e83ab1ba4072805708ee121c0c7c7e7099e4e5c3ef82790afa4024981842c80e7014c041854d00e61ba459f819b0e0a1c1c7c186ff1f924fbc196832b07560f3c57486630cc22cf45678a9b05de075480480e5098e16641ec818f03162cb459c93f10d36087ca4541d58dd22cfc1e78a9b0d3e01fc0a18205021e1604073802f177a092c0ea947284974774664410f8cc2195c06e951880e7014c0418073049600bc08795231cd9043e01780bd2a46043a125ce771da602f40b689f51a39043e139802f19f210dc9a090010fd2157439e928f25960f0a039c0530a9a01fc0418073021e08160668a20821f00bc0419523177a03948f68cf880e739dc6fe8487032605b446e405380e629940298eb700a601cc041810f0bb609b41fd870504da43242ed83fb29222edc2f384b10246357c27e801f090e368c3f4805708ee415431b86ad07ce0b4458293950341043e039949100a6043c01781f3a8e605ac710410f9c72121c0b587e90e7a05fc2b980bb13c90316017858480a719dc062830d07d601cca488bad1b2e2ec429f83ef292213dc5d88bab175a0abc37480831aba176c13683fb21921c145638b3f09ca048c52a83191b42014c58482b714622abc05d8cbd049610cc182948d163d014e13690c90bb60fec09183e7040a) (q (ReplayFast.packedGroup 6 0xfc42e486e9139a02ac13c863a8417007c6ca9223088a366424392bb1b3a054614081d481e3009405780f102a2377a078c44f065a138c95d8ea8815f02bc0128227089e03c495d92491a82488c0f2cd7f1b060a040eb40f1815e131c01240afaa3a009674b867d0049021e05780471d59009601280870a6a3822043c02501e2097c113803303ca082c86380bb010d082e12f822700f2079404380a7232638dc7738ef10db205ac2749014810f37dc6e386d9010d07963288de281e317bc6a440259d72089c0129223027a219c96e823502fe093454e847101e2365c6d58d5d07de13dc0cc86d906f62ec4222805100f64a5c3c98daf04f211d4838830f0bc2123c25e8c4b0ccd03c611a809704be1e540788085266214b2078c235088a488c02887430e761e5c2e282bf057211d4838830f059a0f4413c8527097a130c33385dd0c663e9437c86c1069e0e8a012c0251b5a0d4c0128dad1de63c14078811d06123c62012c0f108e200946d081e5075236ba012c0f1044e097c0bf8f7d0a961b641058e371dce13f40b58a5d14f20e4c012420b84be3df499887430e761e5c79f81f1030a107c9198e3e83e305fc54e854b027a4ccc10583d107ce0f8415f90af2a0903c6078813d044e07c46d68ef31e263c14017804714420aec724817f049a517406e92cb034a136c7af908b0ad507c6078813d044e074402f86d917c2059412689d7145e046437187550d821b1c3d88a310d7a280a0f7ca2f034b0dc437140f188e2113c11381a502fe2a7409e824d0066025c0e8805f070e07bc1bd833d0dc6197435784630d8e11fc0f880f10042036c118855883e307441cc8a39156a04643aa8ac10f6207c41b38a7e867b0dec36c8b1d158a294c08c87550eb61d5c3d887d71f4e10e4023836301ea03c45708497020e0cf459893f9106a191a1b1c9c907160dfc5838af5075a0d8c1b2816b0b9a1f946d54387946a04643aa87b11d720dec36c8a5d14f20e4c1c386e314d2298c3578f3683df2e046d641a582fe2a7409e824d00660dc4a2e80dd16fe1b8c7af8bef0e0607bc582869d09b6137c98581a5041507be0f7837705ad089e11383a72446160a276c3e707c20cd220fc16b2732001420f42278cfa3a7c6d88227074e05ac2a24227844e020c1d391931c1a3c7427691df1ded13b627692cc8b134b3475144ed8e763cfc7ae92231e110096023812f02fe082c0c28025000a46c21d4c3f1232635247be83a91ab9089e11383a72446464c74f8f1b1e3a3c2470683f109da13f42a2cf7d1c990ea627e84ec86bb0fc4276435384be3ae2178c5c92b11089e1d382f10066152c08a8479027a17841d4844b2266129c19b8459176612ec1a98335265e4c2c113863086a700cc1a9835d147d0ea61d3830988e2079628285e105e2152c08a813d02fe2a74126858903ca085412a932f07ce0c1437183a8849b0c242a241e582fe2a7428285e105e2152c08a8589042a28dc0f2824d265e0f9c18295a883cb11e424785e10a96418c319837903ca3f322e5c01f1b4d16fe4fb8e1e874f16fc74f85250106179c75e84b1074e0f76a2d83dc874f219c7648ec31bd60e9c71343dd81760f722e2ce0b1c9627dc78a45bf9d7a160e00f8eb48b03307c042453f803e3a52292c0c31d3d04a605384370252350a001c16d286e51cc2fd85ed0005145e21e817f241200ec09984a720421154aa584148a0f007c6c443aba252014422083aa841f04cc0bf820e88571a8421544ffa8b631d2251c02d157d0f06664818b198d0ef601f95d68723007c6a3438d8b8e1f921b9d2810a4a5762195c0011eb5065601e8c108187030c76341819bea4f6c0ca40c39d863af40c083bd071a0dcc24387e706560f0406184ff1d51030e27b84a30886030c1c893448783007c777432b8a7e121c3f387df1e7e13dc6ef832b0baa39dc9ed905b1c790dce76184f71d7a06041de838d06e6377c05b93bd112a224ca4b8ea886e73af400f8181077a3bbc76184870fce13dc2ea87df1e7e0ef4780832b89ee1784868858f08ea09e43168f570dca00f41e04201807a457a0c0c507030208f419541818a0e3af476180a7071a060424387e90f8e0dcc0e883ef0886342c526843726fe25ec5068b0f14d6125c28b9521040207c458e85eb0c0e0e6455d4373890e1fa43e3801f1a023784278806726fe0dcc70e45079d7a3b0c053838d0a0e14fc95d84f707de121c3f3905b0b0236fca4c8de88b0317547308573a7b6389229fc0e5003e416c6f0801f27b63872283c67d071913fe2f082a721a1135e1f781e121f502763a4809c871b3af41c683bd09c63af41c6951d09ad13b60f08f5c89d313dcadf918f1de90e3627f84ed014e13a41c68ec309ee121c3f38507257636ea283c5d51a8113fe276951d071913b61de8eaa89d30e3476183bd08e213b4acb951d09d113b61c683bd1b3e546c0158cfe89d3224c1f795210b8e13dca4b8dbb0b1e17c4862438d871a0ef47618ea3257635f4053837b26621cec27b8de30baa3aea1c8c57d095a0e421c6c3bd071a3b0a0a2c47502890e3677b80a72b2e36c477b860d26ea1cec69884f700f20e3479f83ef1c1a418460582790b8e434478e44e5a4121154a9992dd0b424092270c4870fce3b146f38f3f0502489c9a5818528aa388a26ec02b0a0d0ef61de8ec689b3) (ReplayFast.packedGroup 6 0xa26196936f0416004c144432da57e3c7a195c01f1b4e4afc6dc42cf9c2a020c00f82b586123692113c01f044e0ad400f830f044d07be91b80c905f20b3c1958e61007e007c84281ef1b4e390c64a802b09ba05b478682a1236107be70a843f210a358c01f95330aee36ec0f795d70b3644146da432b859e48dc064830f01ca3854842801f1ab618f4a9985771b5207be2f386d903dd0c3e17c830988ea10f45a2863d0b1e0d447b98510859f37a4163c01f29610ad695f8e1085130a248ed8e528513020ca0f8e4e844f38140418e02842f375c0418dd882ab099cb01862302aa123a0d4d41f0511057667f81a92b8a06a4809815c815b11dc02b84c3097e02b20aec1a9042e0b1c0ae82272bee39d2113c2711ba201ec70980e51812303415a8279050a121c15f87e702ca3cfc01b89df012a089c22d8308857f172427e8487292e1fa43f383f507e6415486b851d1f161b6c15f42c78352085c0ae82cf04e257dc0c18dfb1c7600fc90584fd030e05a43a484cb03ba0ee482a83d1058d0b3e24387e70b92007c138803703064ecc04a845b059e0ad4842829b04f238d41138309a472486a167c4870fce17246e1949902d2435c4688361059e095a15fc6d70f750af631f82e082bb404c0ae42b9830a082e239820a82bb377c0bb803f09c6395c24395d70fce3a9479f850b215a06140ae801b24350ad601f93571ead085e10b8d1d003e51ec68a4201abe644bc2178200853713dcae1428988ea08c42218b44847751ec07242318c7a163c23a921f0a22006c14d83c51ee618bc2339362842f06a410b8ea9283e138a10bc4e32026085c1188ea51bbe00fc1b98e5684633be473b83bd1bf9089e7398df9210a38e2111ce771bfa421471e4217a0263aa410b81732241085e13396032242377c7528e1b06c2059401f83b6835306a46bc420ba39e486a035c06b08ce04320fdc17504ca214a0f9c47308862d14aa241f184d257f20f2c29107b107562a58fce836f029478041a999fe00aca918e571866121c3f4873d0c71068625691ee8297435c39d413d831601f41f7849709361264ab184ad230247bc2e785d1101a204c3ee90550ec61de43da92a1029a0efc0ee412f8bee17d42ae845120b2105208cc5e1021903c6239845c8177169c2d7902508aa4332012c04f23be0094320804f004a112c09e84d52a6616bc2d58559066e07ec80f404f8176013c74940bb8cfa02ea060c4fd02d64bec96740bb8176013c1a040bb809e3a5a043d2d522f9013e33e80250176021c027801f01e235146ca80c11b3a0a042238d9f090e07549118d9881ff121c27b85d50fcd03c60278ddf0182013c04384e3088e3aac2438ea902a203fa060c04f010e4aec271404f810e03040788083004a00cc02e844f009e165c12185a72a921a8c261909109da04bc0bf803302323f3426480f30042052a08cc2232719013e00f8ba91a8e369c24382810fde1e5c136804e81e3030404380250c82007c95d8d7a818300bc043801f01823784433947302d636fa060c08701e2113c012802f02fe04bc01980c110ce165c91185a70b5e4ebc243845508c219340f987e904ba13dc82a81a10c150306043802501e2020c017801f090e3acc32687ef050230ec12e80c081e303c4320802481e3021c017801f2576547a043c67d1d46009404380bb809602ec01993de810f021c6be40c18f2e013e2ed813d00ba00cc0bf804f049a08d42d385af23560af48cf802107a203cc25086670dbe4d7a027c13d089e1564a41817f003a013c02692df04aa53b412c4087804a113c043808300ba030412e8de31d76310c2ed80f10e763cfc7ae8ead244606a42df8eb681e303c401983548183378c99887430f2e1cec0438083023203020d4d03f074a0c5c0d4845f27c64eba08cd22310ce4b7462985c48183020c06040879d7a3ae436c80250232190495d802f2662408c3a1873b0b8e1e5c79f8de3036e3d149198279030a07c4086808682330dec75c40c19d5a378c08e8eba810f021c6f140258182477c01240ff890e1fa43f380ff0e7a3cfc19595088183009406082272446014a060c02523be009411380530232079400f8ecb003e318c614854b090e28843f480c10e7a362499892cd259e09740b28f671c55079674b8119804a477c01291650232089c0128053003e3df46bd801f1d4200bc00f8191a8e605ac70e411982324594012414b8bb609b48d541199afa009411380532326378c012822700a63df4078873b1e7e0ad41408f451d5903c63278588804b00940788e9a804b0464012814b01e2214402f92232576138411d414b823203c405741199d7203c60128f79004a06442208227023203c401a92230b2e052c6c686d9090e1fa482a94e1092e400ca0284550b424eba0a5ce990db217ec0b5814a83230464078853e82333a5c078c0f1044e0094a71844b0232350400f8d7b24464aec0f24119804a112c078822704be085a078c37b044e009422581191576112c36c80f116390466113837b004a1b6409e83ff03a2017c21d87d90ebe017c08c8a3914a603c61ce8399067102aea578742804b19f40558e93004a0d04055c0ab004a089c22780af2576188491184871d7e054476240af803e3ac2055c0af01e22e945d18025044e082c6a282890176464c1ee8191245636546ce83fd254a))) (q (ReplayFast.packedGroup 6 0x456c1508cdb269a049c0ce42a19982041465a429982ba01acaaf81fa852b1ba441f41fb85f207ec1848d0883f70ebc0fd428b807a4dba13fc193169a0a6a0fdc2f903f609fc0d1915b04aa121c00387e727b2341a13fc27f22b60a2c665934d19b609840938d32851710fc01d817906e2099496592d908be14342098b45217d064607383c0810f05d41f4826506da06441cf868b010d09fe0bf90212412129c09985170036008422a80f508520c14a1f85930c6d03b6a2b80ed2595098603c848704aa1f9c00389f72612339a12ac4870fd21cf4a848cdc810f1b8c2f2808683f732c417c915b198217240fd8cbf04aa32cc9ed812b19690956658915b198217240fd8cbf0c1e121c3f38f3f26de082c01e91ba83f701eca908487001a1f9caeb8f3f196a459c7ab8cb304f207ea0ddccd519ee4f6c673412780f2525c003947281db117c5a2406b82ba03b4035901302ba03b4035812705f2129c115843d29fe00ec20a85a10aba4d14261941328b6095413081bb015a58b4145859b06de0b8212ac4a704564afc12a827f1c2a3602145c5a1052a0a6416594230b3a472c467427f9ae200ac39c947284ab482422c82551ef508ae5ae813f04fd06ee01d843d094e10542ae920908b653fc23b805728b60b7406e81bb0456159c86e815305220dbc12b42618afa402413c8c65108631ca12ac03b087a129c95f94ff282611dc02b82dd01ba06ec115863721ba05941488d8121a60cac75f424181ba00ec8be914521b901ae0358c93024d06d610a8254835f10f4ad7406b824e01ac0d782f90482098469f848705f209946a887e920aa2e4421f94e7036a34f46a5836d26de004c00e855704b109866b3803f090e1f9c79f8f5704f21fa47fa908504ca54cc40a855d2a863592120c5c9087e00ac01d92092a66115422d855d168a17cc12e8355044f49fca3941af80d6049c0d7822722b63532113c03f0c1e456c6b893db090e575c6b087e71b6607be79f91bb041506be03592e3005652cc1e1419182ea521a035c191024e0be40d7843f025601ac6a58265090e35440dac7ef10861fa47fa90550b92443caa190bd092e157413c90e480d70be409585c9083200fc03583d3090e09843f487ef0fce1e247fa88431e7e2094aa18f570506161c30b86e91afd01ae01f84870fce3cfc04c8f57030a09e403582ce835f00ac0d7947302d657346df41af85f204ac01f802b035e3b0c15d95cd1c4d06be24387e91fea55bcaa14191824e0be48ad812b032235346d9803f090e09943f38f3f13be3d5c6b0827902ea214a0c8c02b22b6121ca3987e702ca05ac79f95cd1b922fe401d84a720c2155c13c828a825710fc239936f097e152c5a2805b035e06d4b038566824f04ac8098241086a04acaca81df07e20be40c885c9024e083411382a100fa4c9c5db81ee85432e540f7424185f204ac0c881272026041415080e483df0a4422480bf07d209947fb82e5048a09042d385af200e467c872938b228a1b3c20b41a787d202fc0d38fb12c2a048ca28801b1ebd0646093819103be320c1f484352b2a0fc4224820d22b636cc5dd84f7052209947fb905705ca35842d7807d24d643942e384168323049c809915b1b49049e093807f020a03941f480bf052209947fb961105c9049e093833c825704ac0c881ee854343f46bd41ef8892007ca9991691b521574aa341918056548c072801f005600ec09984a721ce0642095c12b22b6007c22491691b4904ae17c812b22b64a1439d8f3f003e380c64884dd241642b478582a11c8104ae07281278056007c01d940b0266129c87385851c8103b60768127061604ac70a8e60824f0574076886f02ba03b41a0812b03de049c072801f05f20cb414e863d06fa0bf46ad8da929ce3da4201432d803e0a7423e863d06fa0bf46d181bd028202cc00983391ed6129424f863321c218c2093c2f9024e039400f829d0c7a0df417e8d5b02d20cb2093c01f053a18f41be82fd024e0cb66d486d90bf5049e14e863d06fa112423e81650076129c06e8bef1ed603cc196812706050d06076812b067b3854072433986fa112400d8013236a3dac20a86330dee42fa19bc47d053a0ecc059432d853a11f40598013082211647bd41ef825621bc0f7432b8e761cf43ef87e909720f620f7c1ef01c90c3e85f953283df020c00f8c9105f20bf400f80831c2a3692095c12b03dd0c2e8098d82844f0a44132905683df432c149412b85f20b12076c15d246e07bc11380ed0256007c6d386351b6a00ec09984a721ce358c15ad35713bd04ae015947302d604aa149c01f1d6506be239854b26de12fc7e78013200a5792076c0ed03de0c3c015801f007e06bc7579461057638720d7c4490c7a0be423c854b05261784991830b0e9e06bc181853b051304fca8340ed8106007c91b82f905120ad417c801f007e18f41848da31b520a4c2f086d90bf6121c0b287e71e7e02644ef81851ab603b47d2874f08aa4432167cdb713be3592144c03f03de121c3f38f3f1eae026413c81850615089e0ae81ef246e089c6a7802b28e605940b5901d1b95089e00f822700560c3ca39816502d640746e24227803e0be41848d4683df48dc17c81ef044e0a241678e8f257e0392167c30901c90a26167803f003e0cac01584dd02da4a1c8d8842f030a061c144914d1e21) (q (ReplayFast.packedGroup 6 0x17246f28dbf21b200241854299853237a21b1c3ef26820d8c3f4429982020a621b1d05509fa491c18d41018c7e00b421b8100853300dc00f843709121fa43f587c70e6a0a64701921b003600f40c190668533007c21b83ef060237846df822da43600f41854071805201ac21b803f2b8a01c411683651d1a0a6424083631c250d9601f84372be61224aec83631ca108b6035802d086e08b431f8101820212221b1c7e91e761faa185c037283108b60f2822c85eb10dc74795f324d2572c72942d7a4360392038c06b0052571416b8523005a10dc98d84090aba01c472f95f30c1249a216bc1e5086e398484292692b963892116c07b005a10dc1f78c491d7e313432141e580f600b421b83ef0b921214a4a8be528921fa43f785131fea210ca5d904d045900a6035843705f200a40f28049058a507417a422b88d2356a0f2c029003e51ec6bd402986160b5c03582f903ca00a41154341897e152217ad28701c900a621b801f012e4a1c01480e517960bd41a0863f05221f445a793ab04d24324280815302ae005c122909905c10d0621b802d1ff60f0a115c437005a08ac24087e90e7a557c1e1422b803e10dc1158c9109021fa439e9581034e3902115c02d086e12143f487c7080e125c11542f58c7e0a443e882692192070c8fb82f50a1d079618582d700d60be40f2834086a701cc6dd41e5803e00b421b863f03ca2ea424487e90f8e101c20484970aba0d4c1ff80731b510d4e23d8291169e4eac13490c90042007400b860501660e2486e91f683cb18fc1ff8443243a01cc9a087e70fbe07946db4341803e10dc6d284890fce1f7c02b921b088607946d9430b80d610dc0248d8300d610dc1858049098d0c2e035843700920b5c0358437068203241a9830b1a990d4e03582d70682032421b82dd00d60b5c1a080c9086e0c2c21b8d712be649a415c8d6086830ffc17c81f3068235341a8c63f00e635421a0c1d1043300fc03d802d086e0fbc242900117ca128c03394490fd21f9c24d8499068e3cfc10c90ad1eae00441dd80fd0506046c3aa8fa301b213c45da433d805a10dc5f280670673125c088917a861718fca9842dd888615a216bc06b21da131c03582d721da10dc6c183ef020a359c18095d31aa90b5e03590ed1b0600b421b83ef0b9212146a08b99173a2f943f4807b045a3fd43d485130be90b3e10f8e9e856b087c292419f8d5a067a150c01f1a49094665882a11985090600f8de082bb1a8c215406b80d633f40ae806b0ce201ac0ae9237003e36240158241003e362401595232b9a0392120c5851c5505760ae941d04810576120815d00d60ad490e8ecf059e39941288e2908864d1425682d7291d09467678443268a12b4128818523de0b5e407840284a3015c804803728f209441a642cf9d9e13dc769847700ae02dca488ed10b92545442042b582ba01ac12082b5243a3b3a15ac15d00d6361c015824109ee0ad473280d12506133c94c42b59b0e00ac60b82ce8483057403582411bda00fc23a858f0886507c88b8ecf095a092e2f082dc848305740358ded0496399415a824104164f6c71442b59cca37b401f95d71d9d092e035815d04960ad462e82f92a890ad60358ded048201ac7678ded02660b5c15a8e2885af05f401b947925122dfc22c837f0129092e0ae806b1bda361c065802b0496548c732424b9b0e00ac1258ecf2a7a0b3e2c28e288497361c01f802b057638a40b88241830a41f20b8c171026643cc16b8209040e117c1bb8b7f01ea004c264857082bb01ac0ae886f08ee516c17c843f29fe4d14a09830b0672090423680390f1a4d94889859d0b3613242318525049615ea120c2f906160ce421f934529fe164c2c6857d08ee015ca2d80d1256621aca9d80ad04f2518c167816504810ce621f9345097a53fc2c6847728b656e4a04825301a212948bf831101590c2e95f830a865b36440c78d8c859f0b3c243430b887e4d14261941329fe11dc02b910d094e04cca99845b1d3e19042ce84f3272a4e4c81080f527de0084b0d839716090c2674f86d90caa05ac71842cf8fd21fbc39e884321a636446328d8e84a711ac2ec918504a50a669e489de83df4214719415d80d648dc0ae81ef059e00ac14c802b2a4600fc23a82f9180e26bc2c78351095a0b74a0f8e6885bb13dc16e9328859f350c6b4803f2bae507c6c641ef82ba07bc167802b044d0b3e6a18d57210a35a20f7c2cf03dd0a66a918dce83df05746a18d69007e121caeb87e703de36320aec29902ba0c2417c812b00561614717415d82ba0c2617e802b0b290bf66a182b51aad0a6614c82fd02ba00ac3e1801d0bc2193412e937885fb0bf427b847505f21f0c21f89af0036004c5a284ad06121f7c29581851fc50c2617c873b21a640f40b2825d22fa4b6488942fd9a86121c3f3803f09ee11d42f089af0b1e0b9625682dd9e7e1f7c7ab852904f2534a14cc0cb257e0be40958e9909ee0a64167c02b090e51cc3f487e702ca1cf479f903d04ba214c13c90611bb90a666a18d911b1e01eca4b86411129057617c812b1b1901ae035815d0cdd09fe79f827e83f7007c693419d803e32ea0aec06b02ba07ec809815d00d60a640ce42cb8e7a1d8ca649282853321bc0fd419d82ba01ac14c81fb21960674661941319f2456c69a80031a710676a0990cb012e) (ReplayFast.packedGroup 6 0x5ac712419da43a10dc01484850fd21cf486987ef0fc6210c526802d17ca06467fe81218a2a126433c831500f2179c1f7812103221a5c34a832905661c546564191832248ec3d4861b0c321aec2a79152824319e41f785150241064634b86990c3905be0b780ed020200a403583ef05f206740c88cb5197e13dc0d68cb100f6083c6598201061506b604b82511e4624d20c8c2f900d600a408080ed02de06741f7802f035a2dac5b08cc919ea13dc15c8231243e336c0c881c0835b01ac014810101da05bc0ce81ad16d601aa0d6c07907de33dc67a905309ee10bca4b94ff0b1e33e20cec083033a32d46618cbf061232fc0418cc3034f087c662419d87fe2dac31f807319f505be0768101005201ac17c816f033a10bc416805b0026006c2398b450f3605e41b58bef0acd06760b7842f25fa067465a8cb327b632c20cec02f044d05be49a81a3033a05bc0248284833b020c25f847300ae4bf416c842c81db0404ae28052817f416c670405381da0404014806b05f20a241ff81a7033a02fc31f80532a9d069e1ff81a7197200bc7be8358834f067405fc04907de02fc10681ad045e0a0c27b843103622d5466081a7196601f40bf9495198640c41aa85f8836313dc05f83e905ce0b1469c817f0266081c0c28d3b0e3a12020d6c273017e0fa40bf8133040e06b40d8801f16f20a621acc01f0b0a3382144c01f045f32ec1738d2481db0404ae28101005201ac1178289085e03b2144c28916aa515a144d5d3009108be080802900d60a241178d0685130404014806b05f2432c1ff8cb7005e012421790cb06b20d7c2398b45097e152c144952686b318fc0298cd9198a33a4aee835886ab006c0098bee868f007c668430b9966330c65f8cc100fa140ca4b430999620bf613f932885cb10bc97e8cba85a7331c66a949919ad0ae66648cf719f201eca4b4285996257cc65a4283997e0b9c699422f85ce32da107ccc107de007ca4b8cbb0352330a0f3c01f03cd07be0f985b083cf54f465d4197a8be147a0b7c049196504a601e82e4820333f4014c16f025200a4035822f047a029c08093410fd2079421b802d0f8e10241ff80a707de065c6e7820f1b81079601b81771eea023c22c81fe8203029c00f81e503ce07bc0808def283e37ca0f7c0a7003e10dc0f7941f070637ba107d05509fa57cc0b4831b0bd214f20f7c1ef0ad9079e072941f1cd9079605381e5020237720f2c60f086e083c0f281e72be639aa117d5f7025105be1178129005201ac21b816f090a1fa43f587c70e6a00b421b803702fa0a0c142803f0616065e70c803f086e13c46348c6b032e3b82142c0a7003e37bc0998be5092e50c490f4283805a10dc099828505720a0c0f2ce3103ca38ca15cc07b086e0fbc27884fd1dc652547704285841e0a0ea8882d2845f00a4035801f02de029c117941f1dae37bc00f803f18be318421b8f7d032e38aa117c0a7003e08bc76b8def03ca3b62117c4372a7a0cf4107c0a707fe0fbc29e856d060237020b7c029025252441a24129805201ac21b816f01a2007c107822f1b1a35a46c484f70252120c04187e71b221f7c13f933f1a8508be014816f041e01ac21b8079005a0fbc17c9287191a4d046038e6904ba1fa439e90db0786171c10cc35506da4c42107c02902de007c035820f1ad2362410c80a71b1e350c0f2941f1b210866014806b086e007c6c4808306ca350caf992690572355a107c437041e4a1c601420f886e083c9439341180a373c3f387eb007e40ac9b3420f886e4a1c142416f805201ac0b7820f1b1a0864053959705fa350c00f9271068e362210cc0291d3e074403585e70106364421b84811b1a007c10c8d89031e350a107c02900d6083c9a0828300f200b421b83ff07de32349a087e90fce1fac39e87c71e7e1cd496684090a2a1ea42f5853d18de31b4970420f80d610dc00f807900523a7c0b781d1005a0ffc1f7808300e60c546468be526824004a39825d092e126c24c87e90fce05940b5851527f63cfc3d4822f01960c242218def18c2083a184c5510bce284434b86b922a508be1178a571c5508be17c844308ee516c02b8b651e5a130c25e85930b1a168c27681330b76093407a93930cce0c1436f95a71f3905be014816f17420be400f95451b11083e0338e17094505be2a5802900d60ffc0b784712b2e509c282854b1efa04cc0bf824d13c21b8c1848a2482df01ac21b854b005200b4041816f01964d043f4873d0f8e4b342038165092e07b6509813313e6083a0b7c02900d600b42a581b3266611ec00f843705f23df4099927702fe4bc427683e107ce05bc11781ed29ae3b620f6c01f090a51cc3f7816b108607b471540d581aa12da1b2c01f243a36221a3c18502e10b1e0c78d74850b039402b82d6850753443f441e78b9210dc24287ef108641343f38f3f007e128c0339449254e42b407e8347050a0a0c7a440718d3e079a014c029202601c214cc63f284101c614c82c700e10a6603580710052571401f801f086e0a64a3d80e52bb23aba14cc01f086e0404a3d80e52be63872080c02d086e4a2c0c28747215a04443a4924d05a501c6014806b00e20a646f481012b8a00b400f84371b9a12243f487e70fd61fc43e387350ef2101c0048e0f1c062f745ef84430c5605a40c591eb0279002621b83ef0602))))) (q (q (q (ReplayFast.packedGroup 6 0x288a02ec0090052024c15780a7008a0674008805d07fe11c400f8437283e0394af9822a80bb007c1008da6802300a4022843700ba128c11c823703a200b47d5840900ca157c0338437090a1f9c79f90ad01fa00fc7ab87e9094608e411b94491f564dfc03d802d07de126408d875502be1cbc00880d913be3112032c067086e12143f38f3f215a03f401f8f5728924dfc01684090cf2046c3aa875b02be2064325856480bb152c01480451f564dfc0168437081200fc03d8093055e029c00480652a1a4a9c2af84a300ce121413d82390fce1fc479f90ad030a03f419e84c700ba420a032c01f1d623284a0f8caf2a89017608881d1092e00b41f7931f02fa03cc06987210e52026a022c02901260abc053801f1bc2024c0048029008a11d4016843707de110c2c7921f1e8e445c5a28425007a12245f290010fce1fac24c849b0aba1cd40328235234a170402e84d10d5625cc58685dd059253542ad952c808b0abc0538de88013002482d80c480130024022808f001204d406a83ff01fe0ada09ac0c520b6002409a808e8013023c04982af014e00246654135803e03540048045085e3404090c82d220a00f42be8f5b241a0b42022c08f050201ec06a800907de1214ab294951e721fa43f3800b0d321d8c79f8045244e0bbc5ac8147228503560478093055e029c0048cd505022e1c5c280c501aa34cc24395c726961f9c67b8ce71e7e489c7ad8185007a05cc01b80dd25120d34099917281ab0024049808f055e029c00f8d2519aa035421782071059035606a8093011e0abc053800919aa031424287e71e7e572c91340d5811e002404982af014e06ec00f8d25170e2e14aa2408f818a416c0048135085e023c090807b01aa172400f83ef2a4252642438ce119ca525c3f787e7105a11cc88284bf09ea210c79f803d0afa02648f98616826b035424287e700120fbc9ec41218012183c04983ef05a50356062905b0126002407681bb011f069c0624009818a024c01482af014e002411e80d5086e00b45f28135092e00dc0bb81e501ba41fc047850b06fe058206ac009086e12143f587350fce1f7c3f482af279a029c6eb801f1c06293421b802d17ca19e43e383ef093203546e4822d03c903565ef8bdd1c061d8c18d81690b9e174440887f90242383c8f380d5291d048629184bf0966110c5034009855e029c9e68121026a10dc24287eb0e6a1fa43e387e7279a3df40044135886e4f341f783011b7d04861578134808b0a0403d801f07de1214ab294951e721fbc0008045108640045f28f350ac2157c2c3848d21e903160908cb7036200bca8d802f01260484062952319ed06c600f812102de3402090c0c50c1e024c21b8029279a0abc00f80d1014e04845a88d46824300b421b82af014e54346f340c58126014c1579597014e031409081b1198232c40f380ff197d06c6017809300a60abcacb80c52a36341a090c09300a60abcacb80c5003e04841508cbb05e23382090c05301260abc0539597018a048414081b116a632cc9a581f3197d06c601781b12a36024c5c28ce709fa09840f78d32836300bc049950d1a0d04866588cd505e2331a062c01f055e029c21b93cd018a380c1758d46818b10dc157860f16a1024eafb8093003e04840628ce10242024c5bc85e7096207b2062c0930242007c0628cba824357dc090405b885e20b4137805a834f404c080419184da016a090c093196e05bc090802f2a460712090c083012634240b78093032206c465f820d1962069c090420d890e1f9c79f8281244e4d2c32241b1812606440b781b1085e069c4168cb1040f00f40e0d3571eb506c6049819102de0abc24287e71e7e05fc09080cb1962489c0c2854b20d504860c88093024106460b781b103820644217802f055e024c2f384b1010609b402d815d04aa07b62ed826d043107060e0842f055e020c136882d00b7176c00e805b04b246a4a0341c1890a1fa439e80931efa4b3c66e41b1805e024c5328254832312143f4873d259a1fbc3f18843005e2f940c89000834f024c20c82e5034e32fa090c485243a32fc0c78cc48127024c0908a4d0aba11bc00f826f2b2630540b283631c3906b615783448243007c04981211af5024e0e081ad03da00a412e8121055e024c0d841ed824200a49e6825d055e024c6a041c1949a15742f384b1038210dc01481ad04ba0abc0f68437005a2f9424b817f28b6179c25885db07f6432409180f5060a0f8c80385d7066906b60d681212bee06c20d6c029279a06b409095f71a81080621b8d731a9e49a4af981850326358c1058db4835b06b401482af086e57dc0f6c0d1243a0b720d6c1ad024252440d8c0831b0506b6526855d0242179c258826d035a070421b81b1005107062ed826d08ee516c23784b50b7a182caa68b650d8a124410841b1855e03443ed41ad886e12143f4802d17ca29342f384b1093252442ed826d0cf2516c1f78219173a2e642b18d54833b06b464641218242007c0168437090a3ff43f4825d0e7a176c2f384b11876560410c8e1c824301fc01482af010606740658121191a37a40d6c437090a128c3f382b1213d048621b84850fd21cf4942824f086e12143f4873d21a61fbc3f18843005a2f9424b8a4d1ffa04840b2854b03d906760ce945b005a323412e85e70962020c2ed821928e6) (q (ReplayFast.packedGroup 6 0x24220878d26ca157424b80530a4a4e1436c848704ba1fa42a390550a41014e004844126ca1e3402880bb0b36409c2669548805300e42f382af008a1494004961300a6097c1e9802880a700e4029404580121104a7f811f00a2169c022405380121104a7f857d2c26121c3f787e710861f7c6c185c90c3209e41ec8d7e808b166ca25404383860a8c8044039a4460022014cd83286e3982004c029001200e467f4029890e014cae6800900d600a4021825f0fd21cf401c804480a7002403580290086097c01c943719d5011687c8cdc8087010c01c801f197601140298039003e2de45ba826b054e189a029c01f0072349c5bb8029090e1fa43f387630836416c6788ce102d2014a021c04300ce011401c800900d632c465f84f7005203fc66184870fce178423a89af0b1e04a43e14045801201ac157841b0089019e021803900ce32c45a984870fce3cfc03e843d105a04ac00e803d196a3d5c9ed827919660db4820407d8086019c01c8cc31962002403584870fce3cfc1458f5a80cf507c033843f00720024035802900fa04ac0908b5680fb2e24095406788da11cc0788143087e1e349b28b452221014e2e4807d28b20afc0c490d4808710f443780392826324c6618cbf29fe15f401484870fde1f9c42187df00850116067821a807300e405f8045018a014c00f80671a8e368c01f95d7090e03943f38f3f13be57346ad406781360114029806701b226bc25687c3007a11d42c7824a81b3011405f8d41018b007c05f80450136014c4378d7a813702fc01c8045013635fc0628045017e0024035802901fe3502062c0bf008a360a04dc0bf008a007c6bd804500a610fca7f857d017e00a424387ef0fce210c3ef80670086360a033c045017e00e46bf405d80ce2ac2022d237008a00242714045a46e011402e80c508864d5c04d40d584f253aa02ec045246e002402e806a818b00246ef4045a46e002400f80451d41010e0218c64808b110c796857d283a48dc01c8045090e1fbc3f387df0086210c004802918ca3aa201cc0bf0072031490e8053087e0024035802901aa04846a040d5817e00e4062941f1b0500e6062941f01aa0314004806b005200e422180ed018a00e406c800918fe07ca06cc03901aa0314004806b0052110c06c80ed8242377a06cc00920b6088a01cc0d5018a002403582af08da10fc01c80f1097e152c09591a1064a0ab41d894aa807300e4062843f08da104c2b78473168a10440a180f12289035690e80c5817e007c6bd8009003e48dc75040bf805200241f5806a8137507c04d40938c821492029c00900d600a41f58d78805300a402980ae811f02dc9394053a816002400f8ea1005300a40298d0680cf2a8455b4053a57e002467f404384f20f62014c0291926010c0148053001206b4035405d9bbe078c7544053805256e490e808300123a94754821f1d5500a6004806b0052025c01f805300ce01746d9935721f642b47ab84d913be36e40c282790232358202ec05300ba019e015864d090e51cc12e87e702ca05ac79f906104f2214c711405d83c6507c6dc405389624afc041803f00a601740e08d9c80bb00ac04182af012e064401f844302ba07b40f18ef9057638f2029c083055e025c0294029801200a40418ea710de379a014c4b10052379c2588029243a3b1475f8487031e3b1a021c0091d4d00a6014843f23b615d4a048013002e55340ae82a9228900a600480291a8a00ac5ea81ed0b0a370a014c00900ba010c6cc80291b39010e004806b090e1fa439e802b207a4a0ca84804303d50176004806b055e4874029c191243501160048ea48053121c0c78d9e802348746fe40098022014c02e8045090e1f9c79f808f001210c4217802900ce4f6c05f8f3f01360112033c04501360392004c053002200240498067055e08f402e854d0ad228842d285ad0b6a16e450f8a1d144627bc4178349043a3e1a02ec05d011d019e047810100a601140089461047657cc66e405380ce014c04780c5008a121c3f38f3f085e026e23a85e1243e163c7a3803d01363d5a062c04500a6023c00f80111a0211d42f0921f0b1e007401e92a7013709e49e5408f802200246844067802219ba029c05300bb007c008941f1a01014e00f801100122e245c595451a4d00a6022801100ba019c029801f0052023c24387e90fce1cf49b48cb5197632fc0a280d4811f00a4033805d003e023a029c09b008a014c00f806700ba0044062848681ab011400f8011090a03163f487e70e7a4da465d8cbf0bc213dc23a858f243e110c094911681370174029801f00ce023e008941f2a3a32ea033c0930022341a02ec0110012024c0fd8d39198654740b740458126011415780a70022332a022c01102020be40148045068e09c417140458052040400880090c2900a600880ed02de039400f8b6b1975004601482af0126004411e802d086e01147d58409007e002402e808f2892128c03384850fce3cfc7ab90ad04fa03f40fe854d0ad228842da8a22811f00b421b8fab081200fc00f85232892128c0338485046e08e43f787e70fc63cfc7ab90ad04fa03f431281fd011e36f407287171d69023e00f82f500cb507c758405d80520abc0498011047a011401684371f56102401f80a700ba51242518067254e09f42a6856924e208142da80fd03fa) (ReplayFast.packedGroup 6 0x35bc163848680fb002401280ae80bb002402e922300fa02f41678d8c80fb0024911808a80bb002403e805c815f0334608408b808a00a400183511a85010e0048477150601142f384b1008501f605e850680e700a400480251b9d01760148390804f09640a78026809f01140418009004a39b2018c5b700b900a6014801f03a2025c02280830012013c018807300fe033432c4073808a57dc018804f0052074404b804501060024066840f0b9500c6027802903a2025c004803100fe03342078031017600a2018c04f005201140048073006201f4ae380af24464f6c0458e20815f02fc014407d809e00a400f80091d2a121c91187e704fe3a62039c009098e488c0148d772b8e35fa027c029009e2dac0398009008a485c04180030b96488c31f835280e7013c0148b6b0012011490b8029098e121c3f3827f244635fa027c0450106000c7548029003e000c0048ea100a2488c2228ea50326121c02786e91d55013e3f787e710861f7c9c080ce805300a402780b501ca00240288447012e01fc06693e480d7084c061404f809e00a403580731cba01140048031234605940418e551cc20a0419d934b01fd01ce027802901ca0024222806b008a020c6b98d6f1ad20a0406c8d7480d7013c0148009008a485c001863f00e635d2029c02901c9011602280090006188400480af00d64aec03e80450012014cae38ec480d7002403e82af004a011403580e52492375c22392bb1d1e0a0402882d71d160364748407d80fa0744004806b008a031403f801f01e2279c2078ed681e300248f680af808a02ba062c07d001201ac9248045018a37c400f8ed724463b8495d82fd1dc903660eb800880fb002403e830d001242dc03ec04500120094735406b80063a9c022c04500fa5474035407da5c60364022807d04be4f7206cc003001201f415780251cad010e262804280d70114035807d16d603c203ec06b00063a4a035c07d003e3a54022806b01ca02ee5b5809b803e000c75040458012026c05d801f01b2492402284870fce03f400483ef00061724a42865281b3007c06c40ff892e0fdc70940fd97e637a2022c009008a02ec001866881b3000c0048ddf21823a8205dc0c50136036407f80fd2b8e007c004905b0ae64aec05d40fd81fe121c3f3801f001209fc07e40ff80f6002401280e52576040407f8e608203002401280031cca39b41f7834a81fb27a474a40f1801203b60128e5481b30114062809b01b24f6ca5440d98012009472e40c5813630dc004409b8012026c9248d41008a026c0628009004a279c6bf80d901da0654aeb40ed8012039495d8d7281b30364ae38d7681b300240128d66818b002404d92491a82002412380b5018a002417495d6819f185c0ad852e818b0114004801f23da368a061c593051a08ca05ac06b061a002204dc0031af1011604d80b5008a0024911801f014e378400480252446039405fc01f01774f6ca7740b5801200940a180032446039400f8d9518ea531400f80030301026e0048c37008901ae85b8008809f00a4004922301c901160049223098d00a60048003009e031c0048003216a013a001c0290006020c00f8eb100520024022802501ca026ca1c806a8137002492784c680d7007c0228e9480a7488c75f404580065554109801d000e0024a6f8035089a091c31e91e1287500a600492bb0005001e13283692c05000e00491df003e001c0148009000602f401280e51db23c44a1c80451b4d001e00f80290012000c02991df001202f401280e52a46001ca1b8eb100120094072816d024e097ca4c84f5259638aa029c003005200246bd8045816a086a001c00923be000c004802901ca00e685b80248007000c014801f00723b647028f1127b6390c82d94391b4d00e600f8003005200e476b8e03090e571cac687e90fce3c2c720873d1e7e489c7ad818500024a0c9458da4807300a401c8241090e5634236801f00123eb42ae93bb04ba151c0bd8e1c8073000c014801f098e50dcad58e94800700e40148009003e38147888003240a369a001c01f005201140018f0c808b00a40b6801f090e4f6c46e83131c8500e60148039008a007c0298f0b05fa380a029c01f090e1f9c029827f00d6368a029c01f1c02000c6a34045a40a002201cc029003e378400f81d1028600249ed8c3b1c3a177c96540298012477c029807f013601f401c80290176033402285251d7e087c7624053801202fc8ef809b00fa00e4014800908823a2c6b88e6b1d1e584c0298487018605446eb40bf8012477c04d8029001202fc6dc96131c224f6c82d8e52817f00e403e809b0052002405f9613008a0ad46d940bf8072026c014807d0012110405d8487019a1fa49b2805320aa125ca51854d017e117c06281650a8e07fc0e395fb1535031619d8a6f02f6393a05fc44126ca1e340289025084e1684a22409b80120144033cf51004900a60338039005201f424387e920aa3fd405d80cd0bce014c292800908824d9424b809b221e3b8a05dc3ab0011026e2f3800908821e34029855d2a86149203ec00900a2091ca41800880d705b4001812709ea13f49658e2080cf00a42f38009017a584c01c8045090e149419680671dc6000c7364067801202f424385e70a4a063c74c404380864792014c029055e002403380cd0755019e01c82af0bce))) (q (ReplayFast.packedGroup 6 0x9ac04a8459207212ec062802d007e11e421992ff0e621f1498a840720ce08d424b801b01b603d47f390c281a7027c09880510106069c82d813300ee05a401b826b0bc205f40bb802101a609641b08495020105de07984970202277c3a482b500d505a6012805c8263027c0988050813f01f40418225013e05a40284115822a048205fd41f017d045608a80be82d3416c0bb81190312063c0c384fd02d2132c127d4a5032105de82d8053283e05dc07680bf052602d20bbc1150202061c147806a822b039474f957f2426539a04fc22500a2027c0d3811500a6507c0bb80ed283e061c01f80b529ce449c40141778c7a11e4219803f006e060c138809508b656c439887c520ce034c8eb8100822b507c94581b9030a03740bb8037055e0be423c81150176093a08ac03f08662af4919409f80a20894a0f8c37013606b40678115008e03c404f880329ce02ba04fc1871e7e3cf404f93a304f20d841339080822b0abc17c82bf251606e406e81770c7a11e408a824f8c7a00dc1388bef012a0a5c12742bfa51618f429b82ec857b0fbc87740fb82f21c6c2338f7b243207349e983330216093407d85dc84fb04dc0bc824d04f90896028805320b6060c04b81c70a9a0894080406d812e01b215cc54d13d506a66508049035216c215bc35705f50ad682a910e8567561405a42b1824e56140b042ad93da28145429076845f064ca52422b845608ba044c08900490aa6012808a854300940ae42998bc256c2127c45b049d096e1b6825a850b134c229427d81ba05e496f871b06da09f49ff865f042a418c1e582848527061c147c16929ce2014a52428d8236072c0a7428ba46603b2144c02b23650a1e08795bd026908a62ed826d06da0c5c1148b7a850b42bc2024283846a27e213fc7491eb509f606e817906da1c6c5fb8333065e3e5a139c16902da075a115c187045509be090828103d6146a036c26506da4b2c0bc84670e36096400b826501ba4b2c434837102f20db4233850d051e3e5c9ff8259066601b2131c269057909860ce91b30231095618d874924cd0946012815a83cb08b40f2424f86fa0c0a118d41f0461082ea0f820a8497084c8cd42418a1a4dc211ec37d058108ee31e8510847311ec1934237864a0a1a0a5c16b02965422119c5790956437a117c0e702bd08b60d682e702b508ae0c980fe8007000c5f5422780064c72111c00316f9087e0018f18843b000c5fa421b8006328a10bc003175908460018baa841f000c6d7420d80062eba103c0031b5908160018c9a8403000c64441ff80063a1a0fec003195107ee0018ca483df000c61e41ed800631020f3c003183507960018cbc83c7000c6b641d7800635720e2c0031b6107060018caa8377000c65341b78006327a0d8c003183906b60018d2c834f000c75c419d80063c120cac0031e2506460018f1a831f000c742418980063b720c0c0031d9905ee0018ede82e7000c633416f800636aa0b0c0031e2d057e0018e8282bb000c695415b8006345a0a8c0031de5053e0018ee68293000c778414780063bda0a2c0031ce1050e0018ef4826b000c78a4129800634ba093c0031db504860018e66823f000c744411b800638da08cc0031c91043e0018e4a8203000c70f40ff8006391a07ec0031c9903c60018ce281db000c71f40e5800638b206cc0031e0d033e0018d20818b000c75640c38006368205fc0031da902ee0018c8a816b000c78440af800634c204dc00319e5022e0018d1080fb000c751407780063ada039c0031d2d01ae0018ebc80bb000c68140538006396a028c0031af9013e0018eba808b000c61f40438006310a014c0031b2d007e0018d8a8023000c5d840099bc6000e0048003008a020c021805d00a2012c05e8025089e013c00892f30e823da409b948300a653fc91185a70b5202942a68f212b0613ca008c043008a020c028801f0012113c01480031dda0044a7f92dd0b4e06da027c009089e014405e80250096017402180450bce12c40418003009e308c73b80e503d64d147609331098651f4195405d8086011404180030012113c028805d218253fc91192dd0b4e0d4a02ec01f0012014402180450106524c6d3405380860114041829280a3010c0148045010637a2027c043005201142f38009009e02f485b82168087017402984870fd21cf49798043090e1f9c3ef801f0012113c02880450bce12c400184ff013611dc9a284c304c60f62029c05d00d6002402880bd004a0714029404380ba010c017952300860174035800900a202f401281c480870144021809a80d701ac02e8b6b001200a4001866a80870024223804b02ba000c0218ea480d7014400480bd01d9014e0048051017a00940018e5680a301740458b6b0116014402e800900fa00940e2807280a301740288b6b01150146014800900a601440358025015d01ae004805300a200a4022824704d201ac03b80af85ae375203bc009048e011431f844700a205742f384b1018e052403b408b8052000c6ef407d8a46011401480090c7e043c85b8dda80bb0174afb804480bb002422780450bce12c4001805d055e131c028815d244601f4a7f93450b2612b4261808b090e1f9c3ef9483109a169c05280af291e422402285e7096214046b240af800601140528db681170024263805100ba0abc911807d004a) (q (ReplayFast.packedGroup 6 0x94063817f07f10196032808300ce0464000804d011211240d6803f22d20f5c1034067800201340338069894e152c099932500765334224819f1ed613ac26084a7007604cca66854b264a1a4c23c8449221a54cc2798459217e16ac25d86f70aa9019e04f8065000201341ea80a300d2000c0b5801b00ce057401581610db244fa034c0a30332013400083d50036019c06d8021094e00ec09994cd013e01fc032809708924434a9987c308aa116c08384ef0d3a16ac2ce80691ee6032c08489ec81470194080408b84ca580a032c0012b9a013202cc2af05f2112431e85e3217e5494b104005897a0902000c059010601940c780050242028c04d908d0e823da43a1883703d60004709804d0892047c36c816b007604ba032c001000a01640418065023206240c3816705961dd41274065816a000402c808300ca2f9c08c40658002028c002805900ca097c0e580e880cb0394144808a8003000407c8065283e124a032c0f90106000403280f9016b00040028059017e5614000941f016903e6000850b01460164002808301f2063c090809b03d6423428d873b04f23cfc919818504b503e6000850b01460164041816d01f203ec0d640f980b205b4000850b01fa097c9ee80f90b0103f602c816d0002142c0518005011603ee94293ed01f31cec0c28f3f1e8a09e412d40e9ab0a03f202cc001009a016402680f9089203a207cc0f9000a020c103801f03ae061c14781c481f30004026864900a1028e026844b014603a68b4804c8147013400280a280b306c460c80e8800b014ca308059009a0004041800502322f9c07c819c800b000402c9461009a03fc07d8005030e03e40764005821a001402680f9016904360b693ed01e103fe000805928c2488c07f80ed016a001627e816d0db2491489f8803000a3cf43d540ff80b2518407dcbe7020101660268001055e0be402c81b101d357ac0f14059809a48dc02c804d000203a406180f987664dba074c1d70742035613284f880b3000402c804d08da11e40aa405981d2013400080970022032406e84a70076142c15782f90f3605e47bd83c721ba407c07c81b9052e472c1bb837f04420b7a000c05300ee027c00084dd00b9000604f807f01d20164139800080b3020c08c8be701aa0672000c04d00be064c1ff880901aa03ec39d877310060f0c0ed81dd254200041a186db00b103ee79f89f7051503a6152804c81ab013401a844b1012125c2088455253e063204fc04d013348dc028405985fe4eb2026c07d009a507c04181a700b2026402f8083013e01fc0749597009a03ec00180d5024e081407f936904be110c2c7816b0e861d040b088371ed21b6488391230a3e146c24c840104f6074c50540d5813e026407480590106013407d803f005e11d415d80e504be146c2218f470b1e035207dc05f00fe565c0b881850cda097c03940e9813e026401f805f01060fbc02c804d08ea025c15782e70cb6086c0ca863d0b1e06a411d8119071a3dca04cc08300b2013404f807f01d20aa415080252b2e06b49b4873b1e7e27dc0788171030a150404c40e9a146079202cc04d283e027c02c80e9028a13740a440e981d2056c02cc09f01d2013402c8083035a00fc07d941f032903ee041818f005e028202cc04d283e01640748097013e01fc06481c704560ae202cc04d0886020c04f807f009a11c423a8b45059a03ec28584bf285244144168629002601642a481bf021a07f417c95851831043634980dd08ae0cd48e5830681f7013423a8b45013e025c0748b5b02f203ec086809b0462048412f851b0cda09e40c283b4821b020c04f807f012e0134238847501f6114c5ad810d012e027c02680e900fe032490f8f470562153402c819313d607341e58158821b11d45a2823081d34aec026c09f009a020c0748ea700fe025c0a78131026604540ad863d0302032c12f908d0a361cec2f082791e7e48cc0c2810d0a9605da086c185044e043408d41158262013431e802481d30314098804d0c7a020c08a809f009a18f409880250106183c0b4819b034e011c01783ef00f6097c9ba8feb0e3e03a439d86790abe09ec3e782c9083a4bac97c848b1fc2074c41190230efe1ad4408419b809a18f40394169805e0b6c2d881f92a9e4dd436c84f70e82066c7b484010a3104c604f804d010618f403981a700a65614035404d81060132034c6ad0b3a154a026c09f00fe025c098804d0266009406580691efa152c0b48251023600fc015816b236206140bbc17f041105a6098804d00d2045604f807f012e0094065854b026605fc1048185034e01cc9b4873b1e7e48cc0624069813e04c404b804d026605fc12681a70a4a01fc01280cb0db22794517816b034a0402026c131013e01fc034804d028a05440c0825f051a11c4234404d80d204c404f807f08e200bc234804d04c2063a026c479009a04549b481690e760a6404d9585015d013603f8097019a00cc09b913b1822090c124801b009a11a408a825f02d203a413c8c7d06fa08f485780f7095208da0b4c2b3092501a6098809f00fe025c066852500d205140c0814907b6064c1564069834e01cc02980c500d201da098c07d013e025c024813100ba10cc0624131848e0ecca4140d385ce16c4024409f813e034c098805100fa04cc0be94cb006e00942a581f300ba) (ReplayFast.packedGroup 6 0x84c01f835f239500fe00b802126a20e04079402d852200b421981df067e0d6c02d937d043e044411a855d092e4eac13493510c7e098c1c78604801b00f40068741259a404c028403da02600f40f1955f04e500f6aaf927e801b3da402e803d2abe003201ec3ff2026179c238805d007a139c27a90b9038a414ca3d954e807b179c0519053085e10cc97e8069020a0362006c5e720260fbc00680a300f200dc01e81ff072a027a01ed013020a013a01bc15f020a04d2006d013001a05bc829941d05b500368398291202651ec006800f800e061419b400d93fa078a003c5e11ed21ddc15782f90276076c24b811104ca47e404580070496005c9a883810019001600280bf06ea12a4031400b8a121b242294001807a0004ae2805320b60454026800b0201003607980f501b6430a000d05b009a00dc0c1826b012a116491b8001022a01cc14085c90202003c0068149007e0512006c073022a13f41ae85c90502003c00083ef09ae0c6c0fa883d1e6a1b94006803f054100360c2822b0092124a000c073022a01ec00687512bee000408c85c9057a48dc08d4001800257dc291811500e600343a6880f03320424049400d850243ec913919901e20094073400b801a13f42e48255039e002c3b387aa801f011c006c00d001e475a031d075036a199a026c04d034d016e2198408809b57dc01e4047830e0c6c04e403d807a014201fc03f2b8a01ca01fc001007e07ec0f98046807f01b402382af0002025c01f842f220a15f40fb805b00e900fe03690fb0e961cd43a487c7009a00b401f8047080e0ce40314075808e32840f9406d855e0094023822303e5011e15780250002013403680cf008e04a403d8f7d02fa03c427e827f01de564c0d6406d809e01b42198f7d02fa03b427e84d72b260672036c03f009e43ec3a587d301fe1d243e3802d07de1024203849b093207bc7be923b06360402026c07d013200f601e804c809311cc1a0403d812e00f40438115009200fc04d80a100ea01b4942873b1e7e418413c80af005605b48d8818501120be4307804322ee007400b921b01720314536807c815f45dc00e921b281603b4536811a80eb028401e8075010d01b60508e1300da026a050c09b005600fc024803d010e54240b5873b0e7a46c479f8f3d030e418484982790142079c8bb80dd003a10bc90d914d092604340a240a1822a00aca84873b1e7e418413c816b01360124307803d010e45dc0f88021003a005c10a8361243607a40a586110c7e05fc53b409b80e602260158115007a021c14090fb0a361d2439e9509250a07ac03acf7d02010126024804d807a0172024c049022a069c01f802b0191012601e80870092068c01e82af05f2045402685c9010e01ec07884fd178a026c116812b019e56fc418953301f202ba026c03d0359012601e8087012e01343498ca1043601d40c7816d27da06140c3811928020dd4024830f02a10126024820b0b6101d610d8ca1007a021c04b80df02a207cc069404d855e013432d82e7007a021c2a5813300ea129c99282af0cb6037a03ac03d010e3df408a802b00f6046c27e95090e7656fc0f9814e809b0abc17c81150b9200ac02683c324fe1cec79f906104f2099408090d7241656241b081b1028a095c01d8556809b00f40d18086807b0004027803d23da013401e807500fa00bc07e90b700a501d6026844b229a022406281a700a613dc1f8804703c246e2026c09700ee488c062804d00a62f9c13e8100809b42dc01ec02500fe025c066840f018a009403f8097019a01d4608803d22760924017804d05f205cc09090af2366028407295bd024d013601e802f07fe013406381fb037607fc85791b301420a1a063c0c702da041a03ac07d01f601dc04b802500fe033401a844b026e129c1fc91330d2601d488f94b7200603dc22c845b0b660e041cd84f309de1a8c29986d1217d03ee03f809700020094066807301f605140f581ff288e112c09b803d050601d207dc073012e01fc01280cd00fa04dc01985232266511c22584a707f21054235803d00ea059408185af0a490376015803f0e661d248d7400589420012065d3e70431021e043810100ba01dc01595dc817303748bb8233042a03ea043c07700ba137408a808704de045402e807f012e032c015803f0c1e05d411480b901932d0c039408780ba0454307807f012e04bc0c2811d0dd203240ba8b7b010d0326064854d06e21bfc513412f80ba0454856874d101e042408ec4dd023e0704a2b410989ee4bba06fc4a702660f54132817f049a008406f80db01ea41d4a1f830502110456000804e821b00aca84873f0e6a1cec79f833f17ce385c1ad40fda50603f439d410984960cd2083c1eb023903f63ef8f3f01f9040e11791c3237103fe34c869b0846080207ec4f703260a6c3099258817300043208525031202e40ca40fb88d603ec18891450cce54dc0d791b508fd03ee32b866106ea0c6207cc55d2a8503a63e28803032e102a063d1091eb902fe06e829104d22d3c9d587d1219214040a9801721b902d610f81df0339028e0f18207020a083a04fc0bd013600ac1e1406985e607fa033d45b08ee09a45a793ab0fa2055c00b83c703920c84081810b24824d143ac859f25b501961078c830285009e13680268003000402680690106019c03281948113)))) (q (q (ReplayFast.packedGroup 6 0x18f40008017055e0be414e80190bc20aac85d85910471006600b82af05f20c8418e86ad048a008401384490b8658842c58018804f00040108497048a0a741f282e104ba004403e93e9004d00860008017055e0be404180110036008403e8027085e414c0c781190053059c00740278002091414e83e505c20974008807d26621d047b4873f0f921ab418e8321243a0abc17c8017010602f402e802b003658842ae84090b62553c21980ed29ce124a010c0010d5a0c74190847b089258842bb802121ee3daca9a85dc80430c7419086f70d26016200cc001228a103400c40118022014200ec001009e077c062401baabe000200ac0150001004e0008013020a036400080bd1e62017200bc001005e077c30f81ba802b00bc0ef81ba802702d40004011a0260002005c001008a005c0d9847b002a0f242a58021016e023c91f946f0022006c009801d00e2002c3648259027e0234104402180a2005c027801723260174aae80270052008400a83c9035601f418a802d8056031408095092b121cfc3e4873b0f9e00ac020805b220203fc52c4021802e00540d980208053029c0a8814702860604014825f0db217243324027802e55742a580150d3e01140d9847b2826009c330850900161b2437d917f27fa19040718fb5063e16648164027802e00541e4869f008a1c0481983cd0026007497a91128043015c81987010a12075200ac0170366152c2a184bf228e13d43ce963123260174062810100420144015816b2a121cec39f87350f920052010c54b036658c48d340178366152c999890b10c22fb400e8055210e28dc1bc838502464bc2008c7010386004200ac3f10056010403c82c91e7a0404886807d08663f9419f840727a200b2008c3cd0161002602e80012926017401a8009000211ec28581bd2076012c33982f706da0a8c14f80e102c600542104009806a01740048497000201441b6816d004e176c92a831704da096401080170152477c03e92cd289a45043a0842f0aba3da4008803307bd009e02e8009004e000201ac05104e601740048497006a01f496687411ed2528c080403580ba129c0044033a2ba06da017d45b0175009e92484a700f90096647800c801300fc01a80010012020c9248029017a00940a2816d006a000405e8009010649240c0803f0052054412f80850e821ddc00094bd030a02f40419249030200940a294a5028d002601a800900f9004600092490bb609b403784f517c61b4c13a4009800249242ed826d07f6432409b802f02f200cc004831502ca012c966873b1e7a113c7c780110202010c0f6804f09fa009c9a8834f24ee012403b4011800202f40128052801300bc01f80350002085c01480112492176c13683fb02f2075c004844f095e000405e8025007e078c0b7820f09fa04dc01a8029007a49241068211005e05940258f8f0b6613bc256948f0fbe16bc09e80e8801300bc01f8035005205e40eb80012492176c13683fb219204dc0198001007e00d40148011017a00940f18217009612bca4184210492113cab1816f021600241f6818b047d00be01a807d007e0144000813701ea49248db80211fde012c0198465024a011c182804d09fa00bc0009249009600cc05e802507861cec79e80278bb6009a026c21d0bb642240754049826e000405e8025089e04f40604047800202f4012949f24fd00fea498000806b442c01f8001297e00d405e802523be1134208841508aa116c2ae805300e6069c028816d04be02143a18837008e000402582a7297a41cc8e683cf0585011e0d391e9009d00fe00080bd004a012c801844b025a045c2d99481089604b426084ee801352e400f40018002002201ec02f00a100de05e81d10019003e05e805d202607440068207250a1cec3ef8f3d000a0abc01e8037007e087c007811901aa43aa01fc1d103be0674a0981d903420652007c0bd00ba404c0e8800d040e0014157800f007900de05e805d202607440068207000a0abc01e8185006e1f440ce81df001f087c0078047032900de0c287d100be07440068037033a077c19b821e806f017c0e89013000a041401b800f0316075a01bd013020a06140e8805f000a0034157803d094e00ec17c829104ca1bcc0dd8037007e11ec93b83691f6a02cc18281392479011e839829124ee1a4c0a095bd06ea016201fc2650522022c12b81bb0aad003e94287411ed21ddc39d8f3d2542457433a800f2abe043c298814d0316035c0ee849d0f7a0efa007d2850e8241cc148800e807b05140a88181202600f40148471020a4a140a1874109ce3da427a8600801b0014a05807c800b003400280a700ba014cafb80c500a210cc0418079062a05b4942944d1fca1cec39f8735067e044c016c7cf0936126421983ef03da013c91d937725a21dfc431857f09f6174a006c005001a029c03f80d104da0114a2d80cb015a09da006c005014e57dc0284005855e404c14882f9001a00b4008820701064eac5a78269041e00740ef8005018500b6006802d00ae516c15782f9052200fc5a78269000b486c0028066807f00f4966873b0fbe0a4490e844307b20652016c00d00ba00b4041847d031e0674942873b0f9e0ada016c03d055e0be41488069250a1cfc39a87c9005a067405d93ab169e09a431f803f092e12a4250914100c615743638604807f) (q (ReplayFast.packedGroup 4 0x2031c0650001001e003852480b7001c101800080b32c6c00040578646000202ac0071d3d0136a7f80008097213c0004049aa760002023d345000101160008007014d010e796800080834874000403fa83a000201ed009000100de0488000806b4acc0004033a7260002015d155000100a600380d0804f001c0bd4023800e1902010c007024d007e00380e4803b001c039401b816e000200cc007003d005e23b8000802b015c00040118bfa14e2003c001000e55840008007219600040038015004600440d34015802218fc0d34011802a006c0628101000e0044173807d0a06004403c95330aba01ac027960f2a8500560038013801601da007c0a5023d001e029800700360402003c007000200a400840078002003c14e801102ce02f402e802b01021d04009818b0086001a009c001002e02f402e801102ce00ac04087411ed2539c0b0400f809e0004008807f0036183c0828019002600540078118802b000421e801b03b202b425e941308ee005415782f908d6094c8bf8575050a180c16a8be2801f0004008816700fe041400740138002004403f81050036004c03e8021032a04649a3873b0fbe00740c84021855e0be400980190002006c033401d8dd244aa00cc60f0039004e000921d0002004403e801700fe01a401b8012802f) (ReplayFast.packedGroup 3 0x20fc13c805b007a0164019802b003e4ce40b583308007002c0118007008a110c02384ad008615f4002807f246e006c01b8063029200d4001827905290016022803900ba01f4a99855d00a200740d34001800248dc0028050800301f40228005005a00040284005805a014c004805f004a001403e4025805a014c004940b2a6600940d3402d80d2019401c805d0832019c041807d062a013c016836d00ad01a6032806900da5644028406d808a0542034c0650bce019e022807c80cb106c02880652816069a032c03900ba54cc012c55d003b0074035908d04be02aa000c025000100be0178000801b00340004005800a))) (q (ReplayFast.packedGroup 2 0x12c2c984e5246e54cc02e80290b42166c02489f1141a472c03089d6800700fc02784430086000c035800b257e02942d185a72b22001402384ad0afa004c0058015002e13dc374883f04f200f402c803300624ce400840058886011c256804300aa002c01084f70032009c2be8039002a005c05286e90b46) (q (ReplayFast.packedGroup 1 0x40624003800e010c0208003000a01f4022801500ba0024a4185a7001d001e001800500fa011402f800c800b000c00a8017000200bc21f803b009a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37738 : (runProg 6 (evenMask 217) (s37738,get4 s37738 0) p37738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h39 h46 h48 h56 h74 h82 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z821,(R (R Z4842 u8 8) u48 48),Z821,Z821⟩,⟨Z1726,(R (R Z6296 u18 18) u82 82),Z1726,Z1726⟩,⟨Z2797,Z7140,Z2797,Z2797⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4004 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1158,(R Z5228 u48 48),Z1158,Z1158⟩,⟨(R (R (R (R Z2032 u38 38) u39 39) u48 48) u56 56),Z6564,(R (R (R (R Z2032 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2032 u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u121 Z2974 121),(R Z7460 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4296,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z5736 u48 48),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u37 Z2290 37),(R (R Z6797 u18 18) u82 82),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3259 u128 128),(R Z7768 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u94 Z711 94),Z4584,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1532 94),Z6009,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2613,(R (R Z6956 u18 18) u82 82),Z2613,Z2613⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1788 u39 39),Z6340,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2837,(R (R Z7315 u18 18) u82 82),Z2837,Z2837⟩⟩,⟨⟨Z331,Z4052,Z331,Z331⟩,⟨(R u85 Z1187 85),(R Z5320 u48 48),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6618 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7522 u18 18) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4380,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1381 91),Z5788,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),(R Z6848 u104 104),(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,⟨Z3327,(R Z7848 u128 128),Z3327,Z3327⟩⟩,⟨⟨Z749,(R Z4652 u48 48),Z749,Z749⟩,⟨(R u94 Z1548 94),Z6056,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 Z2677 116),(R Z7001 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1022 116),Z4992,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1848,(R (R (R Z6371 u18 18) u82 82) u104 104),Z1848,Z1848⟩,⟨(R (R Z2909 u104 104) u128 128),Z7367,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z390,Z4140,Z390,Z390⟩,⟨Z1229,(R (R Z5490 u48 48) u56 56),Z1229,Z1229⟩,⟨(R u108 Z2203 108),Z6728,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3132 121),(R (R Z7559 u18 18) u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4456 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1399 27),(R Z5850 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2430,(R (R Z6887 u18 18) u82 82),Z2430,Z2430⟩,Z3376⟩,⟨⟨Z768,Z4700,Z768,Z768⟩,⟨(R u91 Z1585 91),(R Z6098 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2697 116),Z7056,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3615⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R (R (R Z1116 u18 18) u21 21) u30 30),(R Z5120 u48 48),(R (R (R Z1116 u18 18) u21 21) u30 30),(R (R (R Z1116 u18 18) u21 21) u30 30)⟩,⟨(R u101 Z1896 101),Z6459,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),(R (R Z7409 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4220,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1249,(R Z5648 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2265 108),Z6770,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u94 Z3202 94),Z7679,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4528 u48 48),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,Z5972,Z1447,Z1447⟩,⟨Z2558,Z6929,Z2558,Z2558⟩,Z3441⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R Z4761 u8 8) u48 48),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u94 Z1635 94),Z6160,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7086 u18 18) u82 82),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3749,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z825,(R (R Z4861 u8 8) u48 48),Z825,Z825⟩,⟨(R Z1735 u38 38),Z6309,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2803,(R Z7149 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z287,(R Z4016 u8 8),Z287,Z287⟩,⟨(R Z1170 u21 21),Z5252,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),(R Z6571 u104 104),(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z2978 121),(R (R Z7467 u104 104) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4312,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z5749 u56 56),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R u101 Z2316 101),(R (R Z6804 u18 18) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3265,(R (R Z7775 u104 104) u128 128),Z3265,Z3265⟩⟩,⟨⟨Z727,Z4600,Z727,Z727⟩,⟨(R u94 Z1536 94),Z6022,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2619 u52 52),Z6973,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3530⟩⟩,⟨⟨⟨Z35,Z3791,Z35,Z35⟩,⟨(R u91 Z973 91),(R Z4892 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1814,(R (R Z6354 u18 18) u82 82),Z1814,Z1814⟩,⟨Z2843,Z7333,Z2843,Z2843⟩⟩,⟨⟨Z346,Z4072,Z346,Z346⟩,⟨Z1193,Z5360,Z1193,Z1193⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6626 u104 104) u128 128),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7529 u18 18) u82 82),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z596,Z4400,Z596,Z596⟩,⟨(R u91 Z1385 91),(R Z5800 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2403 u39 39) u48 48),(R Z6855 u128 128),(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,Z3340⟩,⟨⟨Z753,(R (R Z4660 u48 48) u56 56),Z753,Z753⟩,⟨(R u94 Z1552 94),Z6068,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u116 Z2682 116),(R Z7008 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3575⟩⟩,⟨⟨⟨Z113,Z3833,Z113,Z113⟩,⟨(R u116 Z1035 116),(R Z5017 u56 56),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6389 u18 18) u82 82),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2918 57),(R Z7374 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z401 u104 104),Z4160,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1234,Z5529,Z1234,Z1234⟩,⟨(R u108 Z2250 108),Z6733,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7566 u18 18) u82 82) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z625,Z4472,Z625,Z625⟩,⟨(R u27 Z1403 27),(R Z5870 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,(R Z6893 u104 104),Z2434,Z2434⟩,Z3384⟩,⟨⟨Z773,(R Z4715 u56 56),Z773,Z773⟩,⟨(R u91 Z1592 91),Z6110,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2703 37),Z7065,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3635⟩⟩,⟨⟨⟨Z184,Z3880,Z184,Z184⟩,⟨(R u85 Z1125 85),(R Z5144 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6473,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2946,Z7429,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z498 74),Z4244,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1253,(R (R Z5689 u48 48) u56 56),Z1253,Z1253⟩,⟨(R u108 Z2269 108),(R Z6778 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3219,Z7736,Z3219,Z3219⟩⟩,⟨⟨(R u46 Z675 46),Z4544,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z5976 u18 18) u82 82),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R (R Z2565 u18 18) u52 52),Z6934,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3452⟩,⟨⟨Z808,(R Z4769 u8 8),Z808,Z808⟩,⟨(R u94 Z1646 94),(R (R Z6239 u18 18) u82 82),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2758,(R (R Z7093 u18 18) u82 82),Z2758,Z2758⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z852 u18 18) u21 21),(R Z4867 u8 8),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1760,Z6313,Z1760,Z1760⟩,⟨Z2819,Z7170,Z2819,Z2819⟩⟩,⟨⟨(R Z295 u69 69),(R Z4032 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1177 85),Z5259,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2102 121),Z6592,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2982 121),(R Z7487 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z4336,Z565,Z565⟩,⟨(R u27 Z1367 27),(R Z5771 u48 48),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2325 u110 110),(R Z6821 u104 104),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R (R Z3285 u48 48) u56 56),Z7794,(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨Z732,Z4616,Z732,Z732⟩,⟨(R u94 Z1540 94),Z6032,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2627 116),Z6980,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),(R (R Z4900 u8 8) u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1819,(R (R Z6363 u18 18) u82 82),Z1819,Z1819⟩,⟨Z2855,Z7340,Z2855,Z2855⟩⟩,⟨⟨(R Z350 u69 69),(R Z4096 u48 48),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1202,(R Z5424 u48 48),Z1202,Z1202⟩,⟨Z2188,Z6713,Z2188,Z2188⟩,⟨(R u57 Z3106 57),(R (R Z7536 u18 18) u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4416,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1391 91),(R Z5833 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2408 u39 39),(R (R Z6862 u104 104) u128 128),(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3351⟩,⟨⟨Z758,(R Z4668 u48 48),Z758,Z758⟩,⟨(R u27 Z1559 27),(R Z6072 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2687 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1079 85),(R Z5040 u48 48),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1885 37),(R (R Z6393 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2927 57),Z7390,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4175 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1241,(R Z5591 u48 48),Z1241,Z1241⟩,⟨(R u108 Z2255 108),Z6739,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3155,Z7649,Z3155,Z3155⟩⟩,⟨⟨Z644,Z4492,Z644,Z644⟩,⟨(R u91 Z1423 91),Z5942,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2493 57),(R Z6900 u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3390⟩,⟨⟨Z777,Z4724,Z777,Z777⟩,⟨Z1606,(R (R Z6115 u18 18) u82 82),Z1606,Z1606⟩,⟨(R u37 Z2714 37),Z7072,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3644⟩⟩,⟨⟨⟨Z190,(R Z3976 u8 8),Z190,Z190⟩,⟨(R u94 Z1135 94),(R Z5175 u48 48),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R Z1957 u104 104) u110 110),Z6487,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u57 Z2950 57),(R Z7445 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4264,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5699,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2274 108),Z6784,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3227,(R Z7743 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u74 Z698 74),Z4560,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u94 Z1483 94),Z5992,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2573,Z6943,Z2573,Z2573⟩,Z3465⟩,⟨⟨Z812,(R (R Z4795 u8 8) u56 56),Z812,Z812⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6258,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7115,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z938 27),(R (R Z4876 u8 8) u48 48),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1765,(R Z6318 u104 104),Z1765,Z1765⟩,⟨(R (R Z2829 u39 39) u56 56),(R (R Z7308 u18 18) u82 82),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4037 u8 8),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1182,(R Z5285 u48 48),Z1182,Z1182⟩,⟨(R u46 Z2122 46),(R Z6600 u128 128),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7507 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4360,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1377 27),Z5778,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u48 48),Z6843,(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R u46 (R Z2350 u38 38) 46) u48 48)⟩,⟨Z3317,(R Z7815 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z739,(R Z4636 u56 56),Z739,Z739⟩,⟨(R u94 Z1544 94),(R (R Z6045 u18 18) u82 82),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2646,Z6996,Z2646,Z2646⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,(R Z4962 u56 56),Z1006,Z1006⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6367 u18 18) u82 82),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2886 116),Z7357,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z382,Z4116,Z382,Z382⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5466 u48 48),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2195 u44 44),Z6721,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3116 57),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4432,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1395 27),(R (R Z5843 u48 48) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2424,Z6881,Z2424,Z2424⟩,Z3359⟩,⟨⟨Z763,Z4684,Z763,Z763⟩,⟨(R u27 Z1566 27),Z6090,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2692 116),Z7034,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5092,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1891 101),(R (R (R Z6399 u18 18) u82 82) u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2933 121),(R (R Z7402 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4188,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1245,(R Z5613 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2260 108),(R Z6747 u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u46 Z3172 46),Z7658,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z660,Z4512,Z660,Z660⟩,⟨(R u91 Z1427 91),Z5965,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),Z6922,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3434⟩,⟨⟨Z789,(R Z4753 u8 8),Z789,Z789⟩,⟨Z1625,(R Z6138 u104 104),Z1625,Z1625⟩,⟨(R u101 Z2734 101),Z7080,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3660⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3992 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1148,(R Z5188 u56 56),Z1148,Z1148⟩,⟨(R u101 Z1998 101),Z6550,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2954 57),(R Z7452 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4280,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5710 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6791,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3252,Z7761,Z3252,Z3252⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4572,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 Z1528 94),Z5996,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2584,(R (R Z6949 u18 18) u82 82),Z2584,Z2584⟩,Z3475⟩,⟨⟨Z817,(R Z4804 u8 8),Z817,Z817⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6284,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2790,Z7132,Z2790,Z2790⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3742,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z822,(R (R Z4845 u8 8) u56 56),Z822,Z822⟩,⟨Z1732,Z6301,Z1732,Z1732⟩,⟨Z2800,Z7142,Z2800,Z2800⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4008 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1167,Z5235,Z1167,Z1167⟩,⟨(R (R (R (R Z2033 u8 8) u38 38) u39 39) u48 48),(R Z6566 u128 128),(R (R (R (R Z2033 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2033 u8 8) u38 38) u39 39) u48 48)⟩,⟨(R u121 Z2975 121),(R Z7463 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4300 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R (R Z1332 u10 10) u18 18) u30 30),(R Z5737 u48 48),(R (R (R Z1332 u10 10) u18 18) u30 30),(R (R (R Z1332 u10 10) u18 18) u30 30)⟩,⟨(R u37 Z2291 37),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3260 u128 128),(R Z7771 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4588,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u94 Z1533 94),Z6010,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2615 u52 52),(R (R Z6957 u18 18) u82 82),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),(R (R Z4886 u8 8) u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1791 u39 39),Z6344,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2839,(R (R Z7317 u18 18) u82 82),Z2839,Z2839⟩⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,⟨(R u85 Z1188 85),(R Z5333 u48 48),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u74 Z2152 74),(R Z6620 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7523 u18 18) u82 82) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4384,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1382 91),(R Z5796 u48 48),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z6851,Z2382,Z2382⟩,Z3331⟩,⟨⟨Z750,(R Z4656 u48 48),Z750,Z750⟩,⟨(R u94 Z1549 94),Z6062,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u116 Z2678 116),Z7004,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1025 116),(R Z4995 u48 48),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2915 57),Z7368,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z391,Z4148,Z391,Z391⟩,⟨Z1231,(R Z5492 u48 48),Z1231,Z1231⟩,⟨(R u108 Z2205 108),Z6729,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3136 121),(R (R (R Z7560 u18 18) u82 82) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨(R u27 Z1400 27),(R Z5851 u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2431,Z6889,Z2431,Z2431⟩,Z3378⟩,⟨⟨Z770,Z4704,Z770,Z770⟩,⟨(R u91 Z1586 91),(R Z6100 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2698 116),Z7058,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3620⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3868,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R Z5134 u56 56),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R u101 Z1898 101),Z6460,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),(R (R (R Z7410 u18 18) u82 82) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4228 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1250,Z5666,Z1250,Z1250⟩,⟨(R u108 Z2266 108),(R Z6771 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7680,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z670 u69 69),Z4532,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1468 u21 21) u30 30),(R (R Z5973 u18 18) u82 82),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R Z2562 u52 52),Z6930,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3443⟩,⟨⟨Z804,(R Z4762 u8 8),Z804,Z804⟩,⟨Z1640,Z6233,Z1640,Z1640⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7087 u18 18) u82 82) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z826,(R Z4863 u8 8),Z826,Z826⟩,⟨(R Z1737 u38 38),Z6310,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2804,(R Z7150 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z289,(R Z4020 u8 8),Z289,Z289⟩,⟨Z1173,Z5253,Z1173,Z1173⟩,⟨(R u57 Z2067 57),(R Z6572 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2979 121),Z7480,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4316,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1362 27),(R Z5757 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2317 101),(R (R (R Z6805 u18 18) u82 82) u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3268,Z7788,Z3268,Z3268⟩⟩,⟨⟨Z728,Z4604,Z728,Z728⟩,⟨(R u94 Z1537 94),Z6024,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u116 Z2621 116),(R Z6974 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),(R (R Z4894 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,(R (R Z6355 u18 18) u82 82),Z1815,Z1815⟩,⟨Z2850,Z7334,Z2850,Z2850⟩⟩,⟨⟨(R Z347 u69 69),Z4080,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1194,(R Z5366 u48 48),Z1194,Z1194⟩,⟨(R u74 Z2163 74),(R (R Z6628 u104 104) u128 128),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R (R Z7530 u18 18) u82 82) u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u108 Z598 108),Z4404,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),(R Z5813 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2404 u39 39) u48 48),(R Z6858 u104 104),(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,Z3341⟩,⟨⟨Z754,(R Z4664 u48 48),Z754,Z754⟩,⟨Z1553,(R Z6069 u104 104),Z1553,Z1553⟩,⟨(R u116 Z2684 116),(R Z7011 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u82 82),Z5019,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u108 Z1859 108),(R (R Z6390 u18 18) u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2920 57),(R Z7375 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4164 u48 48),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1235,(R Z5535 u48 48),Z1235,Z1235⟩,⟨(R u108 Z2252 108),(R (R Z6734 u18 18) u82 82),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3143 121),Z7643,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z640,Z4476,Z640,Z640⟩,⟨(R u27 Z1404 27),(R Z5871 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2468 108),Z6896,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3385⟩,⟨⟨Z774,(R Z4716 u56 56),Z774,Z774⟩,⟨(R u91 Z1596 91),Z6112,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2706 37),Z7066,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3637⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z5153 u56 56),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1937 101),Z6475,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2947 57),Z7431,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4248,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1254,(R Z5690 u48 48),Z1254,Z1254⟩,⟨(R u108 Z2271 108),(R (R Z6779 u18 18) u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3220,Z7738,Z3220,Z3220⟩⟩,⟨⟨(R u46 Z680 46),Z4548,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u94 Z1476 94),Z5981,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2567 u18 18) u52 52),Z6936,(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3456⟩,⟨⟨Z809,(R (R Z4777 u8 8) u48 48),Z809,Z809⟩,⟨Z1649,Z6245,Z1649,Z1649⟩,⟨Z2760,(R (R (R Z7094 u18 18) u82 82) u128 128),Z2760,Z2760⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4869 u8 8) u48 48),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1761,Z6314,Z1761,Z1761⟩,⟨Z2821,(R (R Z7293 u18 18) u82 82),Z2821,Z2821⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4033 u8 8) u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1178 85),Z5262,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),Z6594,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2999,(R (R Z7502 u18 18) u82 82),Z2999,Z2999⟩⟩,⟨⟨Z570,(R Z4344 u48 48),Z570,Z570⟩,⟨(R u27 Z1368 27),(R Z5772 u48 48),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u46 Z2335 46),Z6826,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R (R Z3288 u48 48) u56 56),(R Z7809 u104 104),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨Z733,Z4620,Z733,Z733⟩,⟨(R u94 Z1541 94),Z6038,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2630 116),(R Z6981 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3811,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z985,(R Z4914 u48 48),Z985,Z985⟩,⟨Z1822,(R (R Z6364 u18 18) u82 82),Z1822,Z1822⟩,⟨Z2856,Z7341,Z2856,Z2856⟩⟩,⟨⟨(R Z352 u69 69),Z4100,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1203,(R Z5427 u56 56),Z1203,Z1203⟩,⟨(R Z2191 u44 44),Z6715,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z3110 57),(R (R Z7537 u18 18) u82 82),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4420,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1392 91),(R Z5834 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,Z6875,Z2414,Z2414⟩,Z3352⟩,⟨⟨Z759,(R Z4672 u48 48),Z759,Z759⟩,⟨(R u27 Z1560 27),Z6082,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2688 116),Z7028,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5052 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R Z6394 u18 18) u82 82),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u57 Z2929 57),Z7395,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z406,(R Z4176 u56 56),Z406,Z406⟩,⟨Z1242,Z5593,Z1242,Z1242⟩,⟨(R u108 Z2256 108),(R Z6740 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3158,Z7650,Z3158,Z3158⟩⟩,⟨⟨Z647,(R Z4500 u56 56),Z647,Z647⟩,⟨(R u91 Z1424 91),Z5954,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2497 57),Z6917,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3401⟩,⟨⟨Z778,Z4728,Z778,Z778⟩,⟨Z1615,(R (R Z6116 u18 18) u82 82),Z1615,Z1615⟩,⟨(R Z2722 u21 21),Z7073,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3645⟩⟩,⟨⟨⟨Z191,(R Z3980 u8 8),Z191,Z191⟩,⟨(R u94 Z1136 94),(R Z5176 u48 48),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1995 101),Z6534,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2951 57),Z7448,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4268,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5700,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2275 108),(R Z6785 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3234,(R Z7745 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z699,(R Z4561 u48 48),Z699,Z699⟩,⟨(R u85 Z1487 85),Z5993,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2578 116),Z6944,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3469⟩,⟨⟨Z813,(R Z4799 u8 8),Z813,Z813⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6261 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7116,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),(R (R Z4879 u8 8) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1773,(R Z6319 u104 104),Z1773,Z1773⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R Z7310 u18 18) u82 82),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4040 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1183,(R (R Z5294 u48 48) u56 56),Z1183,Z1183⟩,⟨(R u46 Z2134 46),(R Z6609 u104 104),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7509 u18 18) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4364,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),Z5782,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u46 (R Z2351 u38 38) 46) u48 48),Z6845,(R (R u46 (R Z2351 u38 38) 46) u48 48),(R (R u46 (R Z2351 u38 38) 46) u48 48)⟩,⟨Z3319,(R (R Z7816 u104 104) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z742,Z4640,Z742,Z742⟩,⟨(R u94 Z1545 94),(R (R Z6046 u18 18) u82 82),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2674 116),Z6998,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3818,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1011 u18 18) u52 52),Z4979,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6368 u18 18) u82 82),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2889,Z7359,Z2889,Z2889⟩⟩,⟨⟨Z384,Z4120,Z384,Z384⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5469 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2197 108),Z6722,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3117 57),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z608,Z4436,Z608,Z608⟩,⟨(R u27 Z1396 27),(R (R Z5847 u48 48) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,(R Z6882 u128 128),Z2427,Z2427⟩,Z3372⟩,⟨⟨Z764,Z4688,Z764,Z764⟩,⟨(R u27 Z1570 27),Z6092,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2694 116),(R Z7036 u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5095 u48 48),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R (R (R Z6400 u18 18) u82 82) u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2934 121),(R (R (R Z7403 u18 18) u82 82) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4192,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1246,Z5616,Z1246,Z1246⟩,⟨(R u108 Z2261 108),Z6764,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u46 Z3175 46),(R Z7662 u104 104),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R Z665 u69 69),Z4516,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1428 91),Z5966,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2537,Z6923,Z2537,Z2537⟩,Z3436⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4756 u8 8),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1626,(R Z6140 u104 104),Z1626,Z1626⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7081 u128 128),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3661⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3993 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1154,(R Z5189 u56 56),Z1154,Z1154⟩,⟨(R u101 Z1999 101),Z6552,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2955 57),(R Z7453 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4284,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5713 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6792 u128 128),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3253,(R Z7762 u128 128),Z3253,Z3253⟩⟩,⟨⟨(R u94 Z705 94),(R Z4573 u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1529 94),(R Z5997 u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2592 u82 82),(R (R Z6950 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3477⟩,⟨⟨Z818,(R (R Z4809 u8 8) u56 56),Z818,Z818⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6293 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2792,Z7134,Z2792,Z2792⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z823,(R (R Z4855 u8 8) u56 56),Z823,Z823⟩,⟨(R Z1733 u38 38),Z6303,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2801,Z7143,Z2801,Z2801⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4009 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1168,(R Z5240 u48 48),Z1168,Z1168⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R Z6569 u104 104),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2976 121),(R Z7465 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4304,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z5747 u56 56),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨(R u37 Z2296 37),(R (R Z6801 u18 18) u82 82),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3262 u128 128),(R Z7773 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z724,Z4592,Z724,Z724⟩,⟨(R u94 Z1534 94),Z6018,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2616 u52 52),(R (R (R Z6958 u18 18) u82 82) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z970 91),(R (R Z4887 u8 8) u48 48),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1812,(R Z6348 u128 128),Z1812,Z1812⟩,⟨Z2840,(R (R Z7318 u18 18) u82 82),Z2840,Z2840⟩⟩,⟨⟨Z335,Z4064,Z335,Z335⟩,⟨(R u85 Z1189 85),Z5357,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2157 108),(R Z6622 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3052,(R (R Z7526 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z593 74),Z4388,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1383 91),(R (R Z5798 u48 48) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2395,Z6853,Z2395,Z2395⟩,Z3337⟩,⟨⟨Z751,(R (R Z4657 u48 48) u56 56),Z751,Z751⟩,⟨(R u94 Z1550 94),Z6064,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u116 Z2679 116),Z7006,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1033 116),Z4999,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1853 108),(R (R Z6383 u18 18) u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2916 57),(R Z7369 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z393,Z4152,Z393,Z393⟩,⟨Z1232,(R Z5504 u56 56),Z1232,Z1232⟩,⟨Z2214,(R Z6730 u128 128),Z2214,Z2214⟩,⟨(R u121 Z3137 121),(R (R Z7564 u18 18) u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z621,Z4464,Z621,Z621⟩,⟨(R u27 Z1401 27),(R Z5852 u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,Z6891,Z2432,Z2432⟩,Z3380⟩,⟨⟨Z771,Z4708,Z771,Z771⟩,⟨(R u91 Z1590 91),Z6106,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2699 116),Z7059,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3632⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3875,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5135,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1899 101),(R Z6461 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2941 121),Z7424,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4232,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1251,Z5667,Z1251,Z1251⟩,⟨(R u108 Z2267 108),Z6774,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3211,Z7685,Z3211,Z3211⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z5974 u18 18) u82 82),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R (R Z2563 u18 18) u52 52),(R Z6931 u128 128),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3446⟩,⟨⟨Z805,(R (R Z4764 u8 8) u56 56),Z805,Z805⟩,⟨(R u94 Z1643 94),(R (R Z6237 u18 18) u82 82),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7090 u18 18) u82 82),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3752,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z828,(R (R Z4864 u8 8) u56 56),Z828,Z828⟩,⟨Z1755,Z6311,Z1755,Z1755⟩,⟨Z2805,(R (R Z7151 u104 104) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z293,(R (R Z4024 u8 8) u48 48),Z293,Z293⟩,⟨(R u85 Z1175 85),Z5255,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2070 57),Z6582,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2980 121),Z7481,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4328,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1364 27),(R Z5769 u48 48),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2320 101),Z6819,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3271,Z7789,Z3271,Z3271⟩⟩,⟨⟨Z729,(R Z4608 u56 56),Z729,Z729⟩,⟨(R u94 Z1538 94),(R Z6026 u128 128),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2623 116),Z6977,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z979 91),(R (R Z4898 u8 8) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1817,(R (R Z6361 u18 18) u82 82),Z1817,Z1817⟩,⟨Z2853,(R Z7335 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z348 u69 69),Z4084,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1199,Z5381,Z1199,Z1199⟩,⟨Z2170,(R Z6687 u128 128),Z2170,Z2170⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R (R Z7531 u18 18) u82 82) u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4408 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),(R (R Z5819 u48 48) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2406 u39 39) u48 48),(R Z6860 u104 104),(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,Z3343⟩,⟨⟨Z755,(R Z4665 u48 48),Z755,Z755⟩,⟨(R u27 Z1554 27),(R Z6070 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2685 116),(R Z7013 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1070 85),Z5020,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 Z1860 116),(R (R Z6391 u18 18) u82 82),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2925 57),(R (R Z7376 u104 104) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z403 u104 104),Z4168,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1236,Z5550,Z1236,Z1236⟩,⟨(R u108 Z2253 108),Z6736,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3144 121),(R Z7644 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z642,Z4480,Z642,Z642⟩,⟨(R u91 Z1421 91),Z5874,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2485 u104 104) u110 110) u128 128),Z6898,(R (R (R Z2485 u104 104) u110 110) u128 128),(R (R (R Z2485 u104 104) u110 110) u128 128)⟩,Z3386⟩,⟨⟨Z775,(R Z4717 u56 56),Z775,Z775⟩,⟨(R u91 Z1597 91),(R (R Z6113 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2708 37),(R (R Z7068 u18 18) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3641⟩⟩,⟨⟨⟨Z188,Z3884,Z188,Z188⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z5172 u48 48),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1938 101),Z6481,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2948 57),Z7432,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4252,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5695,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2272 108),Z6781,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3221,Z7739,Z3221,Z3221⟩⟩,⟨⟨(R u46 Z686 46),Z4552,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5989,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u116 Z2568 116),(R Z6938 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3460⟩,⟨⟨Z810,(R (R Z4780 u8 8) u56 56),Z810,Z810⟩,⟨(R Z1657 u128 128),Z6254,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2762,Z7108,Z2762,Z2762⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4870 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1762,Z6316,Z1762,Z1762⟩,⟨Z2824,Z7297,Z2824,Z2824⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4035 u8 8) u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1180,(R Z5273 u56 56),Z1180,Z1180⟩,⟨Z2112,Z6596,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7503 u18 18) u82 82),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z582,Z4348,Z582,Z582⟩,⟨(R u27 Z1369 27),(R Z5773 u48 48),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u46 Z2336 46),Z6839,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R (R Z3289 u48 48) u56 56),(R Z7810 u104 104),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩,⟨⟨Z735,(R Z4624 u48 48),Z735,Z735⟩,⟨(R u94 Z1542 94),Z6040,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2632,Z6992,Z2632,Z2632⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z4917 u56 56),Z989,Z989⟩,⟨Z1825,(R (R Z6365 u18 18) u82 82),Z1825,Z1825⟩,⟨Z2857,Z7353,Z2857,Z2857⟩⟩,⟨⟨Z380,(R Z4108 u56 56),Z380,Z380⟩,⟨Z1206,(R Z5450 u56 56),Z1206,Z1206⟩,⟨(R Z2193 u44 44),Z6716,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3111 57),(R (R (R Z7538 u18 18) u82 82) u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4424,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1393 91),(R (R Z5839 u48 48) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z6876,Z2415,Z2415⟩,Z3353⟩,⟨⟨Z760,Z4676,Z760,Z760⟩,⟨(R u27 Z1564 27),Z6083,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2690 116),Z7029,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5053 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1889 101),(R (R Z6395 u18 18) u82 82),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2930 121),(R (R Z7399 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4180,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1243,Z5595,Z1243,Z1243⟩,⟨(R u108 Z2258 108),Z6745,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3160,(R Z7652 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z654,Z4504,Z654,Z654⟩,⟨(R u91 Z1425 91),Z5956,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2499 57),(R (R Z6918 u18 18) u82 82),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3432⟩,⟨⟨Z780,Z4732,Z780,Z780⟩,⟨Z1616,Z6132,Z1616,Z1616⟩,⟨(R u101 Z2729 101),Z7077,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3651⟩⟩,⟨⟨⟨Z192,(R Z3984 u8 8),Z192,Z192⟩,⟨Z1137,(R Z5177 u48 48),Z1137,Z1137⟩,⟨(R u101 Z1996 101),Z6536,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2952 57),Z7450,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4272,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5703 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z6788,Z2276,Z2276⟩,⟨Z3237,(R Z7746 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u94 Z700 94),(R Z4564 u48 48),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u85 Z1493 85),Z5994,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2579 116),(R Z6945 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3470⟩,⟨⟨Z814,(R Z4802 u8 8),Z814,Z814⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6264 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7128,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),(R (R Z4883 u8 8) u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1786 u39 39),(R Z6320 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R Z7311 u18 18) u82 82),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4044 u8 8),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1184,(R Z5295 u48 48),Z1184,Z1184⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6610 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7510 u18 18) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4368,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),(R Z5784 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u48 48),Z6846,(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R u46 (R Z2353 u38 38) 46) u48 48)⟩,⟨Z3321,(R (R Z7817 u104 104) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z744,Z4644,Z744,Z744⟩,⟨(R u94 Z1546 94),(R (R Z6047 u18 18) u82 82),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2675 116),Z6999,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨(R (R Z1013 u18 18) u52 52),Z4981,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u108 Z1846 108),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2892 116),Z7360,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z385,Z4124,Z385,Z385⟩,⟨(R (R Z1226 u8 8) u56 56),Z5472,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2198 108),(R Z6723 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3118 57),(R (R (R (R Z7545 u18 18) u82 82) u104 104) u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4444 u48 48),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1397 27),(R (R Z5848 u48 48) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2428,Z6885,Z2428,Z2428⟩,Z3373⟩,⟨⟨Z765,Z4692,Z765,Z765⟩,⟨(R u91 Z1580 91),Z6094,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2695 116),Z7053,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1095,(R Z5098 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1894 101),Z6456,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2935 121),(R (R Z7406 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4196,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1247,(R (R Z5634 u48 48) u56 56),Z1247,Z1247⟩,⟨(R u108 Z2262 108),(R (R Z6765 u18 18) u82 82),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3180 u30 30),(R Z7664 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z666 u69 69),Z4520,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1429 91),Z5969,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2541,(R Z6924 u104 104),Z2541,Z2541⟩,Z3437⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4758 u8 8),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R Z1627 u30 30),Z6157,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u101 Z2738 101),(R (R Z7083 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3663⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3996 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1156,Z5196,Z1156,Z1156⟩,⟨(R u101 Z2000 101),Z6558,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2956 57),Z7458,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4288 u48 48),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,(R (R Z5734 u48 48) u56 56),Z1307,Z1307⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6794 u18 18) u82 82),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3257,Z7766,Z3257,Z3257⟩⟩,⟨⟨(R u74 Z708 74),(R Z4576 u56 56),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u94 Z1530 94),(R Z5998 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2594,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2594,Z2594⟩,Z3479⟩,⟨⟨Z819,(R Z4811 u8 8),Z819,Z819⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6294 u18 18) u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2794,Z7135,Z2794,Z2794⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z824,(R Z4860 u8 8),Z824,Z824⟩,⟨(R Z1734 u38 38),Z6304,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2802,(R Z7144 u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z272 u38 38),(R Z4012 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1169 u21 21),Z5248,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48) u56 56),(R Z6570 u104 104),(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48) u56 56),(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u121 Z2977 121),(R Z7466 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4308,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1349 74),(R Z5748 u56 56),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u101 Z2313 101),(R (R Z6803 u18 18) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3263,(R Z7774 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z726,(R Z4596 u48 48),Z726,Z726⟩,⟨(R u94 Z1535 94),Z6020,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2618 u52 52),Z6972,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3515⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3789,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z971 91),(R (R Z4888 u8 8) u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1813,(R (R Z6353 u18 18) u82 82),Z1813,Z1813⟩,⟨Z2841,(R (R (R Z7319 u18 18) u82 82) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z343,Z4068,Z343,Z343⟩,⟨(R u85 Z1190 85),Z5358,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6624 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7528 u18 18) u82 82),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4396 u48 48),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1384 91),(R Z5799 u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z6854,Z2401,Z2401⟩,Z3339⟩,⟨⟨Z752,(R (R Z4659 u48 48) u56 56),Z752,Z752⟩,⟨(R u94 Z1551 94),Z6066,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u116 Z2680 116),Z7007,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1034 116),(R Z5005 u48 48),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1854 116),(R (R Z6384 u18 18) u82 82),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2917 57),(R Z7372 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z396,Z4156,Z396,Z396⟩,⟨Z1233,(R Z5505 u56 56),Z1233,Z1233⟩,⟨Z2222,Z6732,Z2222,Z2222⟩,⟨(R u121 Z3138 121),(R (R (R Z7565 u18 18) u82 82) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z622,Z4468,Z622,Z622⟩,⟨(R u27 Z1402 27),(R Z5869 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2433,Z6892,Z2433,Z2433⟩,Z3382⟩,⟨⟨Z772,(R Z4712 u56 56),Z772,Z772⟩,⟨(R u91 Z1591 91),Z6108,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2700,(R Z7060 u104 104),Z2700,Z2700⟩,Z3633⟩⟩,⟨⟨⟨Z172,Z3876,Z172,Z172⟩,⟨(R u85 Z1124 85),(R Z5141 u48 48),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1901 101),(R Z6464 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),(R Z7426 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4240 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1252,Z5671,Z1252,Z1252⟩,⟨(R u108 Z2268 108),Z6776,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3213,(R Z7733 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z673,(R Z4540 u56 56),Z673,Z673⟩,⟨(R Z1470 u30 30),(R (R Z5975 u18 18) u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2564 u18 18) u52 52),(R (R Z6932 u18 18) u82 82),(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩,Z3449⟩,⟨⟨Z807,(R Z4766 u8 8),Z807,Z807⟩,⟨(R u94 Z1644 94),(R (R Z6238 u18 18) u82 82),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2753,(R (R Z7092 u18 18) u82 82),Z2753,Z2753⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z829,(R Z4866 u8 8),Z829,Z829⟩,⟨Z1759,Z6312,Z1759,Z1759⟩,⟨Z2806,Z7164,Z2806,Z2806⟩⟩,⟨⟨(R Z294 u69 69),(R Z4028 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1176 85),Z5258,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2093 121),Z6590,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2981 121),Z7486,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z4332,Z560,Z560⟩,⟨(R u27 Z1365 27),(R (R Z5770 u48 48) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2322 101),Z6820,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3277,(R Z7790 u128 128),Z3277,Z3277⟩⟩,⟨⟨Z731,Z4612,Z731,Z731⟩,⟨(R u94 Z1539 94),Z6030,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2626 116),Z6979,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z980 91),(R (R Z4899 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,(R (R Z6362 u18 18) u82 82),Z1818,Z1818⟩,⟨Z2854,Z7338,Z2854,Z2854⟩⟩,⟨⟨(R Z349 u69 69),Z4088,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1201,(R Z5414 u56 56),Z1201,Z1201⟩,⟨Z2181,Z6704,Z2181,Z2181⟩,⟨Z3105,(R (R Z7534 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z602 74),Z4412,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1389 91),Z5829,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2407 u39 39) u48 48),(R Z6861 u104 104),(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,Z3347⟩,⟨⟨Z757,(R Z4667 u48 48),Z757,Z757⟩,⟨(R u27 Z1558 27),(R Z6071 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2686 116),(R Z7014 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3839,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1073 85),(R (R Z5038 u48 48) u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6392 u18 18) u82 82),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2926 57),Z7389,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z404 u104 104),(R Z4173 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1237,(R (R Z5568 u48 48) u56 56),Z1237,Z1237⟩,⟨(R u108 Z2254 108),Z6738,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3149 121),Z7647,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z643,(R Z4488 u48 48),Z643,Z643⟩,⟨(R u91 Z1422 91),(R (R Z5898 u18 18) u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2490 57),Z6899,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3388⟩,⟨⟨Z776,(R Z4720 u56 56),Z776,Z776⟩,⟨(R u91 Z1598 91),(R (R Z6114 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2712 37),Z7070,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3642⟩⟩,⟨⟨⟨Z189,Z3891,Z189,Z189⟩,⟨(R u85 Z1131 85),(R (R Z5174 u48 48) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1941 101),Z6483,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2949 57),Z7444,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4256,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5696,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2273 108),Z6783,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3225,(R Z7740 u128 128),Z3225,Z3225⟩⟩,⟨⟨(R (R Z692 u10 10) u30 30),Z4556,(R (R Z692 u10 10) u30 30),(R (R Z692 u10 10) u30 30)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5990,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u116 Z2570 116),Z6941,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3463⟩,⟨⟨Z811,(R (R Z4792 u8 8) u48 48),Z811,Z811⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6257,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2771,Z7109,Z2771,Z2771⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R Z4874 u8 8),Z936,Z936⟩,⟨Z1763,(R Z6317 u104 104),Z1763,Z1763⟩,⟨(R (R Z2827 u39 39) u56 56),Z7304,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨Z300,(R (R Z4036 u8 8) u56 56),Z300,Z300⟩,⟨Z1181,Z5276,Z1181,Z1181⟩,⟨Z2117,(R Z6598 u128 128),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7504 u18 18) u82 82) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4356 u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1374 27),(R Z5775 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u46 Z2348 46),(R Z6840 u104 104),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R (R Z3290 u48 48) u56 56),(R (R Z7811 u104 104) u128 128),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨Z738,Z4628,Z738,Z738⟩,⟨(R u94 Z1543 94),Z6042,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2639,(R Z6993 u104 104),Z2639,Z2639⟩,Z3550⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3816,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z995,(R Z4930 u48 48),Z995,Z995⟩,⟨Z1831,(R (R Z6366 u18 18) u82 82),Z1831,Z1831⟩,⟨Z2858,(R Z7354 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z381,Z4112,Z381,Z381⟩,⟨Z1212,(R Z5457 u48 48),Z1212,Z1212⟩,⟨(R Z2194 u44 44),(R (R Z6717 u18 18) u82 82),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3112 57),(R (R (R Z7541 u18 18) u82 82) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4428,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1394,(R Z5841 u48 48),Z1394,Z1394⟩,⟨Z2418,(R Z6877 u128 128),Z2418,Z2418⟩,Z3355⟩,⟨⟨Z761,(R Z4680 u56 56),Z761,Z761⟩,⟨(R u27 Z1565 27),Z6084,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2691 116),(R Z7030 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5066 u48 48),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1890 101),(R (R (R Z6398 u18 18) u82 82) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2931 121),(R (R Z7401 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4184,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1244,Z5596,Z1244,Z1244⟩,⟨(R u108 Z2259 108),Z6746,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u46 Z3166 46),Z7657,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z656,Z4508,Z656,Z656⟩,⟨(R u91 Z1426 91),Z5958,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2516 121),Z6920,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3433⟩,⟨⟨Z783,(R (R Z4747 u8 8) u56 56),Z783,Z783⟩,⟨Z1624,Z6136,Z1624,Z1624⟩,⟨(R u101 Z2732 101),Z7079,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3656⟩⟩,⟨⟨⟨Z193,(R Z3988 u8 8),Z193,Z193⟩,⟨(R u94 Z1141 94),(R Z5183 u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1997 101),(R Z6538 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2953 57),Z7451,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4276,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5705,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6790,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3251,(R (R Z7747 u104 104) u128 128),Z3251,Z3251⟩⟩,⟨⟨(R u74 Z702 74),Z4568,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u94 Z1527 94),Z5995,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u116 Z2581 116),(R (R Z6947 u18 18) u82 82),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3472⟩,⟨⟨Z816,(R Z4803 u8 8),Z816,Z816⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6276,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7129 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),(R (R Z4884 u8 8) u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1787 u39 39),Z6338,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2834,(R (R (R Z7312 u18 18) u82 82) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R Z326 u39 39),(R Z4048 u8 8),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u85 Z1186 85),(R Z5296 u48 48),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2145 108),(R Z6612 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7511 u18 18) u82 82) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4372,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1380 91),(R Z5785 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6847 u128 128),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3322,Z7846,Z3322,Z3322⟩⟩,⟨⟨Z747,Z4648,Z747,Z747⟩,⟨(R u94 Z1547 94),(R (R Z6048 u18 18) u82 82),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2676 116),(R Z7000 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3822,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u52 52),(R Z4984 u48 48),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1847 116),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2898 116),(R Z7362 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z387,Z4128,Z387,Z387⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5474 u48 48),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2201 108),Z6726,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3123 57),(R (R Z7558 u18 18) u82 82),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4448,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1398 27),(R (R Z5849 u48 48) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2429,Z6886,Z2429,Z2429⟩,Z3375⟩,⟨⟨Z766,(R Z4696 u56 56),Z766,Z766⟩,⟨(R u91 Z1584 91),Z6096,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2696 116),(R (R Z7054 u18 18) u82 82),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1111,Z5115,Z1111,Z1111⟩,⟨(R u101 Z1895 101),Z6457,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2936 121),(R (R Z7408 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4212,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1248,(R Z5636 u48 48),Z1248,Z1248⟩,⟨(R u108 Z2263 108),Z6769,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u94 Z3193 94),(R Z7665 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z668 u69 69),Z4524,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1446,Z5970,Z1446,Z1446⟩,⟨Z2547,Z6927,Z2547,Z2547⟩,Z3439⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4759 u8 8),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u94 Z1634 94),Z6159,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u101 Z2740 101),(R (R Z7085 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3665⟩⟩,⟨⟨⟨Z247,(R Z4000 u8 8),Z247,Z247⟩,⟨Z1157,(R Z5218 u56 56),Z1157,Z1157⟩,⟨(R Z2009 u104 104),Z6562,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2973 121),Z7459,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4292,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R (R Z1328 u10 10) u18 18) u30 30),(R Z5735 u48 48),(R (R (R Z1328 u10 10) u18 18) u30 30),(R (R (R Z1328 u10 10) u18 18) u30 30)⟩,⟨(R u37 Z2287 37),(R (R Z6796 u18 18) u82 82),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3258 u128 128),(R Z7767 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u94 (R u74 Z709 74) 94),Z4580,(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u94 Z1531 94),(R Z6000 u104 104),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2606,(R (R Z6954 u18 18) u82 82),Z2606,Z2606⟩,Z3483⟩,⟨⟨Z820,(R (R Z4822 u8 8) u56 56),Z820,Z820⟩,⟨Z1712,(R (R Z6295 u18 18) u82 82),Z1712,Z1712⟩,⟨Z2795,(R Z7136 u128 128),Z2795,Z2795⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37738 ok37738)
