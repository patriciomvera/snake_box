import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 114354578571332) (lf 57349)) (node (lf 57727112241161) (lf 900814494748737576) (lf 57727112241161) (lf 57727112241161)) (node (lf 13960290440) (lf 15972884590) (lf 13960290440) (lf 13960290440)) (node (lf 2007251) (lf 8781388847497343172622) (lf 2007251) (lf 2007251))) (node (node (lf 1206980094170578948) (lf 95668786282536) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403519221927) (lf 9298113878533520130106) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107602973) (lf 8559928836122088685576) (lf 6107602973) (lf 6107602973)) (node (lf 8658067517) (lf 114359544709146) (lf 8658067517) (lf 8658067517))) (node (node (lf 85232590957989897477251082) (lf 15302459492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023615) (lf 806241099449761800) (lf 2023615) (lf 2023615)) (node (lf 64328745918533) (lf 8707908112678497615880) (lf 64328745918533) (lf 64328745918533)) (node (lf 3547567) (lf 8781442900588476366880) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652056) (lf 9150359765465805717532) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 1062947927880466446) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13355992209000642732130) (lf 8707655913298387664908) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3260741) (lf 129754184122416) (lf 3260741) (lf 3260741)))) (node (node (node (lf 89070240841860) (lf 3441021) (lf 1153049056546455620) (lf 89070240841860)) (node (lf 97318121808009) (lf 1008898683024703528) (lf 97318121808009) (lf 97318121808009)) (node (lf 22549364817) (lf 12013060164) (lf 22549364817) (lf 22549364817)) (node (lf 8121131093) (lf 8191147080333092323342) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 116559775957036) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 1117018065336205412) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232909938719) (lf 8781370829800298774536) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634747998) (lf 8781496940485470027802) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 4093911069) (lf 139652339056726) (lf 4093911069) (lf 4093911069)) (node (lf 16711622837) (lf 1112473779751305228) (lf 16711622837) (lf 16711622837)) (node (lf 57731273482311) (lf 6051225687487578062860) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293455) (lf 8781650066171335786528) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453062808) (lf 900822190524940316) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114341567) (lf 738678307805233184) (lf 17114341567) (lf 17114341567)) (node (lf 16913375460) (lf 1044912086343794700) (lf 16913375460) (lf 16913375460)) (node (lf 3211601) (lf 15972810820) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 1135043453861691459) (lf 8781650092559614853200) (lf 4764803079)) (node (lf 26941055082509) (lf 7822257251347178405932) (lf 26941055082509) (lf 26941055082509)) (node (lf 696389) (lf 127551335628870) (lf 696389) (lf 696389)) (node (lf 16443416757) (lf 936826793187917838) (lf 16443416757) (lf 16443416757))) (node (node (lf 810733705035399300) (lf 136351119769646) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105564995961004) (lf 1144030862041284692) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332689952801) (lf 122054918258696) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808609) (lf 8781587012478017601562) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52229017165839) (lf 17046683760) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 1112511163147206668) (lf 1548349) (lf 1548349)) (node (lf 57731273498665) (lf 720652910891106316) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375401) (lf 8191147092427720228900) (lf 3375401) (lf 3375401))) (node (node (lf 99517413499043) (lf 8412670146501176623132) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744829) (lf 1112518861070893088) (lf 141300197744829) (lf 141300197744829)) (node (lf 13503584177088541573166) (lf 8781713105571002810380) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3162463) (lf 129757942218856) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1188972293469052932) (lf 126454307012636) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 130304812884133) (lf 9297996778346138517550) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967255) (lf 6493884492663606050824) (lf 8120967255) (lf 8120967255)) (node (lf 9445854497302812360888) (lf 6936696432321592819738) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143619768329) (lf 12483166266) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685090997) (lf 1117019159479058534) (lf 12685090997) (lf 12685090997)) (node (lf 123709957996704) (lf 936823494653018120) (lf 123709957996704) (lf 123709957996704)) (node (lf 141304358969537) (lf 9445471644047699640352) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122606218076311) (lf 6862945485923151052828) (lf 122606218076311) (lf 122606218076311)) (node (lf 33538661785629) (lf 12013649934) (lf 33538661785629) (lf 33538661785629)) (node (lf 136904835915945) (lf 9445471633052583362572) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 1044925280483328036) (lf 3424567) (lf 3424567))) (node (node (lf 3154452519) (lf 9150620974244193681436) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933327044768) (lf 2023492) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084186193) (lf 720654010268516366) (lf 70926084186193) (lf 70926084186193)) (node (lf 3539307) (lf 1062946276331012144) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 90119) (lf 3252619) (lf 130849266253892) (lf 90119)) (node (lf 57727112224777) (lf 7822257249148155150376) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557309112456) (lf 96761721282608) (lf 127557309112456) (lf 127557309112456)) (node (lf 2023635) (lf 9530015758) (lf 2023635) (lf 2023635))) (node (node (lf 94568470126724) (lf 13423149096) (lf 94568470126724) (lf 94568470126724)) (node (lf 855780697969049742) (lf 9298276008120105762874) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8389402653) (lf 6051225685288554807304) (lf 8389402653) (lf 8389402653)) (node (lf 141304224768237) (lf 130852219371546) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 102265185861787) (lf 16913072252) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515577) (lf 74771488727048) (lf 1515577) (lf 1515577)) (node (lf 107598678076773038304280612) (lf 6051171644292049518604) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 8781496943784004911136) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516209176) (lf 7084333436405832597532) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 12013748250) (lf 4362592315) (lf 4362592315)) (node (lf 68726792478821) (lf 8560136003903971360780) (lf 68726792478821) (lf 68726792478821)) (node (lf 3211591) (lf 12617039932) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 1044949469739221062) (lf 4630585349)) (node (lf 101716705222793) (lf 1035920280788975656) (lf 101716705222793) (lf 101716705222793)) (node (lf 184725470445649) (lf 114357195898948) (lf 184725470445649) (lf 184725470445649)) (node (lf 8389566517) (lf 846754799835119630) (lf 8389566517) (lf 8389566517))) (node (node (lf 1728659) (lf 138550008840236) (lf 1728659) (lf 1728659)) (node (lf 62126769446953) (lf 138551887888496) (lf 62126769446953) (lf 62126769446953)) (node (lf 12913288357932669026334) (lf 6936714436824497684488) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 141304358887647) (lf 1044919782925172762) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103914654638235) (lf 139653010145376) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 1112479277309526028) (lf 12416524441) (lf 12416524441)) (node (lf 61029808365639) (lf 693631312992616460) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195163) (lf 103365099356196) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 837755300114546716) (lf 15235080355) (lf 15235080355)) (node (lf 12819226783) (lf 846775146974248992) (lf 12819226783) (lf 12819226783)) (node (lf 138554371768492) (lf 8191291194421656813580) (lf 138554371768492) (lf 138554371768492)) (node (lf 3342673) (lf 15570108486) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4765048839) (lf 136349643374616) (lf 8707908159957497610334) (lf 4765048839)) (node (lf 59926672416781) (lf 1026930677746794540) (lf 59926672416781) (lf 59926672416781)) (node (lf 16376307922) (lf 1112516665268830288) (lf 16376307922) (lf 16376307922)) (node (lf 974935) (lf 1071934784022298638) (lf 974935) (lf 974935))) (node (node (lf 954862087519223940) (lf 105565196386356) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 434227) (lf 9150593984532266614870) (lf 434227) (lf 434227)) (node (lf 794657) (lf 140746616209416) (lf 794657) (lf 794657)) (node (lf 70926889590897) (lf 8707908122574102265882) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 52231030431759) (lf 7896161310237346398232) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723839311931) (lf 1062947927746248716) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 8707583855704349605900) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 846766894463025188) (lf 3359023) (lf 3359023))) (node (node (lf 125905692598437) (lf 9371909845535072895004) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171377) (lf 98417297096740) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856946281) (lf 6493947546356924235790) (lf 62129856946281) (lf 62129856946281)) (node (lf 3318163) (lf 140753327095916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370117) (lf 139648446742556) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877965025444) (lf 9298276001523035996206) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6510256153) (lf 7674476113383164837896) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 90170288537626) (lf 2056315) (lf 2056315))) (node (node (lf 3825410057) (lf 13423345728) (lf 3825410057) (lf 3825410057)) (node (lf 9002857885867424759972) (lf 1135043453861691504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140752589553824) (lf 1071931485487398920) (lf 140752589553824) (lf 140752589553824)) (node (lf 141304224555201) (lf 10737991712) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8191075032088930599054) (lf 756690506821730332) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899516968988) (lf 846775145766289422) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108474212521) (lf 9395814412) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391803) (lf 8560226089090658467876) (lf 3391803) (lf 3391803))) (node (node (lf 11745435815) (lf 1144000075715706908) (lf 11745435815) (lf 11745435815)) (node (lf 680003) (lf 13959618640) (lf 680003) (lf 680003)) (node (lf 70926084153393) (lf 8560009904213916385294) (lf 70926084153393) (lf 70926084153393)) (node (lf 3260781) (lf 8781587024572645507120) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 1062963868517138500) (lf 548883)) (node (lf 89464347826477860678582280) (lf 1026930677478359080) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1958097) (lf 1153019922709741616) (lf 1958097) (lf 1958097)) (node (lf 2056371) (lf 127552879132686) (lf 2056371) (lf 2056371))) (node (node (lf 94568470126724) (lf 136350717116456) (lf 94568470126724) (lf 94568470126724)) (node (lf 8781505959783715618958) (lf 9298167925027583557696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1567320846489042972) (lf 693629113969360904) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 139104664527037) (lf 8191147086930162090010) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18143888236557) (lf 126458065109076) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543145) (lf 999873890375589896) (lf 4362543145) (lf 4362543145)) (node (lf 134706081079461) (lf 639588117598289932) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 1071944679626932256) (lf 3244301) (lf 3244301))) (node (node (lf 106113677893785) (lf 8412499009715336232988) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 98416626008090) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930605) (lf 936825693676273676) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 129754989428796) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 1044957166320730182) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 1116985074618597416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 102157552558725185994768402) (lf 127551335628868) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 8781496933888400261134) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147957907) (lf 105564793733166) (lf 12147957907) (lf 12147957907)) (node (lf 11216124835161333661736) (lf 8412724220483030745172) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 794719) (lf 8707601867903835865096) (lf 794719) (lf 794719)) (node (lf 9445881521099733975230) (lf 936833390257684506) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805813389) (lf 138553766936676) (lf 10805813389) (lf 10805813389)) (node (lf 94905178124558541550665754) (lf 1112485874379390988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108016365787996386) (lf 8559982881516640485388) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3178785) (lf 122056797306916) (lf 3178785) (lf 3178785))) (node (node (lf 55528357437477) (lf 8265006121918684200988) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862567473) (lf 936836688792412192) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826572574823) (lf 9445669791436188024844) (lf 69826572574823) (lf 69826572574823)) (node (lf 3227993) (lf 122059750096976) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10134610055) (lf 94568469331996) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 8265096202707324796972) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839052823) (lf 1112518865902731368) (lf 5839052823) (lf 5839052823)) (node (lf 2023639) (lf 8560289127390813863950) (lf 2023639) (lf 2023639))) (node (node (lf 5838725143) (lf 12080513076) (lf 5838725143) (lf 5838725143)) (node (lf 1482931) (lf 1035951067114553440) (lf 1482931) (lf 1482931)) (node (lf 8657838161) (lf 8191147077034557440008) (lf 8657838161) (lf 8657838161)) (node (lf 70926621089889) (lf 6936714450018637217824) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 105014166282395) (lf 9150548914451132366872) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064438813) (lf 806229005224329230) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196226605860044900) (lf 6936714439023520940044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211569) (lf 8707709969688055742500) (lf 3211569) (lf 3211569))) (node (node (lf 6641602578041397330052) (lf 9298167905236374257692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288670369) (lf 1112503468176310308) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084202601) (lf 7674539167076483022862) (lf 70926084202601) (lf 70926084202601)) (node (lf 3457381) (lf 936845484885573680) (lf 3457381) (lf 3457381)))) (node (node (node (lf 900812293645844612) (lf 116558836432926) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709976289488437388) (lf 1008905280094470196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549291054145634328) (lf 9445363544462503018504) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8523833403) (lf 7674584209669826576410) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805780617) (lf 125357211287616) (lf 10805780617) (lf 10805780617)) (node (lf 1564857) (lf 16576462899) (lf 1564857) (lf 1564857)) (node (lf 15504023779) (lf 1071931485487415304) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124213952) (lf 129753110380576) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1318945) (lf 6420241642551826022428) (lf 1318945) (lf 1318945)) (node (lf 106115557138605) (lf 78073312083982) (lf 106115557138605) (lf 106115557138605)) (node (lf 1049465172316979368) (lf 129751768203276) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375425) (lf 8781713118765142343716) (lf 3375425) (lf 3375425))) (node (node (lf 15503515811) (lf 9297942726354516951070) (lf 15503515811) (lf 15503515811)) (node (lf 1459221259480481796) (lf 15570108467) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 111225344864161882050265136) (lf 6493992582353198022670) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3211631) (lf 8707908134668730171440) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1062971565098647620) (lf 1335429)) (node (lf 97318121824393) (lf 8486457129393218813992) (lf 97318121824393) (lf 97318121824393)) (node (lf 1958031) (lf 1044938479656304700) (lf 1958031) (lf 1958031)) (node (lf 9224480056518695862450) (lf 6936768483318561112078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1215997190170861578) (lf 98967589650476) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 35737416622125) (lf 116561655234644) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332690034775) (lf 87970057289736) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548161054703804) (lf 846761396904886298) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1946378253) (lf 123159664394326) (lf 1946378253) (lf 1946378253)) (node (lf 8120639513) (lf 1112516660436992008) (lf 8120639513) (lf 8120639513)) (node (lf 1099005867797004452) (lf 8707502790911056789516) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162383) (lf 8560226086891635212320) (lf 3162383) (lf 3162383))) (node (node (lf 864779649745649816) (lf 6862999529118679597084) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341855) (lf 1112516661644951578) (lf 8523341855) (lf 8523341855)) (node (lf 13429788193594314407980) (lf 1071933684510654476) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260747) (lf 13959299140) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 917571) (lf 1153049056546455622) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 7084360466799689891884) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1744981) (lf 135803645329478) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 1044913185855406094) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474329) (lf 123156980039726) (lf 14295474329) (lf 14295474329)) (node (lf 106114751766697) (lf 9150621005030519259220) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510338129) (lf 103363220307976) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841401) (lf 1153006175592693786) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 846764701413228684) (lf 138553901154406) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 855787295844221082) (lf 135799081828364) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108016365720846502) (lf 87970325725196) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359011) (lf 140748495257636) (lf 3359011) (lf 3359011))) (node (node (lf 88255274414891845003001860) (lf 1026930676673052700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96718788228421268019740704) (lf 1112516662047604768) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61030076833839) (lf 9445732841830971326476) (lf 61030076833839) (lf 61030076833839)) (node (lf 3244381) (lf 140751448047696) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9740061028098481635332) (lf 116558702215196) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915728511117) (lf 9371900847131911159852) (lf 103915728511117) (lf 103915728511117)) (node (lf 135254830145686) (lf 5239505895649074839560) (lf 135254830145686) (lf 135254830145686)) (node (lf 8121032761) (lf 8781713106670514438158) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671546503) (lf 105565599039546) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 9150621013826612281444) (lf 1482805) (lf 1482805)) (node (lf 123710025113761) (lf 8560136001704948105224) (lf 123710025113761) (lf 123710025113761)) (node (lf 116061638510497148122693696) (lf 8191093047033168429088) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 105014166282383) (lf 8412426952121298173980) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977629) (lf 720654013691068430) (lf 35738221977629) (lf 35738221977629)) (node (lf 136904835916005) (lf 8191093036038052151308) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473717) (lf 1062939679261229092) (lf 3473717) (lf 3473717))) (node (node (lf 8412526040113556504708) (lf 9150611967044938924060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7121298999747529801888) (lf 12013928496) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70926084202545) (lf 6051252710184853962766) (lf 70926084202545) (lf 70926084202545)) (node (lf 3457383) (lf 1071953475719954480) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106507) (lf 136350046027806) (lf 106507) (lf 106507)) (node (lf 61027123585039) (lf 1135017069743407162) (lf 61027123585039) (lf 61027123585039)) (node (lf 745499) (lf 78074452492296) (lf 745499) (lf 745499)) (node (lf 17114816699) (lf 96767358402586) (lf 17114816699) (lf 17114816699))) (node (node (lf 828750302635278472) (lf 138551351017536) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466535) (lf 806229004821676040) (lf 1466535) (lf 1466535)) (node (lf 59930162520133) (lf 8781587002582412951560) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195139) (lf 792721500045443104) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749209) (lf 8264916049926136627228) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472861) (lf 1044913185855266830) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315742819) (lf 792710504929165324) (lf 7315742819) (lf 7315742819)) (node (lf 3547567) (lf 11811733552) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 9298113863140357341214) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229558381068294) (lf 15839158380) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 111830139851395718072385586) (lf 7674584203072756809742) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3375473) (lf 1071960072789721148) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 122052099489860) (lf 90117)) (node (lf 26940786647049) (lf 7822194198753371848744) (lf 26940786647049) (lf 26940786647049)) (node (lf 127557309112456) (lf 16577839214) (lf 127557309112456) (lf 127557309112456)) (node (lf 2007219) (lf 9445471634152094990350) (lf 2007219) (lf 2007219))) (node (node (lf 1206988890263601156) (lf 98967321215016) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015240155279) (lf 8486529196882861523002) (lf 105015240155279) (lf 105015240155279)) (node (lf 8389353501) (lf 8707502788712033533960) (lf 8389353501) (lf 8389353501)) (node (lf 8389566525) (lf 122056126218266) (lf 8389566525) (lf 8389566525))) (node (node (lf 85232590957988797898440714) (lf 15436677222) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 846751500763291656) (lf 1368215) (lf 1368215)) (node (lf 59930162274341) (lf 9445777875628221857800) (lf 59930162274341) (lf 59930162274341)) (node (lf 3383707) (lf 846764695439769632) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919820312) (lf 9297933718055750565916) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298010295745849426076) (lf 1071955127135223822) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1941613) (lf 8781442889593360089100) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 130853695766576) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1089541) (lf 3473789) (lf 1071986461069115460) (lf 1089541)) (node (lf 128104984289445) (lf 8486529186987256873000) (lf 128104984289445) (lf 128104984289445)) (node (lf 22549495889) (lf 16576462916) (lf 22549495889) (lf 22549495889)) (node (lf 8121131061) (lf 8560081961807954444302) (lf 8121131061) (lf 8121131061))) (node (node (lf 10109185075051814371347) (lf 123156845821996) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35737416605737) (lf 126457259884646) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825364418591) (lf 9445453616455050592264) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634747966) (lf 84667093516314) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4093878285) (lf 15033303136) (lf 4093878285) (lf 4093878285)) (node (lf 12953526441) (lf 806232303625043980) (lf 12953526441) (lf 12953526441)) (node (lf 61029942616135) (lf 84671790792716) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326223) (lf 9445732852826087604256) (lf 3326223) (lf 3326223))) (node (node (lf 10699552943005363372067) (lf 7822257242551085383708) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325103) (lf 10737836064) (lf 12819325103) (lf 12819325103)) (node (lf 138554371768492) (lf 1062926485121712140) (lf 138554371768492) (lf 138554371768492)) (node (lf 3244369) (lf 17180917828) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543626759) (lf 1144050653250650179) (lf 9445732879214366670928) (lf 1543626759)) (node (lf 59926672416805) (lf 9297996777246626889772) (lf 59926672416805) (lf 59926672416805)) (node (lf 958549) (lf 135805256138822) (lf 958549) (lf 958549)) (node (lf 991351) (lf 999877188910628878) (lf 991351) (lf 991351))) (node (node (lf 954848893111255172) (lf 138550143057966) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105564995961000) (lf 9298276022413756923988) (lf 105564995961000) (lf 105564995961000)) (node (lf 70925010329633) (lf 127552476479496) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023808577) (lf 9445669799132769419290) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52228882915351) (lf 138555109113976) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738222026805) (lf 1044912086343639052) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642343) (lf 7674566187574735667212) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408169) (lf 8560081973902582349860) (lf 3408169) (lf 3408169))) (node (node (lf 125906229436579) (lf 9150539909450900865052) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691323553) (lf 1071944680231256096) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503584177088541540398) (lf 9445804899425009385484) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3211615) (lf 130857453863016) (lf 3211615) (lf 3211615)))) (node (node (node (lf 92919001325703) (lf 10469900316) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 109962840637486) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510272537) (lf 6936606350433440595976) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284664) (lf 7674566195271317061658) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910025) (lf 136351925076026) (lf 1677910025) (lf 1677910025)) (node (lf 12416622757) (lf 1135033558256975974) (lf 12416622757) (lf 12416622757)) (node (lf 140752589668512) (lf 999873890375729160) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358772929) (lf 96767761055776) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 105014032031887) (lf 900812294920142876) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810925) (lf 16577052686) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608430249) (lf 96766418878476) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473719) (lf 1062939679261245476) (lf 3473719) (lf 3473719))) (node (node (lf 6912548903) (lf 9298194926834138529820) (lf 6912548903) (lf 6912548903)) (node (lf 9445602263833815416992) (lf 1466438) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70926084186161) (lf 720654010402734094) (lf 70926084186161) (lf 70926084186161)) (node (lf 3178861) (lf 1071953475719970864) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 155655) (lf 3375481) (lf 140746078863428) (lf 155655)) (node (lf 57727649128457) (lf 9297996775047603634216) (lf 57727649128457) (lf 57727649128457)) (node (lf 876635) (lf 98418102419504) (lf 876635) (lf 876635)) (node (lf 2023603) (lf 9530032142) (lf 2023603) (lf 2023603))) (node (node (lf 10470137988) (lf 125355600674856) (lf 10470137988) (lf 10470137988)) (node (lf 1071961176731410598) (lf 9372080998813587701818) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8389304349) (lf 84671522357256) (lf 8389304349) (lf 8389304349)) (node (lf 139105067180221) (lf 792718201376342042) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 102265051635858) (lf 17047289982) (lf 102265051635858) (lf 102265051635858)) (node (lf 4362543157) (lf 98415418064904) (lf 4362543157) (lf 4362543157)) (node (lf 130307766132963) (lf 78074720927756) (lf 130307766132963) (lf 130307766132963)) (node (lf 3326217) (lf 936836688792551456) (lf 3326217) (lf 3326217))) (node (node (lf 88521357631641) (lf 900815593455075356) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 1112485875318915098) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478765) (lf 8707709956493916209164) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227975) (lf 114361826410556) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 1062963868517138502) (lf 2483134469)) (node (lf 128105521225897) (lf 9150620980841263448104) (lf 128105521225897) (lf 128105521225897)) (node (lf 15101206729) (lf 135803645329476) (lf 15101206729) (lf 15101206729)) (node (lf 7852564565) (lf 846754799969337358) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681343016) (lf 139651399532656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101321375) (lf 738665110243147784) (lf 15101321375) (lf 15101321375)) (node (lf 141304358887615) (lf 1062934181703090202) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10537361549) (lf 126459138850916) (lf 10537361549) (lf 10537361549)) (node (lf 16711622825) (lf 12013633548) (lf 16711622825) (lf 16711622825)) (node (lf 61029808136231) (lf 693631313126834188) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277083) (lf 11006410788) (lf 3277083) (lf 3277083))) (node (node (lf 1017911383462019235) (lf 9150422815860589019164) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325167) (lf 1112492472791433248) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 8560226075896518934540) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 15838576710) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597689991) (lf 138548666662936) (lf 8781695136252470034526) (lf 9597689991)) (node (lf 33538124849165) (lf 1035937877001551916) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376054867) (lf 1062971569863491678) (lf 6376054867) (lf 6376054867)) (node (lf 2040055) (lf 1152999578522927118) (lf 2040055) (lf 2040055))) (node (node (lf 954862087519273092) (lf 13423247412) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 483379) (lf 9372081014206750490710) (lf 483379) (lf 483379)) (node (lf 8657838161) (lf 792708305771692040) (lf 8657838161) (lf 8657838161)) (node (lf 70926889590881) (lf 8781695098869074690074) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 86441664369572614550798358) (lf 8265096191712208519192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 1112518859728715788) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454227497) (lf 8781370831999322030092) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457327) (lf 846766894597242916) (lf 3457327) (lf 3457327))) (node (node (lf 125906229469349) (lf 8412724189696705167388) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557105825) (lf 135800692441124) (lf 106115557105825) (lf 106115557105825)) (node (lf 70926084202605) (lf 6936669404126758780942) (lf 70926084202605) (lf 70926084202605)) (node (lf 3342687) (lf 140753461313646) (lf 3342687) (lf 3342687)))) (node (node (node (lf 110512261243017) (lf 94568603549726) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693858444) (lf 9372080992216517935150) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120868889) (lf 8190984947447971807240) (lf 8120868889) (lf 8120868889)) (node (lf 8523849851) (lf 6493992588950267789338) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805780631) (lf 116561118134336) (lf 10805780631) (lf 10805780631)) (node (lf 466983) (lf 1144050653250650224) (lf 466983) (lf 466983)) (node (lf 1859683) (lf 1152996279988027400) (lf 1859683) (lf 1859683)) (node (lf 141303956119745) (lf 114359947362336) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8191210140627843104918) (lf 9150341751067296202780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187765) (lf 1112492471583473678) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835670185) (lf 114358605185036) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522875) (lf 8781587017975575740452) (lf 3522875) (lf 3522875))) (node (node (lf 11342766215) (lf 9298275991627431346204) (lf 11342766215) (lf 11342766215)) (node (lf 55531042021381) (lf 16577593424) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129454063665) (lf 8707583856803861233678) (lf 62129454063665) (lf 62129454063665)) (node (lf 3309933) (lf 8560289146082511536176) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 1071971067906097220) (lf 77978150488493595035746308)) (node (lf 89464347826477860678565896) (lf 1035937876733116456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1712271) (lf 135802303053884) (lf 1712271) (lf 1712271)) (node (lf 1859795) (lf 129751902421006) (lf 1859795) (lf 1859795))) (node (node (lf 1171471) (lf 138549740404776) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 9371954901322555981888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1567320846086340636) (lf 7674539163777948139528) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 1153060609606975724) (lf 8560081968405024210970) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537319477275) (lf 14227996756) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120705081) (lf 999897532694511624) (lf 8120705081) (lf 8120705081)) (node (lf 1099008067021611234) (lf 7674485122781442850828) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260685) (lf 936836688792567840) (lf 3260685) (lf 3260685))) (node (node (lf 123705863938201) (lf 783712104586002460) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341883) (lf 936833390257528858) (lf 8523341883) (lf 8523341883)) (node (lf 68726792429613) (lf 999876089398984716) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162443) (lf 130854501072956) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122437) (lf 3211649) (lf 1062971565098647622) (lf 1122437)) (node (lf 8560118009301034123428) (lf 1134999473396514856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430150867) (lf 135805256138820) (lf 14430150867) (lf 14430150867)) (node (lf 16712114389) (lf 78070023749646) (lf 16712114389) (lf 16712114389))) (node (node (lf 12147990675) (lf 13423198254) (lf 12147990675) (lf 12147990675)) (node (lf 97318524526761) (lf 9150593983432754987092) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510338129) (lf 8781388844198808289288) (lf 6510338129) (lf 6510338129)) (node (lf 9445881518900173848766) (lf 999883785980395546) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12684894365) (lf 139653278580836) (lf 12684894365) (lf 12684894365)) (node (lf 11585104751532957909018) (lf 846775145632071692) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870068535266394278) (lf 8707556834106585333772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211553) (lf 127554355527716) (lf 3211553) (lf 3211553))) (node (node (lf 55528894308389) (lf 9298023790048298139676) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567457) (lf 936836691409895456) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129856897071) (lf 8560289126291302236172) (lf 62129856897071) (lf 62129856897071)) (node (lf 3277145) (lf 127557308317776) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208351879) (lf 95667980976156) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 8486457131592242069548) (lf 103915728511141) (lf 103915728511141)) (node (lf 135254830145746) (lf 1112519965414375528) (lf 135254830145746) (lf 135254830145746)) (node (lf 2039929) (lf 8781650056275731136526) (lf 2039929) (lf 2039929))) (node (node (lf 10671562903) (lf 136351522422836) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 1135030259722092640) (lf 1532083) (lf 1532083)) (node (lf 6510223393) (lf 8707655911099364409352) (lf 6510223393) (lf 6510223393)) (node (lf 70926621089857) (lf 738678304382681120) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122606352326811) (lf 9150593950447406153752) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860077) (lf 693632415926796302) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282160193960349040680) (lf 738667309266403340) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309873) (lf 90164651655204) (lf 3309873) (lf 3309873))) (node (node (lf 8412526040113757855906) (lf 9371954881531346681884) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695665) (lf 1044933530847346724) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856913489) (lf 8191048001141289992206) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359079) (lf 999895880608284720) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7379454317793297612932) (lf 117658348077086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 864793390553235514) (lf 1433647) (lf 1433647)) (node (lf 1549304248956256280) (lf 5682236760618164142088) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8255266875) (lf 8191093043734633545754) (lf 8255266875) (lf 8255266875))) (node (node (lf 12416458905) (lf 126456722931776) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 806221308240166920) (lf 1515687) (lf 1515687)) (node (lf 15369789603) (lf 8191291192222633558024) (lf 15369789603) (lf 15369789603)) (node (lf 1157564758855778496) (lf 130852622024736) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18144022470681) (lf 6862963500321660567580) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138589) (lf 135799216046094) (lf 106115557138589) (lf 106115557138589)) (node (lf 1117020816129196200) (lf 130851279847436) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408193) (lf 9445795905419894161444) (lf 3408193) (lf 3408193))) (node (node (lf 11745419399) (lf 109961766895646) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 15570722920) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 111225898279995991730552880) (lf 6936714440123032567822) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3285391) (lf 8781713125362212110384) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1071978764487606340) (lf 1204359)) (node (lf 128104984289447) (lf 954855487496159272) (lf 128104984289447) (lf 128104984289447)) (node (lf 130856783577230) (lf 1112516663926652988) (lf 130856783577230) (lf 130856783577230)) (node (lf 2007157) (lf 792711604306575374) (lf 2007157) (lf 2007157))) (node (node (lf 9961448981879698046982) (lf 102266124582956) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695688749) (lf 1035945575461994582) (lf 62125695688749) (lf 62125695688749)) (node (lf 69825498701911) (lf 7674566185375712411656) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609204256956) (lf 846761397039104026) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 4093878299) (lf 14362214486) (lf 4093878299) (lf 4093878299)) (node (lf 12953526453) (lf 1062947927477813256) (lf 12953526453) (lf 12953526453)) (node (lf 1099008066820260004) (lf 8781289767206029213708) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211535) (lf 8707800039481580060704) (lf 3211535) (lf 3211535))) (node (node (lf 8265006124671624773784) (lf 7084360458003596869660) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575611) (lf 1062947928685772826) (lf 12953575611) (lf 12953575611)) (node (lf 13429788191944845590572) (lf 1152998479011282956) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293515) (lf 14898937924) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1351813) (lf 123152819290179) (lf 1071986461069115462) (lf 1351813)) (node (lf 8560118009301034107016) (lf 900818893063749676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 696403) (lf 135804584968262) (lf 696403) (lf 696403)) (node (lf 16980549813) (lf 1062927584633323534) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147957893) (lf 125356003328046) (lf 12147957893) (lf 12147957893)) (node (lf 864788446912544936) (lf 9298194957620464107604) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8657838175) (lf 9127362568) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841393) (lf 8191291202118238208026) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (node (lf 1126004373065261234) (lf 135799081844748) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1908841) (lf 6493974566855176880140) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 792723698934480932) (lf 3195173) (lf 3195173))) (node (node (lf 95119098552483) (lf 1035937875927810076) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228420168508112928) (lf 1062937480237834272) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 69826438291503) (lf 8707908114877520871436) (lf 69826438291503) (lf 69826438291503)) (node (lf 3277149) (lf 127558247841886) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188963496369373188) (lf 117658213859356) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812916909) (lf 1008900882047959084) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510272597) (lf 5682227753418909384712) (lf 6510272597) (lf 6510272597)) (node (lf 113643749955258445950943288) (lf 9445804900524521013262) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 13423296570) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 9298194966416557129828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 141302345490593) (lf 8707709954294892953608) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002361) (lf 8560027928508030550048) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122606352326799) (lf 711654510547943452) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311925) (lf 738668407637180430) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108608659657) (lf 8560027917512914272268) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522869) (lf 1071946878650187812) (lf 3522869) (lf 3522869))) (node (node (lf 8412526040113757855876) (lf 9298185919634883772444) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595545776) (lf 12617932860) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129856716849) (lf 87970459942926) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539303) (lf 936845484885590064) (lf 3539303) (lf 3539303)))) (node (node (node (lf 122891) (lf 138549069316126) (lf 122891) (lf 122891)) (node (lf 11142328850567662002214) (lf 8412670162993851039802) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8255168603) (lf 6493893499862860808200) (lf 8255168603) (lf 8255168603)) (node (lf 2072701) (lf 103364428267546) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 693629117391912968) (lf 1466519) (lf 1466519)) (node (lf 59930430971973) (lf 8560289124092278980616) (lf 59930430971973) (lf 59930430971973)) (node (lf 3252619) (lf 7674638256163890004000) (lf 3252619) (lf 3252619))) (node (node (lf 53328528793625) (lf 8412490002516081475612) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084401006900703232156) (lf 1044933529370951694) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8255283307) (lf 7674638245168773726220) (lf 8255283307) (lf 8255283307)) (node (lf 3178821) (lf 114361021104176) (lf 3178821) (lf 3178821))) (node (node (lf 1384489) (lf 9298194927933650157598) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 16577822828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2023669) (lf 8191093037137563779086) (lf 2023669) (lf 2023669)) (node (lf 3441009) (lf 1044938474622861372) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 127550328717380) (lf 155653)) (node (lf 57727649128485) (lf 7822203205952626606120) (lf 57727649128485) (lf 57727649128485)) (node (lf 15570903176) (lf 17181335680) (lf 15570903176) (lf 15570903176)) (node (lf 2056439) (lf 96766553096206) (lf 2056439) (lf 2056439))) (node (node (lf 1206988891270258698) (lf 102265856147496) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131404458762415) (lf 9298194943326812946490) (lf 131404458762415) (lf 131404458762415)) (node (lf 8389402709) (lf 8781289765007005958152) (lf 8389402709) (lf 8389402709)) (node (lf 8389500989) (lf 127553684439066) (lf 8389500989) (lf 8389500989))) (node (node (lf 837756402579759250) (lf 1638512) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023591) (lf 846775145363636232) (lf 2023591) (lf 2023591)) (node (lf 64328208785445) (lf 8781713103371979554824) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178761) (lf 8560136014899087638560) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516225564) (lf 9371720694350722990108) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808193998979228) (lf 806234503587856410) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129722712165) (lf 846753700323491852) (lf 62129722712165) (lf 62129722712165)) (node (lf 3342661) (lf 140749300564016) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3539325) (lf 1153051255569743940) (lf 872488965)) (node (lf 101716168319113) (lf 1026913081534218280) (lf 101716168319113) (lf 101716168319113)) (node (lf 184725470445649) (lf 114354578554931) (lf 184725470445649) (lf 184725470445649)) (node (lf 8389566565) (lf 8707655914397899292686) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237139) (lf 11543642156) (lf 1237139) (lf 1237139)) (node (lf 62125695672361) (lf 1117019164847833190) (lf 62125695672361) (lf 62125695672361)) (node (lf 12913288357932669026390) (lf 90169080578056) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 115457138711704186634616894) (lf 936833390257668122) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10805813403) (lf 136354475212896) (lf 10805813403) (lf 10805813403)) (node (lf 12953526425) (lf 1112477078286237708) (lf 12953526425) (lf 12953526425)) (node (lf 61029942616103) (lf 6493947545257412608012) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391763) (lf 9445777888822361391136) (lf 3391763) (lf 3391763))) (node (node (lf 11208532131) (lf 8264979100320919928860) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 12013797408) (lf 12819325087) (lf 12819325087)) (node (lf 15906668716) (lf 1071933684510670860) (lf 15906668716) (lf 15906668716)) (node (lf 3260753) (lf 13959299142) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4764852231) (lf 95667712540696) (lf 8707908152260916215888) (lf 4764852231)) (node (lf 33538393350157) (lf 900825490133614636) (lf 33538393350157) (lf 33538393350157)) (node (lf 7852433477) (lf 129754385449030) (lf 7852433477) (lf 7852433477)) (node (lf 1040503) (lf 1044913185855422478) (lf 1040503) (lf 1040503))) (node (node (lf 954862087519273106) (lf 139649654702126) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105564995944616) (lf 9372062998708729348180) (lf 105564995944616) (lf 105564995944616)) (node (lf 794705) (lf 129751499767816) (lf 794705) (lf 794705)) (node (lf 70927023743073) (lf 8707863086577828479002) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52228882915343) (lf 139654620758136) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 1044933529236733964) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129454243881) (lf 8191075021639542636556) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424553) (lf 8707655926492527198244) (lf 3424553) (lf 3424553))) (node (node (lf 99517413531813) (lf 9298113862040845713436) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744817) (lf 12013830180) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114718383) (lf 6051225688587089690638) (lf 17114718383) (lf 17114718383)) (node (lf 3244383) (lf 140753058660456) (lf 3244383) (lf 3244383)))) (node (node (node (lf 110511187370119) (lf 136349911810076) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884109) (lf 9150539919346505515054) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120885273) (lf 630578719186059272) (lf 8120885273) (lf 8120885273)) (node (lf 1121531563521933496) (lf 8560009910810986151962) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31338296188937) (lf 138550948364346) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685058213) (lf 9298276032309361573990) (lf 12685058213) (lf 12685058213)) (node (lf 1153045214564843680) (lf 1044909887320522760) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224751841) (lf 103364830920736) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 122606218076303) (lf 8412471988117571960860) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810909) (lf 792711603165724686) (lf 68723570810909) (lf 68723570810909)) (node (lf 136904835899593) (lf 103363488743436) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522871) (lf 1071946878650204196) (lf 3522871) (lf 3522871))) (node (node (lf 6912598055) (lf 1116978477548830748) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 13959299123) (lf 565315) (lf 565315)) (node (lf 62129722499121) (lf 7674566188674247294990) (lf 62129722499121) (lf 62129722499121)) (node (lf 3195245) (lf 8191291214212866113584) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 286727) (lf 3408249) (lf 999913472794427460) (lf 286727)) (node (lf 89464347826477860678582308) (lf 864783494948585512) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1486246157188874250) (lf 135801497763888) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 2056419) (lf 114358739402766) (lf 2056419) (lf 2056419))) (node (node (lf 11543879812) (lf 126455112319016) (lf 11543879812) (lf 11543879812)) (node (lf 1071953480082833550) (lf 109964048597056) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1567320846489043028) (lf 6493947543058389352456) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 141304224719085) (lf 792718201510559770) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 102265185853586) (lf 123159530176596) (lf 102265185853586) (lf 102265185853586)) (node (lf 3825639465) (lf 936823494652878856) (lf 3825639465) (lf 3825639465)) (node (lf 130307497681061) (lf 6493893502061884063756) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178765) (lf 999887084515262496) (lf 3178765) (lf 3178765))) (node (node (lf 106113677910169) (lf 7822203199355556839452) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 846775146571595802) (lf 8523358271) (lf 8523358271)) (node (lf 68727060930661) (lf 8781496932788888633356) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260743) (lf 122058407919676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 1071971067906097222) (lf 4630618117)) (node (lf 128104984289417) (lf 9298194933431208296488) (lf 128104984289417) (lf 128104984289417)) (node (lf 15034097864) (lf 122057803939908) (lf 15034097864) (lf 15034097864)) (node (lf 7852564533) (lf 8191201123528620867598) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 98967723868206) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126824) (lf 8265105231896812109908) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1144037465621446814) (lf 7674584199774221926408) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099734106334) (lf 1071941381092048922) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684861595) (lf 15301738596) (lf 12684861595) (lf 12684861595)) (node (lf 16711622809) (lf 16577036300) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798886) (lf 7674539165976971395084) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440927) (lf 11006427172) (lf 3440927) (lf 3440927))) (node (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 87965628260384) (lf 1581121) (lf 1581121)) (node (lf 62129856929895) (lf 8707800028486463782924) (lf 62129856929895) (lf 62129856929895)) (node (lf 3178841) (lf 15972810822) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10134560903) (lf 139648178307096) (lf 8781713150650979549278) (lf 10134560903)) (node (lf 59927477723173) (lf 109962706419756) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839151175) (lf 1062977062656868403) (lf 5839151175) (lf 5839151175)) (node (lf 2089207) (lf 8191291195521168441358) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (node (lf 417827) (lf 1026943867859796064) (lf 417827) (lf 417827)) (node (lf 6510223393) (lf 792708305905909768) (lf 6510223393) (lf 6510223393)) (node (lf 70926889590849) (lf 8781713113267584204826) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357615255) (lf 9150539907251877609496) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504349) (lf 1071955127001006092) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500738601) (lf 90169349013516) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506479) (lf 8191201135623248773156) (lf 3506479) (lf 3506479))) (node (node (lf 125906229502117) (lf 1008892085954936860) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728433) (lf 98417297113124) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129856946257) (lf 693632412504244238) (lf 62129856946257) (lf 62129856946257)) (node (lf 3514795) (lf 8707709976285125509168) (lf 3514795) (lf 3514795)))) (node (node (node (lf 756688309476966532) (lf 95668115193886) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877965025420) (lf 7084387492795500675124) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120967193) (lf 8559919828922833928200) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 738675005847797786) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893321) (lf 117660629778496) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 1144052852273938544) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6913040483) (lf 936823494653034504) (lf 6913040483) (lf 6913040483)) (node (lf 1157564759124410592) (lf 122056528871456) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8191210140627843104910) (lf 9297915703657241051164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 78069889392654) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117020816129425608) (lf 122055186694156) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309885) (lf 8781650068370359042084) (lf 3309885) (lf 3309885))) (node (node (lf 15503532199) (lf 9372062967922403770396) (lf 15503532199) (lf 15503532199)) (node (lf 1459221260487139394) (lf 14899634270) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 70926083956785) (lf 8781370833098833657870) (lf 70926083956785) (lf 70926083956785)) (node (lf 3342701) (lf 8707863098672456384560) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1153035862406725700) (lf 1106053)) (node (lf 97318121824421) (lf 109962437984296) (lf 97318121824421) (lf 97318121824421)) (node (lf 1958111) (lf 103358791122995) (lf 1958111) (lf 1958111)) (node (lf 1859763) (lf 130851414065166) (lf 1859763) (lf 1859763))) (node (node (lf 1215988393071165446) (lf 139649252048936) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1450033) (lf 1026926275673751616) (lf 1450033) (lf 1450033)) (node (lf 1567320846488993820) (lf 8707556831907562078216) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 1153060609606975676) (lf 8707655920994969059354) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214830107) (lf 138552693194836) (lf 2214830107) (lf 2214830107)) (node (lf 3825541145) (lf 999873892053663752) (lf 3825541145) (lf 3825541145)) (node (lf 9003074085041039229092) (lf 8190993956846249820172) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293453) (lf 1153009474127577120) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454621) (lf 9150368772665060474908) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 936833392875012122) (lf 4228243487) (lf 4228243487)) (node (lf 13429788193594314408036) (lf 1044912086343778316) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195211) (lf 140750105870396) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 3277185) (lf 1071978764487606342) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 9372080988917983051816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430134419) (lf 140754065293380) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 936826793187901454) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537345157) (lf 116559910174766) (lf 10537345157) (lf 10537345157)) (node (lf 106114751783085) (lf 9298185950421209350228) (lf 106114751783085) (lf 106114751783085)) (node (lf 8657838175) (lf 9445471630853560107016) (lf 8657838175) (lf 8657838175)) (node (lf 9408965512754617893054) (lf 1062934181703106586) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103914654638221) (lf 15435956326) (lf 103914654638221) (lf 103914654638221)) (node (lf 105016045559963) (lf 1112492471449255948) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108013067185963174) (lf 8781343810401557757964) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3277089) (lf 129753378816036) (lf 3277089) (lf 3277089))) (node (node (lf 88253503491431971867082756) (lf 954873082634993692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862469153) (lf 1044923081459916832) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826572574767) (lf 8707863078881247084556) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178845) (lf 129756331606096) (lf 3178845) (lf 3178845)))) (node (node (node (lf 747680011046158471) (lf 105563585773596) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553951382) (lf 1153057309863182440) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131113) (lf 8707908115977032499214) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429659287) (lf 138550545711156) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 1144037459111051360) (lf 1466531) (lf 1466531)) (node (lf 70925010214945) (lf 8781442887394336833544) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926620958785) (lf 738678304516898848) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88521357582479) (lf 7895918118056491204636) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 720654009127665678) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044840) (lf 738667309400621068) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326257) (lf 936838887815807012) (lf 3326257) (lf 3326257))) (node (node (lf 8412490009117514285188) (lf 8486529180390187106332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695649) (lf 1062939679261089828) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856913457) (lf 8559982882616152113166) (lf 62129856913457) (lf 62129856913457)) (node (lf 3408231) (lf 1044931877553078320) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900812294652502150) (lf 123155906297886) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026184060943) (lf 954873084648259642) (lf 61026184060943) (lf 61026184060943)) (node (lf 778331) (lf 5903597689503081414664) (lf 778331) (lf 778331)) (node (lf 17114833147) (lf 8707601877799440515098) (lf 17114833147) (lf 17114833147))) (node (node (lf 12416393353) (lf 12885819456) (lf 12416393353) (lf 12416393353)) (node (lf 1515671) (lf 806222407751811080) (lf 1515671) (lf 1515671)) (node (lf 15504007331) (lf 8560226073697495678984) (lf 15504007331) (lf 15504007331)) (node (lf 1157563659344150720) (lf 140748226822176) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 35736342749213) (lf 900814493943431196) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472885) (lf 936847138313863182) (lf 139101174472885) (lf 139101174472885)) (node (lf 1117020815994978472) (lf 140746884644876) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3440961) (lf 103365904662576) (lf 3440961) (lf 3440961))) (node (node (lf 15503581351) (lf 8412670147600688250910) (lf 15503581351) (lf 15503581351)) (node (lf 1468229559387742274) (lf 15570231400) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1007733) (lf 738668408778031118) (lf 1007733) (lf 1007733)) (node (lf 3309935) (lf 103358791188540) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1153043558988234820) (lf 1335431)) (node (lf 128104447402121) (lf 9298113868637915480104) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 1071960077420576828) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 792711604440793102) (lf 8389599349) (lf 8389599349))) (node (node (lf 96217938911367) (lf 105564659515436) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622121) (lf 1035953272043389028) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332690001951) (lf 8560009900915381501960) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8560136011600552755226) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477261) (lf 136353804124246) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622761) (lf 1071955126732570632) (lf 12416622761) (lf 12416622761)) (node (lf 1099008067021611172) (lf 9445372553860781031436) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244303) (lf 8781587015776552484896) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453079196) (lf 9297969746852769595420) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575599) (lf 738678303241830432) (lf 12953575599) (lf 12953575599)) (node (lf 13429788193594314358828) (lf 936825693676290060) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342667) (lf 15570108484) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 1035953265466703883) (lf 1153051255569743942) (lf 1105927)) (node (lf 1417261) (lf 7084387488397454164012) (lf 1417261) (lf 1417261)) (node (lf 5704933445) (lf 127550328717363) (lf 5704933445) (lf 5704933445)) (node (lf 16443547861) (lf 1071934784022282254) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295670937) (lf 126455514972206) (lf 14295670937) (lf 14295670937)) (node (lf 864788446912544936) (lf 1117009263874408532) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510338081) (lf 9127378952) (lf 6510338081) (lf 6510338081)) (node (lf 70927023841345) (lf 8560226083593100328986) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 18144022454287) (lf 16643981424) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126003273486450842) (lf 936847138179645452) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 62129454243941) (lf 6936696424625011425292) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227941) (lf 792723699068698660) (lf 3227941) (lf 3227941))) (node (node (lf 99517145063587) (lf 109961632677916) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691421873) (lf 1062947929088426016) (lf 106115691421873) (lf 106115691421873)) (node (lf 13503584177088541573222) (lf 8781695091172493295628) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3293533) (lf 129757271130206) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1188972292462395396) (lf 123155772080156) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304007577741) (lf 9298167914032467279916) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120885333) (lf 6051162634893771505672) (lf 8120885333) (lf 8120885333)) (node (lf 136905641238713) (lf 6051252716781923729434) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7895918115861830975622) (lf 125356808634426) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363716799950966136882) (lf 9371981942711529554020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 141302345375905) (lf 8781496930589865377800) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304359002337) (lf 8707601881097975398432) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 122608365609119) (lf 9371657643955939688476) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221912093) (lf 738668412200583182) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108608659625) (lf 8707601870102859120652) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359031) (lf 1153011673150816292) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 9371972895929856196636) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 12617441340) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926084186217) (lf 6493974567954688507918) (lf 70926084186217) (lf 70926084186217)) (node (lf 3228009) (lf 999895880608301104) (lf 3228009) (lf 3228009)))) (node (node (node (lf 221195) (lf 139648580960286) (lf 221195) (lf 221195)) (node (lf 91277957943850287122137102) (lf 954865383100809274) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376087579) (lf 6936615357632695353352) (lf 6376087579) (lf 6376087579)) (node (lf 8658067565) (lf 10335322138) (lf 8658067565) (lf 8658067565))) (node (node (lf 32437673631771) (lf 14362935382) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 806234502379896840) (lf 1564839) (lf 1564839)) (node (lf 59930430971941) (lf 8781650052977196253192) (lf 59930430971941) (lf 59930430971941)) (node (lf 3318163) (lf 8191147090228696973344) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 8486276978811053899804) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401697964) (lf 1044913186862333966) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7449960547) (lf 8191147079233580695564) (lf 7449960547) (lf 7449960547)) (node (lf 3195205) (lf 122057602613296) (lf 3195205) (lf 3195205))) (node (node (lf 22542605918217) (lf 1134993975838375966) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 15972810803) (lf 128107132035209) (lf 128107132035209)) (node (lf 2056437) (lf 8560027918612425900046) (lf 2056437) (lf 2056437)) (node (lf 3457393) (lf 1071960072789737532) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 129749620408388) (lf 548869)) (node (lf 31338833158153) (lf 9297942731852075089960) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557309112456) (lf 846775148047990832) (lf 127557309112456) (lf 127557309112456)) (node (lf 2023651) (lf 103363622961166) (lf 2023651) (lf 2023651))) (node (node (lf 9887652997285959254020) (lf 105564391079976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403519221903) (lf 1135009369001164858) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510256157) (lf 9445372551661757775880) (lf 6510256157) (lf 6510256157)) (node (lf 114852675792889672658419772) (lf 129752707727386) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86871888846994) (lf 16644636792) (lf 86871888846994) (lf 86871888846994)) (node (lf 9076653869361316282518) (lf 846751504722788360) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 107598678076773038304280644) (lf 5682236762817187397644) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 8707709967489032486944) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516225560) (lf 6862972507520915324956) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564735) (lf 10335182874) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 846753700457709580) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162439) (lf 12617023548) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 999913472794427462) (lf 2483101701)) (node (lf 128104447385737) (lf 9150611973642008690728) (lf 128104447385737) (lf 128104447385737)) (node (lf 184725470445649) (lf 114361222430788) (lf 184725470445649) (lf 184725470445649)) (node (lf 8389566549) (lf 8781442890692871716878) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269907) (lf 136350985551916) (lf 1269907) (lf 1269907)) (node (lf 62126769446957) (lf 136352864600176) (lf 62126769446957) (lf 62126769446957)) (node (lf 12913153249393756520478) (lf 6493992579054663139336) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 115457138711701987074490430) (lf 999883785980379162) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88521223397517) (lf 138553498501216) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 806234502648332300) (lf 16711688377) (lf 16711688377)) (node (lf 57731273252903) (lf 6936669403027247153164) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162395) (lf 96768029491236) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 8412553052910864777244) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 16577200160) (lf 17114325179) (lf 17114325179)) (node (lf 16913375404) (lf 1152998479011299340) (lf 16913375404) (lf 16913375404)) (node (lf 3293521) (lf 14898937926) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4764917767) (lf 10201464856) (lf 9445777915210640457808) (lf 4764917767)) (node (lf 59927477755949) (lf 864785693971841068) (lf 59927477755949) (lf 59927477755949)) (node (lf 7852433477) (lf 999913478498795600) (lf 7852433477) (lf 7852433477)) (node (lf 974951) (lf 1062927584633339918) (lf 974951) (lf 974951))) (node (node (lf 954862087250788484) (lf 102266661453876) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466419) (lf 9372081013107238862932) (lf 1466419) (lf 1466419)) (node (lf 1056865) (lf 130851011411976) (lf 1056865) (lf 1056865)) (node (lf 70927023743041) (lf 8781650062872800903194) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52228882882575) (lf 139654889193596) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738222026781) (lf 1112516660705427468) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500754985) (lf 8560009903114404757516) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457321) (lf 8781442902787499622436) (lf 3457321) (lf 3457321))) (node (node (lf 95119098552453) (lf 8265105201110486532124) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744801) (lf 846775147242684452) (lf 141300197744801) (lf 141300197744801)) (node (lf 139654017630382) (lf 84671925010446) (lf 139654017630382) (lf 139654017630382)) (node (lf 3277151) (lf 130857722298476) (lf 3277151) (lf 3277151)))) (node (node (node (lf 92919001325701) (lf 138548935098396) (lf 92919001325701) (lf 92919001325701)) (node (lf 846773498580074636) (lf 1008901981559586862) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120967253) (lf 630578719320277000) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315186360) (lf 8707583863400931000346) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214797321) (lf 139650460008506) (lf 2214797321) (lf 2214797321)) (node (lf 16443154597) (lf 9372081023002843512934) (lf 16443154597) (lf 16443154597)) (node (lf 1153045214564843680) (lf 1062924286098440200) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224751809) (lf 10737975328) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 7010483411371519295630) (lf 8486258964412544385052) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570745373) (lf 792711607729127438) (lf 68723570745373) (lf 68723570745373)) (node (lf 136904835899561) (lf 9395798028) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 8191291207615796346916) (lf 3359035) (lf 3359035))) (node (node (lf 11342766243) (lf 1134992876326748188) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 13960110160) (lf 581699) (lf 581699)) (node (lf 70926084153425) (lf 8191075022739054264334) (lf 70926084153425) (lf 70926084153425)) (node (lf 3244397) (lf 8707800048277673082928) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 1044949469739221060) (lf 286739)) (node (lf 89464347790445215167578120) (lf 963880282695057448) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1827025) (lf 1044933531652653104) (lf 1827025) (lf 1827025)) (node (lf 2056403) (lf 122055320911886) (lf 2056403) (lf 2056403))) (node (node (lf 11544002701) (lf 11275206696) (lf 11544002701) (lf 11544002701)) (node (lf 1071961176731410574) (lf 1008911877164236864) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1567305452923551772) (lf 6936669400828223897608) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 141304224653501) (lf 7674638252865355120666) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 936823497270362120) (lf 8120639541) (lf 8120639541)) (node (lf 130307766132901) (lf 639588117464072204) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 1044923081460056096) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454623) (lf 8264925057125391384604) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341807) (lf 1112492472388780058) (lf 4228341807) (lf 4228341807)) (node (lf 62129722662957) (lf 76970512121868) (lf 62129722662957) (lf 62129722662957)) (node (lf 3293511) (lf 127555966140476) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 1153035862406725702) (lf 4630814725)) (node (lf 128105521160329) (lf 9371981909726180720680) (lf 128105521160329) (lf 128105521160329)) (node (lf 6107603027) (lf 127550328700979) (lf 6107603027) (lf 6107603027)) (node (lf 16980582645) (lf 8560136005003482988558) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537345171) (lf 102266258800686) (lf 10537345171) (lf 10537345171)) (node (lf 11216124835161333678124) (lf 9150548947436481200212) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1843297) (lf 8191093033839028895752) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 1153006175592677402) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103914386186381) (lf 136354743648356) (lf 103914386186381) (lf 103914386186381)) (node (lf 11585104751533025091634) (lf 806241099718197260) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 108203214755541699262988326) (lf 8191048000041778364428) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490079) (lf 114360215797796) (lf 3490079) (lf 3490079))) (node (node (lf 55528088969251) (lf 9371783744745506291740) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221944865) (lf 135800424022048) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826572574827) (lf 8781587004781436207116) (lf 69826572574827) (lf 69826572574827)) (node (lf 3211609) (lf 17180917830) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208302727) (lf 92369446043676) (lf 8781713156148537688168) (lf 11208302727)) (node (lf 59926403915789) (lf 1117002670294368300) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376054855) (lf 1062977063395098728) (lf 6376054855) (lf 6376054855)) (node (lf 2023655) (lf 8707800029585975410702) (lf 2023655) (lf 2023655))) (node (node (lf 2080579607) (lf 126455917625396) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 9298185957018279116896) (lf 417811) (lf 417811)) (node (lf 8657838113) (lf 7674638242969750470664) (lf 8657838113) (lf 8657838113)) (node (lf 70926889525345) (lf 90170691190816) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88521357615247) (lf 8265105198911463276568) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 693632411363393550) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642281) (lf 6493992581253686394892) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178801) (lf 8560136017098110894116) (lf 3178801) (lf 3178801))) (node (node (lf 125906229436549) (lf 9150593952646429409308) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728417) (lf 936847139790258212) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129856946225) (lf 693632412638461966) (lf 62129856946225) (lf 62129856946225)) (node (lf 3391845) (lf 96761721421872) (lf 3391845) (lf 3391845)))) (node (node (node (lf 900803497552822404) (lf 105563719991326) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877763625100) (lf 109963243290676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1549304248956272724) (lf 8781280757807751200776) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8523833435) (lf 738675005982015514) (lf 8523833435) (lf 8523833435))) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 9372081032898448162936) (lf 1515699) (lf 1515699)) (node (lf 7181492323) (lf 1044909887320539144) (lf 7181492323) (lf 7181492323)) (node (lf 1157564759124410560) (lf 127554087092256) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8191210140627843072142) (lf 9371702679952213475356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021045) (lf 98415820701710) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117020816129425576) (lf 127552744914956) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 8781695104366632828964) (lf 3350935) (lf 3350935))) (node (node (lf 11745419427) (lf 9372080982320913285148) (lf 11745419427) (lf 11745419427)) (node (lf 1459212463387459588) (lf 16577708126) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 111225898279995991999184944) (lf 90169483231246) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3162479) (lf 8781650074967428808752) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1044957166320730180) (lf 1204357)) (node (lf 92919941079177) (lf 1117002670025932840) (lf 92919941079177) (lf 92919941079177)) (node (lf 1826959) (lf 135802303070268) (lf 1826959) (lf 1826959)) (node (lf 1728691) (lf 140747018862606) (lf 1728691) (lf 1728691))) (node (node (lf 1215997189164187654) (lf 95669054717996) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 26941189365801) (lf 1116998268758130752) (lf 26941189365801) (lf 26941189365801)) (node (lf 1826911) (lf 8781343808202534502408) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910140) (lf 8781442897289941483546) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 33537051025421) (lf 139652204838996) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639529) (lf 1044933528968298504) (lf 8120639529) (lf 8120639529)) (node (lf 1062977070778040484) (lf 8559928838321111941132) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326221) (lf 8191291205416773091360) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454617) (lf 9297942725255005323292) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341871) (lf 999897533902471194) (lf 8523341871) (lf 8523341871)) (node (lf 13429734148749317144620) (lf 1062926485121695756) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244363) (lf 573508) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155205) (lf 15033171979) (lf 1062977062656868422) (lf 1155205)) (node (lf 8560118005452542083208) (lf 6862999537914772619308) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117661972979858) (lf 114361222430790) (lf 117661972979858) (lf 117661972979858)) (node (lf 16980549861) (lf 999877188910612494) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147990681) (lf 117659421818926) (lf 12147990681) (lf 12147990681)) (node (lf 106114751783081) (lf 1035944470044786772) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510338081) (lf 96766150443016) (lf 6510338081) (lf 6510338081)) (node (lf 2105473) (lf 1071941381092065306) (lf 2105473) (lf 2105473))) (node (node (lf 12684861581) (lf 136354877866086) (lf 12684861581) (lf 12684861581)) (node (lf 138001394393243) (lf 98415686483980) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108016365787996326) (lf 6051252709085342334988) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3326241) (lf 130852890460196) (lf 3326241) (lf 3326241))) (node (node (lf 88255274378863047984037892) (lf 1008916278163537948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241712) (lf 1044923082466983968) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69826438324327) (lf 8781650055176219508748) (lf 69826438324327) (lf 69826438324327)) (node (lf 3195229) (lf 130855843250256) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1122313) (lf 13423050780) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 9298113870836938735660) (lf 130304007577765) (lf 130304007577765)) (node (lf 135254360342678) (lf 1153051258992459884) (lf 135254360342678) (lf 135254360342678)) (node (lf 8658034793) (lf 8781695092272004923406) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429642899) (lf 139650057355316) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 1035953266137808996) (lf 1466515) (lf 1466515)) (node (lf 141302345490641) (lf 846751501300236296) (lf 141302345490641) (lf 141302345490641)) (node (lf 116061638510497148659695712) (lf 7674584212968361459744) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 122606352326807) (lf 8264852999531353325596) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977645) (lf 806232303759261710) (lf 35738221977645) (lf 35738221977645)) (node (lf 13282196226605860028456) (lf 7674584201973245181964) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391797) (lf 999889283538518052) (lf 3391797) (lf 3391797))) (node (node (lf 8412526037914533249156) (lf 1026906484464451612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197630113) (lf 1062939679999754276) (lf 141300197630113) (lf 141300197630113)) (node (lf 70926084202577) (lf 8707556835206096961550) (lf 70926084202577) (lf 70926084202577)) (node (lf 3424615) (lf 1062946276330995760) (lf 3424615) (lf 3424615)))) (node (node (node (lf 900812294652502148) (lf 10604118046) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049777679) (lf 109963645943866) (lf 61026049777679) (lf 61026049777679)) (node (lf 1007707) (lf 6051171642093026263048) (lf 1007707) (lf 1007707)) (node (lf 16980598971) (lf 8781388854094412939290) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349897) (lf 136352327729216) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564851) (lf 693629112828510216) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 8707800026287440527368) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 792721499911225376) (lf 3162371) (lf 3162371))) (node (node (lf 53328528793629) (lf 7822194192156302082076) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557073053) (lf 999897533097164814) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449976939) (lf 792710504794947596) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 11811717168) (lf 3522881) (lf 3522881))) (node (node (lf 15503515783) (lf 954849989938020382) (lf 15503515783) (lf 15503515783)) (node (lf 1468220762288046086) (lf 16577790056) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 958563) (lf 738668408912248846) (lf 958563) (lf 958563)) (node (lf 3342703) (lf 1044938474622844988) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1062977062656868420) (lf 1335443)) (node (lf 101716705222821) (lf 9371900844932887904296) (lf 101716705222821) (lf 101716705222821)) (node (lf 184725470445649) (lf 4698177587) (lf 184725470445649) (lf 184725470445649)) (node (lf 8121131109) (lf 7674638246268285353998) (lf 8121131109) (lf 8121131109))) (node (node (lf 95668115988614) (lf 13423181868) (lf 95668115988614) (lf 95668115988614)) (node (lf 62125695688745) (lf 125357748256868) (lf 62125695688745) (lf 62125695688745)) (node (lf 69825498701855) (lf 8707583853505326350344) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 8707709964190497603610) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2214830093) (lf 138552827412566) (lf 2214830093) (lf 2214830093)) (node (lf 12416622745) (lf 806229005090111500) (lf 12416622745) (lf 12416622745)) (node (lf 1892455) (lf 5903651734897633214476) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 9445669802431304302624) (lf 3260687) (lf 3260687))) (node (node (lf 1008911880453079192) (lf 7084387479601361141788) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575583) (lf 806234503990509600) (lf 12953575583) (lf 12953575583)) (node (lf 139104127590573) (lf 999876089399001100) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178833) (lf 15838576708) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1006706695) (lf 138546787516483) (lf 8707863116264642429008) (lf 1006706695)) (node (lf 33538393350181) (lf 900822191598682156) (lf 33538393350181) (lf 33538393350181)) (node (lf 5704933445) (lf 127555362160710) (lf 5704933445) (lf 5704933445)) (node (lf 16443547829) (lf 1152999578522910734) (lf 16443547829) (lf 16443547829))) (node (node (lf 14295670941) (lf 11677859886) (lf 14295670941) (lf 14295670941)) (node (lf 97318457409704) (lf 1135023662652325972) (lf 97318457409704) (lf 97318457409704)) (node (lf 70925010329681) (lf 114358336749576) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808625) (lf 8707800036183045177370) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 52229017165851) (lf 16912449648) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004372998078618) (lf 999897532962947084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500755045) (lf 720652910756888588) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 7674638258362913259556) (lf 3309861) (lf 3309861))) (node (node (lf 125905424130211) (lf 1135017067730141212) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691421857) (lf 1062937480976498720) (lf 106115691421857) (lf 106115691421857)) (node (lf 13503521126143666995246) (lf 9445777877827245113356) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3342685) (lf 130856782774366) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1188972293469052934) (lf 125354795368476) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 103915460010125) (lf 9372080991117006307372) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167513) (lf 76974940848136) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284712) (lf 87971265249306) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (node (lf 11363716797751741530148) (lf 1117018059967430756) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140752589668560) (lf 74771488866312) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304359002305) (lf 8781388857392947822624) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 87421577519247) (lf 6346436651858344083484) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 9529876494) (lf 68723839311901) (lf 68723839311901)) (node (lf 136904835915977) (lf 8781388846397831544844) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408183) (lf 936838887815823396) (lf 3408183) (lf 3408183))) (node (node (lf 2751782947) (lf 1035913683719208988) (lf 2751782947) (lf 2751782947)) (node (lf 9445602264933595480224) (lf 1466436) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129722695761) (lf 6936696425724523053070) (lf 62129722695761) (lf 62129722695761)) (node (lf 3309929) (lf 1044931877553094704) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1155085) (lf 94569274638376) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 9150539925943575281722) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510305365) (lf 639585918440816648) (lf 6510305365) (lf 6510305365)) (node (lf 70926889492541) (lf 10335338522) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85232590831888008332066826) (lf 15034024032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 12013600776) (lf 1564823) (lf 1564823)) (node (lf 57731139018789) (lf 9445732839631948070920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 8707655924293503942688) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293657) (lf 774704905331245084) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 1112516660839645198) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8255299691) (lf 8560081960708442816524) (lf 8255299691) (lf 8255299691)) (node (lf 3227973) (lf 127555160834096) (lf 3227973) (lf 3227973))) (node (node (lf 26940786663433) (lf 9372080983420424912926) (lf 26940786663433) (lf 26940786663433)) (node (lf 15570960585) (lf 15973376110) (lf 15570960585) (lf 15570960585)) (node (lf 2007267) (lf 8707601871202370748430) (lf 2007267) (lf 2007267)) (node (lf 3482023) (lf 8781695117560772362300) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p31511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0a8d8c51f0ae1469603c91a4a35f013c18351aba356030a8d6c5770b812546895805b062a25422a8c5230aa146ae00d806c851f0a3c10651a9a142165a8d3c45f00b5468e01691a2a34b00948d1470b8ede1c2a8d1c0810e2f1c5c3b787a9084546861278f2880ef08b403ac075002a01da8cfc68509214676020912aa337039c2648188a0e301048bd41db85da17e4838875e83a7076c00c81d2a3330c74060519782be0c1a8cac12b0181464e01686fa845f08bc183476585da1de43b2472990321ca2731c11b0242398a8c8c01f018d433e0c487b7a19e1eda8c7c5750ae613c429c4e61880215c269ece611a7a04546934e61823e0464730518d849235928c5c7070e1f20643875189839208d28c3c3b51f2946161248f908f771eec3f98780a307048c08d8d2e8ea31d441575181809645fe019806ca2fb1c3c40c870722f7039c02d51798242048c08d8d1ea2ef133c2485175875e0aba8b9c6850b311f5e40887d68eab1dbc3aa517185c607428b7c6f10d3218bc379516d81ce0162400c8010bf145ae00e81d48f9b00740e8472f8f9a1cba8b4c4f70b2d459e01684fb0df54596264848ea2c7039c02f5161891e457e89d87a08fcb1f9440c87a0a2bb1c5c3b787a92229456e0168709a262020a030c8090e12017e030800100bd456622090e4a14f034c85351578e261cd40c451558efa1cca19dc2d306751c9e39388170e61454e025803100e11cde3b78736a1c719448715151875e06128a7c441098e12328a6c0df0185452e01a80f7044a01da8a4c6770675451e19283d8a28b12d4248514381e201ba8a0c20b18cd44fe3b78716a27b037c02d47358fe61cd289dc8190f6d44e634b893e88af194422b513789aa10a289ac121092144ce2688428a2631c5c3b787a9085144be0128082a25b1f7c1f8512b804a0172395c7f30e5542661029098a253447404151278d0a0944091859920b20212892c59922471fac3de5121878e0f54183511f85ae0b54010511da0b216623a9c7c90ea5446e26284c70962410a88cc15502b20c1a88bc1e3038d445626684288fd71f243f5475d865203e206bc0d708a91ac632683a70eb90ce632686b085d30b4c1b682e9067200ec0e09113814e0082888c66b0c8a1aec2da86a2a21f016c38cc719102e1c12886c03f2217020c38788190e0e016a3cec79d081944261f2802d08420fbc883c77d0f414416016910381061084880c7170ede1ea287fc3a107b5198e32586628ccf192c33350d390121c22413d0d3104d43f640c87e4a0ef192c83b50fb8ee60b7287cc32d20ed0cc616580fd066143de1658330a1eb0bd41788166a1e71dc4878c829104d43be23e814501fd43b686e8082a1d71c6c3bec8190ef943a63c387e2a1cf416c38650e587ca437e01690df0101199e2b58666a1c710cc22b50e187ca020c86fc3ef21bb1c5c3b78784a1b71e2c404871c8ecf20a43b350d983da14d2862c16d05b90cae325832b2189435e32590c4a0db07a41444951841a0bb483687408eb7052c17689510e591c06380875a85bb0b2416e50d58c9a19d435650d39052202a868d0d104211d1e3ff87468eeb1dd4407c811101d43463a387ff102505b63ab880c82d305a417f816ca19f206439950cd8c761a523bbc7010eed1f663ff87d8a197192c31890c705e61982864c64b0c6a0c8433050c789e214d23b9c7730eaf207c3ab475d8cf21ac2381c7030eba0bb23a2c77510221d123e9c8290fa5431631786608ffb1ffc3fe46118c220c1a861c2d105d143067938f81049e358a85fc2511ee90cbe165832e851f1f4c4148740851b0a3417e828ea17b06940fc469b85a60cec30283068d2f1a6c2fe8696867b0b4c33b833ca177192c318894ca17318dc34c860d0a2914ce16983388a3b18e434c45178c9e07c427a853287c7145c2ff851c87bf0f8c17883dea16f0bc417e8236a16b029c08350b38c7a144a858c329047142be07c90ad826242a2855c0b9215300dc04550a7864a063407c50a587a60f1418347df8f06154c37ec6fd0fbd428e1318039011942863f3877f90121dfa84fc2fd07b5254e23987af8efa20643d7495190221d824a7c64b0ccf0cac333474b8bfa183c22446a784aa023213ec645072e1a9c13e882f0ffe1d2a11dc1ed0a6d08d611a82f30475253619586649297252c4a6895108b6254a4a5c949129e11744a5494988c2119c4a4509d83ea13c4299509b8c62197a84cc02b0482020c84bc2ad0ea31c3c40c8750a12b0f9427d802907e11bee04187110df61dfc1f8509389f6165a848c31b07b9423e389908d8fe61eea845c3e50a060fc2844c3e50a0600bc1f85087804e082402e50858f061cfe3e4873ea10710442098292a103011483fc275012d020e03c8082a0fb00bc83dc20320f3010402e50778c5e198a04bc07b012d41d600e801920e708b40385071903e20023c3c8170f0d41be2e78596a0db20a43ae506b873a0a4a834c273057d419e1108070a0cb011404b5063844e01c2830c70d20bf205c38c505d81de0c1a82dc8170e4d41663f587c90e291cf6404873c816b02bc05a802095c3193c0f68306946307d429c4a2b94622b842a58a2a946314f42a08a30a0af14f4553505583da158c29a505381aa1152828c22b04360c1a1dbc30b06860eda0e3c4ed0a5906ee0dd81c70041) (ReplayFast.packedGroup 6 0x1c8c3df529588b60fda949c13d21dd45962209164a52307c427a81aaa3eb10e48fa415f82be058c40c928f860e03d48c0506f8aee41ba3d7c3ef0f5e11c2117c21d045d4a360538021034a0c1c0b18283013d4a2e088847d027e129c3e187c50e521e2c07f800b07ed4a2691e8086a50f047c9385285809645fa941c45f0301419e01a804b20cd417625b905ca503029c085527fa4fa41c28f4d0710082113c8f4527d8e0e1c3c8ac527b8386008293cc0a101fd49de09f847d01fd465e0b19196a4eb042c0b18778a4e7078c14787dc8e4f11e409e80ff0e4e0602395c479027a1cac07f527187ce4912937c0f5235d49b609d8094a4d7050425e926324d30604933c7350e3d49960768306a4c7050404a5261808a04f4088925f812a4184040525d874a1de292dc20920f1496618f80f8a4af039c8e15255805a13ec929d23d01014946018808aa49f098c926c0390121492e12e808ea4930904041522d8c6a48b2923d23b20c947de01a91f6a483113c9204a9b889e148c54d52458882200a921c1450131190606086410185490629183f4a47f00b412084ff010648f686e83f0a4771c6c3878082a37f195c8df52398182030c32090c2a46f03c48bf52358f161ee22abc6fd0aad48ce22783f6a4631d843e1522f83f6017202cd1e10e320162916c3210cc5487e00f81d481970904101921f2339031606580170189462e1208203225e462c895522b847a020a914c0250412482c8e0912aa44f1f543e08508a44b053c8ea522384ae1692910c24120fa487e8c5912ea43b051404a51e5827647920c5d06120c90556025818b02b2055490dc81900d9439612b90e4a43319ec2d047d988be0fea3e8c6f50de619e633a86b4874f0e9c33c86b48f2714243e8879285db1f641765217841601748e083eea42b11e408150e5806a088415f91b3058a0a0407b90e4a0bb11d424740f781ee41728f6c47523d9484e89f8080a42348341f7520f89fe4822906c7870ef5482e27f83f0a4130fc4291877b0f0e0fe2903c50f0b49481625392038f8e1e32900c7890e1e02028ffc7870e0947f601491fb8efe47328fcc03904aa02228fbc22700d947d63bf83eea3e7417c04a472b8e561c7c04a51f18cfa178c2ce51ef803601ba8f6c4b1091d47ae8e083f0a3d31c148f3c78707ed4796139809ea3c746bc03651e1807e41fa8efc26f058947761eb8198a3b70f5c0cf51d98f9e1f528ebc54b00b9475609290b4a3a7183c22b51d1845a0b0a8e7c02d239b11041f74831834a00823b5c76b106125462cc840b0921156609289508a2b1564278851481df03bc40c51cba0b611e407f80110e71472629183f8a38f16fc8e2c7f50f1d45fe01a917ea38700fc02d517f844201b28b3c76b065d0f461e183d0a2b30094040514981e245fa896c02d07dd445e2278816a1df00fc04a50e587a201b286fc249225d03ce07580f3060d415e01f809692a3029c06149498106000404b48358cf20e9c19d47e1828a1f84414c00b0129207e00f80c0903b15dc13a85c0903308641148306902f01141fb4811807e1c34404d05f012d201e0128950900b0f94896480380f2437a400c24723191ffe03c91588fe70f948b347ef80f2439237dc3e50df51f8603e90ee8fbb191c88b446d88da25220e3c647038d14be323852e8a5b191c29643ef87ca0fba1f9c3e507e50fb61f283ec87e30f941f8433385960cca32dc6430cb51a9632286a48d43191435046a38c8a1a8a081c07d0205040603e810087eb0f9c1fa43fb87ce0fea1fcc3e707f11e5629f905681ff01f407f409980f6026216dc2c905b50b7e16482de813701ec04d409580f602521fbc3e707ed0ede1c483b6810301e4040408580f20212043c079010d1de616991488ed71de43b5476f90221e52392c8110e491bfe3b786fe8e471dbc391476190321d82009c81900251cee40c873a8fa31ffc3e847cf903e2002051c81f01451f2640f881c8f83207c3e74769903e1da20d1c82903451d2641487488edb1f243b647b38fe620d23d8c7f30f651eae40487dc8f3720243d8478b90121e2a218c81708611ce640b87388def205c37b4799902e1fba3cbc8170f8117e640385f88f2b200c2fc4793900a17e22c0c7e10b0110c63d58430881b1e6420647638f2e10323b0c79508191d7e3cd840c8e731e4c20642ed8ec60bb2392c76105d91be63af82ec83471ce40d140a38e4a028a009c6f900251bfe37f80128def1bdc0095111824e022a832c07b20c943e632590f8a1b30e5c88844358c9e436206bc43501ad432e2ac90caa18f193c863509b8c96426a4a6c64b12994276327909c8477193c11d46ad8c9a1ab219fc2d3067d1ad632686b48d5f193435746658c961992330c64b0cc1197e325865e8d67193435945358c9e14d2518c64f146114e632785388a63193c29845378c9e14da0d5c2d5035541563289054a0a7194482944538ca2114a22ac65108a911663288458a177159c85d47c78fe61f1a8e0c77d0e0d46fe34f8aeaa37b195c49e51bb845208640a8814d060d014607891810452086488c8051033146e6227840d07ee1e5440c8788a17b09fc85e47f58f921fd2028d11907860adc1838051013d46de08780f1034146ae07891aa87a30f448d751b58076075237dc02d049e140c37d51af809a46ba8d9c3c3050a)) (q (ReplayFast.packedGroup 6 0xb940e8540d82660f3c1c2540b842e06940e85409814a03b40635407823203faa02d08f0109500e11082c48a1b1444286861885bf0c3c16f54018d0a15dc88e452f83c613b429752cf80521e843cf87a30efa1e1c86992cf07e14ffe2e68424a7fb134c07393bca7f715dc2bf8792a7f34e5c9d253f78a1e4fd613185a4811f099404753f3875e0ac2954d117008a4aa43c853f18082113c90283f6a7df11e408a80fea7db048425b93eb88ea467a9f4c02907dd4f9e2688420a3b313b427d857b23b2071a914c03f24514f9602083f8a7c7092404153e1821e020293fc025023e49fa9efc3ef0f7612329eec50f0b454f6e2489213a4261efa9ecc1190ffd4f5e3dc93d58efe0fb29e9c68f0b454f461e4821f05894df69be808482cb05940865191807646440ec52578052495a9e7c20d0eb31d6416f53cd8676042a9e5c7a508414f26387922aa78f06c476e53c582224cfa192c32507b94f0e06a8456a7830bfc17880f8a77f219442c845d10b54ef601f9303a606016a9ddc4d303014ee62ed8422a21700fc012910aa76f2194233885ca76b4c8c1fc53b38076031c9d8c01f03ad4ebe2608420a57300cc95c806c868b0d14464406180c21c426fec1fb00bd2a96125808694db18e43494a39947237d46fe84fb1bfd28e651c84ff0a06395251cce3b09fa38e21b0c6430632033c392435986ba0d841a88a6c868f0d641a3834d1471284e5528a170a86284a9d6c2570b4d293e01f91f300b929265268a490a92293a9d5cfc1147b09447c74a37897210821acc973146e0d6451e4fcd848a42fc7c04d8b9f9a362a9c6d38d1af14ea6014805aa74f00b4041510f807e443c04b4fcd84923f323f0d05b20be1f829d2c4fb07e14e8e86e8086a74300fc0228c66a4a700b492952a1808a4cb27e6d2a11f9a092c7a252a1848a09047a84d8ba542362c11f8d5ca73f356c2818dbaa73b00fc04d539b808a026a9ccc4b9084d4e5e8838422a72b082c1028cb0a543092412182471aa1209631192a08e031c044125393901e1fea90bc54713bd43863b3881a954b153c2a28aa4959300b48704ab3807e0172557c03b01812ab605280c093e700a490b494ba0be4192236ca77137a03f44f9446b929611ac236846308be2aca236caaf08d22b22235c46b08da11945565391a35e01ca9c7d38f27222a7c2a68aa6a723152c2a78aa0a71f285450b854914214e362278d7ca71717ac21153898aee1ce29c3c5e508494b9e9738424a70b09242e78598a70720a407f51fba3f61c429c0c11908f203fa9bfc70f26814df6847848ea6f7110424653798f424dc29bbc4750ec14dd60009342a6e701141fc5371898a10829b7c111049202129a4c70f20be4d24040536d81b2034c037536b805a4c2a9b4d08d09294d9e2278470a6cb00c494e53638d3e12a29b0c329046d447688e8086a6bf0f2c160535d8f76124a9adc44f25154d66220935787de1eec24753558d3e274a9a9c0a702a205349a791af24354d46012803f20ae0254895805b072a033c14b81e1100d4d3e07a934d85c203029a5c7150e42020c9a4c00101294d1e2c58738a68b01041fb5343898a1104210910707dd4d0608c933f805a020299ec06f00e2034c40c533ba2be1092356c6b30d5a0bc42fe8662a673008488f81ef060d1d163a283b8a66f0e5c35153358de61bc4317894ca0b300ac27e9058a3270f948c953338ce243da998c66b0d454cbe3d18422a65b108c9748096a4e719d419c514588ea4512845c7110e1e1dfc845927307e14cae015824f01054ca62e98422a5c30f9c970532780824c968e485d326474b742115321823e4c7e96d92e2a63b132c98dc5d7083d4c6633d85a6a53f1ce43f185988d4f00e4353527380821c1c3c4805b00ba0fe418a92728eb31d1c3ac4743a53e42d2284c20d0e86142298bc27320c91d0e3e08742a62b4ba42105313825642d2988d30d261f4404971530d804a4c2e08f8080a613434c83852f7804a4bda983c4d3260b41c4981c0a3084147ce8f98704a6031034846848ca5ff04940a990b4a5fb192c2b752fb84464be612b82c4a53747b423a929a82b7056c0ce52f781064bce38792f325eb1e8421052f380821c34388878721a6016c23183f6a5e30f5c16252efa3e61e7a976c4cd027a4bae9728420a5d31c8c3d452e78e721e7a972c79f20be43ba971c4cd08414b5e2ef92d6a5c347242bb92aea5bf1e7c20f52d7804e496c21180a38e161ea2009c01301461be2967d2cf07f1469696b91a4a5bb1e2c3d152dba202020296cd15f09294b5e02080810e1a1c443c390d307f215148ce52d5804a41662cb905901054b4e211910101054b4623c8760a59f150483c52cd82ea0aba3a7d05f0e9d421684283f0a597417c95852c980524732875d0eb07e14a9e31f92a68e7f0fc43c187850e7e1c2c0db92c7801a0172951c44125454b1633d85a8a55b1ce495652c3804e47a2960c44f094d4afe84281b6a57b00a422091650f760fba95dc1fb057d4ae600d80c6a56f1d9440a52b5805e140c1f952b388f24592958c04501294abe3c58762a55b1ed48b2514d80520fbc02d843922994aae3be83f0a5531c8c93152a7839a430a952c27501314976085925d020d4a8e1f787bb20b94a86187865aa53f0e94085529d84ba023294dd08d08194a6682e9263252f) (ReplayFast.packedGroup 6 0x53fe0258035223d49ee1cf82c0839f073c93d521f802e487a495c92b125a150c49754fd84963cbaa7dd47b027153e6016811929ea53de8478086a9eb11e408c8490a9e70b94099838587960e12750c12302323a82a78c1231e1153be2198448a1bb021c86e83eea9db0a0c0ac809ea9d70b146fe81a0a9d30f2c1eb8f94a9cf03c48c054e5805a4b4aa71c4cb1945328665085d719453c8e25984cb1e455386025803329bf0ffc038505d823e4172a6ec5d3083d4b3e02092cea4eb029c93a90b4a9b730249d754d988fa1ce28c8c2e52322074c6fec0df1bf9535e02091c8a38311e423a8eba820311f409f8100a0e7012c0199072a1cf0b5c169810a9cbb046472e4ba38076074c0ec81fb003e2abc06480df0872017c8e093e896bf110456442c7858e2d7c8739225005a47ec5d154d3814e04b4a6954d5814e534e01d82e5019153460259142a1cf439c5c34ba3a6d62e8a213c4c1084d533ea2783eea99b45749b554cba2620202a64c63f2185531e46785b111ad4bf63d18a36a4cb193c97e42c989fe2bc20dcc2cd059206e2842d26523c506e684281b88f331e643cf54c581da4602a61c5d129831a7c4a054bf805a4852a5ec11f24a5501e1f89107146d4afe01792bea8030944a00472b822a1caa393c1150e4d472e03e91caa2f343548bc43598232501a1a3c359068d469601291a4a0b3093c82c520f805e483a40ec5cf1039449e03c9126a9770ff4839416d861e05b2a32c6c928c93f361a08fcca17f092485f534f80664d3a8d0c2512341482e017920aa40f009c905443184ae481a0d1c2cd03450fa61f48430a0eb0ff483a546f873e51ba0e3c53d038d50260199408a81700d4a05544d87265132297c5410a5d0b7e31182dea6670e4c99947dd8a821f728d4d1a907e151861ba9460a1f31b9487c40d78ca2035a90dc2e503a548566048422a0c70f2c1624c15806a418a604d10707e12f9629c922d0add2eb6069816e8b5308f427b85a896130e741484af187e2441c99442c7a39e1dec82d9215170e473c3c2913f26d61dec82f8be517fa0b1c13a8099027647545d142c7814e2c2401991cf0f0a44fc99f8123021e4dac1f2802d00f60b3c166877b0dee011401e82c7175a30245788c1501e20f2c19a921b297305340cc54b7844e01d2a5ac475094d485608c9214961300b41f2807b059e0b3458480450dee1dec8e74b09805a2c241f2807b059e0b3401f86f70ef647325f2c41117c9439e08c934121ce48525f2c02d26862f92a59c03301e2156290ac2cf05964852a2cc03528b1514e1fe8077045a514c216540f8076503a9fcc5df27f152c60798aae8dff0f9403d82cf059a00fc01484230dfe1ea29d4c041275152be2e9944f24150cd6094833502a20412077d4af00de03bc03854af809e013407b881900e952b6132808ca95704dc92852c1897a4b028a1c0332285026e09d82730135436e02290db210152a60879270865b0cb433154a7a22a4404a1c48058a462012a52c0452529528e0169342a9434e2496f549fa8c612a2a4ec27320ad526e22091eca93302c401051fda3fa1c42a4bc03f24c5525623a8490a927047c3ff549180524d0a962d2c50921523e13185a8a91b211c232891aa917173421152bb84e64aeaa44c5231205521e1f39476a90b434c3d19370a907010491954818f0e48ca9e5c48f211a4f2a9bcc70f26f151fe1048027283d4b9697292e2a57f4afc1f8547d8efa4732a3dc0a702190fee227804507ce15dc03d847509621e7420687610e461f1c3c484a507f616ec04b52e180f6011497054798866114aa3bc4750e7151d62bb85c90b2d51ce2ef8422a8e30904043546f831a0c92a31c3930ce20cbc3b586a282db518c0b68824a7d712cc9c487b527d551b60538104a2f31acc35883a107010b7631682dc9a7b45e469e41c783ca16cc0e3546b8c3e1534a34c3170cb551261c99448a56f033c95b546785ca0762a32c61d0a9e196aa31c62305b5518618d945f8c76430aa2ec6e7064e41daa2dc24f1e5d516611081d48cbf18bc32f5457a1e24cc2a2ac5b50d8e19c499b5453832e0b12a28c3ab0d651a9633586a482af055c0ae921aa8270454a09544fa20e1092a03c479280e439c042544d8ce21a9293ec025007e49f402e544b89ee494aa24c671093e1a92a23c635288d1d1618887450419511e1908664a88b0c8431a90c2a8871a3c2d35441a1e21d02a1fc25b0b4d43fe3bf8762a1c7036c87146e1864e1b8487f50dba1b64722a1ec7230f951b661d886810db150ee23a92c0a873047c042543780625042157c2ad06220abaa1ac23f22e950ce1228123010949260159248a863020c38787a1277150be09590a8a7e708fc9f9474f8e9e0ab2a15c039285550b601c825f0119466e1d78121233550ae12f8090a83b0104a0e54298a7e2242390c721012d509e02291c8a84b037c0c45423a2be1242812c69f204947ce8f9805aa84303c403a516b8276037c0cd4015802a45aa390c7210fea170292dc02724b5471e8e393e48a6313c429853e182761c3c9f08198a83f00fca0ec42301460172a0dc423014644aaa0cc423014646728ffc031011941e6020907923fe472288cc04b0452086488c809ea82f04cc0d05415826a09640445413827a0614398905f013102ae055814d020d504609a8088a81f))) (q (q (ReplayFast.packedGroup 6 0x5c0a78127020d1eb60bf87ad07ca1064ab78e91291a33542e68c8d0072105c653952719a132362e691111e8a3232a46c0372ade1064a468e9187ca105c01891112ae23a443ee85cd1f053a467488fef2ae713147f985cd25bd55c601891110bca105c1f287dd098a3a0c7df8ff325bd55be20c8cc52ade3e02a67c4c5088200bca67556f882e3ef47e384410bb64e643d0877d07de00bc1478f34aa4f549c9cc556da5ba48caa46d1110bca0f9464584c5088201f423c841f0f4252343b0556b8fca107aab4c04b07fe450aa08c25f28214a7e123807d08f24a7a8d6c6510c9a12b2117c22f01ee01d23ccc79923591eb63d68d62aacf43fc84447ad8f5a35c46b485e52a92108a7b8c685023612423d6c7ad18bd1f7622084c507ca4e643d0877d291a0fbc00193768f5b105c3ee87ad1ee155963be83ec9ee317946b68d4d273212e42208f71291a1e82ab1c7a3273155863f2859ca19f0e741ed47dd8f5a40dc6ae47ad82fe0a3e01a804b01e21eb20bfc17f051e1f748678f7aaabf0fc4aaed0a10b35433e8678eeaaab7029401055598f0e520a867c417197e3ed49638f2f1f6250b47c583af01ce12dc9f68121219d555e3949276aaab037c06255538b9e3edaa8ac13705ca5454aa8c01f155d553e2bb8760a58f00a484485030486080c3c292bf0e164b1aaa6c115257b11e495e554b85ca04dc01c80c50192037c00f805f03f6545294fc685253d52061d086b2a767016c02e80df03f64eca3eecd6b051f05fca4040e58fba078c072828eaa8b09cc2e35481aa8a520477193051ef15516a408cb6a6d34da43c0530589a600a49825525888252ae26294cea9035514a9294810bca52ac77495498f421df49f487a321a61e7c3c3934508be4ea2aa3c0a702d55516a928ef0aa874ea42319344aa5f00a48384a1188122842a95c00928ed453609580a700824532a92d48125c61e84a90c77d259154460ff91e6a903520464c4ff380fa3fcaa55c4c5085152862bb8598a90333142f29115198a1e849a1800329012546123868502422542a40c4cd07ca5204220948d88161df489d858987da16242465481a6ee513e20b8cc0a61313dc1f652818192007c0ec522782564a028f3c4ed244e14b2892c5e52a4906ee98487a282ff05fc7bd817f0376479c20c93eb1dd650b47c58031011a08f420b84191f6e15dc2e791251f614fae7db8f2f0aee173c7b8523180fa48c29ddc0f52a5548c623e9231094d479e0bf8d6aa2d30004a405153800a416c9f741bb9f6a05fea9781bb02fd3fce23c93889e8b01f42628479294106ee0dd8a718062454a0ddc1bb08320f94928810f082e50b40958eed1de6397c772847500fa4faa3d6c06f23ee0ffa3acc50309f63b6a156d44f211106ee7f987ad0376173420b82ac8563113c22087ae855b037c26284191fde0ab47f141bb8f5a3fcc0dd8417056244543d0877d2112479c188c12b24a10ac620c822707ca0c4488a87a10f3e43f43ac83a926260ac47be94d91cf11d667a2828b056245a2188c419044e06b429d80df0062012c02b9251013e043c09d808d047a0ac405b80b5098a138488a81a5034e1e843d4853921fa1cdc2cb81830a0228845388ad10622078c3ac8210a2a752ac046447188820fb20ddc3ff03760f8c2388a9e8377454c018804b24a2023405781ba8f5b3fcc018804b00da01bc0fd83ff23ee1eb42e68417083202347f78f471fc608f48448503257e1dec00694808f5b012c8fb84170f59479e7a08f3d1cd61304213844f0f3e1e5c25351e5a91a24f23d6c03108324944046823d2a221eb27f9c4170bca413a7b8c02f0a06090c8d44f45816e49427a1c2d105aa075a3d6c3e50f5a422401785030efe46a43d18577084e3fba3d6cf411e8e39ac21385772a2511c628184fb1e850ac62bb8f82818f0b5c16880c682ff3bc4a978ff3082e05fc7f08fed09820ac411390371e890ac6018804b00da037c156c44f088211c43d787ad0002479a0bfd52f082e3fcca908227083205fc2ed90371ee105fe0fd8031009644543d387a90ea61cdc0bf80df24a20234087823d27764794156417f83f600c4423808d047a0ac40bf84e112455486a978419009600c403680df082e54842ed904d207613049d7844f0f461e6caa0c44108e1548620b904ea95752ac134504f89c2548281bc02f26853fce7f990371fc217aca9e4ff38832413c7f88ff30ba6148c1ff91532a7f08ec551504fa09e54f61ff8904aa7704dc044553985a20b5430186150a26075aa9bc03301da02940615107a20e482aa9ac225042e0c1aa97d52f1ae145a60d280352816075c11e9168aa5f54bc6b15533825a042aa97cd690bca105ca975531889e129aa97c4230f3e1e1c6b69375a6ea48caa96c0d3060d54ae1718aaea2eb091c8ba55298f0e472206ec0ed014a0372a93d107211154969cb9088aa4715dc8d4504f8bb617ac8275521898a248a8b8c035044a45c2a8fc11322a154761239172aa3711e4a8d529f8aee173c94f551b822a123aa8cc3b509860612a8bc07d08f244549c4879eaa2b097ca075513a9b21e7aa88c12f04d1543e3f5859a894f04fc23e84a6a24b4fb43429124aa1b029c09580c2aa17029c0968aaea9b301f4a6c55098a06090c2cb5507873e0f62a82c121096e4fb43db9150aa07133ca80c3b30309) (ReplayFast.packedGroup 6 0x43c09d80870e1a1c4482f877f21124ac47b0557989ba0f5c016940304a646dcaca8f8ea36f13ec8db53a3a3ba0f5c9d1823d049e500c6f753a381de477426e8bcf07ae160c01693a3147246de1f88785227e46dc04353a3a3ba0f5ca0182532b2a381a8fdd1fb010d4d4e07882211c5f0ffc03a4beb84a6486a539c0f7034103be5e780ef14e6093c797824f16f700b49fc8f3294e711fcabc4355806603c45f58be726a63a02077d1dd179e0f5c016822128060b0c11e825301de0d547c58fb309f60d7e9d183f086ab09cc110802d01061c349fc845320be2fdc5f98fc3012e46cc140803d01ee45fa077ce0d07ae4774110940304a608f45e7802d01de44241f887830f0a1dfc3f5913f0f46021c70885df0b3a107c7038e15095e0d541af91b32b4229ca077c3d723ba500c1298bcf005a13ec71780ef1cae1734a0040ef96fe2dec110803523660ffc0774807807e1c34388905f21a6025404b880700b547765e795b1179e4774adc95bb09f600b41f887850e161dec82f83d70fe608f465f802d007e01740fd82bd04e6025aac0d581057956eead88fb2ab732f3c8ee8e0d2b631014ad3559f84a653ca8eecbcf23ba00b49fc83d708fe47ac66154118df637ba8eecbcf1ed700b49fc8e108ab300ec2ac4bcfab3e5044ad895b91ed62f3c2819089005a0f5c11682c5047a1e1489f8087021e1dec82f95b723a209cc1f295bb273604ec07891dcab7740b42bb859a9ed72f3cadb83d7045a0b1411e91d104e600b48d9828121121dec3c2905f227e021c7d28beb17ce043c9cd80f7027647725e7d5b707ae08b48e88583179e3dacacec577005a01e41f2844107de1dec39c947708f23d9c97f8e70979f2f3c5e883d704e601fc8ef91b305023d7c07b91cf0ef604cc82f959d23b956e6a0895b72b623832adbc3fd2b4d56c61eb9411045a0b1411e91d104e6567c01695b101061c3482f90652b6b1bec79655b1ab6a56c428183d7282208b4162823d005a442470a55b5ab620f5ca08822d058a08f48e8802d23660a04844877b0f0a1e5c89f808716c62d84705810f01ee47740d0813b095e136ca1d8e0eab671a7437855b1ab3e37ba2cdc0790f061dec3c287eb0e7244fc2cd8483010d56be2bb85cd0b3156b62bb85cd0b2d56ae1278ca4a823567ca0895a98df63292ad3c4dd0859569638e878b222d568e8328cbcab431de441a86f0ab3f088c1eb8b5f047a0b12acec13b2735566e09d819c88ff00b403c83e501064414969919315921c342c2847f0e7156560169594a747048c9d155958882048c86e558384a60b12a00c123280153aeac186370ae95046a7583d72822566c37d959516bd566ea0895972b33093c6f75411a9d60f5c11194112b362d7c11e825123d60af45f38beb2b323e2aacdd41104460f5cacb823d04a20af45b18b611c0e5666140828501e6503c09982e52aa1565e01691fd0105504611194eb07ae565c5af823d04a247ac7c582bd04e6415c016871b0e3a1df4869941107dd565ea758e0d1c2a00b403c83e5291615dc3d0879f0e721c3c3be915909020fbaacacf2f23d700fc11e802d2b2609cc15e81fb283e01742c791eaab2700fc016932d20ae163c8754799a91617343cc558d850a1aac2e355838aea15cc278851aab0304ec139939caab304ec0cd4807819e0e5413b8806aa8711a4210508b805a422aa85d5590ef553ae26e83d7005a1bec8fe8083010208f408782c529d60674111870502763cb49658deea81307cc99c5397805a1e1489f80870ef601e41f285772712120caaf5177823e44ce33e91769e4f10e408790dc8b7b191432385bc88670b94a85417fab1a05fc7c0428f8bc244ca0bfc43302fe0a3cac69583005a3c9c21084230b1e0fc43bd87850f0e1c2caa18f789e4f55247bc428fab1a05fc1478f2702fe5634219828f0df6560420b8f40a2131734a91428fab1a44241478cb6a50717349cb510982fe560c219958d005a4a0c269842122121e8421c870f0102044485f94d31cf14a0eac68ee288a717349694433ab1a3dea06ec0dd08a618042199537281204cc86140618406018492451a7a68a01048d3445b88b64a0aac6d58d02fe56461248b5eab1b56347da5495896e5252ac7c02d2a495636a51817eab17179412492d2ab130f3c378558784822d7aac2c249005a1794969558396be05faac0c4b9220955fe2699104a12715dc2e49092aafb13ecabe53a5805a4e92abec02d2af717244025547814a551aabccf69232555de1059078a12f069c0104f698a0613ec7b4449983ea14da23dd09727c510be2ef85cd005a01e41f2919301062b24882850109f2161438687390f0e10bc23d84990f9e0fdc1fa87d5009214b2ab8c02d27f14fee2be93faa8230fc421c84f723214fae18d83069e4f093c79352bf89fe4afa9e4c4f72325444601694bf084613dc3d093c903a93fa61208f349e8b00e4a0847ad85c203120bfcf450f5a05fc7f48e81191b32348884f459fd200dc03e87ad2ae255dc20c847927d63d12abac4412ae955de0bf95711fd21eb4a088f8b051e32fc220847902361a14abad35d259155c63d68fb4aacf4b2423c9566aadf02a42244fe98f5a35aa7a2c3e51e7e3d147f45567a7121deaa93c131018152362bb85be8f5b52443d64f458aee559a748c4011209335621c93e8991b)) (q (ReplayFast.packedGroup 6 0x104c217452b88260282217c0a10a561d1420b876d1f7e3eb45fe8c01085e53923a2c0a108261d1288ec7d1266a25342fe86b48e8b44742958f4f0e8946ce2bb84fb0b9246a23a2ccbf0e8a3eca0efc5cd03bd46ae8c9802d08a63da288ec0a108264474111852b179e3d3caca8f8aa23b0284209852b235614ac88e51ab8a064e5c844511dab3a3d3e2e694e48a5714ac11e859d01421b546638fcb07ae33647a78f6f88263eda7a7cfc3212a1dfc3d19472962f0f5c160452b8a56167411e825129d20b02295c59d01420a541398b17082600b4201852b09f617241f887830fea1d1465e87998a4652323a2c02d09f60fc43bf87a30ef61e1ca4594d71f4914ae2bb8251049e05c47c78cc31f8a3ecc7d483cf0b9a1e64a0c91c711d214ac1c68744962f0284209859d04a253a411e8b1719b3088c1624b17849e3cb47978ca5008217342e581fb2835167605084130142106458b8fb70b3a2c5c66c802d23ba398627d8fb299b3028420c8b1704a23e2c1e5823d0b3a0b140fd8fb31f6e55f47d24ca99e5a55f47994bf583f60aea58cd2cf08452c5e2ce85e12a791db620c8fb68dab093c79b459d8142104c2ce45ddaa164b222e5c23d2bb60b122cec0a1081a100405086b7082e137c26388fe89f3147c730440d845a539a1b4d549051d0cfeaa4948a85c7140c27d8f6e85b319f4a0f41df8b92172c82341a3881a03be8468492814b2c6458b830681433d3c65480ef014a16743f98fc50cfa464c27b802d0bba0cfc050810f010e1c443bf83ef08720b640d180f1044248dc95c804f009a077a16cc02d021e021c388877f07de10e4869833f0b061a5c092803f27660b64864802d010e1c543b68f8f1d0a0da4a7c86d5128502862ee833f007606b405081a301e2088491b801b009e013455781df85a20b8c5fb91b3060d068e0168cd923f5028627c8295005a01e41f2803f225e4434564870d0e22037c21c90d30186017405083150dee077c10681a30e812fc61108015246d177619f8fc50cfa00b42ee810f010e1c543f5941f1f851776016803b1f86507c2ee87e7044247d48d545dd805a15dca0f85cb0fda447489f912f19b10cfe2c183cb04a604cc172838506f619dc19f802d279206b414a8beb17ea2fc47e18221100e330a2cec0a501de00b49e895bf09f60fc43c187eb1c2e17742ce867f1c0d56fe6548e10a7a302947a78ca901de00b4129813305ca0e1433d8e1109f60fc43c187eb0b3a177470b40a5995203bc2c18251014a3e5451e85dd0d2e56fa052c0a5047a3d3c0778583079604cc172838506f619dc9e895dd067f0b041428693067e18e4a6a55dd89f608f41728133070a19ec01683f10f061facaee87850e161dec82f83cb2b02331c3e6c03b01e208843e6917ea7a304cc1e580a5047a3d3c65480ef005a4f441f8877b0f0a417c38594032b02330aaefc5770b9616529e8c3cb047a04cc172837b070a19dc01d858309ee076400f8a6d019102961288e07005a32a47a78e1109f60fc43c187eb047a00ec0778583079604cc172838506f619ec33b82d32bba38545b18bcf27a20b0410a82850d260c1c07980a50c8157762bb85c90b29576e1e591a0abb3043c92a5581807e470c89580df03f656040cc51f3807e47ca7a7c0ef19523d3a66cc12319b13d3e7a795d7aba6464aaeac4750919574e28195d29e9f160c1f1824f04a257547a78f9509f6177449655d5abaa0f2c127823d0b060f8c48088f12bae0b14333892f0da63ce2aebc58307c624b2aeac24f2ba713ec79955d189ee302414755cf8bc2108c3cf87a320be434c9a855bb85ca56eaae2c01f00320322a91c7070e364d42834c7a11e9b1df41f884f717d533262f08cc8995303bca918b5f047a093c83494532b8a32a41e582c503f6329401f912b1e9754843834ca984a2093c2c18f9519521a5c33e92c9098e1dec493878709b23d2c88b8f4cab8b08f4a29825104462f3c15f827319724b243bd905f20ca3e22834cb5f049e548cae2906904a208f411690632b9b00b49a18f8aab970b44169837aab93108c9748098ab8b088c5af825101de57145e78f94ab8b2d7c128823d2b8a548aae3c70f0efa02041f7810f087246aaae2c223179e0afc7c58f8904e6178495055c38b9656faae0c67f127d56fe33e893eab7b0ff4a1055bbaaa2503aad3c5cb2801568604180450e1a441456487872529548ea9195992a465684016867d2b4e140c844955f0f02453e205908d229d569e33e802d239a1104263878129f242346e2848d25fe11d46fd55a181de385a03bc3fd01e201daa50c3d12805507e2e594a09c5b38aca418e2ca0d33cbc1278ca504a200b483481fb283e1784a7491eaa9630e8ca58558397d632e2834c23d20d2564aa91d52316bd55e65f58e06aa47088c1288bcf1c0d4e8e016808325a61c4488286fb159217848698cb508d2470a8eec5cb2a4546de15f83cb04dd380e8ad8e030a06464a403c807225d456e2f08f6189a2456a5e7c3cb2b0503be8ee8bcf07ae00b407784dd2b4e4e8c8db823d049e500c16282c100d609cc0d091db021e04ec7b084fb07e21dec82f939b1e593d860168f61010146de1eb84dd005a46dcabc95a709ba0f5c01695a100d60b0c13980831ec31c34388905f0efe42248328f60ab73192c32686f2ab430f5c01681a123b6) (ReplayFast.packedGroup 6 0x1e1489f82869c9712f4158442f82760412147ce4b04fa0884147842e9c97392c14795d69e2704b485a4e4b84fa392c147858307fa08b463ac42d00ea31d45d04ef58c9e192c2b94ba1a3262e844824e4b85c61bec797828f2afd1fce1e682c4851f1fcc209828e9c070b4416a81d099b30f3466c4cc98e1e4daa3f9c23d04fa160c3f9853b1c0608846644e038fe600b427d83f10f0a44fc9b582e2999357645ce4c75a1f253aa3f9c28f049e08f413e80a10b0600b43f98c750442503c5f584f320ea42cc7d48e1129a649847424c7584fa093c1478f33047a160c1fe822d058a0f241e68c75120a16444844c75a0ee53aa3f9cecf0442503c83a8eee851f31d4147827d044200b45f584f70fe5321e1428306851f00b413e8c7504422fac27b83f10efe1e8c11e940f003a007c172803501423bac5d38c8708460a3c08785cd1dea03049a78ef308a603b41429338990f00b404092530e1e163c3d0842298eb093c0508ecf1e5e11a6971910126d509f6234802d04fa300627d87f387e21e1489f936a881b41942d99372850f047c043427d96be0a1c13e84691986088c08f840d24a511a613e8468850f56a413ec27d050e104c84a87850e1614ec2c192550fe6043c11e82511802321c92b8c751c0d321e84a87850e161fcc1288c010142376c77290950f0a1c2c01f912b03f61fcc11e9255021e14ec2c18b9c98eb2e740fd916298031bec0508ecf24ae50425d0c58d12110a1e1438b5e94e70b449f5428784fa160c01683e5050e2e8460093ab023e020492988030e2213dc21c90d314e5300613e8ba10826088c143811f24a613dc01680810e22434c12892572af12ece0168beb05ca503c27b801f07e22abc3c280df17631c2c8e14ba184fa0a1c37d802d1742105c79891e91e592e8614386fb005a37bc5bdc03f023e45f404042878826028477782e304a20284111823d005a376c7728beb05ca503c27b801f07e2494c3c2810f0e162abc06f91c284fb0a1c65f8b7b212a1e14385828704fa160c92a87f3021e08f41288f8b0b960444a2d8b9d03f6017c06f84331d012dee143827d1f650a1e13e8287005a4fe4661428784fa0a1c0168083052a3d3c3f9908b1f5129ce129919091671fcc0508eee82f7020c38787a10e1a417c88690ef02f61082143c27d0b0600b411e8251050e22cc5398f6b16f613ec2ef909524aa536c3c2877f021e1c2c3d1842902fa017c0fd8b9d082e3e325cec03b05ca2faca07801f034e42cc0644b7b91664c147d44a73805a4ff2459c0a12ae23bba143c27d050d201e20b8f30850f1bec5bd427d84fa32fc143880704fa00b4041871121a641c47d2480784fa201c111945a900f09f4a2d82511f1608f40168fa5008200eca0782e517d6007c27b83f124a61e14087870b227a030219fc6fb1dad0a1e2e5827d84fa0cfc40382872afd10be9e48bea850f29cc14395ab044622cc664842e94e7093c6528223049e329466385cd085d22ce11e825114e60af2403c33f08d3028464c433f867e565a1b4c2871de50cfe13e802d047a0944234822306d20cfc9828f89057a0f347d7906919510cfe1288287067e4c147d6433f805a522c19f87a11e9a3e221b4c22304a208f405088071dca3ba415e83cd06d23bd2403c0a1050e3ba419f8ef28dab536c7df446985c64c14ada4453879a0af2171c6fb01423b3a13ec27d197e09f4171853b005a3834229910d01ce44bc37d80a1052a00b45d88bb31e26201c8454453847a1b54a2d427d85c609f423f86fb047a1b54652427d805a09f4229910d159211a48824453847a0b8c36a825104fa1bec22991eb079a3ca2229c6fb0a760284016845302e60a3c79c41738f421e7c3d1870f20be434c8ac90ef02e6470a229cb9d1742573c770427d8df60b8c050853b052a00b4600845301061c3c84587a11bee378c7248223275e32a47218e4b0d52100444488b31216078413e4c01847a566436ac223057d0b8e1718cbf04e6383436a912f0e1a417c8328fa48dab3834139802d04a23e2ca2d85cb1f4a4984740910f01be10ca2e5c0a11dd50b8e139802d05c6172c36a8c0101061c3482f95a28dab332499680451979172e05086fb18ea31dc11185cb0bc2321c36a957e8b971bec63b802d25a610be20694be85c709cc29d8295005a10bc17185cb08a6020c8458e0a8b9709cc217823d04a2172cacc42e384e610bc29d80a1052a00b4171845301061c3c84587a11bc6392c654c5e1226d300637d8ca5047a094466c8a73879a32e236ac23d04a233641e68c7c8b9733641e68e06885f00b4ac9881101050b8e1718273085d103627b840c885f088cac98e1704a200b4ae8957885c710bcad5827305c510be9d18e02881b0944ac142e3ab265662050c0a1085e012c206841305c61676110803529bd0b8e2e580a1085e0b8c209840d083246ac5ff8c032232539a171c40d014210bc17190670a57104c1ff42e38142103420c85cb0a5646ac2ce8c0305c516762e5840d014210648d58fb685c702842e5859d085e10642068c0107ae09fc02594ed005a10748d582e307e21e143bf913f0f463f0c04385df021e107c5ff84af14e5172e20680a10832093c2e586d503f632a2600c02d1f9630048d98fc49803093c79c440d81421034217476d87ae47423a2d1b723a110be05084190142)))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c11e802d17ea088c527821b04462eea5facb6b174608f40168bb520c6293e5d98ecf193200fc85a813b149e02540d890ea9767046472f4b6b974609f45b5810f0266327c93e925303f613dc0d88beb1db92dae5d1827d16d62ecc0fd8bf496d708f413e8b6b189a029c77883cb066a572c5fd821b20a203cca5c4c4d84fa04647434c018232399a5dfcf4b15652ece11e827d20c6327c5d9927d278e494a5d1cba30266376a5d1cba304fa384c11e82230436376c5ddc3cb08220b0414982ff07520e8c02a819906f602ec05885a50a1606ac0104ba3847a2e8a055d49301552d8e9588faa81572d8c0558bbb1f1e2efc7d94bd788f204641f2934110061c3421c905b24f2030a5eac0f11c5d2efe777813301e20f2c0cc81a1027612bc210879f20be4ac47d44bbb847a08b45dd8ee5006600b407882bf00da09cc01e80972b8e1c6a5ddc22d047a528c8318eea96d709f411e90631de12d8e5b58b631c0d2ed62878bea96d702ac7088033047a08b45da8ddf16d62da45dbc0f100da0f441624bb5847a08b45d1d0631bb502ae0558ba31f1600b4703931f197200b40b9817708412e8e13e8b6308d23ed465f823d005a0f9408f92530102200c93e84f70e2210e40fd85a321a60b148e1837906ea55520bec7850e1645ea0bbc17702fa47ca5b1c27d023e31d492940ab8156573242ac70d0e22417c869885491671dec3c2905f0e162152055c23d005a02ac0d682e511662d8c6f48c9d176e2ed4a91870f0efa02041f8810f09ee2e8a5b1c2e5047a09f4016813329e60f2c1bd95cb16c62eec33b8c8116fe2e8c28682c5058202a410a94b09777528c67a8bb3174207ec383927d0efa04641f78ebd087253525d0c02d176607ec5594b63835a08f40168d01189a313c72a8ba309ee4aaca9148b385ca06b411e827d005a088c0e984f70a1e0fc43bd878520be1c2c4598b63177e327c5dd935096c7088c5e748b3844609f45e78dea815708f401680ab1c2222cc1f892530ef61e1482f870b16c6215464e4b638f0a1c2c3bd905f021e08f401683cb2946560467a48b391663bba51ed1c30842025406f84af2ab122ce7d983bb09ee0f2c11e802d1166020438787a10842168c3478cb5036249f42658d02916704cc661802d1e6606c44598a4f0a0b04ec85a43bb84fa3f02055c0ab0776141451e802d07e21dfc3d187850e161dec82f823d1dd600b421084af10aa538c1e6868f0dea0b142b385a2947b08f41e582c104e600b409983f10f0a1c2c3bd905f2b021dfc3d18cbf08420264257959a8a0b00b41f887850e161dec82f823d04fa141464f8855807e2acc95d80968a0b00b41f887850e161dec82f823d04fa04cc1e595810a0a33da1ddc02d07e21dfc3d192531bb60eec70647758c121122282c3cb02661dfc3d187850e161dec82f827d005a10842578cc5238645ac5d043bb823228dc6e392ff1c1d02ae11e84f7015628f45b185a30d1e2f540d8850524fa00b4040870f0f420eec65193e719350eee14a81330796215c431884f10aa15ac43283130da6196c3ba83ba97ab00b4040870f0f422f5476b93e71dc12f561e58cb496c709f401680810e1e30045ea4a3d815613dc11e85a504fa3bc413e802d147902ae13e8c751bb608f408783cb2b960b145b181191b8e029c055833520a12f565eb8bd52a4632c2664c27d1c2532d601680810e1e1e846648cb527ce32b2664c02d01021c3482f927d03f6527415e4c75805a020438787a109ee08f470985a30d1e38349f38e16980306c45fad27d198922ce459802d007e017438390d30efa1e8c1f78119090e10847404ba1807e4e7402e827317e928f679a81b11f6a331408c803f1d0e017497f90d325fa3ef2459c119191511fe09d92ca851f11f40a2936284fb2d7c14780a104a23b9413e802d180109f6147827d14790cfe19f827d051e00b423f88b31f16047404387110efe39841f848b388fe0cfcabf46fb806601c4937807488ff0cfc13e88b2867f0a3c128833f1f150da670182bf058a0e74852832485c7147caa2427d84fa104423f427d86d209f41718035045a11fc1fe842d29763bd403a804f231e43e45d0459ba45a198c31881d688ff00b41b4859b051e11fc2e5cf8b023a47ea2cdc47f04fa0b8c01a80a10b36012ca5d8eea8b37166c208847f0b95166e1b495950df611fc1b4827d045a0a3c050802d07ca377c7848f8b008a15dc1fe8c7509ee166c1f84c758ae2147c1fc87890efa473a37dc0a11dd111fe23f836984fa0b8c01a822d051e08f41288e03067e3e2c1fe907529760afc1628ef522e20e748d7433f84a20a3c37d87a129160cfc20c8f92867f0cfc37d87a10e360944147836924a6381c7c4842102ee4ac237dccc9067d0da62c78422867f094414780a11dc90b8e13e82e300963ce4116828f005a00cca5d833f2afe3d7a19fc0a1067e0a3c0508583005a01fc7a7850322120da413782be85c71bec13e828f1e723d341718f6b1e9a3ce463a827c9ed700b41fe8f5f9f16047404387110efe42249388f5e98eb08b4016808323261c3427b87870ae2147c7b58f3904fa08b42c18c749ed737e49b98f5e9e9f0a3c05095951da13d367a6802d1e724c3c0414c878502321a7a6cf390142464c01685031bb2020c564870d220a1e1ca528ed49e730a3c8d0428787e2) (ReplayFast.packedGroup 6 0x380a21bc437047a104c50a94e10442104ca7082190452012c019911f09e60a0c93d809e942b10dc11e822d142a0afa21bc413086d2a6e88f80a7232e008430381aa886f10dc50ac04b0066447c9b2828704fe0a0c50a8b2d07912856019911f044208a411682b309e510de0258033223e105c9b28287013e285411684312302531440282bf0586037c07a84592a8e05ac12d946f00422a6c21b802f1a992a6e3c087b11a7235ac6b48d6d099a11049b34a158096027c0199365050e1064a7083ff26da35cc20b8459083208ec11083ff050e28546ad8d551536356250ac1fb050e106450a92bf1add2e7e227923096d71dfc1f94b638d3e358258bd20b0ba61dfc3d18426942b00346b78d73241e35a2509c4c1295d24766c481131a8d20160258283013e0e7c161428788260a1a164c11f1cb90a1e14394e711fa0b2230cc8fd29cd172e22783f4850f0a1c30c828304fe0b2413e83ff17f62fe411683c9a98a4a3a1bccbbd17820c1a143c287047a24745d194bc850f1864509828707fe0b22143c22d123a1864141802d0b96096c16283c906f213dc14345cb923a00b440285ca94270884509491d859223f448e44f38b4a169c31b85190c0e13ccaad83069427095c01a8e03250a0a0c13f94e1298a03d42879265060d1fce12d87f2923b1864a62918101ea0a0c13f80330096447c5d383068c330b2447e8619047a0afa30cc2c911fa09f448e86192afe3ed248ec27d1de218668c080f50096105ca7094c508b200cc88f809f059200b420c82bf0586096c1cf83dd02d6029c01084370f0a44fc48e8086886f0fc41f784f70872168493284370d1a1a248cb81a90c312476053810f24ea042c2d083a70aca138437648fd845a0ffa402c4c522090b26025914320e6012c20c82c90506247411d88051206241429e8543120242ec4834805806601bc88f80ed17ee206236ac0ed00dd0b2683990670096106404f8417142653840fd8229043208ec4028a15059200cc9b6845911fa1b547b6844f1ec91b562e98904859300b416484ff0da928567d48bf71f762fcc269844f232e4a2c74248059dde00cc402936d1daa3b6476f84591535284e20c90730096105c04f8fb329c208ec019936d08b23e947db8a9b1f61247683994e0900b00b427f8ef31dd2174c40246118c0a1842424c13305ca0dea304c2e50c11200e08f8b9e8c7b284c5538aa30a8e2852304c03b0c11184e31e84490c261462170c2e116bd1f3609181191d3d13668fe808686ab0114907421f843e085418342e185c20d5401d823d015614ec13e84d904421f3492984f728b200540e981a7034a01b429a80b7109e150443047cd847a043c73087cc89b30b8466484d9100520a609e882927dd200e13e8cc5005a020438890d304fa00fc8bd8ef089b308f4664835505c2136413e87cd8246047c78344d987ca4914172803b04fa00b408784d917421c1c3be860987e20fbc27b84392501136608f8c9e85c30d5401d823d015614ec170822117e21f3470182e70a26181c5b542e1815608f4664835509b209f430482e11989182613e86090246336a304c27d024600fc96481190ef63a7c82f926d23a9136629d827d005a04cc1e594f305ca39845ce95cb06f607ec10a8677294600ec26c8609003e02a40ec86370a261a4c224860709ba2c5c40180c48c130304064863908921a4c30484dd162e200e07983a9033913665df8cf686ab09f4055835509b2482c3c2913f26d63bc226cc3e5248a09f41aa811f1db90d5613e835509b209f47a88f63024649c226cc24b1f210d5666480ab04fa0f9409983cb1db600cc078819902760d545eb9253100613fc21c94b31ce90d56016827d047a0f2c09980f1033204ec63a80330a7604649a1835520c6136426e894f10921dec82f8b6286ab0f2c09980f106aa0662424c3ef241610e47b980c30cae035c424845f12393b6e66480ab04fa331413e92291e6939861108b9c8a170afc2d285a70a1643e451885729c5f53f47c54e2d801648ca70bd33903e60c1a67ac2f319e937a6315843f27f528f601f877b0f0a1dfc82f870b0f4628f2680c1190fc133d6178829286f300cc93285a30d225184a2e83790ade07d467a84490c2e421267ac0332a6e032416b8306996b08b412d9062996310142164ca3897e441264ec11f0246377a640c02d024653dc6274c7582660f2c0d04c4f8d024512626c25b27a52fd627b91b0976f00b4ad04ba987360b0a055c0ab16bd2dae0198bb6815702ac3ff4a4f8d021252055c12301550e16087944a8157524c05542e1805a47f404040ab815608f41708385149e3c145d58ba9045a0ff415f82c5073a1bea527c23d28a63e3a459c0a707770494060438585c202ac11e802d081e0e141dd8cb8870b11049088384877722cc96443859c5a31f2170c0ab05c20eec10c8385026608f407883cb03320b041d49082877708f483183859dde00cc11e822d28a60ff4a5d82c51dea0ef41e48ba5235d0b860558a4f05c2043c0998c9d1bd249f492981fb09ee06c45f58eda85c302ac1dd8a4f047a2dac77783cb058207a417082e506f60e8c84142e187960b040f4823706520b8406283850c72112430985190b492dae11e90631ddd0eee05583bb149f2dac527810f17e9293e5b58a4f17eb494c5ddc23d174713dc2d24a4f96d6)) (q (ReplayFast.packedGroup 6 0x1e9c9cc84171db22cb47864bb58d4e1ebe02880af1932058c0578d391dce1b56012934282c73bac057c0af02c61ebc01b929d00a21b546624b9f825647e236ac5cd006e186402884cd083e1e8489d8cb927da513a057c1630daa014465d8469015d207e8d99093000254a43f147af82c61b520ddc23b0a62145c0ea4163903e00dc94e81630f5e2e7c79580271f3e06eca454b9f806e4a748fc812b1f3e17341f395171cf9207e0b1881f1426359a40fd27f1ad51ebe0b18f9889f30094172803b0082467402d81fb01be0ac640f940e82c74c143d78037253a00a41f380511f6a058c1588fb323f2088c0958e8100fa11e49c4954f0ef61e241f893e509ee13e23d7d3050f5d2dae01b86189693088c5da4b3daa421e22596c5cd21121dfc3d1841f0966105c7764b23899a4b7a58bc64727c92a963d987e895372dac3884a158cf61252509c025260d1f961298cd885b34c743f282d8907b135498d4805889e520c34f87c58f1a1f1c25247af9ad6524c77546d580a232fa25ec25d079300dc04642b185620f2425e86d52152043c0958ecf257a39a236ac4bd04fa34dc13e802901ce110426487af089e14ae20b8d58897b01446524437814e54ca1e4c4130791109e23c811522650f261588eeb0a0600bc2bb83c9006e18647c5824d0d0a557a1e4c05121121e14385827d2a5e31a215dc3e708ea4abca4142b188263e62141c6851f29061e0288cba82c7425490694d682bf19f4aef40dd8d0a1252057cc5f00a310dc3e280af00a2012c91b40af815e014401a822101ba058c0af86a71b1d058e7018255166d057e0b1841d01ba014401a804b0506027c35382b1100a057a0b1c0dd0826014405786a71b21037606e805129fe061c0b1841d00a2088405794e108623e7a0c3c187015e105c7cd418782c602bc77385cd00a24a1406f822100961304213879f0f521e1c39b8283013e04ec0c383ad057608f496980012465058e0b18413015e4002141c05104420a0a0b1c163082602bc20b900c82c70144833852b00a200d4057804b29763c2c05784bd089e01449458ea5184e088401a804b0daa027c0b183c9100b029c41846d5815e309c36a45558dfa1552028c0510f8b02bc5f0405180a210de057822988323e82028c0af17be02bc7cb822908264d940288417006602bc02584190622284c41e8437100a3e72114c0510f8a03720aac11711f903760578f9680a3105c019804b29da539c02888190452055406e48fd80562a92141c27f05060f223e2c7c511f90ac60578d911426105c6c982b11b2a2016116880491fb02bc6b347c588261f1221bc53b0a46174c1ff8436907b4034808857711f91f1601980af00961b5404f84170f8a14eca70822904322a6c41e4a1380961b5420b809f00664cf40b583ff045a531247ec3e71e163a9425e8b9e907b3b9c7cd8f991cfa13049ad46d58066012c13f8283079208b440c83ff0da91f1620b80af1f3a3b9c7cd8f99045a134c227918101aa138448c45ad87ea16b49cc47aba7324ddc3d0455ba3961ed221bd53f00e10ac62e992410f16558a143cf2b049e359a06ac0d508b1044e7c3824b1e5502be20c8287015e088415884371806044c3d544378d4e2d32089c0af20ce0ff4158804b246e08841438419082e044c2ad8beb0d4e36346d78da51a9636dc3e28d34856302bc833852b015e1a9c057906707fa012c91b8221006610dc143883d165a0ac241ec1ad16922cf45918a151e86134c2e6823d09ee107c3f295ac856302bc83383fd009648dc1108287082e044c2ad8beb05623e2c6ce8d431b5234b407fc4bd01fd0ac61f28287086e012c05792371ae215dc2e682b11ad235b46918d650f8b134c07f455b815e4a1407a80ed0442419c025855b100a42f418342b19a8a347ca899398822702bc94280f501da00cc025928c815f106408984a7056202bc79b461984b254ea057c0af0226129c15884370832105c7e390890efe1e8c5df8f6e815f044c05784a782624942158c619056202bc21b83e3094e104c79747ab8826538230cc2b1015e10dc1f184a708321074a70823b082e17342bb83e51e663b3c7988f2d09f6109c29187a1107a4dda253cbbd082642243bd85030aee0f9420c94e10476105c7d894771f663e94291883c88fb012c88f42b1882610dc79a84371f6a02bc21b8417142502be1168113086e02bc32785fb0c0e192c28d856e815f08b48c080f5298a00cc0258417011602bc095847d0562027a23ec28326710ac611694c5100a05aa089c419050e35cc209811329ce012c47e9142822710dc143811329c207ec1588d571b5a36ac7b48d9d005e55ea158c11329c207ec14382b10b9a11f46aa8d371ab6105c29184fb1ab2154c21387ab0f4511f620b82870c310ac60898437050e357420b8b1682270a1c116918101be044c6ab8d9d1a8600bc20b8e4b1b51044e21b8287022635742e684170fba3562089c287005e044c20b8618822708b48c080df086e0a1c6a48da3082e134c1588db481ff113c09f84a708fa044c3e187c50e521e2c71680fe977f3bcc7e18fbf0bbe109a509c02f1de23f045098fbc977b4a0c8444b179a9236d458b8dba8c331734844877f0f4634e42138d6c886f104c02584370c32450a5d3c6070a312c865908b1f060d2e865968b2b060d285659384f3806a) (ReplayFast.packedGroup 6 0x146429d817706f613dc21782c50ace15a416982d124a6227c4838905119623a41a38bd70da605b21bdc2d305a20f2c12d837a885f2cac0bb81358262492a052c2570446143c0e9406197f22c745088061026a17ac217949105f20bdc17782fb014a4fdc579442f963a2bfc50881350bd617b45fc8b1d00c22d44217912f15921c4421c90d3007629bc6fe80c6885f01fc11e86a90b461a3c602413597f22c74508806105aa0b4409a850f27ee2cbc5af823d03b104d6580802905a601840bb841d0c060be417782d1047210243328c0f026a179c9c78b2f182213dc1f88785227e020c11e8b1f180e1a3c1e7837c80c32bf417782f90462107430a86030c2e0bec200845700c21464332938f181e2f4c61f82032a92283c50b84610841018617782f9046205dc0308a77165e302c21784f3275129de03082ef05f208c40bb8be3085e41f49d48b2709e7037c53b442f80521c1c382877d0f0e0fc45fa93e480c3185c17d845700520bbc17c8231085e2cdc564870d0e221e1c3bf83f109ee15c428f93e5179a13cc605806108be283a57ed03715f929de16882d7006e549a508cb1d17f229dc5a68a1116a3143c5f94b4d94ee29bc0fd8aff005250745f14a77969a2bf40148b3314ee2c9a5a6c02f166629dc5e04b37885e020a599d0ad02ed29de21792d294df0b54168803b03ad284617c82ef0a7608e40bb841d05aa0b4c16890ad142200ec0e881d704c2167c2018a6f14ee2aa41a791111665284629d86150c0614645088b27085e5392508c2f905de14ec11c841d09fe28441048205160104d616a82d10072098c0e8408f826a023a58fc24517b12c7601981770c06185c4a4c0f10892031a446c05102fd215609392508edf1dbc49a8547111d200e49b88910a8a24f23b7c5430a9e2232279c8551815099e3478266885f2f641208bc4869b240c2d8890a82ef05dc14a834d083a10bc0bf8bde885f10bc17c82f705de0bec5d0834d02ee13cc5ab8b8104921dbc3d0870f010a4dbc08790e716a11dbe0bb834d09e62e042f2911516ad13ce0bb834d17f217945d2915d02ee2e941a68bf90492020c9b7800109e62e2223ec7a10f3e1c3c82f8948869b0d3438787a10edd0e0e033806300410d3658e834d08fa05dc14a80852492043c401826107052c7617c82f7085e2efa57cc4412a351dbe9718ba4887710ec3b7434d97c605dc5d28bdb075e10bc14a8af904ce0bdc17783d905aa0b441a68035163e167c0eb88f5044e17ac5f9434d82ee2e945ed83af085e0a5457c8267035a0bdc17783d905a60b4458f88c911b2167c47888f50c5a0d340bb85db0cf62e942178b1d169a105459f949522be4b8a58ec47d010a1c34388870f0f0e434c3d081770bd6176c5d28583052a4ebc58e919d2a224f9258ecb1d082a2c4a57cc17708fa2e9414a82f705de0f645ed83af113911f6217817708fa1aa65e0824517b511f621782f905ee0bbc17d8ba102ee0a5411e8383021e0b541688241178a2f7c016933f0e221dfc613442f885e00c40bb8ba517c61aa423e8b608d530a5417c82f7012601141448af90e3a417c3c5879f26e6108c9d793b90a3e17b45f68bff0b8e1aa46024af985a60b5c04a8b8515f110be2178b3702ee2bfc5ef8bc5258e2fe45c6c037295910be0bb8b37052a0bdc17783d9174a2f6c1d7842e87070bdc17782d305a20dec1c1868f07c12cde5ef90a315fe00a40bb8295083a05fc5d293fd16c12c7e16982d11617232446c834f11f12be604a813d171121565858203179910be5e2829505f20bbc1188aff0406221a0bbcbd9176a2e942178b61163e05dc09e811125c60cfe3d093490f3d05de58f833f008a05dc42a8b8d09e62be242ac177163e4c3c59b8085021e439a279c2d305ae439c08780850e1a417c5c2809482ef2c7c11e817317f208f41278aff09e62f120b9c02502e62154210817722b12e36012817a970b04ec0864b3797364cac5c284f304a608f45c6811d01090cfe58f841d188a0cfc6104b1f95ea2c7c6ad8b3700622e4401e911e9723417c04a813b17120b4c16b810c966f2bd458f8b9102562bd459b8b1e9723439c59bcaf919aa2e4258fcaf5163e133498a809500024d0c59b4af595ea356a701c71b20be1e7c89d807b099a045423c91150ec2161c2484d61a0be356e3cf92e299b74c3c0424af5a0be416c414442f885e2e945da8af4963f04ec16982d7021a2c7a66cc25709e53326965870c95eb2bd45b08b3725c6047c3d0879f0e1e417c04080011992025257ac2f905ee0bbc17d8469174110be5ec8ba5176a0b4c16b825d26ca2bd45b092ed17124b94095842e99ab13340148b5125c64ef401b87a101be1df466a80c695eb2bd497187a10f3e00dc394905f012220a40958af899930b4c16b813b027a04345c84855804a2152613c3f109ee0762279c22109e52ed65da8ba498074b74a414bf78cf612425dacbd917be2ed49828be297e32f145ebc24b17b52f0617c82f7177f0bbc17d8ba0976b014457f49b3868643ec1db499f93660d3c4cf41d9807607625b1c26501212c7658085db16392cb65b18d58866f029c19b953281bb048406e47afa8ee1c3230cc43929a5058e25b9042815f1ebc01b929d015e3bc40b187af006e18640578bb5177e2cb434295af049a3b3a596cf03165a3b425dfc5cd0fd6))) (q (q (ReplayFast.packedGroup 6 0x3e2059c037011a42b428a8943127e02d431880b2816b0c4c18b88f90572224a059c0b3127e14ec28a89430c8600dc045942f011a2dac14a90ad083a17dc40588130ffa17cc2d580e111f20ad415c88c3112602d42f885b503c2239449c894705960e3c1d08703019a41cc43d840f01a21ad47a7891e81c30a5420e80b30a7624fc01b808b0a2a250c2fb88130ffa17cc40a87770e8e202c321808d16d605e449c85b30b62230c4a382b3106a224c47281e305960edc1c48703042223541dc80e1210905e614a841d016614ec49f8037011614544a185f710261ff42f988150eee50bc0468b6b0d4e086c46182b3016a23941db838911aa0ee405b884b02f20c6a10dc3ad0b5624fc14a82730b6a0b0c4a3821b045620d429c88e50bfe0edc83440b38a2a250c01b808b011a0a5449f80b311260acc15c88c311f20c4c36985370a92150c498893909e210d229bc93f083a17c449c81ed0bee204c3fe85f30b5614da2fbc65b104a188446a80bf122917c60f285b30bed02ce49f8515128600dc045942f011a2dac3538295215a107418b854f016624e40f185f1056a230c2d985f70c631adc36889270c5b103c27145f78be61fec3eb880f0a5a17dc32d45f1a85e42b428a8943127e153c47c86d31f8a1bd426b8eef1f763a1409f831ba0f621ea05ac53307462ea2059c62d25220c5c0fd8643052a107449f831b06060bcc17e81f703ea14cc05a802111860b0c20988e5109602cc1c783dd02ce0b2c46a86b710f64adc418431b8a6a153c79985ff09e224c40d988d521860c6c2f8462d852a10740ee81e111860ad449f85f191f21b4c2a790c70a6e24c42d58f5f28d5145648486a716d6511446a82950a2a1594845862d126114563538b6b288a235401b808d253a0a54856841d0a2a224c15982b9127e230c47c830b0c6224e42d990bb126214f40e387d50fa61d5c3fc82dd0be617c41d987591e1d18c621a85ff1299145684985151262152c49f45158c62145449c8545127d424ea2288d51e6606cc1f18930a11714ec2b585650abe224c4988939061a06cc0f193cea10b02dc425507ba85e42b4209840f02d141ce207816aa0d3430c46a506785fa0bc4118505b805a05ec7b5c7ef0e1e3dac97a5043a62a4ac27f4c20924f93f36012920126e53f2e08887e10e1a4f127e0c02523d13dce3b385189edf01049814a9b849e2a6a7b5ced10e193da655987070efa481a7afd3930be53d46336868721c243da7a7c60d0c1e11541818538863b0c74a2f4f4d85a20c741834679875619e27a5c623218a20927a1c2f3060603e23c7d3af25d2498a2aac5550f1d3ce6013907a99ab3f3466a4633848218ca791c4cd1e451d0e05387428a330e4c28c4f0984ae4f72783c31728c9140628091d89e07475c1f84ee1827a1324220847922ca4d5c8a987b49db7029c3a1874a96472c8c8404ed9804a4bcc8ac4ed18f0e529274fc02d24c1398609d93129cbb01045abc4b916ad392e03a8bed247207140604e2da1b63fda6fec4d71f1935761f393889ab7046409e91cb0e1a4c2c00080050e55335685f8f90987f4bfc74c4c278e1a1c443c3877f26e614f41f84c218256022260ed0a3111920a63d088290f3d3066883938a8f770fc43dd849098231cb40a54c0f84ea4cb2051c4230146470a605c13123f1301e8f095210e3530162bb938497ff175413a9098831709d40c54bf38586013c02690a48eb70e543ad42838cfa0a0a5f6c01723dd2f6e1248fe897af03c4099819897a7048c47e4bcd848a56525e3c2491ef11e66a1391c50b921e625e0c479096205145074bbf89f635ba5dac13b23a92e8600b801b00e1006600e801900e1067e1ce83a9033d2e4615b8323219d2e266c780451a1d2a6e0168a9a970b2e149cf4a9b9536021a5c2c4fb09fe35723a7c74f012d2e0682e811f25321efc000913f26152d5eab6842096a348cc90192c0969b12e42108b37a5ba445a591c5db20be2c8a414c72920be20a2597d05f20fd2c9e01683e500f211e439c870d02f52c7e09b90a8963b15dc2e7951c82fb4b24014803f02f92c0626685e5222a1e8489d90fd12a12bfe011934295fb00c4a564af380520fc253bc767065d29be097942a947b07c427a8534942f04f49584a1180a202aa507c44f240a205a418c54f10491d2e05393bb0eea252401a91af0e9603b441883068e97029c3a5843327991dd62fd87749293185c30184488d8304645c746a993d2279436089cc8c67092c7ba46158076519a214c5db20fe4ba421445198ce20cba0bdc119010105ce0128173047a05ea279c6330cc50a86447888705422202230c02b25a510be99193e4870b00cc1c243bb85a60b5c0a7812502090e1616882d701e20eea030c06117bd0dee301861705a20b5c16ac449019105b6301861700662522030cbf900c210bc0b6837b16be076616a82d1047a07645f8437b82ee0d1e099837a82db2fe4030816d070a10ba0b6c4f717f201840bb837b02da095c230416d82ee2fe4030837b09ee05b41eb83470a1e11865fc8061085e00b41f892530f0a44fc0418bd702462f1a1a3c4f7085e00b41f892530efe1e8c0918c191f2a179c211416d82ee2fe4030837b09ee10bc01682d305a205b466c80a507e2494c3bf83470f4630645829329147a307420c8b6882db2fe403086150c06) (ReplayFast.packedGroup 6 0x9fe13f8459138e128c4e94459893e12744e4427f92ae255424d895c80a7014c13f809e88ab17f419d442b8772217424288588773219c48a8487124d0ede4bc8983090a25da1d5c1a50d350e360e794c887170c7c168830703d707ac0f38389817652620dac1eb03690d86a4d923524650d7e1139420869b046482d433d80ea2fb48cc8e4a863b00945bd431b8ba2195c5754313a68600043c7430f898e19f4a7a430d8cfa4512184c04526490bfe016923b24c50b7e014923d225d0b7622787c5222d0ace986811f22ad004609e872b012a0044701423b82824a92115c77b0efe417c3c387a32562205c24e842084373e1c13e8d64836b079c01041b39c3210cc6e441838882131c9ab40ef8a062a6a04ec02d06bd023626692d925c5003e04e80ef0d0a003a045d117241a4222007c037253a50bc045810f013a03bc856808d03661a9c11e840f08263a1c7d58f351f7a384c34084b7027e3f24007939b0e3e1f1ca98400f84360014007813f17f62fe413995310f861f2c394873b0e6e1c8c080929306920d3c6628183036a037c0fd8bf300d9086e93b87290f8654c20d9c6851de103be5b590ad01de3b920bcc02f26b103be5b5942f1cf600dc5b5808b021e11e4264840f1f1a3e2409f953116a21f0c005955681c303bc3f440db88824f5c24a40d793fa27c42da89fe817f1bac27140b58a8a289a059c0b3016a289429f8a28816b15342a38ad68167153c2a1854914450276a178037011a2dac94e86a7052a42b40598697067a1adc04e80b501ae1a6433a80bf127a2504372840f0826248c470816910ee127ca228f8d0686234205fc2950d2e1adc06b869901b60acc05f40d78c6e18bc16f88e3125e0c2c16e40bf8d2e183433a80d701c219d4334860d02f2104405f417987120e2c45740bf8d6e10740bc80bf128a231447386e50b660d0c216856b1ffd05e60d9821b118205e445e41b3928a24ec0bcc5610869038634b86b70a7642e421a81790a7a237c45e80e1127505e646e88bb126603861db90f328a9035e33a8669063a1a5c35b841d115a035c46b838b266e05e441684110a761f5c11d90b9119e071c46640db875a1a5c35b8295058606cc16f86990c1a03841c480db288a220c11584111462151446740db81b6234a16fc62f0c76234a0d9c6970d6e0c2c0d986990c6e18bc471892f05bb0edc1a1877305b906ce34b86b70cd203841c483b7068629dc3b840e18cea19a430686b7083a2214473838d082228c446f8545017f16c40bc40b5813a0eb45b58037253a1a5c35b942f067a1a9c14a80b50586038417f80bf110a20c4406875705be06cc46e86370d32183428d42ff867a038418982ff07120e3446388e70c7619d434c42ff8d2e1adc20e80db1106153c11586990c3617fc32d88130ffa17cc2d5840f0cf228c4a63422b883a1834334867511ae10440bc8a310b62233a070c6970d6e238405f88d101b7517c17982f1210502fe18980be816b02741898b6b006e4a7434b86b7285e0cf43538295063a02d447080bf11a102d63538b6b063a02741898037253a1a5c35b942f067a0a5405a853b0a9242e446e88cd017f188c4d940b58d4e2dac18e8037011a0acc04e8313253a1a5c35b942f067a0a5420e80b5017e1b7433a842d0d32158c30d865b102a1ddc06d83b7115a17c446740db915e17c446f40bf862602fc06b8f4b0686239c2da88ae81af22b42da88d6817f17cc3fd87f9101e43c432d88250bea22b499b88d6816b1a9c5b5831d013a0eb401b929d0d2e194c18986b7052a107485c80b50de602fc2f987fb101e196c412861f119902fe2d5823b08560d3205ac653075a1a5c36e8675081e10b428e8699082218043e882ff216e1154035846a813b2dac01b929d0d2e1adca17833d011a1a9c14a841d013a0acc15c831d116223d446c88c9016a23dc18780bf104a17c440988f30ffa17cc2d585b511f61b742168563047502fe29d8549217223c205ac38f11ea1a5c35b841d0db61b9447d842d0ce216d4208856b02f242e411d88f10a7a23ca04ecb6b006e4a7434b942f067a0234353841d016a02741848317061a517c46986e7119102d634b86b7052a221c44788850dbe0ad43738895110222441c986710b6a05e429d85492172222a04ecb6b006e4a7434b86b7285e0cf404586a7052a42b420e80b511ea236416180e111ee153c05f880b102643c43fe809d0be61b741d585ab081e1f4204ec8f50d6e107447d86f3072619c426b81790b6223cc948944d01ae23b4251886f02d20ea404e95470041035e06b802101b6116205fc54f1062196c4648621017e23aa070c8f50d2e1adc20e86db0dca23ec20788ef22de1044209860d02d228c443788f3289215142d880e0816b2dac01b929d0d2e1adca17833d011a1a9c85686df056a1ba4a3086e707a6103c208841302d202d449e8879128a230449285b5093e394c763813d1e4102d6207942f215a104c0b480b5115e22fc43688b9115a2314a248827106102d614a841d016a239c47088c70b6a153c7af8830816b0784207942f215a104c0b48295083a0b2c1c780b5124621dc4a09449105a0d8423388472156244a05ac38f059607842a780b50ce2086e2da81798d4603862f980cd8ffa20ba05ac54f0c8621f446b88311016204c3818747019a033c108884d00ae)) (q (ReplayFast.packedGroup 6 0x10542734515a8de0bf40298325032e144c28a89cd0d96279a28ac6c90dc9144e71f80ab1a390da60fc9445016e044443241f9822202dc0fc922d0a260da44324513816e044405e8858856b02c405d82b5073a0e2a1b4c46706d2044405b885c86d307e4916831f022202dc0ef8197046e15ac0358369071107e618f8111016e02c405d81df07ae03e4035806503f200841b4c0bb017a07040d283690ca24efa0fcc2d10c96511c2b290a50abe06940ea82b503f10e360288d17142238e2088c38d0221045e08785148223144c0878515022e077c02a811101e210121c5c31f14e60e2ca0482be8a7b34c408d8d888a2b02ec04441d5834a0752235c57302461b0208bc53d021e077c05a831f022e18fca6485650a1e145418086050c9a11ac34c86ed28de0c94a3691f90ae6184405087cc8c23048c6094573860a0c04590811b166911ae087819723f211aa28ac31f0a7a045ca6481c30a29158e08a8dca8a2b144c15f839d0a2a29ca29ec513021e02d418f82d10446430c05d85fb0112158c82841178a260b4493281170ade51148da922d034a429208bc1170a27043c854831f254e02d402a8513078606341eb853d057248b42b9863102360c7c6988611164118c602a8b351b1229cc308c3ab0add15ce28980b50786063429e80f1047a037c0918119171e323c539802500a644346e5453d821e51b2289c10f071a42a469e438d821e02d4058810a85b325dc4d183531389087e5c28d9483bf077c31f82d9016e18d42fd8055016a0b441c6842d043e0f0c0c6946d0a7a144c42b453da0a215d2289cf330c6200bc9a184f19f16046c75e421f871a02dc05880bb03be18fc31a863b0bf6015405a831f05a2087c1e282e785ce03e210fc32509e20ae42ba90a9064a0e841d680df0ac61aa410f8678871b077c31f80bb016e18d42fd80b505a20e342ba82b920a213c604486ce871b065c0ef85fb063e0b441c6800f01f2065c17383c509d10e3602a8197016e02c405a831f01f2087e028816728da087a173c8190df50b6617381de843f044442b41df863e196c1eb922d016e065c0c683c3016202ec02a80b503be430c12b857328da47e410f81a5042a07541c681f3057d087e2b08a730c2231545cc8b470d2a046435441df863e430c32d83d7245a15cc05a80b7031a51b48fc83c3016202ec02a869703be0ad415b821f14e62e645a3811909e1087e0d281f303aa425c28941df8cb60f5c34b831f218648b42b980b5016e0634a368197085a03c41e18055017a037c10f836703bd087e8fc82d10c9a158410f8053057e08f429e8d311b12046c35a41df8ae6171c8fc81df27560b6453980530a790b6662a8c5318920b64628453d815614f4672446d81563e720efcd311b7636f40ef846c8ae7088c2ba8573039a045a251c9291232128c43a46f38de63e7208bc1f5057d0446088891d1a6104460888e9d023a3992088c11702223c12379ca111add196e32d86f28e4f143c2ba46f3816a02dc192831f218647e4367c56310ad1aee4f389eb0d7e27ba354c6a90dca1b3c35d89d28dcb27ac36889d08dbb09447cf46b5936a26fc24289b68d371a6c78281151d391a6e090811b1cc919e67928d031b7e0acc25784cd085a411a32dc31f2186196c11080f88cb70c7c05880b72186015405a80df0cb63bd45dc80f900a247e40858b7f168e310c2648b9924c20014393465b85a20f1437d92588c633aa408d8ff680ab14eca2380548c4726f44b18545075626ea30fc9bf13420d4c4ba45f78bee186c4b3854312d1186e2a792168bef25ac4f2854513c1059e1cf81668ad7019411b45618c9a0e84539405580aa15ac2b081f50edd17d62a389348ad7158402a81f50ad602ca0fac39d0c9e07d4539456b80aa158429d831f05a215ac40145f18a8a24da2b5c64f190e42720b3c10b02cd158e1cf83c328da34f211bc19701f1015602a8561057d01562b082370a7607040e68055271d158611b822124b208dc0e58561063e0b441e18ae11255158611b853b063e0b442b082210ac60f0c57084050be1158e2b08237044249622b0c56309ee08dc29d85610382015605983890756019402a84130805158611b803b046e13dc0ea81a50ac215ac192830106d115ae27b82d1214a193c0594563920e15344444561878613dc05983678c9e0d461d58a72846f0c7c86185ff0bf602dca309445299214ec05a82d10ac629cc85283a10ad608dc29a83670ac22a0c4ea8ad915b62b741a886b91f2915862b0892e86cf0d9c7ca85f50a8250a22fac9370a9a28b435c8a2e846f0c7c86185ff288a532429d82370a6a01ac2f9c5f115422a742a18a9e8be31e54481456b863e5114a64853b0ad60ae411b806b149115ae18f90c30bfe5114a64853b0a6a02ca2b1c31f016202eca2294c9036a0eac05943678ac60d4c1b389610a9a26aa2b1c56306a225b42a689ea8ac72a142a08a0a8ac3151c445445593b6269c1a9897a875707c422c40b5863e0e6c1d58455218502ce0598a2b15be02d456c453da2160b8471c445983ee0e221d5c39b063e0b4405b8459067618141d591af214d14de2458489121914ce312858d0b76479a28ec54115450eae18f839b07560e2228ac1f3071113c65a38c5118360944342898288d711ac5928121166911ae08f8123175511661cd90b50a65) (q (ReplayFast.packedGroup 6 0x4444898549121d085e44982971185071e45288a710fe153c0e3406780aa0c7c1e780f900d6019a0f9c48714ad07ae45188a708ce2282033c055079e0f0402a837103d60b941b380b31e660dcc05d808906d610dc03341eb8ade49941a841df8aea2b842b641c7912e22a444d88a710d622ac43f861d0d72071a0d8c2871f3d02d64a18891125e02d42c981b11ce907165dc8c33168e2e646218e9f16fd070e5ed90c083530b4453991af035200820e0c19724b106f610b81d4835700c404841a585ca06ac1c4406780ce04460888d31023e39920c6c035002a01c208bc05506e20dd42d14111822a04646a340d5877210aa05ac86511c603f443c4067909e217c0d8885080cb276c4e084851395015603281eb063e015403282fd07b206440c680b500ce044431d945f017602c406a946d2152126a06ac2fd07b203c40c6819128da06941ed86e70dbe065c08b802103ee171c06a81bd095a115c854860f0d32103c20087270c7a13c429e89050bb63a820ded46d21520e3206ac49701aa0c9208bc1f300410446033831f00aa019417e83d9032e144a066c3910661019e033805500ca0c7c17e83d90322065c05e80cd10b9019e033831f00aa019417e83db07b206440ee8305016a511437086e7035a0694a238111071207e408b856510ce218c429886910be14cc43041178ae24a9c08b4111834a1162033c31f00aa019417e83d9032203c429d84050c450196032853b288e0194058805500ce044208bc9630c3e262c4ba82971ee9019e29d831f046642c40338063037a0082088c065016e045c18f811103825322088c117016e01949c785f70222019429d856100aa0c7c0e1856b147a0e220e1c6ed07be03c4204411180aa04420e0c53b0396431c2fb4065863e019431d81c10dce198a04fc04b013d070602a80650223070408880b7022e02f442e846710b107060cb86e907bd044608b80b710c90336235885880cb01942b0811100aa033407886ed07bd033605b80bd022e077c18f80f9078e127a032c31f019a02dc08b81df06020b4431a94450382198c89080f90712019442b4111819a02dc08b81df073e09fc2b08055016a065c1ef86b70dd6214c18f80bd070e4a9c08881c3134e25644ee89c113b2157c0e38965038a419c03589b88387070c43141c78cda0b2c32181e1062e51a4405876721e21c0c35281430665070e18f80bd070e4a9c08880bd10d2163431285b521b220ac416882f0f821f5c3fe81c70bde0a7c432885908ba110428384eb10b6213c430905510ad04464d689ef132e27144ed89e713d619c431585b50d4620b4407946912da03e403589be819b09a405b811704fe158402a80b5038613dc22a857306a604440cb83df0b461adc066898313ce163c7c040cd819a164c66a8d80819b26144bf85b521b2163406685ee822302f416c84f7022212144c18d630b4633521a9c0b504fe045c13480b700aa070c22a85730c020a6c4f383531351180608b80b710a117f614b884e88ab3dd427b8851231a168c7c841c384d202dc08b827f0ac2015405a81c31eea1154a228601039617f44b8895f053e25fa300c99112f60a6c4eb44559eea02f418f885f2992072c22a85fda31a3e442878f8e88ab260c4bb898512e626044af86270d723dcc4059468838702dc08b81df016a02f422a82d90386065c1e38111245a119c2fe41c3863e53240e186008acb1594a234601816a045c05b831f01f20e24032861e8bfb26ac4f58353130115ce4c3899706a625c22afc6210c4e27aa251c54f28d1127e42c922d276d11ae233886484d302dc8544111934a04444e8411783be0e7c05a810f28da0c7c02a846b032e0f7c3748d3d04d2045c95385a10a6d09a623581971a7a045c02a8269063e4a9c02a846b032e0f7c37581c1038a127c2b5838884d3160c134446b821e077c1cf80b508d651b42518d3c8a6f3e44090811b1ccd145628a848709122ad228acab109162b3a289c0bd0771128e08790a8893f4e3c2ba869a8773043c29b83b889373dd4091811b1a4911ae05a856103be0e7c1e3922d01e202f423584ad0936122424f91d32199127e48a84671285126e207840111fd11ae087946d08d642b41c6446b864a414c300860f0d2a11ac486848b124d11ae235849f128a119c48b446b90e2119c43c432589460c9443e849b10e50e368c18f8c86d33e547c684bf1f150c9624e849f1241077e18f805507b229cc05a818d032251b40cb856103be03c4857846a83bf46b432881de84ff158402a80b5063e0e741ec8a73032e06340c88651235a51b40ef90ad08d505ae0c6839f02d507e61ce81f314e5077e13f8bee82cf06340b3411186a625e202ac31f03f2430c2fd94c9288a02dc85481df00aa0b4408883d7214a03e403580650de615bc0f88388822351bc18f81f921861804a309445016e42a408881df00aa0da41c680930a2a144c19283c3278215cc1fe93c309d2157a2b9d021142236fa192c111016e07e4a22946106d21454289838d012651bc18f90c30c0242a402a8325032e115c2af4409996210222afc27f095a36e4055901c8a2b0c7c0fc90c30bfa0e8435784150671144e35d86c90d7227a21c6c36903be0c7c0fc90c30bfe17eca649461288a02dc854811100aa14542b08a7307864f04028806b071a144c1fe8be50d52) (ReplayFast.packedGroup 6 0x46469d8b8d1dfd02c6152829b143e282450281f528c616c450c406b9406296452a8a411e0e0c5c2a7866b0c3a0e4c4058813101a43c43a387c90d4608442e7868680cb065c18f80f9063e01541e082d115c2050c031848b017a244402a837306e202c405d831f00d60f040a18063019a1b8c35b8197017a0dac1a08065036a29ca032c1ab0916019448b8a7501130e4c2d893330ed64cc2032c11502322c92031c05507820f3405e806506ea0c7c04480d7143a072c05d80b1036a29cc118860700c6069206bc05506820dd40cb80bd0d6e050c044836b15021b8c56381110e8202d4561837114ae03341e0831f054a0c5c2a780f900ae08440ee81e314e6193c55d4089819a1b8c02a83c10d6e02d41b8836b06ea0c7c0448a4315122a2c06b81671415035e02a837506d6022418f806b14f1022606686e300aa0f041e680b506ea035c577808914e6194422e8aca81130c1402a837506e2297c18f80bb01620eac0da808915ce28d42e38a6b0b660a947c140d7819a050c371805507821adc0cb806506820e4c33880d7101603ec351882b0ed24ccc08a8119022e04140b58a72820b18fc3038b2505ca04120b5c197063e0c1407c805505ca02c405d86e30782065c032863f063e06a408280890b8e352a08bc05507820d9a07dc0b500aa0dd42da85b101f6045c53481f515c903ee02a8375063e24e416881f515c2281a06bc76721e2035a066c1430dc61adc05e80b500aa0dac1ba8341038a06f4405876721e203342458aed01ae2a1a066cac114fa19c4999944d019a03ec24b816b13ed0716574848b157906f60a18055017a0dd418f81bd038a122c50d806b15310716519806b155106f602a8375017a06f40a183c10d6e51a42a381c509160d9c55b41c580aa0f0435b80bd06ea045c55f41bd8c42187455f41438dc601541e086b7017a02d41b8837306d60dd41a0831f03be07144f481431326518c2dd836713bd050e02a834106e61adc1e683c1063e0dd41b58371016a02f437181df038a27944f489e70cda050c405861d03ea06f44b4806b137906f630d946882870e4c32182cb0ece43c40de9333289a1a8c4c980fb092e16ac0b5828b12b607740f4814312d20c5c38141c5863e01541a0837506d60dcc1b880b5017a1adc37181df038a26044c189850c3a19b41c981e1101643c435190d90b6225c40fa897c83c32604251895f00d625d20e2c1c5063e01541a0837506d60dcc1b880b5017a1adc37181df03c227bc10b880b043e25b403589be842f19c41c9876721e206f435189970b6207d44f141e18cda1644343855f0c3a270a0e2c31f00aa0d041ba836b06e60dc405a80bd0d6e1b8c0ef88211036208c40787670ffa07140fd81e1043e19b478381bd132a07d42fb8216843f01541e086b7017a02d41b9837513d6045c4e24217854a3c1c2c889e113da16c42f741e193023c1c4c141c590361d9c18f805506820dd41b5837306e202d405e86b70dc6077c0e2831f00aa0dcc035885683bf25cc4d489ad135e268c4d585910cd6157c3438821101e3c1c4b0806b1341071628c896e837b0e3c1974167854a153c18b81171016204c3a4874702ce29840fa8a8503c6084402b823682cf0a942da81e1072e09ea06bc05506ea0d041c98671019a4ccca2686a301f6125c0b580d713fa07d42d889fa822f01541ba8621094651a42a3836715c50446338876721e20334999944d022227e2035c06b046d044607d849702d502d60328565016904165c6851a81fb0e8419c4089873a07e499c4065817a0192033c0350379019605d805506e20dcc04482e5020a045c1ba806500ce04446a48d3f0a0634da033c117020a0154172806701760dc41b9808900ca03f41ba831f05a205c406a816707821bac0ef8a7301f2087c37d81ed0be5059e18f805506ea0dac1b98371022e019c08282e50176022403280fd02e20b4421b8167077a0b9a0b3c1671aa634a46cb8d9b1aee0454121867d1305059e42b81151a66140c69040fd96962ca42818b3880cb01541ba837300ca065c05d83710112019c17280b1020a0dac18f82d1016a03e40e2816728da085c69f8d1f088227044fa80fd14f5085e48784411a52343c08a813d12b107ce86082431a9907ae08f8c00820b0c7c0f9819701f2019c02a837506e60dc40f581f3032e041408b836b063e0b4405d80b105ca07140b3946d10ae047c164824f180107ae4548851091622820e3c39f073a027a0e2c051009601c40e283c103be06d411941c5882613a2082c067016b18d43258055063e0b44a238663079e0f0407c8a73043a1bea033c05506e60dd418f80670c6a198c37580d480d305fc7eb406780aa0dc418f80b500ce08dc0f54067816a019c02a837106e60dac1ba806b00d20224082819709d20ff405881c700a20afc08581f50166071415a41c7863e0f841c3839f07420e740e340b5816a019c0f9811700aa0dc41b9836b063e065c11b84e900d601a48ff83fd01620b9486083bd00a20afc08581f5016607141c541f380aa0dcc1ba80d480cb145403240b580aa0dcc1ba80b50223065c06a4105876e04140f98a5c820b122c2448a50816b0a54033811700aa0dc41b9836b06ea0c7c07c83e1017602c4172806b070e0e7c1d0839d011204140e380b501aa13a410b83fd022217f442941118916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d401692468aa34ad48509508860700b494442f59ef609d4706423985ea0c0c11c45478d0a36122a0c079234514762a5851c8a7b00b41f84533806e54321dec62f077914c62e695168a0315dc280451b9dea463a28cc1151dc106e601781b88a2b0484a81451399b24392283c1451cbd13c6397874c86eb0dd484844eb9ace0bae36e8f86842701947cf420f84260bac10743719c120dc47bb430b85e6427a0bbc30b02ed13a608c8e9889b317941c4440d88f235721bcd05f0f0e1032106c4cd06f102c60588741041912b693e8fcd0a82494a251cf6b267d127e8f387d88423082c10844898aee574c8d4448788820712242c033184111ee59b939888d7267c1a1835b1359119e3bf87a3084111762658a4e88b301140a0809508af499c8a84455818a55bc06044498a1e35ba158c03b05ca098409982b08857048462744098052501a1f0d08125d24ee21b3c47506cd0f362f38f848783193c325863c877b1b9c0d443bb911224142a7890687733e541228f84876f229443f829f112d0eae1d88a468653520c5d8879081ab173c12480d504ea000423d41e9865207a21cbc3ad05520a821c9d171003e4eea18fc225006a01d400c831f03a10e3e9ea8762867b00cc19e42b986460ae41ed41918322451a1c5c32305720f621c4c71701090e1e87a950686fb28f40104379905210921b9c07d07ca559a1b8c2751f410dae11e91ff038707cc0e18d7083e7070c0f94367896a0d4e22093de86a31a3c1728261281907a60f4818283c307841f9434785ca571417b4339a2624922199c4b906634f8c8809386865f02847c843258cf6301218bd06120fd0c0612092d285f70bd4178816e85f348ac2d342f784c21852177c40b0b290b9e014873e85b7080c013821085b30bf4178823885af169c2d2867b09ee1eea16ac47526010b4e6b0809485a344ec98c84908597097404842c988ea06f215ad34326e20004977428b804e4c1a143c04100ba15149f2427f896611d49e54269882a3e320efc57703bd08de124906f0fc61fb482f913f20fe00049f14233a5624ba4a39408984923bc41198241047a3b3c11b84f71dce00b41f887830dfa143c7778ef30baa13dc77485310a4615442a98653011108de11984f704823b3c2878eef1dce08dc2088eea846f17aca5f4233847a1692118d4a31dcd08be53194511555087e2629161083d085e34292c908824da2108c03f15661c6483f41f5898a440a05bc01503a602dc8bf41eb84123da20f0c5570f05077e2e4905883bb13dc016920883b311e408c84c500f20f9c21087a10e1e44ec3b080850b1653d20e2c02d023211e49ab41c18d0a4f6a0dec07b0e7106a6193866083270c9c37584f283070ea4a9641778c520d6c16d4167a1aa169a0b2c6852b5d03ee20584b126f503de227840b097203dc3e384a50b5e16dc9cc92dd07e903de227878d0f4a16b2037c06f009e0134117406f80de01c410e80f681f312ec40240cd97be031e0668bd9001e2cac01680fb017a2f6417c82f705de0bec0638b1b05c203e41bc8c451f8241c4625870702ca1c3c0f5933e81f30b84016860305de0b4c16883bb17361104964811908f21e14aba818326ae44fc33d8c57095e021c1eb823d06fa1bd416281d90ace1992063c177018e00ec06680bd17b2180c177861705f60b4422480c501be03e41a3841317e20334207802d02ce064c091910d16d1064e01684d882cf2fc405e8b13160a12c4220812302cd05de08787fe818f033405e8bd905de0bec0bb823d06f606a406380f90326104c0d28cb0835300b479341778c06185c16882d705aa2f6406680bd05f20bdc17782fb1292031c07c819121060b02066c0fb019905b612e85a482d7152448340fb97b203ec0078bd904fa2caa085c5770f3903ee5f38bd902ee02845998b2a817b02f40858bd900a203ec0b58bdf02da2d840d48be306aa2f120d4c0ab168903ee5ec810b0b560be417b860b07fa08b4216908301f6463a0b5cbd9021616ac02882f905ee182c110816b07fa463c149842d01f70b0c37580fa82db003c5ec410b97be05b4030810b17cd069629d80aa8217103c085416d97b2160c0b6805105c22caa0b6cbd9001e02f60b680bc832f1a1406d410b82da042a0b5cbd919b2088401a953882172f8c5d28bd900a205dc16982d702d630b46238b77001e2cfc0169261172e52a4085416b82ee4aa45ec805116ea10445c1416788ea123c3df913f010e00ac5e2416585a60b5c0b2414384e6045e408912e82230094abb4105896e52d207dc60305de198a06bc26b112d035613a874e819f011459740cd80c22f9a05ec17717cd02ee46a834311c902d62688f8481630e540678702811301ac2a782a5114d01ae2fa893c80cb3ddc1248d6680c700b487683f280ab01541b9837500c602f406a4063832e018c31684e880c7065c05e80b500aa0dc41b586b7079a1b8c0a180cd00c6122c032806b0c9e02245018a5914aa29045298f07072616c4a2b880a8113122c1b583410b2202c405d8437171501ae032814300c6122c06686e300aa0f041e686b7032e02f405a837106d60d0453981dd0382015c0358591016202ec0448a0914fe3c1c18b854f21a1022606b861d158a02249998ab90ed207d441590d914c9035e33686871ea220841c9880f158a3c1c50f40bb822a) (ReplayFast.packedGroup 6 0x18ae266904315ea04ec9898ecc8c2f13348218af50276185a314c62304d1189e71d80511fad188e20e86228c4b396444690228c473e7c4468e128c4337fc4468f588c2f4c4c73a428ba6263aaa134c23104d20a2c65d4165849a05922b2c68522691406323864907e90a2e145859284d308c497187a10efa09a4049804515ea0b4c09d93050a02422422fd3130ac909a6118845f206e09a2299c0af1a0909a697187a321a61e7c3c387a10efa133414a82690b563294072c04100523dbc9f2805d01ca0fc2134d2e30f421df4266841d04d202bc9828cb281470114a4585cd0f3e4cb482f80a32561117e26692e30f421e7c3d1878721a640dc22f804515ea0b4c09d93050a034c4c644445f8efa10740bf83e71be231dc6ff8b5d16b601040148f6f27d24f9402e83f101be10e421f81ff0a0214cc3038dc484d30f9c7008c771bfe55cc0148f6f27d2371406f845e816309a41fc80b08c1f4d946b743f987f215ae9b28d6687f34d941f5d0371a9902c613480b104620c4662f828b1a9902c6118825d07f2169427b80b11e6614ac2b540b184ba169427b8419046210742008415062202c467192a918fd0c46971852b06220faa2b5c28b19c90fe6118856b0c1e32ec14583f88c1f10740578ce905163d6a188c7a321a60104014922f062115ae57f929c8a574b8c0178c08816309742d3867b0832133497187a122760fe401380b1171a50bc30743f99bea2bd4a178e6c87d731dc57a942f19110c463d0879f0efa1e1c1f88bf507f109a61f583111ace08c429582690ad6106470d456ba5520fde20a8fd284d34b8c3d487370f4244ec2668afd083209a409083af0312037c20a83f70ad64aa47cd456b9c6e47b422fc4390a650fde22f92a907ed117e6e680ff1c6d0fde57a8ea684d3106471492a904d10c461f58d67046214ac7958f77171a4b8c3d487370f3e1e1c82f87a70ea61e84266856b1646176c7c38121075e4fcc0c481fb0622037c89d83f708be546c8c08dcc87ef00c41fb803d00d915ae7fc856b24a2105c095901b01fe3ab2295c2310c2e14ac1458cb68c2f3cec295c2310c2e4b8a1f5c2310a564b8c3cf878707d64d0c000802f24660fb620a8d5887d72e3411892e30f3e1e1c3d0877d227613349a1844100020fb491983eb024209a2295c2310a564b8c3cf8787171a4d0c000802f2466357c6a78d5907c2105c684461faa6e0c1c07a87ac8a5708c430f903725c61e8489d8d5f1a9e35441f08121293614ac684461fa06e164a30dc3af230d15ae2b58e3c8c2f3cac3d190d31e7232ea307c563092211e420a94951ba5158e090856287d713dc1f58a150b41182e33d94948c0f01f49684603a7f61d822fec5eb29c917de25c91028beb00ac0fa4019a81e0ffc00c45efa0be4c5a2ddd3790109077601e81dd002916ce3be853c8b5f095c2878f09243e497202ac05523c514de110805104ae143c97d82bf00ce41aa18ac10f05a108c611582311a7102de11080b685f7176c607422b9dd20bec2fb83150a6e16bc018929d090a09542fe8415045516be2fb85bb0a6f0bec18a8ee916d63b9c018929d0a6e3bc47798bbd173e3b3a2b3c255090914de018929d07ce397c29b95731de514de72f84790a6e11042fa43159dd23b8c2d985af062a17dc2b386031cbd16ce2d98ee88b8b17942f745b39dc60c542fb85c51cbe3bc42f285b2862b3ba42d785f7062a16ea301c12f1de23b9c892942b1d9d16068b385808c0320d42e345b38b66108a2fecee71de242247674315862a3ba49b885b38f3e417c73092b0862b0c546f0812b249e16ca2fbc3151bb517d626293ca8be71f843cf45ef89f655849c545c588f23b94778811b0bca1a1421187a10f3e44ec2498ed1092116ee72f85678b7605142b345bb882a3bb22d9d0371bb116be18a8ddb1de63ba41f08ee285f70bec64c452d888213149ab431585f6107464c8ee7183a40dc76740fd804e01041f3879f02de1e7c07e8787162d08ae1158eec85c702ac77341e580f6009c1f387a10f3e417c3c3837920ca4ac49f29345283a09dc2dc827901a2081c3b0947705c503f603d802700820f9c3d0879f0f46417c3c390d320ca4ac49f2934500ba07941ca80d1040e1c943b2872d0fb614b4277876126ee11e40a540b180821e7c3d180b121a610542e2867500ba07ec15e86df01f90b8e392847918210a1e3cf87a30f0e434c14340b18082417c3c3809705c64f92051c42f03ca507405183150161142690a94ab08462c64217941d09da18ac3d181e321a6142418a93a88b5b19f436b455d8bda248a17dc2fb00523b9a17dd3431dcd0ba6091919e859f1a14ab58598859b0bdc06c940e83db02bc774405581da01520b7c2cd059e1bda06cc1ed0aba431a069c1450232497a060c0a7006e489c083874302de0bec06980d90c820ba406045938992164c6f785ad1e5e10843cf8787082e3cc4919800126863caa2d6c593082637ba2c9cf2b02fa329428c8591862239a22c7c0450e56001493041f7a5b620f20f8c1f103ee00822c6c92d0a9a24f22c5d38f218e18f22bac3e708ea46e22b9c205272a13ec655417786b605da2b6c11d04a202122b5c37120c9159e25990428acb325464f8af5190505de31481770e021a1a2b0ce631f15157e0978b628aaf40c482590491fd639446d982490aa7)) (q (ReplayFast.packedGroup 6 0x3cdc20a8f3088e313ec238453180fe42b4001823125c64b3c854812b0a62322a316c07f0a76162685680028203040451b40b1882a3e6a052c4c508821622008c5cd1d21000e11880b10006004405245ef84c2486a052d3710bde1e7c82f92b102764194139878710524dcc28f85c7014a18ea315c4f708e117be20c8d0a83f300049a18d66814b0294a3d40e5883a05fc6b340a59e2620d2008c6a7046202940728045002207e46b08533a56204ec9898e7883f3011400884cd16024e1c3cf905f256204ec989942d1cf50756a168f8681cb1a9c072401d803a01340fc81d081cb08c405280e507163ddc58085ab045207521c5c41d183a381420e8c1d071514c697187a12276133457c40e5846202949718531099a16ac0d68b010f46434c3cf87870f421df465b80e51eed14c62c1841d285a14167c3817f1c0d02962828231014a1334298904315ea04ec9898ec88a63141411880a5249e2bd43364505846202949fb804505a62bd409d93131d0d029620c8231014a395471c924f25c6043c3d0812b22764acc6ea40a5899a16ac0d693f71c764b8c3d0913b014a320ca168f910a0a389412a85328a0b4b8c3d487370f4244ec266845f8242454409d84412a364c4c6eb40a5a5c61e8c869879f0f0e1e843be84cd0082039401493e927ca0fc402e84472a21019e20e817f1f3d000e05882310006019c0528d0b08be13349ff879f20be4ac409d80450022348c78984cd27fe1e8489d8d670c923592051cd290146316a22fc045002213346cc8d3525c6410c3d0813b22763c4c3248d8c814b08c40528e11008a1334008845f27fe1e7c82f92b102764c4c742445f899a117c76585052085029611880a5008a1334008853127fe1e7c82f92b1027617bc314d3131cf917be26693ff0f3e417c958813b20ca09cc0228b230022028c2f78227262618a473c45efa626322a298c0a525c61e7c82f906504e61334821813b008a004429882270bde189c314c255057d189e9898e968bdf2c04a168f928a6314c46748ead1cc24b92298c4cd208604ec9829313192d02961f38e150a6202942f78255090a371a2f7ce0507172c040ead42d1c0d029626693ff0f46434c3d0877d22760f9c29880a51c120f9c2989305173e31ca052c4cd014a2c0406e84411c350296052812fa85a38a2052c039285a31f48a68dca80cf02c4001812f1ae235bc0588003025e08c42248d0b03aa089c6b9838b04ae3c24052945900ce069c29c856f245a1b9c97182bd0bde1e7a1c5cb231ac50756224838b1646189c12b822325f60afc01d839d03aa0a4a313cc61260a35da1c5cd99260a31ba097c12f0715117e72b8af502563b2a1c5c23121460c441c5845f0c5a38ea22fc4cd25c61e8489d845f04aa14cc57a84851d0d14ce2428af91bad117e2668e131646410c57a8e611d290e2e2668c83208604ec22f43118c563962145d24f0256371a12fc12b1d1104be1188041260a428c1458e3a800708c40588417000635b46b392e302031e7c3c39374800708c41888583099a0f9c20e8003020215dc9ff838b0f423e6c32193768203107429986510b0610740bf8fd90c96040412f8ead025e4932299d01b183a33f2001c583099a0f9c20e92e30f4244ec29985cd0aee0e2c7cd93ed26ee000c7b7941d01be07eca8a8f868a674b8c3d190d30f3e1e1c3d0877d0b0613340d68fa1083a14cc0bf43118462196c313841d21460c447cf46278462133420e92e30f42198431486630c4e13dc7ce86718052536a313d24f0c4e19b60958e848cc74c1480b466187163e7a314c23125c61e8489d84cd04c6493c287810f0c4e198431494948cc34c140958ea68cb7107432d90a30622408a32dc65b18064b8a32dd305203519460288cc68c9f0f9c74c85311ff1193634282ef0ac9192e7ec8b011ff118a633d93dc8c4f44ec927810f08f22fdca474533852a03921f6c62719cd028e1f085770b9a522c3d387f50b7a2ef401486ff01450e2e057817e86232234299817e84b3186c7c283b31ee905960e3838a816308c40588259062218a41f681648c7f4aa46b643ed87da14ac6b3463ba552105469743eda5520fb20b2c311046218a405882591a9a011400884cd1a4635cc9ff87a121fa0b4c0b2813b1e263592188c6290162096411883111a1214ac6874311883a02c412c8311111a359a188c231016209641884629816209646b842699c2201447bf42598c5208c4134863b0c96193c81b863f04b219347c3425984b23dda31fc2310c7e18ea327c64f1e7601140088e6d04b23ca4326c1210d0a1932327c0450022133497190430f4204ec89d93131cd62dac3248f288c9708c426693870f3e417c958813b0b2240dc98982310c7f01140088e7c8b23011400885908c7718ec325863e8c9b04ac053925d10cd192e295864b0a563822325c0511eed14ae281852a8c7f133420e863f111a4b8c6f887a122762dac6f986498882037231fcdf500a23cea31dc63b224a18fc70484cd270e1e7c1148475092e133420e8d5d0c87138441b463f9f36105c704463b883a37bc4468f2a82030f9c26693870f4211d43d487370f3e1e5c3948b01022a3fcc09f81012a32527a31ac88d1bdd18c66e2888d1cd918be14485c68c5308c43148617206e18b212cc259025e06aa316c04505172bd4169813b0515) (ReplayFast.packedGroup 6 0x52e02f8d0d061235fa00bc017276103f607e94910bbd03f611880fd00a6117c2b28101844e539a07ec05f029628dc3cf878700be172c29181011b31014e07e80530a6505ce02f8d728207196432a81da81fb03f4262810300a6177a0a5c4171ad9040e233920a81d331bc0288d1a81c7017c6b8405381fa040c02991a50232284c012804100f20f9c72e84c526e23dbc3cf828701d2038c82f816f283210bc95092b10402191c3ad40538206014c72e81728207014c081819902960d3408c822b1ead052e0cc814b0206014c9b88b4d0f3e39cc053905f0f0e4194958937304e604ec0f2c51f1e2618040864199882a052e02980fd02060c2479b41038c4e014c0f240d18bd6046408182450711014e07e8053290a496a029c0fd060200ac99080d1029603f40159321046214ec20e9343098a07d4210823d0f421c3c040817b1c12043c0288407191623fc20b814f09be014c1eb92f126c206620a5c0fd00564c84180839101a30c249b88b4d0f421e7c387905f0f0e05ec83292b126e6205c06883950a4e09ec278814a872303f418083910a0b1064702439180564c841188301098a10843d0870f02f60e4418084171f0617147be43919c4e37242e292ff1c41040e21187a10e521c3c1f3811908f2181c0bd8001000a4ed49c081030a4219cc1c88580860300ac2f5830089431c148698379265d127697f8d06845301ec1f3842f08461e7c82f878720ca4ac49a285b9093a128497340fd80be08a407e8d4c845340dc114447f80be34545ab803d229109a62eb89228453177c07ed4a301f9079665280511bdd06c69a791ae82e7201c6f740fd9e5600ac0b993210056141411885f5049606c45a681e5045203f4661422987964dc45eb847f0f3d07967c693710f424bfc387817b1d3906c628281b11f76105c70841b18362397466141b1852a09a20c3c25b26bd05ce0c38505036205cc07ec0fd26e106c601593210a0a17d411881b1022632d465d41b1830e17d4127863b19cd03f6022802b00f20f9c3cf80fd0f0e05bc58b81e4830f00ac2829321005608c40d8818707da08a420e8057080224142eb92f7047a092c7d194431f0d0fb672e92f31c6e05ec97f8dcc830f061c0158c7f098a32d4881824b1c5106c60d8802b052a185c1f6463b8c76093c7cf463b8a0a08b4015805f01061c3482f906504e61d1231ad0bb0de906c602f81b125ed141628286270a6518b602f81011ad9141681b85048c53137c4914627a946141230bc24f03e914167bb85df0a0a3caa2f9c4cd023e532a2efc05f1acd171607b84c508421e7c1f3952b16ad164697f8e6a8b13017c685407383f60aa4a1280728ae70094ac5456580be35ba299c05f1a9914c60918c4e8a0b4de492444d9808a13649b887a10f461c3c869912f054a44aa26cc0252832108c969879f052e252a253c24909b1117e02f8c5e824f049c8fc428b8b32029620580a480d301a4712425f995613f46734235899a08c2115c5f3146d04c6201888880cf51f438d405f8c5a08ac12f805f0516019c097c0511c11019e25e8067181608c497187a1227647e45b5812b1f3e3e1c266856508f239f2033c4bd083a100c1f189011f3e13f4795405f84be08ac316828b046a3ddc851805f094e50b41188f9f16023e1a02fd0a327161e8c86987a1227610742018131099a04bc0338b011f0e32ec105954b00be10e406f951b062310cc73e412f9c762c040974131883a08c40988e09191a50b442b8505023639f211ac28b04be08ac316845f046a3ddc70484a704624944095813706223d645808f4886234e2c3d387530bd608149f98f910832193a11ac23506223cea11ac41d080608d41f189011112082c2b9445f851608ac5c690a9026208c49718f771e5617ac3d38753040a4fcc7c3425f8456097c1458f9f046604ec856823115ea18a2188cccb25ae3f5a12fc22b0516097c8518310867b1054753425f808a0a2c9929365215a08c4971825f0f1e0b4c57a87a702761d4c19e8627082a3df219ec045264a2e342f5820527e63e3420a8f92862300dc94e8f771e5617aca3f8cba851701fc2c4422b8a6218b420e822b111a0c4419e828b16d6117c605825523f208c426692e3016e1e8427b913b21fa384c2ef864d1c0d117e20e888d07c628e41c5c3ff12010a2e19e8311083a14c4115888d0c5a14cc14582310b220e2c19e8311083a14c4115888d0c5a14cc14582310b224b8c3d487370f4244ec266845f0b2750b47c8445f88be38922c8c41d0c690a2e20e813101e206ac11e828b083a223429983e30c4237c451c94730b8a217c3d0848b2ac914ce60c802f27f23892188c53104560cf41888b6b215a08c497187a10f3e44ec87e877d20be482c83282730a66095411082be8a67133430b8f290bbe13ec3264311808a0cf41158531215a08c49718af50f1e1e843cf877d20be482c2c88533285a08c40229325083a22342c9831116023e4a2c9d42d0462164c0958e87160239ea2c9c037012210540608e828b23164430b433d883a14c4316807f000604c407881ab206e3ccc145cf4507fe0cf2115c531215a08ac97187a100fe000c3be920b04be10742c98c1d2276133457c828a8b2742b411592e30f421df4905859284bf4b8c3cf8787008a2bd43c794270c76493c095825f082a3a0a31dc0450f1e))) (q (q (ReplayFast.packedGroup 6 0x3c403292370036066401e8003002209f40288e2904a22d5c1c48e370b9a105471e41b38006047c0d980030022019413e858305d6336a0d9c05300ca08841298beb09ee000c008827d00a2076470492e30f3e417c0d9906483b332a42f087a1227643f48bb867d05dd06ce13984531f45069e1298b9c80d301940298221083a0b4c09780030022019413e805f00d2000c008806504fa014c110858304a62faca078f9d034e08cc859813d29a639f2097c0030022019413e812e80d3086c2b6870f0f4251cc7ce40658366014c0ec822700d20044001806501e207d4087820103c9052e09181190295080611e82512b763dd20fac069000606cc2518f7680cb00440018231023e01920f2cbb71eed0196001805f00c906ce02981d9044e01a400181e504f603c4a738123023206ca0f2c05303b2089c034800303ca539ca518e1a83cb0044001805f04620196987933f00ca02120ecc1e500d2000c00881d91eea09442dd41e5800601a419e81d983ca03c40ec41e5800608c408f8069046207d47ba81e525c6000c19f813b027a3c4c73c41f58022000c987856c83cb08c4001811f00d207d40f28f7e83eb01a42828f8283b3014c03480110866000c0ec8e7883bb2d340ed419985ca04cc557406980d2000c00882490bca5394180805280d300442538002803307c429c40118032000c0088051050d004600c8f9f00a60064008800300d2066400c801107c2188a034c003083a150425185db00d1006602981f5002216ac29b805303ea095c02880110006077400c820105324c94184803d246e327214cc1231fed080600881e51f3900660298221083a00620eec05304ae0144110800314220c240f281dd021e48dc14c8c9c83eb00440fa80530006080418080530a1e089c2f7853b00060b1c188833d82463dd2188c003005a01e402981ad07ce176c9dc9431295652fc3d08245088e120421f8bdd0c050806029850f044e17bc00183111eee176c100838886231ffc00141f5862207d402980030603047c08c8123046239f40c68f8683eb014c001833d0602047c08c812303ea08c2180c30100210cf6001802d021e004402985db295652fc21c84f7068e000c0169431048a0c047c74311802207947ce81e50006128c2a0933f0bb61c3c71187a1146e105c7f543018ba64c9417bc0012a49079600193252652000496d40118022000c02881e5050f0b847cf41e583ca0a1c08780530442000c17b8b490b5e3a8217bc1e500a60884001841d023e0b4e5ea82308533000c5088053083a08aa143c053000603f413dc11f046108ae12b839304422fac172851128160ffc332858a83cb0794001805304ae08ac2518fa08457014400180531c7a15042348a110bce08c472d83d728050796001822b0946014c07e82310006163c02292e30f1e0b4c3cf813b20be1e1c19e906526e6029c13981e48457014c07e823100a2000c2348e088333047c08c8123033208c2114c1231f25038e09982f705ca03c4aa8401182e600447cf40b1823e046411892ff1d5500460b98f7702e63e84008817301c62d3405841db8246046461f8f8c81c7014c11381db1c7a038ca73823081c7000c07192e30f421c3ca1c8201848a3e1a071c0e300a507e61228f9281c7143c2f740d1969a3f4a008c173002208c40718f9d1eee000c9c5879f20be4ac409d80d123aa39f20ccc1991d2907d674981999eea0636078843282e7528c0014011800600442348fa08023038c0b98f9d008a1e3c97187a10f3e1ea4387905f0e6e41941fb80032872047c2668299284a0042071c41d031a08c40cc86251f423f0c7c1800300a64e2c2fe87a1048a1df40718f928333066420c8e10833306640edc4191c11066620c81990bd638120ccc419000600b421194ab0f4210e438793410331038e07880e2833352cc6e3418d831a05cc7ce418d883a0ffc0c681731f4106360b984191c3617ac482417388d2000a0a5ce8b08663dd2008c00300a650e41228f8701a20c42001c00302e60114008805f0f1e052a0b9c05f1a161064001c01102e2000c02f8d7303f24c920a5c4151ad903f612b8513044217ec30292f1179e1a542d340118bbe004420a862c81cb12ccaea40e385ca04cc55780c5003e10e498482f6814711e47b8401180be35cc0a580e5046203f400880e300a6088c29d80a302e60f9ca45879f20be4ac409d823100be55cc8ea8d2282e7017c1f3847f2ae61272051d48b0f46434c3d0877d0f3e15dc2e6805f07ce05cc0c695491a1e364cab992ff014505cea4587a10aee017c1f38c592ae601ec05192ff02e50636029805f07ce08a4a6c8d0f1a0e4ea49f480df08721562008c051083a00440714173a6ee31aa072c0fd01ca017c0b98d6329161e7c82f805f2102342a0b9c05f1a3201146c082fb1a31039602f80e48297017c0a58045264a35ba0a5c58900be105c2e28d6c81fb05cc029814b01fa160c0d68199031a0a540ed84a10bbe00a49d4850906f21dec3cf954327d1076e0a580fd03b606620c6c0fd02960664020805f031a076e02f94911a1d066602981990a6e117a0ccc05f0b1201140c6c2fb1ac5052e07e805f0296066499394911b29052e029805f083a00d40a58257044206ec1ff818d291211220a5c14b03b6017c1f08d1683b7017c86d8d0a8333017c62c830918d9) (ReplayFast.packedGroup 6 0x17c7d2401d844200d400e859c81d700ec172813301d62ab2072c7a122760392100c12311fa423c8f641f5a5fe3742061c7750185077609181191b9502b62fd8ba6804346bc05680208357110c21d409d89fe0c0a032d4b3024a47540a8874a80bf017c0d5805f0832000c0ee8df9171a019402f8419000602746f28e35005e097420a8e4d1f16048425b847505ad077602f8065082a4d94001809d03ea027402f942f00be019412e85a5082a13dc9b281dd0e361df45798003197d0276032813500bf017c0018f9900ca027420c81a483eb3c2c7aa8ce1258640320eed2b10366000c13d8f16831b130ca80406580ca06340d5d3f70139034e08d8d2c80cb000c03281ab0006034c0328ccf1e7e009c0c691e9215a3bea032c415031a50bc03290ad03190196069818d00062e347c585611f62000c0328f2f1f32000c0fa8cbf040641f4173870709ee44ec30585a0831b063402f40d3831a000c0698d7b1e7e3f445c6802f215a3e2c77d8121254606ae20a8fe481a7034c85681dd083204ac20a80c10355077620a81dc83eb000c77541dd8006034c8568b8d0ac23e2c0ee81f5008a12c41b084591e1507d675d8f170a3240320f2c2d10e65034e0c680031aae364401781f508820fbc3bd80d31a8608fc20c8d1281a7000c0f280d283eb000c69684191a262f0411541b38282141a00fc50f04c2066400f8614831b000c0c68fd1239e49c43bd8119023e3a3c77d81e50365063620c818d00063e648e792710ef604643c38e0d222e079420a8eba831b000c0c68089023e49c47cc418d8832000c0fa818d0e1907d6a1c93a71e15063682f818d082a01140018b5f1e16498c806418d800606320f5c0a7024a48e20c6cb5f1c6905ce1da84cf0309052e25a8db081a7106442a8d12813b052c049800303ea086c04e84030426000c0698f99000605cc7c58123095a494c27b84ff244632b20b9c02d0006096c09981730402046464981eb031a39c2100c25b03ca1dec5d1853c83cb417c5da92b082e700b499f8c271379034e0018233120a3384785811f1f9a151493e409d843607d40018201043607d40b980cd0296000c0f280fd1f320114001802d04323e2c7178ac9013a10e427f94b3082a39c40698f668433000c12d90630266061c10c8273050a419438d877d241644b45e884390c3d07960f28233808a000c1198f8b0246494c27b84ff082a1694911823d1dae0bfc7b3423384b608cc82f92b1082a169409d84f71e26494c13d8bb2846700b4001870d0ef64dac0bd920b225a397c30c8ed6843707d40a580030436403c6d5803726ca097409a85a50b4e0b2c78c942f09ee19ec08784150581086e0fa821b026a017a10dc0031f32086c20181f50296000c119825d215250bc2d285a7021e13dc33d84151dd60b06001827b0e3644ec3be949507e200a4679427b808a000c9318a171d7508ce022800318d2350c014823f120a1c143bd8f02843707d40a5804500064d946c8821b1a8603f46ab920b0ef6417c9588415027636a48ea921d1a59086e00193651b2208fc3bd920b1aae095c10d8f8b024208cc38d84151b5211d425b82d0846701140018232847f0114001905f0467498c115c4151b51086e00193651b220114110822b17d604b427b8d2d142e1cac38d80052555084e055900e8403284480741f582e607a60018f7a83bb000c20c8e0c83b728f416641b38832387a0c6c4f90e161e1430441738366076c02f81e503ba000c0b98bcd1f1505ce001817308821fbc08c811f1d02063477541dba146076c0a541dd83ba07960018f9883bb000c91f8f2e83b742b40018f99000601147978eeb24161dec82f9263082a3ec20d9c0031f6505ce0018cbf1f32010422089f28297106420880031c1901ae035854f0be104be0eb8a3d01650346447888b0a922242032c23f1e5d017e0018d6a80a7413497f8ecc802309842d2400380a6019402f8253000600440d9810f025d017e02f80110366524400193110462136408c8e8b25fe0342032c00300be00440d9949126220774118405f800600440128173262208c41f6800300ca00440d9810f02964c441188025008205cc029805f03b61e8c86992f72256016c11e81fb01be56ec27541db8232043c2108a37095e076c1e5815b033a053c753414b8022000c9888231004a05cc1f68011000605cc20c81b3021e048c0a5932703ca3fe20a5c00300ca05cc0088053086206cc08781e5053100460b98011197502c60ce81a103d20b02032c173000601940588011023e048c1188cd71cba076a058c1b302e6019400880031996335c12285ba80d3048c65c40658022000c029806502e602c408f8119046201a401285730296037c2628f6e8163000c03281731db2004400184a7199501960328173021e0044001805f023e04641188069004a07940589019042617da0f2c00300a60984097d48509f101a663f922519210196008841d080204bc034806483b31a4422a41b39db2000a097c011083a10040018469046201a6099885680cb00440018231142632ea008c0030022019413e8053036608c491b80f1003606640ec806903ba04ba0ecc295017a08f41288c13294101a60ec806900ca06cc1188053246e0a5405e8003002209f404283890e1a178482f906504e61db48e88c3507a1076602981b30462)) (q (ReplayFast.packedGroup 6 0x84c110803504ae038c2c1805f063e01ac27b80bb24e60dd40e88a3d0b8e0d9400e418f8426095c2d280e30b06017c18f806b017649cc0c7819581b20adc2e3418f8b06017c18f806b01c60ef41ab4177886a17fc306869481c7105410990a30426063c02f8583063e01ac0bb819509be072419580e302c6076a071c32b01c6446c0d941c98656100c16c927302d60a020cac1772446084a0c7c21302ee4fd40e481bf02ee084c02f85a5047a09841db8391045606540c783b1152a2a5c2a68a0c845740a48189005194636820e4c58300be0c7c32f806a837f4be41094177882a160c02f831f00d6084c2cf84f7039205dc19581cb037e428c11986b1045506fe0df81770b06017c18f806b06560a240e484e502c62bf40edc1b3077106fe109858300be0c7c03581c9214606fc0ed422b83520b5c1c8422583520d0c1c841cd9846303460b8225167506fe02f8583063e01ac1098289214605dc0df868b039a0e0c0cc41cd8b060c7c27b836307110086010850c82ef160c02f831f00d607240e68177045506560ca83cc84670c448058f951f0a08946d3422b8b3e13940b181b3205e40e47c285eb054505de1ff817683b7167c27b834b045606a411983cd031e0eaa0bbc58300be0c7c03581c9039a076c0bb82fd0b160af20bbc1db0426160c02f831f00d600ec0e481cd051205dc15ed0391fbe3fec0c78308844b09148c941778782162c179817683b7017c2c1831f00d607242cf8289286e084c0e684f7044a076c31e42898b06017c18f806b0832072414482d901b249cc83685c68513160c02f831f00d607240e68403051249cc17e858b1f510a2620183bb05030c4481c41cda1ae432c17982f124e60a220e4c58300be0c7c03582130b3e073411082bd05020ffc0e44365984630e461d8baf167600b4a6d41c9844201449b281c8839b084c0e6858300be0c7c035832b214610641a6840306c90e26054850c86cb03641a7c905120e150c48141cd80be084c85184190806160c18f806b0b3e073218fc061186d01ae20a806a8433361c08c8e9a839b0af414081c9a136162c1a6406b80d616820bbc0f1272102ee17e83a1073a0862035c2130b4e095c130831f039a072402f823d04c60e4405d806b07fe01d448488cb228e0d3c1cd88da80d701ac10985a7063e072405d83ff00be05dc1e08c4282ef0f541e38213006a46bca6f40bb80be169c11e821304c6095c1308391039a06b42c180bb106a0ffc0bb431f8426169c12b831f2312168218fc5a10426169c130825704c608f402f84f7039a0e4420188891212232c105836524a60df48a08da08553100c48088e9111224142a582a91fbd0a961ff831e844b40a46d09031054a4012010c035044a06fc0109534863f00d4038831f235d0df66bc92531f9d0c86054837c839f0c8405491af039d0d5e20183bb069906567ed84bf1fb9063e2f485ed205101ae10990a3042601ac130823d06ae017c1db839304660e241e683b10d0223e449383df032a063c43381230236475469543cd9fb635e48828fce86d3005c557406b80d6168a119c4cb06d236748138c812001038e071822a83530f347c4406b86ae084c02f85110b4e08f413081c9076e0e4c27b8233069617a41d888f5111e06a418590c700d50ee681790391f0a17ac1dc43cd9ef209146b442898b8e106414442339fb635e47ef82331f9d0ee68178da72016533478a422b9b4e0ee411543b7a05e369c80590390bfa3e121dad0a304250e5629f8fa887273684818900519023fea105ccdf200a082c7e743919ff60e267c58d871fea17f47ba422ba05e369c81c8f9504560de20bbc9091196242c474866b0d7a05da1bcc12307110d8e59d8c2318720a9461d435ba05233bc818840920090d5e9d68212803b084c12b801c85df0bbc1a5434d9b4202ac802434b9f16361c7c68ff5054b00b4a0341b391de2494369892282c7058c79184b5099e3c5a09fc13f1c6e3c3409e8ea6827f06cc6f0813f1b990a8e5478a5b0546288214dd0c9129e074a0b1cf2302c63c7a14bc3b70536223c14b88be85370a9414d88808687291451d8343147d0cfe44482a512090c46188833f0da61b1c4a2433f927a1b0c4a042d7867e0b5a0b5c90502d624021a4c46b133226741a4899a868f00b486e43459d8607146d8433f867e0d2c1a2433f918e0d5c46c433d920a1b1c485431191ea23dc35f88fa81a303442c6854f0a9624ba184c3b1151902ee58580bb06920d6c46340d39f16048c069414b829636a2180c9cf0d7e274a17fc0a700763b6c06442ef913e232c1b1834b12121de446d41af807e2acc38c809681cb039451b4013835e004a175c11b0a590b9e01b8c2085af226444d8343113906360a0811d03190b4e08d87e083fb00fc84341af828a12cc975401387ca009c01f807b096628dc97587a10f46051c0a4877d21a64fa41f88ab3087e081c0fe81af00250416389908d0e6a1c343cb811f0282041482e42d18e661cc4394905f27050b36005925e8597090438442c18066444a155d37126421e7c0008808850b1fcc85d86ee84270a14109407380e60aaa142c05f1e5a017c81b8f9684f70bcc1ec423f95ea3a32082c45b020908ce016822b046616a490a4233805a4b4c115c5eb0799087e0a282b48437046c23c8441043d086686385c68427) (q (ReplayFast.packedGroup 6 0x44272816d1f160ecc0a583df0d022a4486a8a930d3e3eda0a5c4bd029505b65c6814b8296042400994931ad5052e0098f988213017c0098eea81d32e34074401380be004c2f686b709ce052a009c05f0d6e1394009814a81d30f7c12c8a8e8027017c08480110bae004c0bb818d0bae01440748cc7097e061421086710f4213dc89d816d08563632074c09329222e340744185897a352a0bbc5d71b3212f47ec40138bae06a40098d831c4e3c040a08b8d02ee3dd2009c5d7097e1adc00985d7097e06cc0e4818526ca346c6c6814102ef04840bb8514839312fc21087a10f3e44ec82f9497085638c20c2c4bf19ba31bc64283b30242097423a814103ca06120d9c1c903664d941898d1a839310843cf905f292e2e3468d41b3971a31ba009cbfd1a962f0c6f6936504ba11d4650801308423b7c3d08315249d06a671e8d991e223f640a0936519d243bc38f87350a2a2e347fc418d80063f8a084c05f0d6e139408484bf04d1042602f81090022063400884691de506367888fd900a24c44674410980be1adc27284bf0212248a0a5c4bf1245042602f86b709ca12fc00885e70212052c0c6802d01564c84780418d825e3c4471e8ff9031a05de3db8c4e829700440a580ab1e02047c096885c8297000c80441098212052c74b8e271f963c020a5c5e7015504267888e3d15ea3ab202fc05f02123ec2088c02d2861042602f809f80063e9a035c1192995017e0e4817702123e2c1d8809f00d6176434f805f0d6e00440888c8d0296137c0e841118bb21a7c7c584b50db220cc89d8c4f215a034a084c09f02ee072a04fc06b039205dc02f81b3013e3e2c1228c80813f176434f86b70022027c0a784b503520e9c084409f858e176434f86b7002212d47408be91f4a04644a0809f197e044491081c524a637a459341cb811e35aa0e4c05f02ee01ac7bd805108ea32fc07c8fa483673e640bbc06b00be1adc00885d702ee520486a809f0d5a10045538aa90d9a2a320bbc1cb00d505660018fce813f1acca288159013d01ae0f8806b097e17b435b862880d700447db805f00d600440bb81ad039207cc7ba81b3215a360a0f9c1f3005e42b410941f380a212fc0f981b319b907260e490ad1b3105de0088fa104163dd47a381772146360a0bbc68102ed082e049820b215a03a401482139b1a1a041b3420b80a212fc66381f388421e84387822922b101ae0088f830d6e004412d83cb030e514416286b70622199c03541db848a076a0f8c0111f6d07a614688be83b71d449d341d195aa520454741cf8bae563a0e6c5ed2b1d072e2eb94c083933d6c7fc8bd3211e14c20dfd43d051d06ce1258c808353137c56a419580063eba084c1290211063e5468aa70d862aaa0b5c3010da21b144f6413183d23de206cc681127d02ee7c580031f1102a615080bb072e02a205dc8f5053a22fa02fc0110835007609980f12b75004606c801d04264fdc287801100be02ea097c11f29e1042e84d829a81fb012c8fb40e58b0607ca071c07b021502ee05d8f9681b3084c218801c817706a45af8d6881530a7c458406b867a23a2010c50f0021007602f80e30b060c7c03580d9077a1ba41ff801d02d623fc2629028803b017c1ff80e30b060c7c03580d9077a0074344868f0cf6084c01d84150176063c01080a920524014818844101c9008627b8583063e008485181cc81b3105402f8583063e01ac071868f042603649fa801d035203f433d839103660ffc0b540fd81fa160c02f831f00d6038c346894c81fb10542c1805f063e01ac109801d01c603642d2823d27ea03f4347867b072206cc1ff938e81fb106410980d901fa00d42c1805f063e01ac07186db003a1a34a23866503ae0bcc1788a3d0c5d03f602f80d9003a0aa206cc21321460362046c08d0461036607e80d90426072c07184150b06017c18f806b0b3e13dc344868f06c60d2c85d818f00421aac2e383a305ad03f61ff805f0b060c7c035867b01c6084c20a84f70d1e0d2c0d9803b0d1202a402f8583063e01ac33d80e30426105400e84f70d1e0d2c0d9868906c6143407e859f025e0bf486381a9149a28042a28a4a825f167c2c1831f039e1de411240fd81c610542c1805f063e01ac2cf84f7003a1a3c201812f069623a419f835d06f900761da821304ae1694071813107ae160c02f831f00d61b7c1de82130d1213dc01d8415032a106407e836501c6160c02f831f00d61b7c109803b07a60f14344850d003a46bc19085c68263084c91184150426095ca018130836740a481890051b4205de23a802d0966048c9ed413181c606fc06c958d0426072c201858300be0c7c03584f704ae1a3c17740e38426428c071412f8806227a07ec583063e100c1a680a98782162c31e850d015207c2071c419082a160c02f831f00d6038c10981b301fa16941308b9105720e840bb85c681fb06cc109805f0b060c7c03580e301fa04c47d78035077a169411e826106160e4c059812f0a6a183486641b380be084c2c1831f00d6038c07e813109ee02ec1b181b30646008434583da8367160c02f831f00d6038c05d80fd09ee0d8c2cf8213054a04c61de8583063e100c483818f120206cc098832304720b645708395120506ce105854d205233bc36a8da0831f100c27b835b069e03641dd40fd8426095c0c780fd0b4a) (ReplayFast.packedGroup 6 0xa9699f92491ea90a8e81692712025099e07b8147082e3e2c0f882451c1a0214386905f21023e920a3c1471ef5068e1f28441034503a634283e708f2181c39c87890f6a03a20a3c1471ad5082e97f80d283eb0f3c10e4153a5fe3b0a0a3cfb91f6a099c0a380f682974bfc760412982a604a40ce4147882e051c105814b023207d2105c3cf09b6052c08c92ff1d82082c758414b89b6105c0a595530545052e1248085079e052c7db42a382520a347db82f513250a76809829d2001051e20b8f8b024609240a38084854313ec1814267882a03da10fc4171c1908760789416841709d42bb85cf008a4204390871b0d3a43f419286f0828f051c7db414b8e2a1fd43f5870d00f2301433d86f10d3a2074720840d1ba105267608eb11ba2154c75241478e1a417c38a87eb163a393c840902a81ef42b407b412588f211d4759410189720a9207ec02b28e103de011801104ce049407e8d7b1b0635f425c8b3101e204046869181271a35e410e80f705420a8c03e8d24820311d425c8d770202087c6924101a3aa04ec5078d7881fb099c0a381f704ce008c0088147024a03f42628db70bb65494000802f085235640808d1481fb099c0118147024a0044078814929a2460407e85690972052c2ed841f0f3e1e1ca928001005e48cc6aa414b9abe11d4220802f24324f7a0a4c4b908421e7c3c381491a36445c6d2414784ce35aa092c267004600440928f851af635dc6bf8d831afa12e4a6e87a122761df49058d4f00ca0d44220849b23d904961338d672ad2099c0a38023002204946db81631a2904960118267028e004409281498bb612e4a9280010852342a0a2c14b2a49049668d82b5024a051469a414784ce008c6d89569002236a46d7820b1a25040e2528149028e112c081420b9b2211046d585d50416355c27f892d0c26244a105cd9100ca0d44696820b1f150a9607b844f05470f9c23a87ab26ee1e243e183f50b621292133c26700063e5ca518266854303c401991d5116605440a68f4c824b03c401991d5024a52cc05388b302761904a2394ef23ca176c2f582b51cad099e7cc82a30542008c133911b088248941a24267809603c4a68918123ee15a42d282670b410a8eab482a19c1a3ec47cc802d03e63e9214fc12309d10a767e890811c690a6e9069426851f332404242899fce09a60018fe082b305647e8402384d2008c140c0031ef109fe0018d7884d3008c7bd42618b925002021c7530fea417c021425d80064494796422b8e862eb4219422585a2547a0c2c5770aa1008e0118f9f02fe008c08e8185044a09741158a370f421df496482b50282327a12ec225023a06140bf802304ba09846f59343088200b413f8d190242164a130c225023a061401183131de109760c2802304ba40dc310425d844a04740c28023206e0c4c76e4239800640dc7b14225823a06140118225146e1e843be92c9198908aea488c82844b04740c2817f0046089411580031e8a3e44723820b0467019475a422b823a061401190370c4240dc15a813b028a475473a4225830a008c112422980ca34ca112c0032946368a109c02f03e5082e169811b0f6a526a0f9c4412422445a0c2cfb50047008c0c281e580063e5a0f1c20d1ced06160f2802380463e62003c71b000e1d82035c3e500d608ea011cfa5023a05fc0118e0d25523baa011c11d08ea05fc01181851e8a3e2c3428441096206349ef81cba2d21ed20c2c1851c1a01ec02285750b0e011403d81ca830b078c0c28441123651e448941e381163cba0e5d1170aea48d407d4023823a07cc01181e303ee000c66f84b30395008e0f9811d03c6008c0fbc0031b1d008e2f28249000612cc23a9399294e0ce419881c70f4208c47a980231fea1c3c07882e51166021408c8ea283c707cc08e81e3039107ce6b595911f31079608e85e50fb9078e016833283a3009465d41cf80063eaa0e5c025066107260018d68838f048ca0282e88323071c0c841b3828254120d4c5770f5d063623a84b10d0a12320c2c44f1c8105dea1e94b482db04f4a8f416ba7be161c1c74163a686052e00082fa823b027c7d841118492529a084c02b09a60b2a021c2490b9e15dc13a823701aa41fc40e9081254a0abc2df81e30a5e010c1cc82ec81d3028c94a849281c74a94035c72301c5004e0098fb102221354084806b0026017c35b801109ca04742eb80e8823b135435b8fef0bda03a2088c01300be3bb2084c0131f62017c03581090022004c0888f9b02da35b2088c6b709ca13542ae8fee8213017c0358013002235147908efd1e1a0224088406b897a004c7d8814b00be1adc0b18013002204242eb806b1f1a04746c98121107a1e8489d844108b9047608e94cb005a3e6a035c0131ada004c02f86b702c61394035814b002204242eb816d1b26047c09689cc8297017c00980111a8a3c8478b81cf1e1901ae02f86b709ca058c009801100d6052c7c6838d02720ecc4e689b1290205ac4e9832707ba0e744c785b5021241020a5c01100be004c03586b702c6096c7d881090bae052c0b68d2f022a11e41068d1500a231ac0148421242a1e8427b913b258905b6016811f03ed052e2eb8d931d4e047c10681f71c6e00940288ce28213406ca518db680d71adc0b18d451e423c5c7868e5f005a175c03540138212130c009805f0d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x3aca0c6c56704d1046e0e48c0b013f072405281e5013e046c1898230823701ec1348031282a046c0c68f28841f1a7c6ba416b88e236ca0aec22104d210745ea411b88ea05aa06cc269083a0a5406c40a5814a10740f2817f02ba083c11a825d099a000c2f291150f4244ec87e8951023650b4715411b899a179488a87a1227643f44a8820d056a04eca16811a846b029420e81e502fe09a400282fd07d5083e0ae80a5083a07940bf820f0006387415a8e61047d083e052827e82bb029420e815d04d1046e00193131d3503660028ee6814b02943538269014a0b5c116853b03ca046c11882350a560bfc1348295092e015c1a0868502420bbc24280a70256489c3a1823d24ba20d419d80d912da27bc33485cd0bc2083ca2086a085df09a420e830105de18c208dc0a503ca40dc1348031282a3ca442a80511bde01ec08d8e6886032bd40018e6e85ff2dac79442d783ca0f8cae9841d0715029616b81f7014a09a402882fd898a000c13482311a224b8c57a84410f4234ac89d821f01ba361a179c4711b410b5e1f581f6843f04b410f40a583ee0f94001826900a234449b882b50f4204ec89d877d23aa029416b40c384d200cc078813305da2fb4061419f81e2067c8f142ef80fa046a10dd525005e354497f821a85db0a5405e803302ad0bae80480451c7906ae0d5882c8363043c3a18d3c82bb0014118415787962f5c09980f102ba055c00d81b085b339ac07f8f4085af181c69542d3850a137a00ec25300390b465c08fbe859f174c77742cd8086437a165c6830f9d0af62ed82fb000252aa0edc3af03b50ae60088fac856f4bfc69a421b84363482157c2ad27f61d842e085bf0cde13b43c942ad8c8a191c2e1428584b60a2c3478285189905ae262844107ca00bc281816b2a490a8e989813b056909a61518268831b11d4259868507ca11043ee818d260216149eb42a9865e318a153c0ab18d9046e22084c508f20f94342811b04364c042c280da854b11e417542a3a922079214ec13d24d24a4a145c3a722f21a3c1c04283883a008a134c0031979099e67a8e16848f174c6b7423980063eb20e3c251038d08aeae28614843f0b9417f419184563c4a0b2c12b1db5012e0258165032201b210cc5cf163a09d43f6875522e9082e3428503256a082c3c1840b2a1d082e9ae92b483e3048425b81f083eb0e6c1cf947a83e3050422b823a82a704cc0a941e9806a54d403641cd848a46120a9c0f102a506fe0f28f9881070924021808283370efc1bf83a517ad052613a8d728253200466a8d70816b06fc92140438e2a010c386405f848a1d440424005800a3de400180051ef5007e0018e0a800b02d4008800500be007c20b85ed00060a3445f8e0b04ea3eb200fc0b5000a017c10f80b50252428c6b580b5000a017c97f80f1025207c47cc8fa5005a01142a99081048a1c6c38e8f8b0e1e1e2c00f817b23923af2094d0ad016a001402f84170022066c97f81290291066e6898e352b0e37e2094c1291b22355c6ce814b805e019e0339080825304a4386871320be423414e90811d62046423c8441098e123a0a4cdaf02960a8a094c2a52492099a072c2750f310366167840b2846107a05ac0d91f0203647bb8149000a036407286b7016a3d1434b80050bc23d14ae08f74816b03640a480e5000a04a4a1b823d0d6e02d42f0841f0f4244ec87e877d0cfa0a2a094c14901b2001435b80b50bc23dd434b867f15a6137c20f87a10efa422410d859081b304a47cf8129029200142f680e503363d1435b869701b23e420cdc12904720522094c0e5000a066c0a48f450251066e0a4825d03c906561b881e882531adc34b812881cb05240ca8269032a3ddc0728149032a09fc0a480050336089c8ad823d003a42fa0cdd5711efd03960ca8f77029200142f0819501ca353c26882ac81cb052400285e101ca3d820cac1951f3e06540a48d71039a00120cac19503ca05220cac1490392052400285ed04923d820a4cf7b215a3ed46b580050cfa05220a9c2e506d105260a480050492178c35b803301e2054c0ca8ea50232501418741958bc6092401693a72252453c389415382664bfc05383372236137c320869315a505260028f8b0cfe178c00286b7227104a62f28283127d00168568129032a04a4002828081ef528c7ec40058252000c002801101ee105c0a48d111b4a058c6c741498252000c07b84db000a004420b80f125fe054c0fa85db04ea4ee417d95c90f4211f4000813b0e1e0914040810f0292066a0fac003294640220a9c0031c6639246e793b926fe1e820a4c3cf0431001600282810251001609480f702920014001903d25fe000c6d38eb90232129a002c0f109b604cc1e7819b02764bfc20b81530006368c75a8e470232131400289cd054e26c20a9c0f109b604cc1e7819b02764bfc20b80031ad21794001824903ea054c6e741f5800639fc002c11906b200141664153823213144e641498252000c0a48da31f224de4a1941498252000c07b81491b0e4bfc2f280031a56131499d80a2829304a407b92ff0292000c10c84a68293091c2f28378825342b47bd81291ad5051e067877a825307d40a380f7025204640a941298416136c1e78417025200440a4824106a2099a0a4c1190291099e08c8e70829704640a541f59f7203dc13384db03e9) (ReplayFast.packedGroup 6 0x481f42ab80023c6a152c0011b510a8e0008cf2853f0004670428380023092140c001185109fe000901084fb0004800426980024032131c00120290976000900e848f0004615423f8002404a11cc00119f108d60008fe48463000475e421b80023a92107c0011d0108360008ebe83ef000473841eb8002324a0f2c0011d1d078e0008f1883c300047d241db80023eca0e9c0011c19073e0008fb68393000467641ad800236720d3c001193506960008cce833f0004587419580023d9a0c6c0011959058e0008ed682bb000479741458002364208dc0011b55044e2e891bc816b12ec05a411180023baa084c001197d03de2e891be81cb081427f81e0818713fc10287df07e502ce6cb80e51a1d02361078d6c80c342dc88e40039ad60006001800100c1007e113872680031074134800100a2001400f8231011a176ca6681e4811b007c134800100a2000ca518fce803f1074134800100a2001404681c9082e007c2ed904e803f007c1348031295a01447ba841d082e42a40878c1d285e1074134800504623de416c802f25463df2046c41d04d200040288005003e08c426681f7006247fc8548417295a012c2708f77000623bc1d78ff48003000c0008e0a80c3107415c801e802700f48a14001883a007c008823904d2004c00080c3011a089c00f850f0006018413a85db1f2e076c2f78f8880c30184140408d803e004c85181c88003030c00084690119000600081630119000604680b30002007c009826300c2030c28c82e71d25000607b82fb0002174ca9240f78ba6007c009826300c2030c10682e71cf102ce04680f70ba6051405940f7811a0f940308013035a01ec00f85831afe2d0c9dc82750bb60af417d87a10f4e111421e80010fea0abc90a40b380c2358a046cf9d0ba60184049841d003e00440ca40618126018408d806103ca024c055806103ca00b400f801304ae09a4110841d00222bc427b80b280c3030c03080f7003e004c784867b04d24d945a4800302e2361c2208121011903de134801f26ca35bc03084c508421e843be862b04d2007c00982570442107400880b3a8b2074c28b94470165030e1188013003e09a420e8005002214dc0ae40138186004c001841d003e004481b8f648187107400f80111f42004e00980c3023e1ffc08440c3821240dc07b80c30bb6004c6a79371056a20a40cf41098186176c7bb80f78186174c049811304d20fe400f40c3831a030c0888013083a007c00880f7299a04220c6c0c3022206940d3818d206e030c009841d003e004415181e2834f030c08880130126107400f801104d236647ad820d222a00c475687a70abe1d4c7fc83712869069620e801f00223d1c81b8fd88213030c009841d003e00440848f5a8187069400994cd034a004c06181a50222004c79d8275055506960f294cf03ca1314212879f20be069417b907e834b079408880131a9e083415a819f9cc239aa088c111299e004c0cf94cd0221067e13481a7003d044603080131e56030e01585f280c304441344013802601840cf80c32946107400f80111e22176c77b40c38126004c06181a500c2107400f80111de60184167819f8026563c061cee700c3004c049841d04d2001403080c3023714ec089c0ab03c9030ea5180c281630f5c97895b90161030e20e801f00223e842e98f9c80c3004c061958f00c10366055800480c310742628629098a01840158f2a80c31074134800507ae007c2c1806100221c24a65823d021e4bc4142829f0c2246ec8ea40c38026528c20e8269000a030c5f082ec81873cac08984608027030c1188269003e107400293650022036408d8013020336646af8db7005e07cc6d2401384d21074002801f26ca004c6ba841d04d2001400f8cb526ca024c008876d19ea35940cf8101005e10741348005045a007c65a9365006603c48a481eb003648e4087852d054a11d46974101883a09a4002801f26ca01ec6ac81011aa9067e20e8269000a007c9b2821a823709a400f841d000a4d9400882471ae50366134801f083a00149b2801101b2067c6af802f023636f465a81cf1b19046e134801f083a00149b280110bce370c1eb84db046a046c6c64235805e09a400f841d000a4d9400881cf854a0ada0cfc41d04d2007c00293650126175c0e78d75083a09a4002822d003e00441eb84db0eda56e467a8269003e160c0308033033d073e2e9841d04d2007c30780048187030c1188269003e107400293650022073c0c68d98839f09a400f841d000a4d940e794cf043701ec6c781011b25073e6aa847b1ab1069e9b28d4c8237313434786350fe5030e11880c3023603620c6c41d003e0044a678d5e823710741348005003e32d49b2821a822315ac00f40c384d2107400283ff0186107400f8269000a4d9410d80d984d2007c20e800526ca07da00fc01f039d029609681a6813f00c4a0a401f813e17940528111003d027e00f81e504d21074446809f000609f470e40a5803e07941188269083a0284002409f803e027cac2801f013e09242f294a701b1027e00f809f04d2107400280031f9e3be4abf8003178d027e00f809305c2079200fc01f014a0a0a00fc09f04d2014400f409f8392029404f818d023608c4260814104d20954028841d09c221d42428168831b02940e4809f023608c4001818d15ea)) (q (ReplayFast.packedGroup 6 0x13dc0fd81531c5a3fd205ad01f21b6401a000c0c300ba033405a80d902f200d403d85ab000a091c29b827d04fe01142bb92ff02ae086c05d800101d103660bc853b01b102d605a805c8187030c06780e51acd063e0a28c0705ad05e61fe835e819f0a5420780048187017406180ce82df11e469141038cf6567a07cc44107ca0e3c39c84fb0ef64b2415340cf80f64e8406780f91aee35e463083e525921dec82f878725fe4dcc692847903fa1ce207cc40f0446051420081ad05ae4b243bd878726e6147c97f82cf06e60bbc2878570819f103c0a281ad02360b5c59e94268187017405a82272b7a000a05ac40f01634d4c002409d822e092415a408b88ea12c40e340778aee1724128917280df1374058406387ca01ec2bb830e80bb004c02e806100c63b9c77180890aa63ba2031c53b05c501860098d3880bb004c02e806100c60ae477740639dd20cbc77340619da63ccc016844107de1dec3c394271da901760098d371a8e34fc220802f07de1dec3c394271a81004e04e805d00ee018404580c300de11046038013016a0904924818500c61c4c27b908d198211d4258848d0cf6168466240b580de301c652401387fa004c79880d31e5901be13a806f1e56090408b8cba80df09d41fe95b700263d5c5e58bc91eba02d4736803323aa054403740c380c2030c06781df01cb301c62f40cf84ea359c220802f019e07cc6b440cfab6e0ff42d58b3f168236e42ec822f1532298c34e803300de0bc41ce84f3031d030e6ac8d5308ea12c46038c5d2b6e2cb416e8d548117017403b8d6301163ddc015821d1ef9022e0458f3a80c3018406180cf034a1104896877b20be4a9409d91d502f1030e07c844102de00bc0cf8475096207cc6d0802f07ca01ec10285d509fe06e41f9838f018603943bd857d0afe191c29285b70f2e040c254419f833e36ca0b7cd59096211d46aa8bc102de283a07ccd531b2612c46ca85d504ea16ac6c780f90a461374568849914cd01861038061005a473c3bd8787041208760f98f7884133faca138fdc811700b47a081f31e7901867ea8f3b1fa6022c7e784b1089e0184a13408b81163cea103cd7d1a9e35dc01781f31af107f62dc809683bf0b6c63240cf84822d7c9248bff0e1a033c80241799e66436c7a993d91cdd03e66ca8d8f1b360814a13852303bd01de207809c80274924386905f002641fa030c4750f121e3438787c717a612947ba869d0d3e3e1426e868f2b11017604e817900c214ec20780ab00ee07f47cd8cbb1f2e12c423a802b00ba520c19480f927e21e2406f94e927c107f67ab8cab1ea611d4258802501f24fc41948f5d0276037c26e91da835f0fec66f4061881e018410381af065e02ac103802b09fe14f43c2913f17a611047d3847509624f7c33d85a704b63e220d7cf9d040e00ac2d58f9b043a56c465d81fd04123fa438381af02461c3c139912f030e08f47ca8167298508761258f97096211d45e0821d141e1a7c09d91d51d5d092e07884b108ea13748ed813b141e3e5a103c1a5005a11041f78781211a3cc423a84b129361234091867b0b4e096c79441a59eae12c423a8f531782283c5da8e6c80c3092c1708f9d04c212c410380611f3e12c42bb824f09fa1724a3a92d50fd233ac3d986570d3e16b2030c3e30b5613741eb81a500c208f41618273022e339c12f85c91599081e25884750056081c13b9007201613f42e486570d3e19f40af8aa50dad09de97090250439081e07884b108ea13748ed8c750276283c1034261a03215dc12784fd0b92165c3f18787284e400a125c2e11e55081e80382611fe9069626e83d700c24bc20bcc09d1a9a05e42078d6d034a359c2ee8d68834b319c1098c6482f3103c03b80f1034a067c23a84b102f2081c34f8d69043b509c22787c4840f369c1aa8d9a82f312c423a84dd07ae476c0d0813b021e283c0bc8d8e83bf195c2aa41a59b2a0d341098db2833f367c1aa8d9282df2ed4690409d82220574001809d000a04c4924870d20be478408440ad834a067c17d8083056d02760ae8003052a033412e816f013a02b491481be815b14ec0ef8247015a1dd422084ff121d077e2d5810902660f2c019815705a6087204ec0bb0246092c04e81be82df14ec0ef405d805601ec5e9870d008a0f9c0b78713211a1c44869878720be092c0919057268a4f9402e91a700b609dc13c8501089a11442318529040e4df424a86f908ee0b2a197c045241e02aa187d0ff25690ae6773923f1dc5022e15c8feb1fe23f540458fde85730c3c15c432d9fd63f7c5e08e9284bb02ac0df41df84ba0b840ef432b856e028414f4327856a02840df41df83be09fa192cc2f0106407a187c24f09fa51d418787e31f9e0c863c3942685733f5c1aa8fe084bb097405082b8863f1044008427b96120e7413d4059804e00fc101805885b30b6479e4315868205c409e886d070e22c2189c24d061f172401784888617088c01a907507fa52eca5b842d009e135c28d859b0cba0cb2184cc6b18da16ac0b3810b01ee31c2181c63f1ad106162e7818481a7569484040018002034a180c00123810bd600082f485ff00045ca42fd80022e4a17dc00116190bde0008dae85df00046d642ed80023c7216bc00118d10b3e0008d2c857b00046d842b98002411215bc00119ed0ad60008fb4855f) (ReplayFast.packedGroup 6 0x3e5c86d8f9c80d300a47bb4061800a0a7a014c171012600e403f8013000e095c014803f00c24b243bd878520be1c2c82b92bb2255018600385ab00c200040b88093007201fc00982570052015c21895b102ce042c01d8295019a01a41e5959f05ca04cc0c38bcf10920c443488455042a0e8c61a80f280d3001c0b88093007201fc00980610052015c21895b1004a000412b810b00d216ac0b3808d01021c4c8468fa30a623e1a046c123053203dc7ca4077a42647b2034d01702264072030c0390052009401f8171012601fc009803b000e06fc96487ff0f0a043c091870b0176016cacf82e501be0762014c00702e2024c01c807f0026095c00085ab00c200a421895b10216059c03b802d0882023423a84b127be040c23a802d00d24d5a046ccfb022633fa03bcce519d603dc671406182e2024c01c807f0026001c2d58077021100e60038039011a01848518d63180e359a046c00700c2428c62f8061000e428c00080651ada35a45e08d228073001c00085ab0072015c04e80610d4e095c21895b10216059c6b78d75011a0c6a04ec007026a000a01cc0070002024c2d5803900c21a9c12b8431005256c4184406182e2024c85680608073001c0b880930b5600e400982d700ef14dc0584039a6ca0422014c2570442500c15f83c3246e013c149401dab6e0ff4287822722961c9c83b85a0800f42b4003801d005200e46038cc4807300747c080070072024c1704039803a35c2014c01d02e2024c0098007000200e42208029005a01dc25881f3038a08ca03bcfed01ca40ca014c01d000236d40b880930052004a01cc01d02e2024c009800700020b846da80299b462f04114401d800e0f94000807b0aee007401c8029005a01dca3b81f30e1a1dec9f192c9199901de0168f7d180e01da014c007003a00e4220857707ca00a4000807b013a11d425894770ebe4c043bd87f50cf619f434292c918e2318c63084dd079e56cc40e409d98d6301c6be4077962a2c44041406f80023df201cc01d000e15dc0b8809300260f9403d84410072088c5e7806f096251dc16a877b0d0a4b24154406f800e02840008d6c8073024c0b88007014200742bb80130052000403d80f908ea36cc0b584fb0b921e0c3f5815f0b2a36e4342806f1f19007600381710126004c0148001007205e42bb83e500f6007423a94770ec61dec3c58471222e368406c8fde803b007406c80930b56155c10487890efa4e9201cc0070aee05c4049801307ca00a4000807b0b56028404e801d08ea51dc3b1877b0f16445c179401d9b3e36cc14d816a800f42b47cf8039000e007465d8f7704ea092408b4007800e05c40498013003a00041118bcf0072027c01280770d2e02cc23a84b1038e570c7ca40b39f1a569c80e409f800206bc671407787ae4bc4161823d028500e62bb801d000201ec6c98c650576363a003c577003a000401c80071976030c7bb400780f6364c6328d771b2a11d48f08007042100e60b88093002600a401c83cb04a601bc099959f05ca212433b86930c7218dc115406f84a601ba01cc0770aee05c404980130052000403d85ab1b26365423a84b10b9200e4129806f1b36042c33e869f0cae1b5c419876110824354421406f852a0334099806e807317240008d93096211d42bb802900f6151c6c280391b361a5c34f86570dae20cc41f8760807311d42bb84dd07ae2a3c41d94770fc61ed42cc835d09210076856802902e2024c009801d00723f5c07880b507fa52da01cc1710126004c0148179003a05c404980130002027c7cd847501aa00e204fcd8f1b2a02cc6bb401d82e2024c00980290b56027400e8f9e813b088401a95b707fa027200ec1710126004c110801d013e01de2bb800100f6049c23a84b1031a0ba43de87b50fd6521c03b8fa8831b3fd49708ff6824f3e348019017284e43a403b409f8aee024c000807b1b26363c5c48574813b52ec83a914b009e166c28d40399faa4b847e74029837e027c0148039056e301c14440398002067c1f2807b0aee51dc3bd92c9021100a604e818d0072027c0df84410002049c8fc94150602043c05d8195055e0adc258802926ad067e11a8c070545063604f81bf056a11041f2800100f615dc08e847528ee018c3bd92c90319027e04e80051816027a0cac07b0aee1a140d1409f800a027404f80bb037e000403d82b508820f942bb86850236065425882d48237140c95a824d2ab9027608d8295000a067c04e818e833f09fc0a2828105060b3414f411b833e04c408d83e5012600040d282e1054a0bbc23a92c90aee06f43bd41a586560b5a08dc3e502e2024c009800100f600140d282a505de11d425884410aee06f416a877b0cfa1a1423882bd01761f9408d41a585c200120cfc159064e0512070cb1d0d0a03820c8cb1d056900068568000818700941088c31064900062078001018606fc6038108813b00b413a8295013a02b2061c1710126030c0df802d088244b43c2913f032205ec97f81e4832305c404981bf01861104896877b0f0e02aca1381e08003024c0b890ad0001012e1bb804a82af04b40c840c1825603020a9c24d0415008e0088022828f0a546c54129852a04a2074c31f0a15033e1f2838e8003033c00040e5828e473a06cc02d046e092427d8553187a310404140d58aee08dc06a85cf224e))) (q (q (ReplayFast.packedGroup 6 0xe401e800700c2087c02d406180c200e202bc47500d500f601e80290aee00e400984c90882007402b8c5b15ee2bec0394057802600e402b802908821324003809304ea0f942d580a7025a0cdc031810702760a340718853117222d424184d714da230a031c01300ae00a42208185012600040ab801318ba01c4657403d800e004c014803d0aee00e413a85ab012613242208219003a02ec03182cf05fa0bfc039c02d0105018e10f8058807b0b5c01680ac8073001c014805f0072004c66992510a3204ac74a40398072017c207803d021e00a4009800724a2334423a84410242018c7ba942b194d00f6014844100f6001c014857700e60f94009807523fe494411e812b026e3dd403f803d065a13ec40f8125019d00f600383fd296e305406f803d24d63df203fc029000e054c16c4075a5363342039c3e5046a110494d405f800e358c021d4930053010c0df805f00ea00a45c68275000e00042d5809309920a3445c84d70c3601ca03ac0290086017c009800700022e3413a85ab012601d4928812b051a04fc0b4886c80eb335c0f88ce280e70f7c458405f837e010c0148013099201cc02f80810051017e287805f18ca089c2f78d8503e2103c6c9405f8a1e00ec65d822707fa17bc02f8f8680e7359c014811f1f2e01cc795405f84ea091402f9439007a0c5a038c11f0992050411d8b8100e21c7c39a845a80e7062c07e4071828205dc11d405f823e0ebc122805f28721c5438987530e6a01ca021c0290026010c0388ce724a2043c09581371d563e4409e847909920892038c0430052004c10c85cf1976494409581371d3204f423c883901c501be3f887f70fea1c3c3aa934b259a0212021cd6700523e7c12485cf04ea50e438a870d0fea417c1569081183e010a030c275000e16ac049828d04da04a444b40578432318c5818b0700ad017609e951b252e4a9202dc09304ea16ac02cc28d0386035a02bc249008650e2009c0010026015c02a401382fa004a02bcc07002501560038ee28027000477380550052478438f87350026466c0ea40558052039c02c8f2a8027004c6b34039800e04c2009c00700020c740098ef68053001c7bb401384ea022408b4007802600e40038029292632ea01cc029063a001a01ac0e709920aca009c057002600d404985ab00aa0a5405e8257007101560038093050d00d602a8035000e00a404985ab023e016c29d830b07fa52eca5b803d01be49ac0558f9a80b7001c01485771ab6160c110809308da524c2e48e7d224e02947c34055800e00a4026d493037d004e0038093009a018402e80070052047c264805b045a0ff403a80df002600ac985870d0e26417c39a8189075a0b0c1398097007a00cca5d4013800e00a402d83fd045a01d406f842d0992047c0098055081e03a411e94390e261cd40c081411e610156003809301563d62009c3fd045a01d477a8ba1052a02f4003802900fe024c2d585830aee356c01986fb01da015413780131cd1018602680070126097202ec0ab1975016e003809308d90136003802900b600ac02684ff2979016e003802929263caa026c00700524c2c38683211f2d00a6000802901260b8c0034029800e013403f809300ba00ec000802904ae3b9c29d802500ae16ac20281bb1dd2535c83c87890a3a16ca02ac2bf058a0e74133404d800e16ac049800100fe01740148257052a033464c8039807608840264029800e024c00082e11dcd001e02a800f00aa001c01c80e7099205f4014942f043500e601c800f00d10156003803902fa359a014c1150539001e02d86a718be024c02d82950052031c2d580350442001c12b804d858a0afc1ce8cf505260c1402a940a800f018402d8221006a01bc35382950052031c00085ab000e0c2c1fe94bb296e2e842168ef5009e013407a84e30df642941618183074604346b492a90a3234ba003c05b044201bc35380290a3201c400380a51ac901c602d80290d4e01bc6b8812109921a145df80da800f34cc69880071a5501be02d86a70071018602d8029000601a403084c904aa4d948fc810f0a3204ac5b5820d016e02ec34284f701b501a6000811080b701a4007802900b601a462f8295018e00042d583fd045a00cc21680751dea01c406f80f50df6013c28d865321f2023420780e90b42138c05f825b254e1adc16181b107460ea4a7d83491aa201bc1098d86811b024c220805d0992023401789532399023628c8d21002607d48ef406f9bfa3e52034c0290002000c2208069021211049b28b6b017604840ae8153056901a60b181a726ca0aac5b5857701761a1408d405b80b6003c0148d6f1a9a482c3bd8787284e35a202dc0290002016c16b81a700c31464a1781ea80b70004001936516d602ec02d84c902420ad4ae9819680b7058c155831303c500e60008d38805306fc0078d66803b045409e855b2a35004e0968742800f05bc9704001812605c4003803900fe004c014801d005a1104000803f2592301c3f7878502461c2c7ba912b00b607ec06f82b08003007401c802d000207cc65e801d007200b400081f30962024c0b8807f0026110403281c51cfd00060008039003a01840728fa680c300a4037401d8052024c00085ab06e2007482b871d0f163e6ca418f96803b32ec0b88093007201fc01480610026001c00e80690103) (ReplayFast.packedGroup 6 0x40ec0f980310fdd00de01a95910022028401683e50026000403d8fe30882473c0f9877b0f023fbc84692ff1d2e046423c8347268e124a01ac013007900a60098028806304640294013863e004c017d0ad0021008e5e9908f05d1007607d82c8803703c401d813301d60b940cc837b018a115400d87750c72066c0f440138822004c0df401582664d32009c00300260ad4ac881308027000c1938011802210440094011802200047794013822200460118011002600040498031003a00540178b8d001e331c0be8ff91fb213241d78371282500c60118011002600bc9b28b8d000200c47ec8ff9075e016a018c0010a323a22017c011004600040188ead005e3662018c00100b21ffc00085191a69008e18f8012802b00040214011802a0044000809300ae073a00ec001047e05f411c4015803a103c008801500ce047c008802d00021104943807720690076008800105ee524c11f4011802600440498057082a007402e8302803b4aa46b494931f2d004e00080130046017c01a803700c200747e384c9000200c4021cc9702fa3ab200ec0130046017c01a801d006e01840009251021e132402a80431d990156264803100a901860008ffd2552018a01bc05f081e007401b812b0122024c060405b81260a3475683710629007602f840f006a008c009800100c20734097805b00d2007482640698002132404287130e6a42348a8814101ba110480d40619b8236340d98db6806b2c7c01a405580023a2201ac4c90002004c011803500be0164030805500d23adc9388eac80ab00046e08d351b4a04f4954887500aa36dc26b8dc280c3008c01a800100b2004c09d803d00c201a6243802e80c33b3475b8249051d016608a811f1a6900d609690a9006a10cc096802300260a54049826b03860164428811f029100d609680a70046004c14a809300d24f047a18291006a041c0b090a70eba02a201ac0930046004c14a806927823d0c148812d00022eb403094d3087200d41688148806b00044368853028205d46db803519f9018614a826b03860184435406981da029c096934f0066024c873802300260a540348775051a1d0c10f830704d606d414b4069806604b40538013052a534c064843706da0dbc0e18851052a070c450848b1151019e000901b25524022030c1411f7d005600080151b6d017e0008023039d01767cd92871f4d016ea1c81051f19008e208802280ab045421387b702e5010e09e8479044900c605187b702d9008e20a8013052a008a00ec105287100569548da4802700740008043002600546c1942f0a323a5a00ac013082204c2009c01d0086015402d800f002650bc28c820c80271104264800f16d602ec06e87b90efe11c43cd87b50f0e04840a986850a32036c27b80130462159cae94013801e132411680150ade147c009401596d6003c018865308e6037c036801b00ba095400a405d83ee51148ca405b803a00046b9801d0822000a02ac17d00aa003c084405582fa317a021cf77037e003c00e8d66807b00046b940399032034200ed493003900be000858f2011007600e8411005300047d0401d837e024c170813080274dcc0f04007839e00060008007003a00a400992511dce043c774804506c2103c7764013800e004c0008c988053001c034401d803a001c0008d39000e00040448b5f1dcd00760008055000f010c00e802f171a00a400380010b56024c2648441051a016c02f827500ba0184928810f214600e401e8e7302963aca030c0290882132402f805d0086004c645405f808600a400385191cf1016e003802908821324021813100ba083a021c01d005e001c00085ab01260a3402b82f50992010a02bc2e7081e0302021c12b171a02ec090898f09c212ac989402f80be00a4264844100ba010c691804300ae00a402f805b043e353401780671ad1016e021801318bd015e02f84c90052110402e8275000e00042d5809300ae34f409c803d00b634bc1678d27075e0a344c7806b1311016e2648029088201740308e7a80af132402f8275000e00042d580930086015c146805b0072010c6b6406f87ca4ab202dc0d303e2361a02bc05f008600a422084c904ea001c00085ab0126063c05d8033075e048414688b5117222c442980b903ea064c42283d911820c8c232806d21c622da01ec14129364a5c04c403980de22e426b8258803b015c00e803904ea00a400380010b56024c264844100ba00f402d8071041a50b47c8828d075e07c40378ec480e3164c09582750b56024c090828d02ca263202dc03d00ae001c5384057803a00e401484c908820174743805b00ae00f400e8071043e3e42038c0290882132400e803904ea001c00085ab01260d041d781f100c236d4146806f917222c4035c4d707bd016e01c84c90052110402e801d00b634cc0728eb480b7001c2d58093051a001c01c8275007a007402d8f91025a0dac1358971023e35c202dc03904ea001c00085ab01260d041d78271028e016a030c1210fdd016e44e827b112d015e00e802929260bba01ec01d0026331200ec03d005200e42bb80130992110400e8057030a086402d806124a204ac09b8e7a80c30184a168063881e3e32030c40f195d016e10c80bb285a057201ec029007215dc2648441003a00f469185cf0aee09d4016824900de16f45c38082807b)) (q (ReplayFast.packedGroup 6 0x1fc02c84b10022072c0514013809e030c013801300aa1104007808b00fd015602a8123159201fa02ac0870e221c4c3bf908d259247b40074051800a00a40328179006a000415080ac809f02dc01ec441007a2b22024d493013100f6061804a807700ec01e8055010a00240314047805a013c16081e703de11045af823d22920afc024402d805a110401f807724e2011a01fc119000a027405f80bd0012028201ac05f007e00d4028800900ad012604680490109017600680ab0105014e0028066801f001402e400b8016003a017c005008900960028f8c80170204012800b0106009c04c84750aee00ba012c0270016020c025800f08ea0094258809925920d4c3c2867b227e0be2024c0891591011e002806880170204006800b0095009e084841300a5004e01681d0801300248e7400f800a0182001c419000500162078415000900361e490ad00da00a4a17840f00c2099404d806b01fe02a2005c029000f002c009800f0486001c0138203008e41bc3f390d30e7a06dc006916c808f140c04c4007800e014a007c00f00e5004e00580070026011c024806f012a553404f406f8092001c009804700161a9c03a954d014901260038013008e002c02486a714de01d47ba81210992085a024c049002750bc003805300de026400580c100264af405740138026002a037d42d012501260078096808f02d43538090801742b403640078052494408790ad026e04ac007800b0882001c03d8e5f011a11e4070400b80b201fc056807507ce4a7a003c4c90aee110400580a5000e02ba005c07d08f201ba004c44f088212c423a877b0f021e1c3cb87b1211a48cc1fa943b094a11bcaa0848d0012002c0238049073219ac30e8319290e0fa43b284ef0bf1030e1248072800300040ee40c18002158a05fc001169d02f60008b52817700045b940b980022d9a05bc0011c7502d60008c7a816700045b840b180022dba057c0011b9502b60008dcc815300046e340a580023722050c0011b9d027e0008dc4813b00046e9409b8002381a04cc0011c11025e0008df0812b00046fa4093800237ba048c00118ed023e0008b5c811b00046ee408580023782041c0011a1502060008e1480ff0004714407b8002377a03ac0011c3501ce0008e0480e30004708406d8002376a035c0011c1501a60008e4280cf000471040638002379a030c0011c1d017e0008e5080bb000471b405b8002387202cc0011c65015e0008e4480ab00046f14053800231e2028c0011c7101360008df6809700047094045800237ea021c00116c900fe0008b7c807b00045ac403b80022d5201bc00116d900d60008b78806300045ad400580020012014c00103a5007603c8087089e12c423a870d0e261e5ca43908d287612942bc857b23da0c34248839903564cc200cc4f50031004609181c0800f03748918b1c800b074c001c005000642b40f080af039d000e002800300520044003811f0ffe0072017c07907ca43fc964402985ee02bc0d6401180a208e405781c8800f07b417640038022001c09983cb0006053c97f82d30339000e00381330796000c0a2821b0232105c11f825b050a0a2c26f826922364d54131400382660f2c2208003041e071425784b102b60472003c00700230c9c0014007817648940e78051000e10c40df805102124b243bd878703b6535c0f04007837e04249648785227e000c107815502b900160028007002204445c6804d00050076012930d0e22434c838827c802304c405d8111075e1324008801d0066000c8ff84172152138402588ee803b04440df80bb0212004e8cd91552591004609881bf179a02ea002c005000f05fc0df4005802200140478002800b0044003800502120d440099225041d004e0128479023205ec3ff870d0e221c4c131878721a64234263848f234e09f2008c011017600740e781310176001400982b70aee173c893401381760734009401d82fe08fc0a2815904fe323458e821b0fc601f423c8d5d04f9004e0918025010e1c543f581908023004400990a30005004e05d81230ffe06fa008c007215a000a003c00502ba04c408480cb03c10006014801d000e009401f802f0026004400092c90ffe2d7c3c281230e16470c55980df03f600c401a803723163cda01bc001002600c47c14035856207e47ba4031800e007401292c90f0a1c2c55981fb0ef6417c5af823d293a0afa00ec013002200048568d72800f004c000801d19d2004c0038011215a0004637802d081e33f40f98cf0803b00c4003801300220004049801d006a00dc7ad8fd905d64924386905f012a04ec8ea8ead1a02103c80d4037806a00740038031081e11040168037225a1dec3c28787227e492401d4037802600047b681f31ec900d6003840f006900760038031002600042078035003a402401b901a803b0044003802f081e004c000802d088244b43bd87810f0a417c846913f003a01140f98f6d17a63e341e5818701362f5a00ec441005e001c2078013000240d47b28201003a3ff433d943e806b00c400890ad002600040804031802600046638011215a004c000801b00ca00d475087ff1f4100be0178030800f004c003401d87ca007201dc01300023f8c88b8fee806300c401440378026004400084b108ea2f045078bb51d5900c601a80130022000401680370882) (q (ReplayFast.packedGroup 4 0x7c2b8922d03ae005c00c400b800200340419587005d001e002853b00020034041800701560262003c02700160264007806b000e1e24a418052801f01ac2d580410002003404180050a76160c91080070e0e1e249d4919d290607fc0178021004a091456482df088a127a003c001001a020c387877d274e2eec29e40058002001418f800a800b00040068083000e05c404c802d00e22d7c0028033008e03c4a59838500ca475445987750c2600540a8814d288e006c01c8632800f0264000800d0106524c0084001809600040418029000e1044040400181320b84024804f0002004c013803d001e01d486f870d0f0e520c02c40138066030c00880f10026003c05d80b1016600dc03a809500b211d4258802300fe04cc00e8119015a029c19a801b269e06d48f1401d87ce00ac03c80fd0352007200dc13301e200cc05391d511660cd49a7814d1e9a478a009c011000a030c0238015002602e402180670012016a00ac04d008a023c01880088027110401480f10066140c95a80ef0f06043c091803f0fd60dec05391d5296622cc8f88151029a1dd45398f4d23c6068400a84dd1f290046002803a8003012402780c300022d7c0424001809e030c000801b004e565c04c4001800a013c0618029002601940bc8051006a000423c82a1001e) (ReplayFast.packedGroup 2 0x800308260006014841100d60014000800d0106026416391cf00121dec3c38500800b026400380050a7601740004007800e02640028029000201ac006808300a6002c20795b7250e00ea005c0070132001401483fd00660004005850f044e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31511 : (runProg 6 (evenMask 217) (s31511,get4 s31511 0) p31511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h74 h85 h98 h99 h103 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R (R Z7733 u98 98) u99 99),(R u1 Z3 1)⟩,⟨Z999,(R Z5317 u36 36),Z999,Z999⟩,⟨(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R Z6443 u21 21) u85 85),(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R (R Z1866 u98 98) u99 99) u108 108)⟩,⟨(R u121 Z2933 121),Z7093,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4785 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1181,Z5678,Z1181,Z1181⟩,⟨(R u46 Z2336 46),Z6744,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u46 Z3174 46),(R (R Z7324 u21 21) u85 85),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z642,(R (R (R Z4862 u8 8) u36 36) u72 72),Z642,Z642⟩,⟨(R u91 Z1389 91),Z5982,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2558,Z6878,Z2558,Z2558⟩,⟨Z3339,Z7432,Z3339,Z3339⟩⟩,⟨⟨(R Z799 u8 8),Z5099,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,Z6158,Z1550,Z1550⟩,⟨(R Z2722 u21 21),Z6979,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3637,(R (R Z7575 u21 21) u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3876,(R Z7765 u98 98),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1027,(R Z5399 u120 120),Z1027,Z1027⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z6534 u98 98) u99 99),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2949 57),Z7113,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z406,(R (R Z4804 u8 8) u72 72),Z406,Z406⟩,⟨Z1210,(R Z5776 u36 36),Z1210,Z1210⟩,⟨Z2395,Z6791,Z2395,Z2395⟩,⟨Z3232,Z7351,Z3232,Z3232⟩⟩,⟨⟨(R u46 Z687 46),(R (R Z4882 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1424 91),Z6040,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2597,Z6918,Z2597,Z2597⟩,⟨Z3388,Z7481,Z3388,Z3388⟩⟩,⟨⟨(R Z829 u72 72),(R Z5128 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1586 91),Z6295,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z7005 u99 99),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨Z3690,(R (R (R Z7595 u21 21) u85 85) u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4723,Z7810,(R u1 Z92 1)⟩,⟨Z1107,Z5445,Z1107,Z1107⟩,⟨(R u46 (R u44 Z2128 44) 46),(R Z6587 u99 99),(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,⟨(R u121 Z2982 121),(R Z7137 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4823 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5813 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2444,(R (R Z6813 u21 21) u85 85),Z2444,Z2444⟩,⟨Z3270,Z7375,Z3270,Z3270⟩⟩,⟨⟨Z733,(R (R (R Z4900 u8 8) u72 72) u120 120),Z733,Z733⟩,⟨Z1500,Z6084,Z1500,Z1500⟩,⟨Z2651,(R Z6937 u99 99),Z2651,Z2651⟩,⟨Z3508,Z7507,Z3508,Z3508⟩⟩,⟨⟨Z914,Z5159,Z914,Z914⟩,⟨Z1636,Z6340,Z1636,Z1636⟩,⟨(R Z2830 u39 39),Z7034,(R Z2830 u39 39),(R Z2830 u39 39)⟩,⟨Z3750,(R (R Z7627 u21 21) u85 85),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4763 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1139,Z5530,Z1139,Z1139⟩,⟨(R u44 Z2229 44),Z6719,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3100,Z7296,Z3100,Z3100⟩⟩,⟨⟨Z570,(R (R (R Z4845 u8 8) u72 72) u120 120),Z570,Z570⟩,⟨(R u74 Z1345 74),(R Z5863 u120 120),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2483 u108 108) u110 110),(R Z6840 u98 98),(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,⟨Z3297,Z7410,Z3297,Z3297⟩⟩,⟨⟨Z763,Z5076,Z763,Z763⟩,⟨Z1517,(R (R Z6118 u21 21) u85 85),Z1517,Z1517⟩,⟨Z2682,Z6958,Z2682,Z2682⟩,⟨Z3575,(R Z7535 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u27 Z941 27),Z5184,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1657,(R (R (R Z6412 u21 21) u85 85) u98 98),Z1657,Z1657⟩,⟨Z2873,(R Z7072 u98 98),Z2873,Z2873⟩,⟨Z3809,(R Z7657 u99 99),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R (R Z7739 u98 98) u99 99),(R u1 Z8 1)⟩,⟨Z1005,Z5354,Z1005,Z1005⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6457 u99 99),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u121 Z2937 121),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1195 u85 85),Z5705,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u46 Z2345 46),Z6765,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3186,(R (R Z7330 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1394,(R Z5993 u99 99),Z1394,Z1394⟩,⟨Z2563,Z6887,Z2563,Z2563⟩,⟨Z3353,Z7442,Z3353,Z3353⟩⟩,⟨⟨(R Z803 u8 8),Z5104,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),(R (R Z6242 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2758,Z6988,Z2758,Z2758⟩,⟨Z3644,(R (R (R Z7579 u21 21) u85 85) u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z7772 u99 99),(R u1 Z39 1)⟩,⟨Z1032,(R Z5408 u120 120),Z1032,Z1032⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6539 u98 98),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2953 57),(R Z7118 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4811 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1219,(R (R Z5784 u36 36) u120 120),Z1219,Z1219⟩,⟨(R Z2406 u39 39),Z6795,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3245,(R Z7358 u98 98),Z3245,Z3245⟩⟩,⟨⟨Z700,(R (R Z4888 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1428 91),Z6048,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2606,(R Z6922 u98 98),Z2606,Z2606⟩,⟨Z3443,(R (R Z7490 u21 21) u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z872 65),(R Z5134 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1596 91),Z6306,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7011,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,⟨Z3696,(R (R (R Z7601 u21 21) u85 85) u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4748 u8 8) u72 72),Z7843,(R u1 Z104 1)⟩,⟨Z1111,(R Z5467 u36 36),Z1111,Z1111⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6616,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7143 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4827 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5820,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R (R Z6817 u21 21) u85 85),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3275,Z7392,Z3275,Z3275⟩⟩,⟨⟨Z744,Z5021,Z744,Z744⟩,⟨Z1504,Z6090,Z1504,Z1504⟩,⟨Z2658,Z6943,Z2658,Z2658⟩,⟨Z3536,(R Z7512 u98 98),Z3536,Z3536⟩⟩,⟨⟨Z922,Z5171,Z922,Z922⟩,⟨Z1643,(R Z6362 u98 98),Z1643,Z1643⟩,⟨Z2860,Z7056,Z2860,Z2860⟩,⟨Z3756,(R (R Z7631 u21 21) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4767 u8 8) u72 72),Z182,Z182⟩,⟨(R Z1143 u85 85),Z5584,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2236 44),Z6723,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3105,(R (R Z7307 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1355,(R Z5869 u120 120),Z1355,Z1355⟩,⟨(R (R Z2487 u108 108) u110 110),(R Z6846 u98 98),(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,⟨Z3306,(R (R (R Z7414 u21 21) u85 85) u99 99),Z3306,Z3306⟩⟩,⟨⟨Z772,(R Z5084 u120 120),Z772,Z772⟩,⟨Z1526,Z6126,Z1526,Z1526⟩,⟨Z2689,(R (R (R Z6962 u21 21) u85 85) u99 99),Z2689,Z2689⟩,⟨Z3591,Z7542,Z3591,Z3591⟩⟩,⟨⟨(R u91 Z967 91),(R Z5189 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6419 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2877,Z7078,Z2877,Z2877⟩,⟨Z3814,Z7665,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R Z7745 u98 98),(R u1 Z16 1)⟩,⟨Z1014,(R Z5376 u36 36),Z1014,Z1014⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6490,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2941 121),(R (R Z7103 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4796 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1199,Z5736,Z1199,Z1199⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6769 u98 98),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3202,Z7338,Z3202,Z3202⟩⟩,⟨⟨Z673,(R (R Z4871 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1399 27),Z6009,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2585,(R Z6892 u99 99),Z2585,Z2585⟩,⟨Z3375,(R Z7451 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z815,Z5109,Z815,Z815⟩,⟨(R u27 Z1565 27),(R Z6254 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2768,(R Z6993 u98 98),Z2768,Z2768⟩,⟨Z3651,(R (R Z7585 u21 21) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R Z7787 u99 99),(R u65 Z62 65)⟩,⟨Z1036,(R Z5412 u120 120),Z1036,Z1036⟩,⟨Z2086,(R Z6555 u98 98),Z2086,Z2086⟩,⟨(R u121 Z2974 121),Z7126,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4815 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1227 u8 8),Z5796,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6803,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3260,(R Z7362 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4892 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1470,Z6056,Z1470,Z1470⟩,⟨(R Z2641 u99 99),Z6928,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3469,(R (R Z7496 u21 21) u85 85),Z3469,Z3469⟩⟩,⟨⟨Z896,Z5141,Z896,Z896⟩,⟨Z1621,Z6317,Z1621,Z1621⟩,⟨Z2811,Z7015,Z2811,Z2811⟩,⟨Z3727,(R (R Z7607 u21 21) u85 85),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4753 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,Z5474,Z1115,Z1115⟩,⟨(R u44 Z2179 44),Z6692,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7163,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5843 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2452 44),Z6824,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3281,Z7400,Z3281,Z3281⟩⟩,⟨⟨Z753,Z5033,Z753,Z753⟩,⟨Z1508,Z6106,Z1508,Z1508⟩,⟨(R Z2668 u36 36),Z6948,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3546,Z7519,Z3546,Z3546⟩⟩,⟨⟨Z930,Z5176,Z930,Z930⟩,⟨Z1649,Z6372,Z1649,Z1649⟩,⟨Z2864,Z7060,Z2864,Z2864⟩,⟨Z3780,(R Z7644 u98 98),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4775 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1147,(R Z5634 u120 120),Z1147,Z1147⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6730,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z3118 57),Z7312,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4853 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1379 91),(R Z5918 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2516 121),(R Z6854 u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3314 u120 120),(R (R Z7420 u21 21) u85 85),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z777,Z5088,Z777,Z777⟩,⟨Z1537,(R Z6131 u98 98),Z1537,Z1537⟩,⟨(R Z2696 u120 120),(R (R Z6968 u21 21) u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3614,Z7564,Z3614,Z3614⟩⟩,⟨⟨(R u91 Z977 91),Z5233,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6433 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2882,Z7083,Z2882,Z2882⟩,⟨Z3820,Z7682,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7760 u98 98),(R u65 Z22 65)⟩,⟨Z1021,Z5385,Z1021,Z1021⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6518,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z2945 121),Z7107,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4800 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1203,(R (R Z5757 u36 36) u120 120),Z1203,Z1203⟩,⟨Z2383,(R (R Z6780 u21 21) u85 85),Z2383,Z2383⟩,⟨(R Z3209 u110 110),(R Z7343 u98 98),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u46 Z680 46),(R (R Z4876 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1404 27),Z6016,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2591 u98 98),Z6898,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3382,Z7464,Z3382,Z3382⟩⟩,⟨⟨(R Z824 u72 72),Z5115,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1572 27),Z6280,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2777 u38 38),(R Z6999 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3666,(R (R (R Z7589 u21 21) u85 85) u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4035 u8 8) u72 72) u120 120),(R Z7793 u99 99),(R u65 Z67 65)⟩,⟨Z1040,Z5432,Z1040,Z1040⟩,⟨Z2117,(R Z6572 u99 99),Z2117,Z2117⟩,⟨(R u121 Z2978 121),(R Z7133 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4819 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1238,Z5808,Z1238,Z1238⟩,⟨(R u44 Z2440 44),(R (R Z6807 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3265,(R Z7369 u99 99),Z3265,Z3265⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4896 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1494 u85 85),(R Z6064 u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2646 u99 99),(R (R Z6933 u21 21) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3477,(R (R Z7500 u21 21) u85 85),Z3477,Z3477⟩⟩,⟨⟨Z907,(R Z5151 u36 36),Z907,Z907⟩,⟨Z1631,Z6336,Z1631,Z1631⟩,⟨Z2819,Z7030,Z2819,Z2819⟩,⟨Z3745,(R (R Z7611 u21 21) u85 85),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4759 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1135,Z5480,Z1135,Z1135⟩,⟨(R (R Z2221 u99 99) u108 108),Z6713,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u44 Z3072 44),Z7170,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4838 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,Z5854,Z1307,Z1307⟩,⟨Z2470,Z6835,Z2470,Z2470⟩,⟨Z3288,Z7406,Z3288,Z3288⟩⟩,⟨⟨Z758,Z5067,Z758,Z758⟩,⟨Z1512,Z6111,Z1512,Z1512⟩,⟨Z2675,Z6954,Z2675,Z2675⟩,⟨Z3568,(R Z7528 u98 98),Z3568,Z3568⟩⟩,⟨⟨Z934,Z5180,Z934,Z934⟩,⟨Z1653,(R (R Z6402 u21 21) u85 85),Z1653,Z1653⟩,⟨Z2868,Z7068,Z2868,Z2868⟩,⟨Z3789,(R Z7650 u98 98),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4781 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1168,(R Z5670 u36 36),Z1168,Z1168⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6735 u21 21) u85 85),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 Z3144 121),(R (R Z7320 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4857 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1384 91),Z5966,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2547,Z6861,Z2547,Z2547⟩,⟨Z3319,(R Z7425 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z783,Z5095,Z783,Z783⟩,⟨Z1542,Z6153,Z1542,Z1542⟩,⟨(R u37 Z2706 37),(R Z6973 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3620,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3620,Z3620⟩⟩,⟨⟨Z985,Z5283,Z985,Z985⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z6438 u21 21) u85 85),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u57 Z2929 57),Z7087,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3826,(R Z7695 u98 98),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R (R Z7736 u98 98) u99 99),(R u1 Z4 1)⟩,⟨Z1001,Z5318,Z1001,Z1001⟩,⟨(R (R Z1867 u98 98) u99 99),(R (R Z6444 u21 21) u85 85),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u121 Z2934 121),Z7094,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4786 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1182,Z5693,Z1182,Z1182⟩,⟨(R u46 Z2339 46),Z6745,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u46 Z3177 46),(R (R Z7327 u21 21) u85 85),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z643,(R (R (R Z4863 u8 8) u36 36) u72 72),Z643,Z643⟩,⟨(R u91 Z1390 91),Z5985,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2560,Z6880,Z2560,Z2560⟩,⟨Z3341,(R Z7434 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z800,Z5100,Z800,Z800⟩,⟨Z1551,Z6162,Z1551,Z1551⟩,⟨Z2753,Z6980,Z2753,Z2753⟩,⟨Z3639,(R (R Z7576 u21 21) u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7766 u98 98),Z35⟩,⟨Z1028,Z5403,Z1028,Z1028⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R Z6536 u98 98) u99 99),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2950 57),Z7114,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4806 u8 8) u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1212,(R (R Z5779 u36 36) u120 120),Z1212,Z1212⟩,⟨Z2401,Z6792,Z2401,Z2401⟩,⟨Z3233,(R (R Z7353 u98 98) u99 99),Z3233,Z3233⟩⟩,⟨⟨(R u46 Z691 46),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1425 91),Z6042,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2600,(R (R Z6919 u21 21) u85 85),Z2600,Z2600⟩,⟨Z3390,Z7482,Z3390,Z3390⟩⟩,⟨⟨(R Z852 u21 21),Z5129,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1590 91),(R (R Z6297 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2801 u117 117) u120 120),(R Z7006 u99 99),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,⟨Z3691,(R (R (R Z7596 u21 21) u85 85) u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4727,Z7811,(R u1 Z99 1)⟩,⟨Z1108,Z5452,Z1108,Z1108⟩,⟨(R u46 (R u44 Z2129 44) 46),(R Z6588 u99 99),(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7140 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4824 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5814,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2445,(R (R Z6814 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3271,Z7376,Z3271,Z3271⟩⟩,⟨⟨Z737,(R (R Z4901 u8 8) u72 72),Z737,Z737⟩,⟨Z1501,Z6085,Z1501,Z1501⟩,⟨Z2652,Z6938,Z2652,Z2652⟩,⟨Z3509,Z7508,Z3509,Z3509⟩⟩,⟨⟨Z918,Z5162,Z918,Z918⟩,⟨Z1640,Z6343,Z1640,Z1640⟩,⟨(R Z2831 u39 39),Z7036,(R Z2831 u39 39),(R Z2831 u39 39)⟩,⟨Z3752,(R (R Z7628 u21 21) u85 85),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z4764 u8 8) u72 72) u120 120),Z175,Z175⟩,⟨Z1140,(R (R Z5547 u36 36) u120 120),Z1140,Z1140⟩,⟨(R u44 Z2230 44),Z6720,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3101 u108 108),Z7299,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4846 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u74 Z1347 74),(R Z5864 u120 120),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z6843 u98 98),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3300,(R (R Z7411 u21 21) u85 85),Z3300,Z3300⟩⟩,⟨⟨Z764,(R Z5078 u36 36),Z764,Z764⟩,⟨Z1518,(R (R Z6120 u21 21) u85 85),Z1518,Z1518⟩,⟨Z2683,(R (R Z6959 u21 21) u85 85),Z2683,Z2683⟩,⟨Z3577,(R Z7536 u99 99),Z3577,Z3577⟩⟩,⟨⟨(R u27 Z945 27),Z5185,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1658,(R (R (R Z6414 u21 21) u85 85) u99 99),Z1658,Z1658⟩,⟨Z2874,(R Z7073 u99 99),Z2874,Z2874⟩,⟨Z3810,(R Z7658 u99 99),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R (R Z7740 u98 98) u99 99),(R u1 Z9 1)⟩,⟨Z1008,Z5361,Z1008,Z1008⟩,⟨(R u37 Z1885 37),(R Z6458 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2938 121),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4793 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1196 u85 85),Z5707,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u46 Z2348 46),(R (R Z6766 u21 21) u85 85),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3193,(R Z7333 u98 98),Z3193,Z3193⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1395 27),(R Z5994 u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2568,(R (R Z6888 u21 21) u85 85),Z2568,Z2568⟩,⟨Z3359,(R Z7445 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z804,(R Z5105 u36 36),Z804,Z804⟩,⟨(R u27 Z1558 27),Z6248,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2762,Z6989,Z2762,Z2762⟩,⟨Z3645,(R (R Z7580 u21 21) u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7773 u99 99),(R u1 Z41 1)⟩,⟨Z1033,Z5409,Z1033,Z1033⟩,⟨(R u103 Z2042 103),(R Z6540 u98 98),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u57 Z2954 57),(R Z7119 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4812 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1222 u8 8),(R (R Z5785 u36 36) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u103 Z2417 103),(R Z6796 u98 98),(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨Z3246,(R Z7359 u98 98),Z3246,Z3246⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4889 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1429 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2613,(R Z6923 u99 99),Z2613,Z2613⟩,⟨Z3446,(R (R (R Z7491 u21 21) u85 85) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R Z878 u85 85),Z5135,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1597 91),Z6308,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2806,Z7012,Z2806,Z2806⟩,⟨Z3697,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4749 u8 8) u72 72),Z7844,(R u65 Z115 65)⟩,⟨Z1112,(R Z5468 u36 36),Z1112,Z1112⟩,⟨(R u44 Z2171 44),Z6678,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7144 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5837,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2449 46),(R Z6819 u98 98),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3276,Z7393,Z3276,Z3276⟩⟩,⟨⟨Z747,Z5022,Z747,Z747⟩,⟨Z1505,Z6092,Z1505,Z1505⟩,⟨Z2660,Z6944,Z2660,Z2660⟩,⟨Z3540,(R Z7513 u99 99),Z3540,Z3540⟩⟩,⟨⟨Z924,Z5172,Z924,Z924⟩,⟨Z1646,(R Z6364 u98 98),Z1646,Z1646⟩,⟨Z2861,Z7057,Z2861,Z2861⟩,⟨Z3757,(R (R Z7632 u21 21) u85 85),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4769 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1144 u85 85),Z5586,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2239 44),Z6726,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3106 57),Z7308,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4850 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1364 27),(R Z5870 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2488,(R Z6847 u98 98),Z2488,Z2488⟩,⟨Z3309,(R (R Z7415 u21 21) u85 85),Z3309,Z3309⟩⟩,⟨⟨Z773,Z5085,Z773,Z773⟩,⟨Z1527,Z6128,Z1527,Z1527⟩,⟨Z2693,(R (R Z6963 u21 21) u85 85),Z2693,Z2693⟩,⟨Z3596,Z7544,Z3596,Z3596⟩⟩,⟨⟨(R u91 Z970 91),Z5190,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1732,(R (R Z6420 u21 21) u85 85),Z1732,Z1732⟩,⟨Z2878,Z7079,Z2878,Z2878⟩,⟨Z3816,Z7678,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R Z7746 u98 98),(R u1 Z18 1)⟩,⟨Z1015,(R Z5377 u36 36),Z1015,Z1015⟩,⟨(R u103 (R u101 Z1988 101) 103),(R Z6496 u98 98),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2942 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z300,(R (R Z4797 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1200 u85 85),Z5737,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6771,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R Z3205 u110 110),Z7339,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z674,(R (R (R Z4872 u8 8) u72 72) u120 120),Z674,Z674⟩,⟨(R u27 Z1401 27),Z6010,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2588 u98 98),Z6893,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3376,(R Z7453 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z816,(R Z5111 u120 120),Z816,Z816⟩,⟨(R u27 Z1566 27),Z6261,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2771,(R Z6996 u98 98),Z2771,Z2771⟩,⟨Z3661,(R (R Z7586 u21 21) u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3888,(R Z7788 u99 99),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1037,(R Z5413 u120 120),Z1037,Z1037⟩,⟨(R u121 Z2093 121),(R Z6556 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2975 121),(R (R Z7128 u98 98) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z491 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1228,Z5799,Z1228,Z1228⟩,⟨(R u46 Z2437 46),Z6804,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3262,(R Z7365 u99 99),Z3262,Z3262⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4893 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1473 u21 21),Z6058,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2642,Z6929,Z2642,Z2642⟩,⟨Z3470,(R (R Z7497 u21 21) u85 85),Z3470,Z3470⟩⟩,⟨⟨Z898,Z5146,Z898,Z898⟩,⟨Z1622,Z6319,Z1622,Z1622⟩,⟨Z2813,Z7027,Z2813,Z2813⟩,⟨Z3729,(R (R Z7608 u21 21) u85 85),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4754 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,Z5476,Z1132,Z1132⟩,⟨(R (R Z2217 u99 99) u108 108),Z6696,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨Z3052,Z7165,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4835 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5848 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2453 44),Z6826,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3282,(R Z7401 u98 98),Z3282,Z3282⟩⟩,⟨⟨Z754,Z5039,Z754,Z754⟩,⟨Z1509,Z6107,Z1509,Z1509⟩,⟨(R Z2670 u36 36),(R Z6949 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3550,(R (R Z7522 u98 98) u99 99),Z3550,Z3550⟩⟩,⟨⟨Z931,Z5177,Z931,Z931⟩,⟨Z1650,Z6386,Z1650,Z1650⟩,⟨Z2865,Z7063,Z2865,Z2865⟩,⟨Z3784,(R Z7647 u98 98),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z191,(R (R Z4776 u8 8) u72 72),Z191,Z191⟩,⟨Z1148,(R Z5659 u120 120),Z1148,Z1148⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6732,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z3123 57),Z7315,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4854 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1380 91),Z5954,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2523 121),Z6858,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3315 u120 120),(R (R Z7421 u21 21) u85 85),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z778,Z5090,Z778,Z778⟩,⟨Z1538,(R Z6132 u98 98),Z1538,Z1538⟩,⟨(R Z2698 u120 120),(R (R Z6969 u21 21) u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3615,Z7565,Z3615,Z3615⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z5273 u36 36) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),(R (R Z6434 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2884,Z7084,Z2884,Z2884⟩,⟨Z3823,Z7685,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7761 u98 98),(R u65 Z25 65)⟩,⟨Z1022,(R Z5386 u120 120),Z1022,Z1022⟩,⟨(R u103 (R Z2009 u99 99) 103),Z6520,(R u103 (R Z2009 u99 99) 103),(R u103 (R Z2009 u99 99) 103)⟩,⟨Z2946,(R Z7108 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4801 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1205,(R Z5763 u36 36),Z1205,Z1205⟩,⟨Z2388,Z6785,Z2388,Z2388⟩,⟨(R Z3210 u110 110),(R Z7344 u99 99),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u46 Z681 46),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1421 91),Z6018,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2592 u98 98),Z6899,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3384,Z7465,Z3384,Z3384⟩⟩,⟨⟨Z826,Z5116,Z826,Z826⟩,⟨(R u91 Z1580 91),Z6282,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2778 u38 38),(R Z7000 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3668,(R (R (R Z7592 u21 21) u85 85) u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4659 u120 120),(R Z7794 u99 99),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1041,(R Z5433 u36 36),Z1041,Z1041⟩,⟨(R u46 (R u44 Z2118 44) 46),(R Z6584 u99 99),(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 Z2979 121),(R Z7134 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4820 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1248 u72 72),Z5809,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2441 44),(R (R (R Z6808 u21 21) u85 85) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3266,Z7372,Z3266,Z3266⟩⟩,⟨⟨Z724,(R (R Z4897 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1495 u85 85),(R Z6068 u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2647,Z6934,Z2647,Z2647⟩,⟨Z3489,(R Z7502 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z910,(R Z5152 u36 36),Z910,Z910⟩,⟨Z1632,Z6337,Z1632,Z1632⟩,⟨Z2824,Z7031,Z2824,Z2824⟩,⟨Z3746,(R (R Z7623 u21 21) u85 85),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4760 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1136,(R Z5490 u120 120),Z1136,Z1136⟩,⟨(R u44 Z2224 44),Z6715,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3074,Z7172,Z3074,Z3074⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1329,Z5855,Z1329,Z1329⟩,⟨Z2471,Z6836,Z2471,Z2471⟩,⟨Z3291,Z7407,Z3291,Z3291⟩⟩,⟨⟨Z759,(R Z5069 u120 120),Z759,Z759⟩,⟨Z1513,Z6113,Z1513,Z1513⟩,⟨Z2676,Z6955,Z2676,Z2676⟩,⟨Z3570,(R Z7529 u98 98),Z3570,Z3570⟩⟩,⟨⟨Z935,Z5181,Z935,Z935⟩,⟨Z1654,(R (R Z6406 u21 21) u85 85),Z1654,Z1654⟩,⟨Z2869,(R (R Z7069 u21 21) u85 85),Z2869,Z2869⟩,⟨Z3792,(R Z7652 u99 99),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4782 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1170 u21 21),Z5674,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z2290 37),Z6736,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3158,(R (R Z7321 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z618,(R (R Z4858 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1385 91),Z5967,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2553,Z6874,Z2553,Z2553⟩,⟨Z3322,Z7426,Z3322,Z3322⟩⟩,⟨⟨Z784,Z5096,Z784,Z784⟩,⟨Z1547,Z6154,Z1547,Z1547⟩,⟨(R u37 Z2708 37),Z6974,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3632,(R (R Z7570 u21 21) u85 85),Z3632,Z3632⟩⟩,⟨⟨Z989,Z5305,Z989,Z989⟩,⟨(R Z1789 u36 36),(R (R Z6440 u21 21) u85 85),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2930 121),Z7090,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3828,(R Z7701 u99 99),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R (R Z7737 u98 98) u99 99),(R u1 Z5 1)⟩,⟨Z1002,Z5331,Z1002,Z1002⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R Z6446 u21 21) u85 85),(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4787 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1183,Z5700,Z1183,Z1183⟩,⟨(R u46 Z2341 46),Z6746,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u46 Z3178 46),(R (R Z7328 u21 21) u85 85),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z665 u69 69),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1391 91),Z5986,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2561,Z6881,Z2561,Z2561⟩,⟨Z3351,Z7440,Z3351,Z3351⟩⟩,⟨⟨(R Z801 u8 8),Z5101,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1552,Z6238,Z1552,Z1552⟩,⟨Z2754,(R Z6982 u98 98),Z2754,Z2754⟩,⟨Z3641,(R (R Z7577 u21 21) u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R Z7767 u98 98),(R u1 Z36 1)⟩,⟨Z1029,(R Z5404 u120 120),Z1029,Z1029⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z6537 u98 98),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z2951 57),Z7115,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1214,(R Z5780 u36 36),Z1214,Z1214⟩,⟨(R Z2403 u39 39),(R (R Z6793 u21 21) u85 85),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3234,(R Z7354 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4886 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1426 91),Z6044,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2601,Z6920,Z2601,Z2601⟩,⟨Z3403,Z7485,Z3403,Z3403⟩⟩,⟨⟨(R u65 Z859 65),Z5131,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),(R (R Z6298 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z7007 u99 99),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨Z3692,(R (R (R Z7597 u21 21) u85 85) u99 99),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4737 u8 8) u72 72),Z7812,(R u1 Z101 1)⟩,⟨Z1109,(R Z5454 u36 36),Z1109,Z1109⟩,⟨(R u44 Z2131 44),(R Z6590 u99 99),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7141 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4825 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5815,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u46 (R u44 Z2446 44) 46),(R (R Z6815 u21 21) u85 85),(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,⟨Z3272,Z7389,Z3272,Z3272⟩⟩,⟨⟨Z739,(R (R Z4902 u8 8) u72 72),Z739,Z739⟩,⟨Z1502,Z6086,Z1502,Z1502⟩,⟨Z2654,Z6941,Z2654,Z2654⟩,⟨Z3510,Z7509,Z3510,Z3510⟩⟩,⟨⟨Z920,Z5163,Z920,Z920⟩,⟨Z1641,(R (R Z6350 u21 21) u85 85),Z1641,Z1641⟩,⟨(R u103 Z2852 103),Z7054,(R u103 Z2852 103),(R u103 Z2852 103)⟩,⟨Z3753,(R (R Z7629 u21 21) u85 85),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4765 u8 8) u72 72),Z176,Z176⟩,⟨Z1141,Z5556,Z1141,Z1141⟩,⟨(R u44 Z2233 44),(R Z6721 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3102 u108 108),Z7303,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z582,(R (R Z4847 u8 8) u72 72),Z582,Z582⟩,⟨(R u74 Z1350 74),Z5866,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2485 u110 110),(R Z6844 u98 98),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3302,(R (R Z7412 u21 21) u85 85),Z3302,Z3302⟩⟩,⟨⟨Z765,Z5082,Z765,Z765⟩,⟨Z1519,Z6121,Z1519,Z1519⟩,⟨Z2687,(R (R Z6960 u21 21) u85 85),Z2687,Z2687⟩,⟨Z3579,(R Z7537 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u27 Z954 27),(R Z5187 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6417 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2875,Z7074,Z2875,Z2875⟩,⟨Z3811,Z7662,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R Z7743 u98 98),(R u1 Z10 1)⟩,⟨Z1011,(R Z5369 u120 120),Z1011,Z1011⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z6460 u99 99),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u121 Z2939 121),(R (R Z7099 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4794 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1197 u85 85),(R (R Z5713 u36 36) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6767,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3195,(R Z7334 u99 99),Z3195,Z3195⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4869 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1396 27),Z5997,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2574,Z6889,Z2574,Z2574⟩,⟨Z3372,(R Z7448 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z809,Z5106,Z809,Z809⟩,⟨(R u27 Z1560 27),Z6250,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2764,Z6990,Z2764,Z2764⟩,⟨Z3647,(R (R Z7583 u21 21) u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7774 u99 99),(R u1 Z42 1)⟩,⟨Z1034,Z5410,Z1034,Z1034⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z6550 u98 98),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u57 Z2955 57),Z7123,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4813 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1224 u8 8),Z5789,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2431 u109 109),Z6798,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3258,(R Z7360 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R u74 Z703 74),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1430 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2616,Z6924,Z2616,Z2616⟩,⟨Z3463,(R (R (R Z7492 u21 21) u85 85) u99 99),Z3463,Z3463⟩⟩,⟨⟨Z883,Z5136,Z883,Z883⟩,⟨Z1606,(R Z6313 u99 99),Z1606,Z1606⟩,⟨Z2807,Z7013,Z2807,Z2807⟩,⟨Z3725,(R (R (R Z7603 u21 21) u85 85) u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4750 u8 8) u72 72),Z7846,(R u65 Z116 65)⟩,⟨Z1113,(R (R Z5469 u36 36) u120 120),Z1113,Z1113⟩,⟨(R u44 Z2172 44),Z6689,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7147,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z512,(R (R Z4832 u8 8) u72 72),Z512,Z512⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5839 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 Z2450 46),(R Z6820 u99 99),(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3277,Z7395,Z3277,Z3277⟩⟩,⟨⟨Z751,Z5026,Z751,Z751⟩,⟨Z1506,Z6094,Z1506,Z1506⟩,⟨Z2662,(R (R Z6946 u21 21) u85 85),Z2662,Z2662⟩,⟨Z3542,Z7517,Z3542,Z3542⟩⟩,⟨⟨Z927,(R Z5174 u120 120),Z927,Z927⟩,⟨Z1647,(R Z6366 u99 99),Z1647,Z1647⟩,⟨Z2862,(R Z7058 u98 98),Z2862,Z2862⟩,⟨Z3763,Z7640,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4770 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1145 u85 85),Z5587,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2242 44),Z6727,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3112 57),(R Z7310 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4851 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1377 27),(R Z5871 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u57 Z2490 57),(R Z6848 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3311 u120 120),(R (R Z7418 u21 21) u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z774,Z5086,Z774,Z774⟩,⟨Z1531,(R Z6129 u98 98),Z1531,Z1531⟩,⟨(R Z2694 u120 120),(R (R Z6966 u21 21) u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3603,Z7559,Z3603,Z3603⟩⟩,⟨⟨(R u91 Z971 91),Z5191,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6430 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2879,Z7080,Z2879,Z2879⟩,⟨Z3817,Z7679,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R Z7747 u98 98),(R u65 Z19 65)⟩,⟨Z1016,(R (R Z5378 u36 36) u120 120),Z1016,Z1016⟩,⟨(R u103 (R u101 Z1998 101) 103),(R Z6497 u99 99),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2943 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4798 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1201,(R Z5739 u120 120),Z1201,Z1201⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6776,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R Z3207 u110 110),Z7340,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u46 Z675 46),(R (R Z4874 u8 8) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1402 27),Z6011,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2589,Z6896,Z2589,Z2589⟩,⟨Z3378,(R Z7460 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z819,Z5112,Z819,Z819⟩,⟨(R u27 Z1570 27),Z6263,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2774 u38 38),(R Z6997 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3663,(R (R Z7587 u21 21) u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3890,(R Z7789 u99 99),(R u65 Z64 65)⟩,⟨Z1038,Z5417,Z1038,Z1038⟩,⟨(R u121 Z2106 121),(R Z6568 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),(R Z7129 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4817 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1229,Z5805,Z1229,Z1229⟩,⟨(R u46 Z2438 46),Z6805,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3263,(R Z7367 u99 99),Z3263,Z3263⟩⟩,⟨⟨Z711,(R (R (R Z4894 u8 8) u72 72) u120 120),Z711,Z711⟩,⟨Z1476,Z6060,Z1476,Z1476⟩,⟨(R Z2644 u99 99),Z6930,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3472,(R (R Z7498 u21 21) u85 85),Z3472,Z3472⟩⟩,⟨⟨Z904,(R Z5148 u36 36),Z904,Z904⟩,⟨Z1626,Z6333,Z1626,Z1626⟩,⟨Z2815,Z7028,Z2815,Z2815⟩,⟨Z3742,(R (R Z7609 u21 21) u85 85),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4757 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1133,Z5478,Z1133,Z1133⟩,⟨(R Z2219 u108 108),Z6700,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u44 Z3066 44),Z7167,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4836 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5849 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2455,Z6827,Z2455,Z2455⟩,⟨Z3283,(R Z7402 u99 99),Z3283,Z3283⟩⟩,⟨⟨Z755,Z5065,Z755,Z755⟩,⟨Z1510,Z6109,Z1510,Z1510⟩,⟨(R Z2672 u36 36),(R Z6950 u99 99),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3551,(R Z7523 u98 98),Z3551,Z3551⟩⟩,⟨⟨Z932,Z5178,Z932,Z932⟩,⟨Z1651,Z6389,Z1651,Z1651⟩,⟨Z2866,Z7064,Z2866,Z2866⟩,⟨Z3786,(R Z7648 u98 98),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4777 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1158,(R Z5663 u36 36),Z1158,Z1158⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6733,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 Z3132 121),Z7317,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z605 74),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1381 91),Z5958,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2529 121),Z6859,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3316 u120 120),(R (R Z7422 u21 21) u85 85),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z780,(R Z5092 u36 36),Z780,Z780⟩,⟨Z1539,Z6138,Z1539,Z1539⟩,⟨(R Z2699 u120 120),(R (R Z6970 u21 21) u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3616,(R (R Z7567 u21 21) u85 85),Z3616,Z3616⟩⟩,⟨⟨(R u91 Z980 91),Z5279,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z6435 u21 21) u85 85),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u57 Z2915 57),(R Z7085 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3824,(R (R Z7688 u98 98) u99 99),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7762 u98 98),(R u65 Z26 65)⟩,⟨Z1025,Z5388,Z1025,Z1025⟩,⟨Z2011,Z6526,Z2011,Z2011⟩,⟨(R u57 Z2947 57),(R Z7109 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z343,(R (R Z4802 u8 8) u72 72),Z343,Z343⟩,⟨Z1206,(R Z5774 u36 36),Z1206,Z1206⟩,⟨Z2389,Z6789,Z2389,Z2389⟩,⟨Z3211,Z7349,Z3211,Z3211⟩⟩,⟨⟨Z685,(R (R Z4880 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1422 91),Z6022,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2593 u98 98),Z6900,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3385,Z7466,Z3385,Z3385⟩⟩,⟨⟨(R Z827 u72 72),Z5125,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1584 91),Z6293,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2779 u38 38),(R Z7001 u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3670,(R (R (R Z7593 u21 21) u85 85) u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z4673,(R Z7795 u99 99),Z88⟩,⟨Z1095,Z5443,Z1095,Z1095⟩,⟨(R u44 Z2119 44),(R Z6585 u99 99),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2980 121),(R Z7135 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4821 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1249 u120 120),(R Z5811 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2442 44),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3268,Z7373,Z3268,Z3268⟩⟩,⟨⟨Z726,(R (R (R Z4898 u8 8) u72 72) u120 120),Z726,Z726⟩,⟨(R Z1498 u85 85),Z6070,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2648,Z6935,Z2648,Z2648⟩,⟨Z3491,(R Z7503 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z911,(R (R Z5153 u36 36) u120 120),Z911,Z911⟩,⟨Z1634,Z6338,Z1634,Z1634⟩,⟨(R Z2827 u39 39),Z7032,(R Z2827 u39 39),(R Z2827 u39 39)⟩,⟨Z3747,(R (R Z7624 u21 21) u85 85),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4761 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1137,Z5492,Z1137,Z1137⟩,⟨(R u44 Z2226 44),Z6717,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3093,Z7293,Z3093,Z3093⟩⟩,⟨⟨Z560,(R (R Z4843 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1330 u10 10),Z5856,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2481,Z6837,Z2481,Z2481⟩,⟨Z3293,Z7408,Z3293,Z3293⟩⟩,⟨⟨Z760,Z5072,Z760,Z760⟩,⟨Z1514,Z6115,Z1514,Z1514⟩,⟨Z2677,Z6956,Z2677,Z2677⟩,⟨Z3572,(R Z7530 u98 98),Z3572,Z3572⟩⟩,⟨⟨Z936,Z5182,Z936,Z936⟩,⟨Z1655,(R (R Z6407 u21 21) u85 85),Z1655,Z1655⟩,⟨Z2870,Z7070,Z2870,Z2870⟩,⟨Z3795,(R Z7655 u99 99),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4783 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1173,(R Z5676 u120 120),Z1173,Z1173⟩,⟨(R u37 Z2291 37),Z6737,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u46 Z3172 46),(R (R (R Z7322 u21 21) u85 85) u98 98),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z621,(R (R (R Z4860 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨(R u91 Z1387 91),Z5974,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2554,Z6876,Z2554,Z2554⟩,⟨Z3326,Z7429,Z3326,Z3326⟩⟩,⟨⟨Z790,Z5097,Z790,Z790⟩,⟨Z1548,Z6155,Z1548,Z1548⟩,⟨(R u37 Z2712 37),Z6977,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3633,(R (R Z7573 u21 21) u85 85),Z3633,Z3633⟩⟩,⟨⟨Z992,(R Z5308 u120 120),Z992,Z992⟩,⟨Z1863,(R (R Z6441 u21 21) u85 85),Z1863,Z1863⟩,⟨(R u121 Z2931 121),Z7091,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3829,(R Z7703 u99 99),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R (R Z7738 u98 98) u99 99),(R u1 Z7 1)⟩,⟨Z1003,Z5338,Z1003,Z1003⟩,⟨(R (R Z1869 u99 99) u108 108),Z6450,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2936 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4788 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1184,(R Z5703 u120 120),Z1184,Z1184⟩,⟨(R u46 Z2342 46),Z6747,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3180,(R (R Z7329 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1393 91),Z5987,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2562,Z6885,Z2562,Z2562⟩,⟨Z3352,Z7441,Z3352,Z3352⟩⟩,⟨⟨(R Z802 u8 8),Z5103,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1553,(R (R Z6241 u21 21) u85 85),Z1553,Z1553⟩,⟨Z2755,(R Z6983 u99 99),Z2755,Z2755⟩,⟨Z3642,(R (R (R Z7578 u21 21) u85 85) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R Z7771 u99 99),(R u1 Z38 1)⟩,⟨Z1031,Z5405,Z1031,Z1031⟩,⟨(R (R (R Z2036 u8 8) u36 36) u39 39),(R Z6538 u98 98),(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R (R Z2036 u8 8) u36 36) u39 39)⟩,⟨(R u57 Z2952 57),Z7116,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4810 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1216,(R (R Z5783 u36 36) u120 120),Z1216,Z1216⟩,⟨(R Z2404 u39 39),Z6794,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3236,(R Z7357 u98 98),Z3236,Z3236⟩⟩,⟨⟨Z699,(R (R Z4887 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1427 91),Z6046,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2604,Z6921,Z2604,Z2604⟩,⟨Z3441,(R (R Z7489 u21 21) u85 85),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z866 65),Z5132,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),(R (R Z6300 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z7008 u99 99),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,⟨Z3694,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4747 u8 8) u72 72) u120 120),Z7814,(R u1 Z103 1)⟩,⟨Z1110,(R Z5460 u120 120),Z1110,Z1110⟩,⟨(R u46 Z2134 46),Z6610,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7142 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4826 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1254,Z5816,Z1254,Z1254⟩,⟨(R u46 (R u44 Z2447 44) 46),(R (R Z6816 u21 21) u85 85),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3273,Z7390,Z3273,Z3273⟩⟩,⟨⟨Z742,(R (R Z4903 u8 8) u72 72),Z742,Z742⟩,⟨Z1503,Z6088,Z1503,Z1503⟩,⟨Z2656,Z6942,Z2656,Z2656⟩,⟨Z3512,Z7510,Z3512,Z3512⟩⟩,⟨⟨Z921,Z5165,Z921,Z921⟩,⟨Z1642,Z6358,Z1642,Z1642⟩,⟨(R (R Z2854 u117 117) u120 120),(R (R Z7055 u21 21) u85 85),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩,⟨Z3754,(R (R Z7630 u21 21) u85 85),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4766 u8 8) u72 72),Z181,Z181⟩,⟨(R Z1142 u85 85),(R Z5568 u120 120),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2235 44),(R Z6722 u99 99),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3103 u108 108),Z7304,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4848 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u74 Z1353 74),Z5868,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2486 u108 108),(R Z6845 u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3303,(R (R (R Z7413 u21 21) u85 85) u98 98),Z3303,Z3303⟩⟩,⟨⟨Z771,Z5083,Z771,Z771⟩,⟨Z1520,Z6123,Z1520,Z1520⟩,⟨Z2688,(R (R (R Z6961 u21 21) u85 85) u98 98),Z2688,Z2688⟩,⟨Z3589,Z7541,Z3589,Z3589⟩⟩,⟨⟨(R u91 Z964 91),(R Z5188 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6418 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2876,Z7077,Z2876,Z2876⟩,⟨Z3813,Z7664,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R Z7744 u98 98),(R u1 Z15 1)⟩,⟨Z1012,(R Z5374 u36 36),Z1012,Z1012⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6478,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2940 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z4795 u8 8) u72 72) u120 120),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1198 u85 85),(R Z5734 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6768,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3199,Z7335,Z3199,Z3199⟩⟩,⟨⟨Z671,(R (R Z4870 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1398 27),Z5999,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2580,(R Z6891 u98 98),Z2580,Z2580⟩,⟨Z3373,(R Z7449 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z813,Z5108,Z813,Z813⟩,⟨(R u27 Z1564 27),Z6252,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2766,(R (R Z6992 u98 98) u99 99),Z2766,Z2766⟩,⟨Z3649,(R (R Z7584 u21 21) u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R Z7775 u99 99),(R u1 Z45 1)⟩,⟨Z1035,Z5411,Z1035,Z1035⟩,⟨(R u57 Z2070 57),(R Z6553 u98 98),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2973 121),Z7124,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4814 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1225 u8 8),Z5793,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2435,Z6801,Z2435,Z2435⟩,⟨Z3259,(R Z7361 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z705,(R (R Z4891 u8 8) u72 72),Z705,Z705⟩,⟨(R Z1469 u21 21),Z6054,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2618,Z6927,Z2618,Z2618⟩,⟨Z3465,(R (R Z7493 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z887,Z5137,Z887,Z887⟩,⟨Z1620,(R Z6316 u99 99),Z1620,Z1620⟩,⟨Z2808,Z7014,Z2808,Z2808⟩,⟨Z3726,(R (R (R Z7604 u21 21) u85 85) u99 99),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4752 u8 8) u72 72),Z7849,(R u65 Z117 65)⟩,⟨Z1114,(R Z5470 u36 36),Z1114,Z1114⟩,⟨(R u44 Z2175 44),Z6691,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7149,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4833 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5841,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 Z2451 46),Z6821,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3278,(R (R Z7398 u21 21) u85 85),Z3278,Z3278⟩⟩,⟨⟨Z752,Z5029,Z752,Z752⟩,⟨Z1507,Z6105,Z1507,Z1507⟩,⟨Z2665,Z6947,Z2665,Z2665⟩,⟨Z3545,Z7518,Z3545,Z3545⟩⟩,⟨⟨Z929,Z5175,Z929,Z929⟩,⟨Z1648,Z6370,Z1648,Z1648⟩,⟨Z2863,(R Z7059 u99 99),Z2863,Z2863⟩,⟨Z3776,(R (R Z7643 u98 98) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4773 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z5613 u36 36) u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6729,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z3117 57),(R Z7311 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z596,(R (R Z4852 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1378 91),Z5872,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2499 57),(R Z6852 u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3312 u120 120),(R (R Z7419 u21 21) u85 85),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z775,Z5087,Z775,Z775⟩,⟨Z1533,(R Z6130 u98 98),Z1533,Z1533⟩,⟨(R Z2695 u120 120),(R (R Z6967 u21 21) u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3613,Z7562,Z3613,Z3613⟩⟩,⟨⟨(R u91 Z973 91),Z5192,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6432 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2881,(R (R Z7082 u21 21) u85 85),Z2881,Z2881⟩,⟨Z3818,Z7680,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z7759 u98 98),(R u65 Z21 65)⟩,⟨Z1018,(R Z5379 u36 36),Z1018,Z1018⟩,⟨(R u103 (R u101 Z1999 101) 103),(R Z6500 u99 99),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2944 121),(R (R Z7106 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4799 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1202,(R Z5747 u120 120),Z1202,Z1202⟩,⟨Z2382,Z6777,Z2382,Z2382⟩,⟨(R Z3208 u110 110),Z7341,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z679,(R (R Z4875 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1403 27),Z6014,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2590 u98 98),Z6897,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3380,Z7463,Z3380,Z3380⟩⟩,⟨⟨Z822,Z5113,Z822,Z822⟩,⟨(R u27 Z1571 27),Z6274,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2776 u38 38),(R Z6998 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3665,(R (R (R (R Z7588 u21 21) u85 85) u98 98) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4021 u8 8) u72 72),(R Z7791 u99 99),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1039,Z5431,Z1039,Z1039⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z6570 u99 99),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2977 121),(R Z7132 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4818 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1232,(R Z5807 u120 120),Z1232,Z1232⟩,⟨(R u46 Z2439 46),(R (R Z6806 u21 21) u85 85),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3264,(R Z7368 u99 99),Z3264,Z3264⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4895 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1483,(R Z6062 u98 98),Z1483,Z1483⟩,⟨(R Z2645 u99 99),Z6932,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3475,(R (R Z7499 u21 21) u85 85),Z3475,Z3475⟩⟩,⟨⟨Z906,(R Z5150 u36 36),Z906,Z906⟩,⟨Z1628,Z6335,Z1628,Z1628⟩,⟨Z2817,Z7029,Z2817,Z2817⟩,⟨Z3743,(R (R Z7610 u21 21) u85 85),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4758 u8 8) u36 36) u72 72),Z141,Z141⟩,⟨Z1134,Z5479,Z1134,Z1134⟩,⟨(R (R Z2220 u99 99) u108 108),Z6706,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u44 Z3069 44),Z7168,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4837 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5853 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2469,(R Z6829 u98 98),Z2469,Z2469⟩,⟨Z3285,Z7403,Z3285,Z3285⟩⟩,⟨⟨Z757,Z5066,Z757,Z757⟩,⟨Z1511,Z6110,Z1511,Z1511⟩,⟨(R Z2673 u36 36),Z6951,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3564,(R Z7526 u98 98),Z3564,Z3564⟩⟩,⟨⟨Z933,(R Z5179 u120 120),Z933,Z933⟩,⟨Z1652,Z6391,Z1652,Z1652⟩,⟨Z2867,Z7065,Z2867,Z2867⟩,⟨Z3787,(R Z7649 u98 98),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4780 u8 8) u72 72) u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1167,(R (R Z5668 u36 36) u120 120),Z1167,Z1167⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6734,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 Z3138 121),Z7318,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z608,(R (R Z4856 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1383 91),Z5965,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2541,Z6860,Z2541,Z2541⟩,⟨Z3317,(R Z7424 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z781,Z5093,Z781,Z781⟩,⟨Z1540,Z6150,Z1540,Z1540⟩,⟨(R u37 Z2703 37),(R Z6972 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3619,(R (R (R Z7568 u21 21) u85 85) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u91 Z982 91),(R Z5281 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z6436 u21 21) u85 85),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u57 Z2916 57),(R Z7086 u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3825,(R Z7693 u98 98),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7763 u98 98),(R u65 Z31 65)⟩,⟨Z1026,Z5389,Z1026,Z1026⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R Z6533 u98 98) u99 99),(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2948 57),Z7110,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1208,(R (R Z5775 u36 36) u120 120),Z1208,Z1208⟩,⟨Z2392,Z6790,Z2392,Z2392⟩,⟨Z3219,Z7350,Z3219,Z3219⟩⟩,⟨⟨(R u46 Z686 46),(R (R Z4881 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1423 91),Z6038,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2594,Z6917,Z2594,Z2594⟩,⟨Z3386,Z7467,Z3386,Z3386⟩⟩,⟨⟨(R Z828 u72 72),Z5127,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1585 91),Z6294,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2797,(R Z7004 u99 99),Z2797,Z2797⟩,⟨Z3689,(R (R (R Z7594 u21 21) u85 85) u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4715 u120 120),Z7809,(R u1 Z89 1)⟩,⟨Z1106,(R Z5444 u36 36),Z1106,Z1106⟩,⟨(R u46 Z2122 46),(R Z6586 u99 99),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2981 121),(R Z7136 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z504 74),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5812 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2443,(R (R Z6810 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3269,Z7374,Z3269,Z3269⟩⟩,⟨⟨Z728,(R (R (R Z4899 u8 8) u72 72) u120 120),Z728,Z728⟩,⟨(R Z1499 u85 85),Z6082,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2649,(R Z6936 u98 98),Z2649,Z2649⟩,⟨Z3495,Z7504,Z3495,Z3495⟩⟩,⟨⟨Z913,(R Z5155 u36 36),Z913,Z913⟩,⟨Z1635,Z6339,Z1635,Z1635⟩,⟨(R Z2829 u39 39),Z7033,(R Z2829 u39 39),(R Z2829 u39 39)⟩,⟨Z3749,(R (R Z7625 u21 21) u85 85),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4762 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1138,Z5508,Z1138,Z1138⟩,⟨(R u44 Z2227 44),(R (R Z6718 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3099 u108 108),(R (R Z7294 u21 21) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z565,(R (R Z4844 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1331 u10 10),(R Z5857 u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2482 u108 108) u110 110),(R (R Z6839 u98 98) u99 99),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3294,Z7409,Z3294,Z3294⟩⟩,⟨⟨Z761,Z5073,Z761,Z761⟩,⟨Z1516,(R (R Z6117 u21 21) u85 85),Z1516,Z1516⟩,⟨Z2681,Z6957,Z2681,Z2681⟩,⟨Z3574,(R Z7531 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u27 Z938 27),(R Z5183 u120 120),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1656,(R (R (R Z6410 u21 21) u85 85) u98 98),Z1656,Z1656⟩,⟨Z2871,Z7071,Z2871,Z2871⟩,⟨Z3799,(R Z7656 u99 99),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4784 u8 8) u72 72),Z247,Z247⟩,⟨Z1180,Z5677,Z1180,Z1180⟩,⟨(R u46 Z2330 46),(R Z6738 u98 98),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3173,(R (R (R Z7323 u21 21) u85 85) u99 99),Z3173,Z3173⟩⟩,⟨⟨Z640,(R (R (R Z4861 u8 8) u36 36) u72 72),Z640,Z640⟩,⟨(R u91 Z1388 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2557,Z6877,Z2557,Z2557⟩,⟨Z3327,Z7431,Z3327,Z3327⟩⟩,⟨⟨Z796,(R Z5098 u120 120),Z796,Z796⟩,⟨Z1549,Z6156,Z1549,Z1549⟩,⟨(R u37 Z2714 37),Z6978,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3635,(R (R Z7574 u21 21) u85 85),Z3635,Z3635⟩⟩,⟨⟨Z995,Z5312,Z995,Z995⟩,⟨(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R Z6442 u21 21) u85 85),(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z1865 u98 98) u99 99) u108 108)⟩,⟨(R u121 Z2932 121),Z7092,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3830,Z7728,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31511 ok31511)
