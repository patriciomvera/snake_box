import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s31856 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195229) (lf 1153035864151556122) (lf 90117)) (node (lf 2751782949) (lf 119854284357637) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 8412643141396086767674) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 140752723689542) (lf 15906676941) (lf 15906676941))) (node (node (lf 1646725) (lf 136348502523909) (lf 8191147092427720228900) (lf 1646725)) (node (lf 8781505959783715618958) (lf 125354929586220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1117005965339312206) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 720654007852498958) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 139646903238700) (lf 1153040263674527792) (lf 14027202705)) (node (lf 32439015923739) (lf 1144040759793533030) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070879) (lf 9298276032309361573990) (lf 14967070879) (lf 14967070879)) (node (lf 141304358887647) (lf 140747554865172) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103364831690892) (lf 1026932871938015237) (lf 8560226107782356140102) (lf 103364831690892)) (node (lf 14161584323) (lf 1135033558256893996) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 1022418281220735008) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375405) (lf 7231844335302459260950) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1138823) (lf 3457383) (lf 792721501521838112) (lf 1138823)) (node (lf 15637749925) (lf 125353251962980) (lf 15637749925) (lf 15637749925)) (node (lf 936861435992506508) (lf 9150566947541339553850) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718415) (lf 6493929530858903093260) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403045515) (lf 119857371734106) (lf 1153043561404153892) (lf 10403045515)) (node (lf 97318457376912) (lf 1144009973467955246) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106587159) (lf 1135020364117442638) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643491687329514818043960) (lf 1153003977508569102) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1252013892092182534) (lf 1035923580867362862) (lf 855785090444673080) (lf 1252013892092182534)) (node (lf 9224227823600260169882) (lf 1135002771930857516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248755873) (lf 1022425976460066828) (lf 17248755873) (lf 17248755873)) (node (lf 3482023) (lf 936838887815544852) (lf 3482023) (lf 3482023))) (node (node (lf 122608365592731) (lf 1144026463994478599) (lf 1153049061915164752) (lf 122608365592731)) (node (lf 1630279) (lf 9371783754641110941742) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1022425978070679588) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440955) (lf 8560081966206000955414) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3391859) (lf 8191201133424225517600) (lf 1155205)) (node (lf 26941055131661) (lf 126451354222599) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 9372062984415078187066) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974931) (lf 7674593209172499939340) (lf 974931) (lf 974931))) (node (node (lf 9961448974183116652550) (lf 139648580960263) (lf 7010591507102250238000) (lf 9961448974183116652550)) (node (lf 11363716799950966112292) (lf 1117004868378099788) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1777817) (lf 136347495825494) (lf 1777817) (lf 1777817)) (node (lf 9187586568371679461560) (lf 7674638246268285353998) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805780631) (lf 927843783054671877) (lf 882808887232200764) (lf 10805780631)) (node (lf 8523341883) (lf 112157702848556) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 124806918242324) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 972878680487821332) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 1117005966346223694) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 1035923578652639278) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 846773495223779376) (lf 909387) (lf 909387)) (node (lf 3211591) (lf 7674701301061115166742) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335877) (lf 3441021) (lf 8560181050895361425440) (lf 335877)) (node (lf 34637770743823) (lf 1135043453861691397) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434573) (lf 9371927886321861476428) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 8191201122429109239820) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957263) (lf 125353251864620) (lf 8191210149419573297200) (lf 5435957263)) (node (lf 855785096216887446) (lf 138549069316182) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1126021967331868826) (lf 1144034160576168026) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852565098911132447113276) (lf 8191246159524894654478) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 1116994970222804997) (lf 1153030369009254462) (lf 12550627475)) (node (lf 4228358177) (lf 136347495612460) (lf 4228358177) (lf 4228358177)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277083) (lf 999907975236206612) (lf 3277083) (lf 3277083))) (node (node (lf 125355399856260) (lf 126452897726550) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638143177) (lf 1135002771931398190) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 855787289937690684) (lf 1859755) (lf 1859755)) (node (lf 3342673) (lf 6493974574551758274586) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 90119) (lf 3277151) (lf 6936714450018637217824) (lf 90119)) (node (lf 3288670245) (lf 1117012562409111557) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140365) (lf 9298086856935755857978) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 1044959922079203408) (lf 7584211047) (lf 7584211047))) (node (node (lf 1384601) (lf 95668115922990) (lf 828752497564123172) (lf 1384601)) (node (lf 62125695688749) (lf 138549069316140) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 981897975981359182) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 999877188910219278) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 918829990421299246) (lf 8560289146082511536176) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 1135043456143425656) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245034143) (lf 1144050653250650224) (lf 122610245034143) (lf 122610245034143)) (node (lf 9445881521099734106334) (lf 140747823333396) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357615247) (lf 112157702848517) (lf 999907975236386886) (lf 88521357615247)) (node (lf 1613893) (lf 139646433361964) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1022425977802244128) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522861) (lf 6789140491931134230550) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3359083) (lf 6936804522011184791584) (lf 1204363)) (node (lf 8560118009301034123428) (lf 1117018059967332359) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 1026922977138868282) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 7231844329804901122060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624369291) (lf 126454441500774) (lf 1153018272770555942) (lf 13624369291)) (node (lf 417811) (lf 981886983952089146) (lf 417811) (lf 417811)) (node (lf 52232641372183) (lf 9372081009808703979598) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 7674566188674247294990) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 711652314142883974) (lf 95666572230702) (lf 8560172056890246201400) (lf 711652314142883974)) (node (lf 8389107771) (lf 102260353220652) (lf 8389107771) (lf 8389107771)) (node (lf 140752388292768) (lf 1022405085873045518) (lf 140752388292768) (lf 140752388292768)) (node (lf 3178761) (lf 846773490995822612) (lf 3178761) (lf 3178761))) (node (node (lf 7010483411371519295630) (lf 981897977390645326) (lf 140752387293276) (lf 7010483411371519295630)) (node (lf 98531217785703672605851654) (lf 9150503890549486485550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 1044959919126413348) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 7305739397988488773654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3252619) (lf 855771896305139744) (lf 122887)) (node (lf 33538124849165) (lf 1135033558256893957) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439695047) (lf 9150512914241415659596) (lf 122609439695047) (lf 122609439695047)) (node (lf 111830139851395718072385586) (lf 7674638245168773726220) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198713999) (lf 102263641554988) (lf 828759094633889840) (lf 113811198713999)) (node (lf 12819308723) (lf 981897979068366926) (lf 12819308723) (lf 12819308723)) (node (lf 16711884953) (lf 1144050653250650198) (lf 16711884953) (lf 16711884953)) (node (lf 1040507) (lf 7674674275065304383502) (lf 1040507) (lf 1040507))) (node (node (lf 14563942553) (lf 102263641784378) (lf 1153030368875036732) (lf 14563942553)) (node (lf 12819325087) (lf 113255469662252) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076771388835266596) (lf 124807857881108) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326223) (lf 936852081955274772) (lf 3326223) (lf 3326223))) (node (node (lf 12013854883) (lf 1135020364855738446) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 1144009971320143918) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 936845487771353136) (lf 614443) (lf 614443)) (node (lf 3375437) (lf 7674737329858134196246) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598033) (lf 3359103) (lf 8560226086891635212320) (lf 598033)) (node (lf 91277957943850287122169870) (lf 1144050653720461432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 9298185946023162839116) (lf 62127843418185) (lf 62127843418185)) (node (lf 991349) (lf 855760901188861964) (lf 991349) (lf 991349))) (node (node (lf 3288604689) (lf 7516553221) (lf 7969876242132420296752) (lf 3288604689)) (node (lf 1107989974287171734) (lf 119857371545690) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725718605901) (lf 1035953266137808996) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975676) (lf 8560226076996030562318) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698373275) (lf 1135009369000722437) (lf 1153049060707205182) (lf 14698373275)) (node (lf 4094107697) (lf 1035947767908483116) (lf 4094107697) (lf 4094107697)) (node (lf 128108608413863) (lf 1022407285701640218) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 1044949469739221012) (lf 3244321) (lf 3244321))) (node (node (lf 88859811084653856798556166) (lf 136348368306262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996939) (lf 9372080992216517935150) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 936852083230507068) (lf 1941613) (lf 1941613)) (node (lf 3178841) (lf 6789194537325686030362) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 6494001599448057430048) (lf 286731)) (node (lf 7046832169) (lf 1135026961791287386) (lf 7046832169) (lf 7046832169)) (node (lf 100344827885064449117683724) (lf 1035930175722405946) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735143) (lf 6493893502061884063756) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 113260301967438) (lf 8191201135623248773156) (lf 1006739467)) (node (lf 62125695672337) (lf 927837191353778222) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564352197) (lf 8486529207877977800782) (lf 14564352197) (lf 14564352197)) (node (lf 17114783975) (lf 6051207674188580175886) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 927837189810274350) (lf 7674692312553558081592) (lf 10403111059)) (node (lf 103916399648923) (lf 918829986595848236) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967054545) (lf 1022399588180606988) (lf 14967054545) (lf 14967054545)) (node (lf 9408965512754617893054) (lf 882793492458504212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606352326807) (lf 1117004866700378188) (lf 1153049061244076102) (lf 122606352326807)) (node (lf 11953940561512800755716) (lf 7600896323561772761134) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642313) (lf 1022439171941974048) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 7305658333195195957270) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3375473) (lf 7969822190140798730272) (lf 1597587)) (node (lf 3959808043) (lf 1135032458745249799) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784583) (lf 1035930176393625658) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510795824) (lf 8560009903114404757516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797105876965343236) (lf 136350046027781) (lf 8191246172719034187814) (lf 9887797105876965343236)) (node (lf 12550824099) (lf 1116994972773449786) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 1135026961187029078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641107641) (lf 8560027918612425900046) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825410071) (lf 1116988374160179246) (lf 8191291218610912624696) (lf 3825410071)) (node (lf 499757) (lf 102262098051116) (lf 499757) (lf 499757)) (node (lf 843875) (lf 140752723230734) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 936845484885409812) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843072142) (lf 1026933973798649934) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486430125394151096454) (lf 8043708253324154880046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129196200) (lf 846767996055027750) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3473729) (lf 8191183113528157863958) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171591) (lf 3449251) (lf 7305793446681575456800) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1144040757645852677) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606491791) (lf 1035940071327055948) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007219) (lf 1153018271025725452) (lf 2007219) (lf 2007219))) (node (node (lf 7600770206283894702214) (lf 113258757996588) (lf 7010609521500759752752) (lf 7600770206283894702214)) (node (lf 16577454265) (lf 1117005967889727566) (lf 16577454265) (lf 16577454265)) (node (lf 52233044189211) (lf 9150612001129799385178) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089211) (lf 1153024868229808142) (lf 2089211) (lf 2089211))) (node (node (lf 1270046982567772170) (lf 1026922976333217797) (lf 1153040264479834172) (lf 1270046982567772170)) (node (lf 140200551866527) (lf 113257214492716) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 124809468690452) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 140750105313300) (lf 3277077) (lf 3277077))) (node (node (lf 3020234789) (lf 119855693643862) (lf 3020234789) (lf 3020234789)) (node (lf 14027399367) (lf 9298140893534214635566) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 140752723509296) (lf 2056429) (lf 2056429)) (node (lf 3408207) (lf 7969930271034297679894) (lf 3408207) (lf 3408207)))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 1044923081460252704) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 1144052852743716988) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226540187664) (lf 1117004865827897420) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980582645) (lf 8191246158425383026700) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805715087) (lf 136347495268357) (lf 7674737344151785357360) (lf 10805715087)) (node (lf 991289) (lf 1035953269224816740) (lf 991289) (lf 991289)) (node (lf 52232909938767) (lf 1117018059967430756) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529118) (lf 999877188910809102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8043618172539877081226) (lf 1144016568994218042) (lf 8560226106682844512324) (lf 8043618172539877081226)) (node (lf 1441185969646010416) (lf 1144034160575987756) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870068535266394278) (lf 1022420479841370138) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 140753058463764) (lf 3162407) (lf 3162407))) (node (node (lf 11745435815) (lf 138547525812310) (lf 11745435815) (lf 11745435815)) (node (lf 13758980235) (lf 8412634134196832010298) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 1044938474623098940) (lf 7584194605) (lf 7584194605)) (node (lf 3342681) (lf 8560081968405024210970) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 6936768493214165762080) (lf 1138821)) (node (lf 12416524455) (lf 1144034161180262490) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1144016568389910586) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 792710503452540940) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 10604306518) (lf 882795693092667428) (lf 9597722763)) (node (lf 97318457376912) (lf 1035923582410866734) (lf 97318457376912) (lf 97318457376912)) (node (lf 16376332498) (lf 1035941171509903438) (lf 16376332498) (lf 16376332498)) (node (lf 66527500640313) (lf 7305586271203111387150) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 1026916379263352837) (lf 7231979461982978293816) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 1026916379263352876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14966988961) (lf 1022413881831981068) (lf 14966988961) (lf 14966988961)) (node (lf 17249050873) (lf 999887084514967572) (lf 17249050873) (lf 17249050873))) (node (node (lf 105014032031895) (lf 1135019264605519879) (lf 1044949469739319376) (lf 105014032031895)) (node (lf 13758963909) (lf 8486340039101441851438) (lf 13758963909) (lf 13758963909)) (node (lf 108807751488355205487591464) (lf 1022413883442593828) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473717) (lf 7010555464011580047382) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106501) (lf 3482023) (lf 1153022670414479392) (lf 106501)) (node (lf 11745452171) (lf 1144039658134208519) (lf 11745452171) (lf 11745452171)) (node (lf 52232104501263) (lf 1116994970223247418) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 738667310877016076) (lf 958563) (lf 958563))) (node (node (lf 13758472331) (lf 138549069316103) (lf 1153040263003439142) (lf 13758472331)) (node (lf 4094107669) (lf 112160789938252) (lf 4094107669) (lf 4094107669)) (node (lf 12691900403601495359512) (lf 1144039658134208598) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136904835801273) (lf 8191102044336818536462) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972893717) (lf 1135002772669693998) (lf 1153049060304551992) (lf 5972893717)) (node (lf 16980091067) (lf 927853678659469356) (lf 16980091067) (lf 16980091067)) (node (lf 1892579) (lf 124805307432980) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 140749299908628) (lf 3244301) (lf 3244301))) (node (node (lf 1319071) (lf 113258624057422) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 9298086850338686091310) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 1022435873809694758) (lf 1007725) (lf 1007725)) (node (lf 3227973) (lf 7674692293861860409366) (lf 3227973) (lf 3227973)))) (node (node (node (lf 139271) (lf 3219847) (lf 8560172043696106668064) (lf 139271)) (node (lf 26941189349415) (lf 138547391594608) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 1144026463994560588) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 7674674273965792755724) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 119852807585797) (lf 8560136023695180660784) (lf 1187857)) (node (lf 12013854871) (lf 125354929586262) (lf 12013854871) (lf 12013854871)) (node (lf 104576584816600607743361050) (lf 9298194960918998990938) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347548) (lf 1153029266276384782) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579283) (lf 102262098051077) (lf 7674737351848366751806) (lf 10671579283)) (node (lf 140200551768223) (lf 119852807929900) (lf 140200551768223) (lf 140200551768223)) (node (lf 8707908163813707907236) (lf 1022407285433204758) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 936856480001851412) (lf 3227927) (lf 3227927))) (node (node (lf 125905424130211) (lf 125353251864662) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564270277) (lf 1035923579323858990) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 936849884207251512) (lf 2056431) (lf 2056431)) (node (lf 3178833) (lf 999881586957320214) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646727) (lf 9060401157) (lf 6789194542823244169252) (lf 1646727)) (node (lf 7010555477762724118670) (lf 112160789856300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448465) (lf 9372062994310682837068) (lf 14027448465) (lf 14027448465)) (node (lf 2072821) (lf 1153040261258608652) (lf 2072821) (lf 2072821))) (node (node (lf 11879456909) (lf 138546786959365) (lf 936845485690978352) (lf 11879456909)) (node (lf 16711622825) (lf 1144039660281905252) (lf 16711622825) (lf 16711622825)) (node (lf 1576312102422495310) (lf 9372081021903331885156) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 115457101795695841518534718) (lf 720658405899026452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684894349) (lf 112159112216652) (lf 1153043563551637572) (lf 12684894349)) (node (lf 1597507) (lf 1135032458745249836) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1022407286104293408) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 1153006177068728342) (lf 3309863) (lf 3309863))) (node (node (lf 15503515811) (lf 1026940570734198874) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 9298077849736501100602) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 1022431477373730878) (lf 8389501005) (lf 8389501005)) (node (lf 3473755) (lf 1153024869035114522) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 1153049058291286042) (lf 155653)) (node (lf 3288670247) (lf 119855693824090) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 8486430117691059191866) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 1022435876628267088) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253521) (lf 138547525812229) (lf 8560081973902582349860) (lf 1253521)) (node (lf 8781505959233624260750) (lf 126454441230380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1135020364117229646) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 792711602964168718) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674638256168252850316) (lf 139647037456428) (lf 999895880608481328) (lf 7674638256168252850316)) (node (lf 94905178124558541550665770) (lf 136350046027888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587343) (lf 9372063008604333998182) (lf 17114587343) (lf 17114587343)) (node (lf 141304358887615) (lf 720660604922314772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12617728140) (lf 1026932874152804428) (lf 1153035867104346182) (lf 12617728140)) (node (lf 13624729795) (lf 1144040757645852716) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 846764697520144416) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440941) (lf 7674566193072293806102) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204359) (lf 3228009) (lf 8191147090228696973344) (lf 1204359)) (node (lf 12416589993) (lf 125353386180708) (lf 12416589993) (lf 12416589993)) (node (lf 1062963875027697804) (lf 9298140900131284402234) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718383) (lf 6789077436038792790028) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 125354929586181) (lf 6789194543922755797030) (lf 11476787339)) (node (lf 11879645328) (lf 918836589168787514) (lf 11879645328) (lf 11879645328)) (node (lf 52232775721031) (lf 1144027563506401358) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 6493974567954688507918) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10256777027746147745798) (lf 95665028186117) (lf 8191210153817619808312) (lf 10256777027746147745798)) (node (lf 1548349) (lf 1144009971319816236) (lf 1548349) (lf 1548349)) (node (lf 17248690337) (lf 1022431474018287628) (lf 17248690337) (lf 17248690337)) (node (lf 3514795) (lf 1044925280483049492) (lf 3514795) (lf 3514795))) (node (node (lf 105014031999119) (lf 1144026464598868044) (lf 140751984623704) (lf 105014031999119)) (node (lf 56630151028807) (lf 7600977388355065577518) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915945) (lf 936838889090973732) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 1153018271696814102) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3424627) (lf 8560136014899087638560) (lf 1351813)) (node (lf 33538393350181) (lf 126452897808486) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609573945543) (lf 9372080998813587701818) (lf 122609573945543) (lf 122609573945543)) (node (lf 974899) (lf 6789194529629104635916) (lf 974899) (lf 974899))) (node (node (lf 9961593089371192508422) (lf 139648581034110) (lf 7231952435987167510576) (lf 9961593089371192508422)) (node (lf 11363716799950966112276) (lf 1135019266887614540) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16711885001) (lf 138546787516502) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 8560081961807954444302) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12416393367) (lf 927843783054671879) (lf 1153029269363392572) (lf 12416393367)) (node (lf 8523341871) (lf 1117004865827602476) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 103360737280020) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 1044936275599491092) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 1135020364117164037) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 95665028513838) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 1022425978875985968) (lf 909355) (lf 909355)) (node (lf 3227975) (lf 855766398747000854) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598021) (lf 3473789) (lf 7969930276531855818784) (lf 598021)) (node (lf 34637770711055) (lf 1135043454465704056) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523155985) (lf 8486529206778466173004) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 1153024868095590412) (lf 2007157) (lf 2007157))) (node (node (lf 2214731789) (lf 125353386082348) (lf 8560145030894435418160) (lf 2214731789)) (node (lf 1107989974287270054) (lf 139648580960342) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1126021967331803290) (lf 9298276025712291807322) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224719037) (lf 8560181040999756775438) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 1116994971095728186) (lf 999903577189875774) (lf 14698111123)) (node (lf 4228325425) (lf 138546787303468) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798918) (lf 1022431474689376278) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293467) (lf 140750776483860) (lf 3293467) (lf 3293467))) (node (node (lf 125355601207428) (lf 8926396502) (lf 125355601207428) (lf 125355601207428)) (node (lf 1663051) (lf 1144009971320356910) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 882808887701962812) (lf 2056363) (lf 2056363)) (node (lf 3359063) (lf 6789122479731647971354) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 7674584212968361459744) (lf 155655)) (node (lf 3825541157) (lf 1117012563281772634) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 9371873833230728282170) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523751535) (lf 140752723771472) (lf 8523751535) (lf 8523751535))) (node (node (lf 1646745) (lf 102265185689658) (lf 8560118002699601379364) (lf 1646745)) (node (lf 7583703087) (lf 139648580960300) (lf 7583703087) (lf 7583703087)) (node (lf 1728659) (lf 9150566958536455831630) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 1044913185855012878) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422724115) (lf 927837185984806917) (lf 1153043562209460272) (lf 3422724115)) (node (lf 94905178124557991190806554) (lf 1144050655398183032) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612319) (lf 1144052852273938544) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099734106302) (lf 792721498568917012) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014166282395) (lf 112159112429644) (lf 140750776664134) (lf 105014166282395)) (node (lf 11953832472922519257092) (lf 1144050653250650156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227529) (lf 1022431475360464928) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359023) (lf 6936714444521079078934) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3391851) (lf 7010591498306157215776) (lf 1335435)) (node (lf 1400875) (lf 1117018060974129252) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 9150611983537613340730) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 7674566187574735667212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7453250302387237781643) (lf 10604118021) (lf 8560118003799113007142) (lf 7453250302387237781643)) (node (lf 1532083) (lf 1026922980225876026) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151174) (lf 1026940568519524438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283609) (lf 8191075022739054264334) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1253401) (lf 1116988373152940037) (lf 7969885253729721565240) (lf 1253401)) (node (lf 4094124077) (lf 981886979388424236) (lf 4094124077) (lf 4094124077)) (node (lf 140752388227232) (lf 846754801915494414) (lf 140752388227232) (lf 140752388227232)) (node (lf 3211529) (lf 855780690384781332) (lf 3211529) (lf 3211529))) (node (node (lf 8191075032088930599054) (lf 981897977524863054) (lf 140753058463836) (lf 8191075032088930599054)) (node (lf 98531217821735768226848774) (lf 9298077843139431333934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020816129425576) (lf 140752723410980) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 7674674279463350894614) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3375481) (lf 8191210140623480274976) (lf 188423)) (node (lf 90671650296583557193433100) (lf 1135033558861054054) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 113813078204559) (lf 9298086866831360507980) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023669) (lf 792710506405560332) (lf 2023669) (lf 2023669))) (node (node (lf 96217938911371) (lf 112155286667269) (lf 8191183127821809025072) (lf 96217938911371)) (node (lf 12416606359) (lf 1026933975342153806) (lf 12416606359) (lf 12416606359)) (node (lf 1794139) (lf 1144052852273938518) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 8560117990604973473806) (lf 1007707) (lf 1007707))) (node (node (lf 14564139161) (lf 981886979388424197) (lf 8191291220809935880252) (lf 14564139161)) (node (lf 17114325179) (lf 981897974504865836) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 114355853721620) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178773) (lf 103360267517972) (lf 3178773) (lf 3178773))) (node (node (lf 12013887651) (lf 1144027563506122757) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 8412697177994545545262) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 999895880944042032) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457357) (lf 7969885235038023893014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335897) (lf 3383707) (lf 1153035864554209312) (lf 335897)) (node (lf 91277957943850287122137102) (lf 1144050653250650119) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418129) (lf 9371972922318135263308) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 7674728317161321299980) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436088337) (lf 8926396460) (lf 882802290162434096) (lf 5436088337)) (node (lf 1107989973884518550) (lf 1117012564959494234) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 191321265094732) (lf 9150621013826612281444) (lf 191321265094732) (lf 191321265094732)) (node (lf 1153060609606910140) (lf 1153035863346249742) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 102815008776339) (lf 1135009369605242938) (lf 7674737355146901635140) (lf 102815008776339)) (node (lf 4094107681) (lf 119854284357676) (lf 4094107681) (lf 4094107681)) (node (lf 131407143297191) (lf 1022413882771505178) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 140751447654420) (lf 3277089) (lf 3277089))) (node (node (lf 10847144904496058220550) (lf 136348502523990) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107553867) (lf 7600977394952135344186) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 1022431477239513148) (lf 7584194661) (lf 7584194661)) (node (lf 3211609) (lf 7010555466210603302938) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 6789149504627947126816) (lf 548875)) (node (lf 7046897705) (lf 1135026961925505114) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939107644646129676) (lf 102262098280506) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 7674485122781442850828) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 10603905029) (lf 1153024869706203172) (lf 1812045835)) (node (lf 7583703081) (lf 95668115521582) (lf 7583703081) (lf 7583703081)) (node (lf 16443449541) (lf 9150611994532729618510) (lf 16443449541) (lf 16443449541)) (node (lf 2089207) (lf 6124994650483552600078) (lf 2089207) (lf 2089207))) (node (node (lf 12013723795) (lf 95666437799982) (lf 8191201146618365050936) (lf 12013723795)) (node (lf 103916399583387) (lf 927837185984806956) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248805081) (lf 1022401787203895308) (lf 17248805081) (lf 17248805081)) (node (lf 141304359002361) (lf 936836688792256532) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 105014166282383) (lf 1117004865827602439) (lf 8191327260602071187536) (lf 105014166282383)) (node (lf 13758931139) (lf 837765193974366254) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642281) (lf 1044959918857977888) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 8191102048734865047574) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3408241) (lf 828750298540867616) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1135032459483644004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523106831) (lf 9150620990736868098106) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488242360368) (lf 1153009474932572172) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81000834017446539126980612) (lf 136350046150776) (lf 1153030367398641702) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 1135009371282964538) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1035953265466703958) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 1153011674090078222) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5972893719) (lf 1135002771930857477) (lf 8560226100085774745656) (lf 5972893719)) (node (lf 1024061) (lf 1116994970222805036) (lf 1024061) (lf 1024061)) (node (lf 811075) (lf 140754333843470) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 96763197653012) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140077751713934) (lf 1035941170838618117) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035937878814244998) (lf 8486430111093989425198) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020815994978472) (lf 1022425978204897318) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3522881) (lf 8560117995003019984918) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3473785) (lf 7674728328156437577760) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1144040758115811430) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 112157702930508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 6936804511016068513804) (lf 2023651) (lf 2023651))) (node (node (lf 7600842263877932630150) (lf 5771722757) (lf 7674692308155511570480) (lf 7600842263877932630150)) (node (lf 12416508055) (lf 1135020366399242318) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825608357357961290) (lf 9298185953719744233562) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056411) (lf 855762000700489742) (lf 2056411) (lf 2056411))) (node (node (lf 1270064574753816586) (lf 1026922978682372154) (lf 140750105575484) (lf 1270064574753816586)) (node (lf 12819226783) (lf 1117005965339246636) (lf 12819226783) (lf 12819226783)) (node (lf 130307497435301) (lf 127558583386132) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326229) (lf 936853181466918932) (lf 3326229) (lf 3326229))) (node (node (lf 6778331173) (lf 119852807929863) (lf 6778331173) (lf 6778331173)) (node (lf 14564270279) (lf 1026916380069101614) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 140754334122032) (lf 1941707) (lf 1941707)) (node (lf 3440975) (lf 8191291199919214952470) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187975) (lf 3506559) (lf 140748226527264) (lf 1187975)) (node (lf 97318524477583) (lf 1144052852877934716) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226405969936) (lf 1135019264605814860) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16712114405) (lf 1153030365653811212) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879456911) (lf 136348368306220) (lf 8191246178216592326704) (lf 11879456911)) (node (lf 8120639529) (lf 125354929684580) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 1144039658134306916) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529086) (lf 8560289127390813863950) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797005) (lf 927853678659469317) (lf 1153035866970128452) (lf 10805797005)) (node (lf 1441185969646010400) (lf 1035953265466703916) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8781695141208057757862) (lf 1022425977399590938) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211559) (lf 5903651740395191353366) (lf 3211559) (lf 3211559))) (node (node (lf 15503532199) (lf 139646433148933) (lf 15503532199) (lf 15503532199)) (node (lf 13893198019) (lf 8486421110491804434490) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 140750105632828) (lf 8389501029) (lf 8389501029)) (node (lf 3359067) (lf 1153018271965249562) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 7010555469509138186272) (lf 1204357)) (node (lf 15637749927) (lf 1035953265466703877) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 8412697184591615311930) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 936825693675880460) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403029131) (lf 119857371365381) (lf 8191237164420267802660) (lf 10403029131)) (node (lf 11879694504) (lf 95668115734574) (lf 11879694504) (lf 11879694504)) (node (lf 134154915823812) (lf 9298194954321929224270) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872496543863466164312) (lf 7674521152677973508110) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 945853788618670227) (lf 1026916381478387758) (lf 7305766438277950718008) (lf 945853788618670227)) (node (lf 9224227824150620029082) (lf 1035923578652311596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248805025) (lf 1022418279878557708) (lf 17248805025) (lf 17248805025)) (node (lf 141304291885304) (lf 1044923081459761172) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 122606218076311) (lf 1135019265344110668) (lf 140751447752784) (lf 122606218076311)) (node (lf 15369576645) (lf 837765195719196718) (lf 15369576645) (lf 15369576645)) (node (lf 136904835916005) (lf 1022418281489170468) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522869) (lf 7231916392896497319958) (lf 3522869) (lf 3522869)))) (node (node (node (lf 172037) (lf 3506545) (lf 7010609512704666730528) (lf 172037)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 1135009369001164858) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958547) (lf 8191093036038052151308) (lf 958547) (lf 958547))) (node (node (lf 13758505101) (lf 138549069406332) (lf 999890383050342438) (lf 13758505101)) (node (lf 3825508373) (lf 1026932875830526028) (lf 3825508373) (lf 3825508373)) (node (lf 1549304248486395928) (lf 126451354222678) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9445854497302812360920) (lf 1153012773601722382) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3825475609) (lf 1144009971790233646) (lf 7674701321951836094524) (lf 3825475609)) (node (lf 16912982202) (lf 112155958018092) (lf 16912982202) (lf 16912982202)) (node (lf 1859779) (lf 124805575901204) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 855785088431357972) (lf 3260685) (lf 3260685))) (node (node (lf 1319065) (lf 113258758275150) (lf 1319065) (lf 1319065)) (node (lf 4899528773) (lf 9371873826633658515502) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 1044959919260631078) (lf 893003) (lf 893003)) (node (lf 3293509) (lf 7969840199041750106134) (lf 3293509) (lf 3293509)))) (node (node (node (lf 204807) (lf 3375485) (lf 7674737335355692335136) (lf 204807)) (node (lf 26941189349391) (lf 138547525812336) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 981896876469731404) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 8560117989505461846028) (lf 1859795) (lf 1859795))) (node (node (lf 1140973581) (lf 119855693643820) (lf 1153024870511509552) (lf 1140973581)) (node (lf 12819161239) (lf 126454441230422) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825607806998102042) (lf 9371981937213971415130) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347516) (lf 7674737325460087685134) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10671579275) (lf 102263507779642) (lf 891817185998585918) (lf 10671579275)) (node (lf 1144019321196232862) (lf 125351037157420) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003056068993060733092) (lf 1022413882503069718) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 1044942872669356052) (lf 3277079) (lf 3277079))) (node (node (lf 92370051022980) (lf 125351037157383) (lf 92370051022980) (lf 92370051022980)) (node (lf 15638012101) (lf 9150620984139798331438) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 1022431476971077688) (lf 1958091) (lf 1958091)) (node (lf 3211601) (lf 140747555438614) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1187973) (lf 125353251864583) (lf 6936768495413189017636) (lf 1187973)) (node (lf 8781505959783715651750) (lf 113260301500460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 9372081008709192351820) (lf 14027432137) (lf 14027432137)) (node (lf 2007269) (lf 140746884349964) (lf 2007269) (lf 2007269))) (node (node (lf 14026940557) (lf 138547391594540) (lf 8191291214212866113584) (lf 14026940557)) (node (lf 16711622809) (lf 126454441312358) (lf 16711622809) (lf 16711622809)) (node (lf 1576329145188302926) (lf 1117019159479058534) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 141304358953199) (lf 792716001010696212) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 103364831690892) (lf 112155958018055) (lf 7969930297422576746566) (lf 103364831690892)) (node (lf 4765294659) (lf 1144039658134208556) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 1022408385615937568) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326247) (lf 6493974572352735019030) (lf 3326247) (lf 3326247))) (node (node (lf 15503581351) (lf 1035947767908483077) (lf 15503581351) (lf 15503581351)) (node (lf 14698504331) (lf 9371864826031473524794) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 1022431477910601798) (lf 8389500973) (lf 8389500973)) (node (lf 3490139) (lf 7674728324857902694426) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 6493992592248802672672) (lf 286725)) (node (lf 3825541159) (lf 119854284357639) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 927843785336537146) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554371768524) (lf 999913473130086480) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1384593) (lf 10604306476) (lf 1153018272636338212) (lf 1384593)) (node (lf 1450033) (lf 10604118060) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1144027563506188366) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 846754799297921038) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 837765192095219719) (lf 1044931877553274928) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 138549069316208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14966972575) (lf 9372081023002843512934) (lf 14966972575) (lf 14966972575)) (node (lf 141304358756543) (lf 792718200033984532) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12617777292) (lf 1035940071326973957) (lf 8191327255104513048646) (lf 12617777292)) (node (lf 14161600707) (lf 136347495825452) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 1022420480244023328) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457325) (lf 7969714098252183502870) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335431) (lf 3309929) (lf 8560081971703559094304) (lf 1335431)) (node (lf 15637815465) (lf 1117018059967332357) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 9371927876426256826426) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040714415) (lf 6493974566855176880140) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 125354929586183) (lf 7305703377987562766374) (lf 13624270987)) (node (lf 1466419) (lf 927843788423544890) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 9298276019115222040654) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496542763149099064) (lf 6789122473134578204686) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671562903) (lf 95666438012974) (lf 1153025970560024632) (lf 10671562903)) (node (lf 499771) (lf 918836583665713196) (lf 499771) (lf 499771)) (node (lf 140752388292816) (lf 124804099375118) (lf 140752388292816) (lf 140752388292816)) (node (lf 3547567) (lf 792724797103849492) (lf 3547567) (lf 3547567))) (node (node (lf 122606218043535) (lf 113258623844430) (lf 1153049062452035672) (lf 122606218043535)) (node (lf 56630687948871) (lf 918829987267182638) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 1022431475628900388) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 6936804516513626652694) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3473779) (lf 1153024869437767712) (lf 1613957)) (node (lf 26941055082509) (lf 1117019159478976517) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 927853679196356684) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 7010555458514021908492) (lf 811059) (lf 811059))) (node (node (lf 81605370723237347941498886) (lf 95666437472300) (lf 7305739412282139934768) (lf 81605370723237347941498886)) (node (lf 11363716799950563344404) (lf 1144026466142371916) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 16711884953) (lf 139646433362006) (lf 16711884953) (lf 16711884953)) (node (lf 9445854496202495295672) (lf 1153018271159943182) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14563877015) (lf 927843786880041018) (lf 7969885255928744820796) (lf 14563877015)) (node (lf 69823216705583) (lf 1135019264605519916) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 124807186710548) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 140749836845076) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 1135020364721520718) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 1116988373153267758) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 936845486160740400) (lf 811051) (lf 811051)) (node (lf 3260743) (lf 8560145016600784257046) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204817) (lf 3506557) (lf 936836689597956128) (lf 204817)) (node (lf 91276186993368266130636814) (lf 1135043454599921784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434569) (lf 1026932872743518284) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389599349) (lf 7231979437793722482700) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288473613) (lf 126450682658821) (lf 1153025970023153712) (lf 3288473613)) (node (lf 1107989974287270038) (lf 1026940572411920474) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1126020317460381850) (lf 9372063002007264231514) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224653501) (lf 1153030365788028942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 1116994970222804999) (lf 140750239793214) (lf 12550627467)) (node (lf 4228325409) (lf 139646433148972) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563847118798886) (lf 1044959918186889238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 114355383959572) (lf 3178785) (lf 3178785))) (node (node (lf 1368103) (lf 9060614230) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 9298276001523035996206) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 891816086956720188) (lf 1663147) (lf 1663147)) (node (lf 3424599) (lf 7231844337501482516506) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 8560027928508030550048) (lf 548871)) (node (lf 7046766629) (lf 1117012563415990362) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 981886979388653626) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 140753059471464) (lf 7584211023) (lf 7584211023))) (node (node (lf 1646761) (lf 112160790339660) (lf 1153022670682914852) (lf 1646761)) (node (lf 3288703017) (lf 837765198806204462) (lf 3288703017) (lf 3288703017)) (node (lf 14698569923) (lf 9298140911126400680014) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 140747017977870) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 927837189676056622) (lf 1153049059767681072) (lf 5570207763)) (node (lf 105016045559987) (lf 1144052854421438588) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699514015) (lf 138001326563388) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881521099733975230) (lf 828750296124751892) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88521357582479) (lf 112159246647372) (lf 8560289158177139441734) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 1144052852273938476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 1022435873407041568) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408175) (lf 738672808435154966) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3457387) (lf 7305739403486046912544) (lf 1597579)) (node (lf 3154485291) (lf 1135032458745249797) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784587) (lf 9298185936127558189114) (lf 52232238784587) (lf 52232238784587)) (node (lf 13577312605488510992432) (lf 720652912367501324) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155085) (lf 10604290160) (lf 1153022670817132582) (lf 1155085)) (node (lf 1466531) (lf 1035930179480633402) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 119854284357718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283577) (lf 6493992582353198022670) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1677910037) (lf 1116988374025961518) (lf 8191246182614638837816) (lf 1677910037)) (node (lf 8389107771) (lf 1026922976333217836) (lf 8389107771) (lf 8389107771)) (node (lf 140751985574048) (lf 936826794463068174) (lf 140751985574048) (lf 140751985574048)) (node (lf 3227913) (lf 882802288551657492) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843104918) (lf 1026933971449659397) (lf 1153049062854688862) (lf 8191210140627843104918)) (node (lf 127007486173379) (lf 9371864819434403758126) (lf 127007486173379) (lf 127007486173379)) (node (lf 1049465172316979368) (lf 1022413883576811558) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408193) (lf 7969822184643240591382) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3408249) (lf 8560145022098342395936) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1135033558256893959) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439694991) (lf 981896874993303628) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007267) (lf 8191147079233580695564) (lf 2007267) (lf 2007267))) (node (node (lf 113811198828687) (lf 113254932512773) (lf 8560118009296671146032) (lf 113811198828687)) (node (lf 12819308711) (lf 1035941174596911182) (lf 12819308711) (lf 12819308711)) (node (lf 52233044189267) (lf 8486529214475047567450) (lf 52233044189267) (lf 52233044189267)) (node (lf 1007675) (lf 1153022669206519822) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 981886982274367546) (lf 1153035866433257532) (lf 1269787)) (node (lf 105015911243935) (lf 1026933971449659436) (lf 105015911243935) (lf 105015911243935)) (node (lf 134705812644037) (lf 124808529051668) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195157) (lf 999902477677985812) (lf 3195157) (lf 3195157))) (node (node (lf 8338730055520019054755) (lf 1144027563976278094) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 981880383795314734) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 1044959919931719728) (lf 1958125) (lf 1958125)) (node (lf 3490125) (lf 8191246163922941165590) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598041) (lf 3408255) (lf 8560262115688654241824) (lf 598041)) (node (lf 105015240155307) (lf 1144050653854679160) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396576851988690042896) (lf 9150621000632472748108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1024117) (lf 8560172032700990390284) (lf 1024117) (lf 1024117))) (node (node (lf 5436219409) (lf 7516553223) (lf 8560172052492199690288) (lf 5436219409)) (node (lf 1515577) (lf 1135026963469008986) (lf 1515577) (lf 1515577)) (node (lf 191323345494092) (lf 9298194966416557129828) (lf 191323345494092) (lf 191323345494092)) (node (lf 1139548161054703804) (lf 8191327224318187470862) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 102815008776331) (lf 1135009369000722439) (lf 8560181070686570725444) (lf 102815008776331)) (node (lf 4094042145) (lf 1117012562409111596) (lf 4094042145) (lf 4094042145)) (node (lf 135805189808295) (lf 1022418280818081818) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326241) (lf 1044953867785797652) (lf 3326241) (lf 3326241))) (node (node (lf 10847144907794660253702) (lf 138546787303429) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893214411) (lf 918836584336949306) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 972880880249536572) (lf 8389533805) (lf 8389533805)) (node (lf 3227993) (lf 7231916395095520575514) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 8560036935707285307424) (lf 286739)) (node (lf 11342766245) (lf 1144034160575987717) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 1116994970223034426) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 1152999579327774732) (lf 8523735119) (lf 8523735119))) (node (node (lf 5033271307) (lf 10604290134) (lf 7674701308757696561188) (lf 5033271307)) (node (lf 7583703057) (lf 981880386882322478) (lf 7583703057) (lf 7583703057)) (node (lf 134154915823812) (lf 9298185947122674466894) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023655) (lf 6493929531958414721038) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 95666572017710) (lf 8560136028093227171896) (lf 14161207443)) (node (lf 105015911276715) (lf 95663283355692) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967054497) (lf 1022405085738827788) (lf 14967054497) (lf 14967054497)) (node (lf 17249067261) (lf 972865486348091412) (lf 17249067261) (lf 17249067261))) (node (node (lf 122606352326799) (lf 1135019264605519877) (lf 1153040265822011472) (lf 122606352326799)) (node (lf 125907840311491) (lf 8043618181331607306286) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807456308923179341512744) (lf 140752723378208) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391797) (lf 1153012774138593302) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 8191183119025716002848) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1144039658134208517) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784527) (lf 9298194943326812946490) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312604388730732592) (lf 7231862344203410636812) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9887797121270329483268) (lf 138549069316101) (lf 8191291208715307974694) (lf 9887797121270329483268)) (node (lf 3825623077) (lf 1144016570537721914) (lf 3825623077) (lf 3825623077)) (node (lf 66526426882073) (lf 125351842578518) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185273) (lf 6494001589552452780046) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214797333) (lf 1135002772535476270) (lf 1153035866164822072) (lf 2214797333)) (node (lf 8389107757) (lf 1135009369000722476) (lf 8389107757) (lf 8389107757)) (node (lf 811043) (lf 124804636262420) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 999895880608120852) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1035941172919189582) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 927837188266770478) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 909421) (lf 936839988602601510) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 1153022669743390742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3539321) (lf 882793494069411872) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 1144040758250029158) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8191291231262545068174) (lf 1117004865827684428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023635) (lf 7010591487311040937996) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581174406) (lf 8926183468) (lf 846773493143404592) (lf 7600842271574581174406)) (node (lf 16577405079) (lf 1144027565653999694) (lf 16577405079) (lf 16577405079)) (node (lf 104576584825608357357961242) (lf 9371972930014716657754) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056379) (lf 1153025967741452302) (lf 2056379) (lf 2056379))) (node (node (lf 1270064576834265106) (lf 1035930177802911802) (lf 1153043563014766652) (lf 1270064576834265106)) (node (lf 17114325167) (lf 1135020364117164076) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229124) (lf 17181728788) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 104459779162132) (lf 3162391) (lf 3162391))) (node (node (lf 6778363941) (lf 119855827861590) (lf 6778363941) (lf 6778363941)) (node (lf 15638012103) (lf 9298185929530488422446) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 846777891659677752) (lf 1941675) (lf 1941675)) (node (lf 3457359) (lf 8560226081394077073430) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253511) (lf 3539327) (lf 1153043561135718432) (lf 1253511)) (node (lf 105015240155279) (lf 95668115193900) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448525) (lf 1144026463994773580) (lf 14027448525) (lf 14027448525)) (node (lf 2040053) (lf 8560226075896518934540) (lf 2040053) (lf 2040053))) (node (node (lf 14026940559) (lf 136347495268359) (lf 8560181059691454447664) (lf 14026940559)) (node (lf 8120639529) (lf 1117018062517633124) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451407) (lf 9298276031209849946212) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902398014) (lf 1153043559927758862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684894363) (lf 927853682350473292) (lf 1153040265016705092) (lf 12684894363)) (node (lf 1441185969645944864) (lf 125351842578476) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9076843046387410583718) (lf 1022431474957811738) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227943) (lf 6493947550754970746902) (lf 3227943) (lf 3227943))) (node (node (lf 11745419427) (lf 139646903238742) (lf 11745419427) (lf 11745419427)) (node (lf 14698537163) (lf 918836586081779770) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 140754334220348) (lf 7315693645) (lf 7315693645)) (node (lf 3391835) (lf 7010591495007622332442) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 7231916398394055458848) (lf 1335429)) (node (lf 11879653541) (lf 1035953267681312868) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 8486484160886587736122) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 999876089398591500) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 119857371717722) (lf 1153030367264423972) (lf 11476770955)) (node (lf 97318457376912) (lf 1116988375703683118) (lf 97318457376912) (lf 97318457376912)) (node (lf 16376283332) (lf 9371981930616901648462) (lf 16376283332) (lf 16376283332)) (node (lf 13872496543863466164280) (lf 7969669057857863204878) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1243006692703223812) (lf 1035923578652311557) (lf 7674701319752812838968) (lf 1243006692703223812)) (node (lf 9224227824150619963546) (lf 95665028186156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248755921) (lf 846753702403866636) (lf 17248755921) (lf 17248755921)) (node (lf 3195139) (lf 828752495148040212) (lf 3195139) (lf 3195139))) (node (node (lf 105014032031887) (lf 1144026463994478597) (lf 8560289163674697580624) (lf 105014032031887)) (node (lf 15369609413) (lf 9150422825756193669166) (lf 15369609413) (lf 15369609413)) (node (lf 128108608659657) (lf 846766896543399972) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359035) (lf 7305703369191469744150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 303109) (lf 3539313) (lf 7231970441589584003104) (lf 303109)) (node (lf 12550758539) (lf 126451354222597) (lf 12550758539) (lf 12550758539)) (node (lf 100949364581849158054887438) (lf 1144016568390123578) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958515) (lf 8560027917512914272268) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 139648580960261) (lf 1153049059096592422) (lf 918813498284261508)) (node (lf 4093943829) (lf 1035940075085283404) (lf 4093943829) (lf 4093943829)) (node (lf 1777865) (lf 1135033558256894038) (lf 1777865) (lf 1777865)) (node (lf 9445854497302812360888) (lf 6789194530728616263694) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5972959257) (lf 1144009971924451374) (lf 8191210156016643063868) (lf 5972959257)) (node (lf 1564735) (lf 981896874993221676) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 124805710135316) (lf 1859747) (lf 1859747)) (node (lf 3326221) (lf 882806686598234132) (lf 3326221) (lf 3326221))) (node (node (lf 1319057) (lf 1117005965339246597) (lf 1319057) (lf 1319057)) (node (lf 5436416071) (lf 981880382318886958) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1022418282294476848) (lf 892971) (lf 892971)) (node (lf 3342661) (lf 8191201127926667378710) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335879) (lf 3391869) (lf 7969885240535582031904) (lf 335879)) (node (lf 26941189316623) (lf 139646903238768) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 9150566957436944203852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 1153022669072302092) (lf 1859763) (lf 1859763))) (node (node (lf 2214731791) (lf 119855827861548) (lf 7674701315354766327856) (lf 2214731791)) (node (lf 16577454231) (lf 10604118102) (lf 16577454231) (lf 16577454231)) (node (lf 122610245066907) (lf 1117012562409291866) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050675216444) (lf 7969885230639977381902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550660251) (lf 102262098051079) (lf 8191246185913173721150) (lf 12550660251)) (node (lf 4228358201) (lf 126450683002924) (lf 4228358201) (lf 4228358201)) (node (lf 9003074083391570215076) (lf 846759199962005526) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162395) (lf 140750642249748) (lf 3162395) (lf 3162395))) (node (node (lf 1026913085091496068) (lf 125353386082390) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564335817) (lf 9298194936729743179822) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 1044959920468590648) (lf 1958059) (lf 1958059)) (node (lf 3244369) (lf 8560289131788860375062) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253509) (lf 126452897726469) (lf 7010555471708161441828) (lf 1253509)) (node (lf 8781442908838841073806) (lf 10603905068) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 1026933971449725006) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 1153043559793541132) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 138547525812268) (lf 8560226095687728234544) (lf 11879587985)) (node (lf 136351858360472) (lf 1117019162029260902) (lf 136351858360472) (lf 136351858360472)) (node (lf 14967070927) (lf 1135033558256975974) (lf 14967070927) (lf 14967070927)) (node (lf 141304358953183) (lf 828744798566531092) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10738679948) (lf 112159246434380) (lf 936857580318883910) (lf 10738679948)) (node (lf 13356277955) (lf 126451354222636) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 792721501991600160) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260715) (lf 6789122477532624715798) (lf 3260715) (lf 3260715))) (node (node (lf 8486285992611741450374) (lf 1035947769988956250) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8043708269824413548682) (lf 927843783591706682) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 1022439174492110918) (lf 7315497005) (lf 7315497005)) (node (lf 3539291) (lf 8560172040397571784730) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 6789140497428692369440) (lf 548869)) (node (lf 7046766631) (lf 119855828041818) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 9150512904345811009594) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1022439175163199568) (lf 1957999) (lf 1957999))) (node (node (lf 1646737) (lf 95668115193863) (lf 7674674287159932289060) (lf 1646737)) (node (lf 3288719405) (lf 136350046027820) (lf 3288719405) (lf 3288719405)) (node (lf 1794259) (lf 8486484171881704013902) (lf 1794259) (lf 1794259)) (node (lf 8523800663) (lf 936826793187508238) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 837765197262700590) (lf 140749300269104) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 139648580960368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587295) (lf 1135043453861691504) (lf 17114587295) (lf 17114587295)) (node (lf 140204310388959) (lf 936833390257324052) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521357615255) (lf 1035940073407561804) (lf 1153040265150922822) (lf 88521357615255)) (node (lf 8338874188302428700867) (lf 138546787516460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 1022421579755667488) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506477) (lf 8560009908611962896406) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597575) (lf 3342697) (lf 1153018272367902752) (lf 1597575)) (node (lf 15637881001) (lf 1117018060839911524) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027648652) (lf 8486529196882861523002) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129722499121) (lf 6789122472035066576908) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476885643) (lf 125354929872996) (lf 8560081975002093977638) (lf 11476885643)) (node (lf 483379) (lf 102265185288250) (lf 483379) (lf 483379)) (node (lf 48934106488855) (lf 9372062995410194464846) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299961) (lf 7231844330904412749838) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10671546515) (lf 95665028186119) (lf 7674728341350577111096) (lf 10671546515)) (node (lf 4094124077) (lf 927843783054671916) (lf 4094124077) (lf 4094124077)) (node (lf 122060287901856) (lf 1022399588314824718) (lf 122060287901856) (lf 122060287901856)) (node (lf 3383707) (lf 828759092217905172) (lf 3383707) (lf 3383707))) (node (node (lf 122608365592727) (lf 113258758062158) (lf 1044957166320730204) (lf 122608365592727)) (node (lf 98530627489893313900199942) (lf 918829989012013102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 124805576359972) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522875) (lf 7231952421693516349462) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3539315) (lf 7674701306558673305632) (lf 1105927)) (node (lf 33538393350157) (lf 1117019160485757030) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609573945487) (lf 927853680941187148) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 7231916387398939181068) (lf 679987) (lf 679987))) (node (node (lf 96217938927759) (lf 95666571690028) (lf 7674674293757002055728) (lf 96217938927759)) (node (lf 11363716799950965997588) (lf 113260301566030) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 16711885001) (lf 1135043453861691478) (lf 16711885001) (lf 16711885001)) (node (lf 1024123) (lf 7010591488410552565774) (lf 1024123) (lf 1024123))) (node (node (lf 12416458905) (lf 102263507566650) (lf 8191246184813662093372) (lf 12416458905)) (node (lf 12819325103) (lf 1144026463994478636) (lf 12819325103) (lf 12819325103)) (node (lf 107598382910851810972958756) (lf 124807320944660) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293455) (lf 882808885621522452) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 1135020364117164039) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 1135002771931185198) (lf 7047028805) (lf 7047028805)) (node (lf 1007659) (lf 1022431476434206768) (lf 1007659) (lf 1007659)) (node (lf 3342663) (lf 1153029266813255702) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335889) (lf 3539325) (lf 8191291205416773091360) (lf 335889)) (node (lf 91277957943850287122169894) (lf 1144050653250650117) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 9150611993433217990732) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131109) (lf 7674701295563557027852) (lf 8121131109) (lf 8121131109))) (node (node (lf 5435957261) (lf 126452897726508) (lf 7674728336952530599984) (lf 5435957261)) (node (lf 1107986675349635222) (lf 1035947771666677850) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956382669815962) (lf 9372081016405773746266) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 936826793993306126) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 1116994971229945914) (lf 1153043563148984382) (lf 14698111115)) (node (lf 4228259873) (lf 1026940568519524396) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563297027211302) (lf 1022405086678351898) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 999913472794427412) (lf 3211553) (lf 3211553))) (node (node (lf 10846892702916925472774) (lf 136347495612421) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107537483) (lf 9372062977818008420398) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 1022425979681292348) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473751) (lf 7674566195271317061658) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 1153011675298037792) (lf 155659)) (node (lf 3825606697) (lf 1135026961187028997) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947140) (lf 1026922976333447226) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 5903597691702104670220) (lf 7584210991) (lf 7584210991))) (node (node (lf 7379454317793767374980) (lf 113260301951054) (lf 7674692301558441803812) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 918829992099020846) (lf 7583703085) (lf 7583703085)) (node (lf 14698569875) (lf 9371927887421373104206) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 5903633721598635327502) (lf 2040055) (lf 2040055))) (node (node (lf 1812127763) (lf 927837185984806919) (lf 7010609525898806263864) (lf 1812127763)) (node (lf 105016045559963) (lf 837765192095219756) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530023070) (lf 124803965157388) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 9445881521099197104318) (lf 846764694902669332) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014166282391) (lf 1117004865827602437) (lf 1153043563685855302) (lf 105014166282391)) (node (lf 11953940559313576148996) (lf 7527109347266800336942) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 124805307924512) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 8560027923010472411158) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3285391) (lf 7674674284960909033504) (lf 1335443)) (node (lf 3959791659) (lf 1135032459349426276) (lf 3959791659) (lf 3959791659)) (node (lf 44535523139599) (lf 9371972912422530613306) (lf 44535523139599) (lf 44535523139599)) (node (lf 111225344864161882050265136) (lf 8191075021639542636556) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9887652990688889487364) (lf 10604306544) (lf 1153024869840420902) (lf 9887652990688889487364)) (node (lf 1466515) (lf 102265185501242) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215052822) (lf 1117012562409111638) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238713) (lf 7674584203072756809742) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214797335) (lf 1116988373152940039) (lf 936849883737489464) (lf 2214797335)) (node (lf 68723570860077) (lf 1035930175722176556) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 1022431474152505358) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 891809487940616212) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627843104910) (lf 1026933973664432206) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 927851487757353094) (lf 927837186521940014) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9150634525732254580904) (lf 1022418281623388198) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 828744800982728726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3424633) (lf 1153025968949411872) (lf 581639)) (node (lf 90673421184014633310388236) (lf 1135033558995271782) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609439662223) (lf 1026932871938097228) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007251) (lf 8560081960708442816524) (lf 2007251) (lf 2007251))) (node (node (lf 6420178585566483398790) (lf 113258623778860) (lf 1153022671488221232) (lf 6420178585566483398790)) (node (lf 12819308695) (lf 113260301779022) (lf 12819308695) (lf 12819308695)) (node (lf 52233044189259) (lf 1026940569324912730) (lf 52233044189259) (lf 52233044189259)) (node (lf 2072827) (lf 7674692289463813898254) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707987) (lf 981886982408585274) (lf 8191327249606954909756) (lf 50031738707987)) (node (lf 140200551866543) (lf 1035941170838618156) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644005) (lf 15234465812) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227925) (lf 1044938474622779412) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 1144027564110495822) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 9150566940944269787182) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 140749300326448) (lf 1941731) (lf 1941731)) (node (lf 3359055) (lf 1153030366324899862) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598057) (lf 3441023) (lf 999887084515459104) (lf 598057)) (node (lf 97318524510351) (lf 1144052852273938437) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 9371981929517390020684) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958565) (lf 1153029266142167052) (lf 958565) (lf 958565))) (node (node (lf 9731956877) (lf 9060614188) (lf 1153029268558086192) (lf 9731956877)) (node (lf 466969) (lf 1144034162723766362) (lf 466969) (lf 466969)) (node (lf 1826911) (lf 9371981942711529554020) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1153040261392826382) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 1135009369739460666) (lf 1153030369411907652) (lf 120409073901723)) (node (lf 3825606689) (lf 1135026961187029036) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394310) (lf 846761398985261082) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 140752387293204) (lf 3195173) (lf 3195173))) (node (node (lf 10847144907794593103878) (lf 138547391594582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698520779) (lf 8043699252721969889338) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 124807186972732) (lf 7584194637) (lf 7584194637)) (node (lf 3277145) (lf 7674638252865355120666) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 6789194540624220913696) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1144034161046044762) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 1135009369000951866) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 738667307118788620) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812062219) (lf 10603905031) (lf 7674728330355460833316) (lf 1812062219)) (node (lf 91882494582086001678942224) (lf 1026916383156109358) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14497235140) (lf 9371972923417646891086) (lf 14497235140) (lf 14497235140)) (node (lf 2039929) (lf 6789077437138304417806) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 981880385204600878) (lf 1153024871048380472) (lf 12013756563)) (node (lf 105015911276699) (lf 981880382318559276) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248805073) (lf 1022408384273760268) (lf 17248805073) (lf 17248805073)) (node (lf 17249067257) (lf 87967104499732) (lf 17249067257) (lf 17249067257))) (node (node (lf 87421577519247) (lf 1135019265209892940) (lf 999913472794525776) (lf 87421577519247)) (node (lf 15369543875) (lf 8412553062806469427246) (lf 15369543875) (lf 15369543875)) (node (lf 108807751456828358694338600) (lf 1022408385884373028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 6789194535126662774806) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3457393) (lf 8560118000500578123808) (lf 1089541)) (node (lf 12550791339) (lf 1144039658604183652) (lf 12550791339) (lf 12550791339)) (node (lf 52232104534031) (lf 9371981919621785370682) (lf 52232104534031) (lf 52232104534031)) (node (lf 974965) (lf 7674584201973245181964) (lf 974965) (lf 974965))) (node (node (lf 9731940491) (lf 138549069389948) (lf 1153035864956862502) (lf 9731940491)) (node (lf 4094107685) (lf 927853684028194892) (lf 4094107685) (lf 4094107685)) (node (lf 1549287205854838808) (lf 1135032458745249878) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141303956054201) (lf 7674593210272011567118) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3825410069) (lf 1135002771930857479) (lf 8191327247407931654200) (lf 3825410069)) (node (lf 8389107757) (lf 1144016568389681196) (lf 8389107757) (lf 8389107757)) (node (lf 1876195) (lf 124804904730644) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 1044931877552914452) (lf 3195149) (lf 3195149))) (node (node (lf 158331889188880) (lf 1035941173053407310) (lf 158331889188880) (lf 158331889188880)) (node (lf 1035941177349128326) (lf 9150512897748741242926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893027) (lf 1022431475763118118) (lf 893027) (lf 893027)) (node (lf 3195205) (lf 7305757412386998288406) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3187075) (lf 8191237162221244547104) (lf 1630343)) (node (lf 1433647) (lf 138546787516421) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 1135019264605601868) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023603) (lf 7231952416195958210572) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574514024582) (lf 9060401196) (lf 8191201142220318539824) (lf 7600842271574514024582)) (node (lf 12819259543) (lf 119857371365462) (lf 12819259543) (lf 12819259543)) (node (lf 104576584825608357357895706) (lf 1035947768579670106) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 7674728318260832927758) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834265098) (lf 1035930177937129530) (lf 1153049060572987452) (lf 1270064576834265098)) (node (lf 17114325151) (lf 1144027563506122796) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229092) (lf 1022405086409916438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 1044939574134423572) (lf 3211543) (lf 3211543))) (node (node (lf 88255274378863047984037892) (lf 125351037157381) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 9371972905825460846638) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 1022420481854636088) (lf 1958115) (lf 1958115)) (node (lf 3490127) (lf 1153035863883120662) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384583) (lf 113258757996549) (lf 1153049058693939232) (lf 1384583)) (node (lf 131403519221903) (lf 102265185058860) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448521) (lf 9298276018015710412876) (lf 14027448521) (lf 14027448521)) (node (lf 16980549861) (lf 1153035863212032012) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715085) (lf 136348502523948) (lf 1153030368069730352) (lf 10805715085)) (node (lf 8120639513) (lf 1135032461027147876) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418639) (lf 9372063007504822370404) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544365527102) (lf 1153049057485979662) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12684845197) (lf 112155958018053) (lf 140750642446404) (lf 12684845197)) (node (lf 1441184869865881632) (lf 1117018059967332396) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076870067985174806694) (lf 1044959918455324698) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260711) (lf 7674539171474529533974) (lf 3260711) (lf 3260711))) (node (node (lf 127005338427555) (lf 139647037456470) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893197963) (lf 9150503897146556252218) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 936853182742134846) (lf 7315693613) (lf 7315693613)) (node (lf 3440987) (lf 1153022670011826202) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 7674638256163890004000) (lf 1597573)) (node (lf 12416524453) (lf 125351842578437) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027697860) (lf 981886980865081402) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911023) (lf 6051207673089068548108) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 119857371365383) (lf 1153035864822644772) (lf 13624254603)) (node (lf 11879694480) (lf 1135002774213197870) (lf 11879694480) (lf 11879694480)) (node (lf 16376332484) (lf 1117005965339525198) (lf 16376332484) (lf 16376332484)) (node (lf 13872496543863466033208) (lf 8191029986742780477454) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1237015) (lf 1035923580733145134) (lf 7969849224932702535736) (lf 1237015)) (node (lf 9224218816401005428890) (lf 1116988373152940076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564335777) (lf 1022421578413490188) (lf 14564335777) (lf 14564335777)) (node (lf 3416479) (lf 882795691481792532) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076303) (lf 1144026464464650316) (lf 1153043564356943952) (lf 122606218076303)) (node (lf 8412634141899923931268) (lf 9297996778346138517550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659625) (lf 1022420480512458788) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391803) (lf 7674638250666331865110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 565253) (lf 3359091) (lf 7674692299359418548256) (lf 565253)) (node (lf 837765199679471754) (lf 126452763590758) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644900102929465358) (lf 9298276008120105762874) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974947) (lf 1153011673955860492) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 139648581017726) (lf 6936804530807277813808) (lf 1171471)) (node (lf 7852040213) (lf 112160790151244) (lf 7852040213) (lf 7852040213)) (node (lf 2040025) (lf 1144040757645852758) (lf 2040025) (lf 2040025)) (node (lf 9445854497302812229816) (lf 7231916388498450808846) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5973155865) (lf 918836587625283642) (lf 1153025970828460092) (lf 5973155865)) (node (lf 4228341807) (lf 1026932871938015276) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 124806381305876) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 936849882931986452) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 1117005966212005966) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 1026916379263680558) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 846773493613166640) (lf 909411) (lf 909411)) (node (lf 3162439) (lf 1153024868766679062) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204805) (lf 3416479) (lf 8191246169420499304480) (lf 204805)) (node (lf 34637904994319) (lf 139647037456496) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 9298140910026889052236) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 7010609501709550452748) (lf 1728691) (lf 1728691))) (node (node (lf 3288473615) (lf 125351036813317) (lf 855780692398161968) (lf 3288473615)) (node (lf 16577257623) (lf 136350046027862) (lf 16577257623) (lf 16577257623)) (node (lf 1126021967331868874) (lf 1135026961187209306) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020088513050138345532) (lf 891790797719519246) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698143899) (lf 102263641997370) (lf 8560181067388035842110) (lf 14698143899)) (node (lf 4228358193) (lf 7516897324) (lf 4228358193) (lf 4228358193)) (node (lf 1892455) (lf 1022420479572934678) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 936857579513495572) (lf 3195163) (lf 3195163))) (node (node (lf 1026913085091496068) (lf 126452763508822) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638077641) (lf 1116988373153480750) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 140752723574840) (lf 1859787) (lf 1859787)) (node (lf 3260753) (lf 1153049058022850582) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384581) (lf 9060614149) (lf 7674638258362913259556) (lf 1384581)) (node (lf 8781505959783715651726) (lf 119857371365420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 941365585509941392) (lf 113257214558286) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 1153049057351761932) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 139646432804869) (lf 1153035865627951152) (lf 14027071633)) (node (lf 1531963) (lf 1135033560538775654) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 1144040757645934694) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953151) (lf 846759197344448532) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12617777306) (lf 981896877879017548) (lf 8191291226307494019142) (lf 12617777306)) (node (lf 13624713411) (lf 1117019159478976556) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1022413883174158368) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 6936696430122569564182) (lf 3309867) (lf 3309867))) (node (node (lf 1384489) (lf 1035947770123173978) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8043708259921224646714) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1044959921408114758) (lf 16980484325) (lf 16980484325)) (node (lf 3178845) (lf 1153029267081691162) (lf 3178845) (lf 3178845)))))))
set_option maxRecDepth 524288 in
private def p31856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f840db87a90ed911c623892d300e14bd6409885110c14bce39f88570eca06da3f6c8490fda12ea978c143011d09c613881fc8fd31fa43aac8570ea94b660a392d89083217c4208648a5df10cc25389a68e5f1cbc03852e3836e4b8c3ac47eb8fd61d3642c874ca5db4b743954737820e048a0abc1570e6d4b861a092e0a5d7014c02a82eaa5d319bc421c851108619223cac85f0f294b9e3b292e590ae1cfa971c8490ed14b2697192c919614b8e27984f719191e3e34484ab0f1e158a970c33f17d14b7e3ed92dd90b21cda96dc14925b303f404752d781fe023a63ec4f309ea31f2397c72f023a20bc3a852d58976485603892150fdd4b4e39688490fb94b4651b8a3b011d4b3e07a808ea59b47141b852cb8296023a964c4f5190546fe36791bea5870c1c96184daa58f0e141d7449f85d60b8c08881430251125e24b864f093d4ac636984e309c2176c95852c5870a0df424a52598da2188c92c52c38f4e1ed43fe52c18da21a4430d870aa4471b4c911482b8d9e488a3f2c8510fc9172e30684610b9620ac21d52bfa2f2150485052bd8c1613cc3439250a5770404047528f8f6a1e9a410c839104117462e885cd251d4ae6143826890d321a43ce86f38d921bcc3218302a56f174c2e89288a56b47c442d52b38c5a0a1413d52b18caa1c42957c5d10b9a0d5c8d847cf90d61f3a3f3c5310fcd4ab634286110de14aae07980d0a5530e942b152a78ca20ac424a839300694a962bd862ca54746bc950c22305f94a7e19a929d850e0dd294dc3ed083d4a661ed808ea3730fbc8dc524d8daa46dc18f91bb05620acc926529786721b5430191be8ebb215c3ae5295a42a01c28dbc6d50bca08ec11e91b6a52708842d8482b9056217c3e85291890612b2947c6930e114a3636a834f0e1d1c9e3938780a517182c378482d905a172a944c48709bd4a1e36386870de9492e36a865f05620acc92584e690bb1b5442e84e0a50b1b540b484e309c2179442ec65f06411c7e38f885ca507118431852398d960f9c2fc9238a5031c9c42d86daa4ff1b5411b834f0c461c4432b8320a4fb033422c527b873a107a93cc6d70e350c6e0ae831aa4c349843f252778ca2197c24c52758daa08dc1a786230632195c38847f390d61fca37bc6c90ded49ce19c86d524e319e4374526f8c2a1bda8f6c6d523d949b61ba926b90ba217c3d65269847a05b4921526782ba490e1a486d52485499633c8498a44b1b54155922486371b5415583490635122e244848b00690a7e36a83510e210a6e14f80850535498e4188630a4c3214443743f787ee0fcc01a525f8d921b6492ed22b24b71b2434286110de5159e2988566a4b30d3c385525786aa1c2a92ac21b042a155a929c5390a7a07f2928d1d10de120a639388290b951fee2e5885b10d620a2391c7230ff51ece2fc84e909ea1b2492886d910b61c9c3f988690f65494627a83eb0c2a1b2431b863b0de247bc269524f90be1fd2926c3fb24970fe401a52498de247be8f787f4a48f0a3c3165245a45221ba921c2ab0641490629d853d006948fe34384f70de11f2e41c87caa47b217442f8832a477470c418523990da1c7c3fa88690e4e216c27486d90c76134a91bc60b246b1b243795233851e18c2918c2ab24431b541a48237244148be29b86770bfe155a916c23704fd48ae90e88688e431b24390522990a2207a913c22d0512099a8e7d1cf0b951f9e1d285668f1f208441c87e68e4308b41a186f910e21c843c7828704cd48961a483188de31b2437852238cf21b9a910c15d0641487e3f9921d90d6216a90dc8390f1d48663c7883910e1485e06b80d50052020c0945215905e1cba908c2af0cc2045417243b186fa0ec20eec043042a07728d9c74d02af21643b3415582ae003c0aa50638d2a46ca82ed21120ba0ef48315213a426405c1099024a427083c1089036a4230efc1e4905aa41f14e42b585e6a41b07040ed41dd83820772905c05707060fb41d752098a6e14ec1cf5059a41241641e19068889311241c183aea4130f2c1e39052a40f0f3c1e8841ea40b08441069004a407015410c808e9e1f05dc787520180ae0f5404751ffa0ee18a483551fd8a721b4434886608edf21643b747bf90ae1efa23dc47b011d47ee0dc85070a5147e61ef808e8b6f16dc2de86490606210c42887a0a3ef12fc29451f5890e47a636984fd23d147ce312845ca3e321ac3ce51ef8e3e21b28dad1b509cd4766297866f0bee47622aac5370aa947b618d831d0ca2175437651eb8da60fbc27247b38d9218541f586f10c82134a392c7250f6547a61fa84dea3cf14dc1ce855ca3cb19b42fd83370db5478e36a82ab0631477636491e28f3f1b248ee872710b6475c3cf871f10da478e37a86f70c6e16d436d51d7860a18f48eb51e190da477e42f879ea3bb1b243ce8869060a190c37a51db854e0c0a8ecc1d50a91475e18385bd0db547561ed85b0a3a71b243f987f50e4e1c7c42d886d0db216d437851d18b9621b48e7c85f1055473633285f90db5472e34191c98cd20bc434f51c7850e185c1a183710de647163d591c390d621a28e0c5fb066a1b7a8dfc6790dd946f63918872a377139432f831ea373121c27251b789ca46d6246848f006946ce29c861f03f615da8d8c6930e2146be0418089054516ae118822f163d16a62d4808d0b55) (ReplayFast.packedGroup 6 0x1ef4038538390ae1a6c9c0c80d10954dfe420886ca6fb08dc141535f8bfe4d7a9bdc0a1019d130e33a84c30d7d4de638f884ca6ef19c49935375844e16b29b9c6670afa1a729b8c1d5213d4dbe11385b0a6db12fc33a86baa6d708dc18c44d7a6ce135a9b4c0a101ad495e3009256a6cf487c370536587ea4a229b1c487073a12529b0c67b0aa94d7e33b8554a6bb11d49adc3ed26b3180493d5357814203429aac5d30dcd4d4e23a83ed08a54d46311934f8d161c229a6c6230e1d4d2e2fc86d8a54f180495353498c0620aa9a3c5ff10554d1633293438bf213a4992921f0db14d063ea87f8a67f180c37553278c061b9a992c48309d20f9c26952d98c42140c38452d38c06108a961c21d03c54af611285aca5530fac26952a78cf6495e1ce8554a44f08942d852178d16483631087088fa71f4c8edc7e50955475e07980d4a38f08b441344558bb6115285cd0b90ac2461a8e0c37d076546f63379324a3770acc9534471809e11c205ac039016946d636692c29e1f1b2495e45cb87ca172a051c05101451e3e298878e893f4bac24f486b8da646d22dcc043241916de2dc85b690bf1b1c8eb48598d92471a42bc68925511c8630b872090a31b548dd484f8a6246f2424c6d3264d211e3689256908b1b348ed473780961cda41fc53125a509c602a82709073088c96c44d58d92135241bc6c7238120be3079226905b014c90b482382e63c3a40dc0f905450c1e36683068a8714bc2a145638a62158a0ebc03d03ad0e3601f838c871700fc1c5438f807e0e3a059c039016502be01c80ae816300e405841238096048a090c04b0241030602480c0818b012406240c38092030a0f4c04d03d107ae02681ea83cf01340f341ef809a07ba1c8c03f072107b602681ec823b00ec08e43a9809e0ea21d3c04f074d0eae02783aa8deb1b2437a45658a621592408c85f10211cce4358732901b21ac40d47e390d61f8a119c82f04651dde41787768e7720bc39d4745905e1d123efc82f0fbd1f1641787c48f87212441147b990921ee23bac8490ee91d6642487588e9f21243a747b590921f0a3cdc7b50f351e263da87888f9b20343e64827907220b2412c839106d204e428884e8f2f21443cb480590a2204a3d4c7a910091ef63d487bc90171ea441347f18f521fc23f0c7a90fc11f1e3d487c68e63202c3984807901620923c8c80b0f211de64058778802f216400b480190b220023dbc8590f6d1d7e42c875e8eff215c403477190ae1dc2324c8470c911df642286488e6720fc32442338efa08ca398c77f046501c639980708e571cc403847298e5601c238ec72900e1005e38e8016a67b21b43fac85f0fea136a937c6c924dd0c0e366830286171b3418543058d9a0c12184c6cd06111b6636386d88dc31b1c37046df8d8e1b7a8e6c6c723991be636486f889af1b2c26b44db8d96136a269c6cb09a5136636584d88a8b14bc2a245478a5e151a2a4c52f0a914cce0289332a557014495552c780ae4b1a946c623251949c63679270a4ab14dc92a43b180ae0ec291fc615247d112602b844883fb01540fe43b380ae0eca1dbc057076d0ebe02b83ae876b015c1da470d8da21c32385c6d10e151c3e368870e8e131b4438447118da21c428d8c6d12361138e36984e289c31b4c27043218daa0c82273c6d309cd137e36984de89cb1b4c27252898da64a22374c6cf0dd1073629e81cc870f14ec1c340d380a2034a06bc05101ad15de29c85768253014c09440d580a20352067c051019d034602880d0817b010405e45578a6e155a2adc5370ab515d629c85748ae714e42b945718a7215c22b7c5390add076e02181da83c7010c0f141df8086077a0f0c04303c10e7e022839e86331b5418c431d8daa0c7218fc6d5063d479636391e48ab314dc2ac455d8a6e1572376c6cf0dd91bae36786ea8dcf1b3c373532f8d8e4cba994c6c7265146e636991b8a4a701549295209808a482271fc247048638fa238c3bd08e1028e06780a3014b02942f3533ba6760a2c1478b20a6772f841438b86a6730ecc29d83850cc14cde822911706de436a99ac18502fe026c05e51bd8c2215923ebc6c90c2a10fc37c91bd0fad4cce05280d0a66308dc1a3827ea65f1b2c3668c22a65b2b4c27b8ae0a65717dc0ea824ca6531b2c3648ce6a61f14bc2988cec8d8b1a143438cbc85f70bec98746c38d86192c36253278cea121c330530f85f2023a3d3c7a70f6a4c3a940c6c7250121a68e1880e8f3b1b1c43447278e4e1e72992c52f101e1e4c2a282c10af20bb435e53238cd617cc36dc6c70db54c863cc878590721e1298fd0931ea20aec88b531d808a4c6e25f84968dbb1b1c36e51db8462476a90ec28703aa421226ac48309e61352434c6db243a21a23eac8390fa94c6627986f0a5034a043ce531790ce1c941b8525d8d8e497436d531582e205f2986c1d526194c4e15382c0a623197c24e530f90ea496a40ac2c1102a20e43cc530d8cde14bc2fb8287045a0cc42a2824d2617204c4288782a6070a1c9815309a4361e8a3c5c86b0f154c1e1008dbaa5db4bb403840b580e24bb405a5305a3e21eaa981c22d04cd4c06243849ca5ff12fc35d52fd8d1e1aea40fc81f10a21f4a97dc2ab05c54be603d807f05314bde41c88148e7f012442b873f01854b4e30885628e5b212439680708edb)) (q (ReplayFast.packedGroup 6 0x15a42b5856d14d624bc35d86a90d7924be6988d33009a3aec0278ee5098615b45358569145224bc77782d903e651242dc855a925f013475d82d31d9a130c16d8ed5258224ba514c04d14523aea535c04d1d7619ec514c2d303ba28a476644c3809a3aec02982df05b20b4c766804d1d76130c33d81dd145329ac75944c3809e3b948e08ecd009a3aec6999339011a0f4c1ea84c31dde16e477b8ed91d66156c5144a6b85763a32514c6990a8228a2497c04d1d76013c772856903f63bdc34c8a6b068624baa80c2b104760c62848c55d044215522a1c6670a8539867309091048a435a353c6a70d5a1982a7fc0f126f553f60298051036553e60b784e729f153ee1f784e2a9f305bc435832089cf197c273486b8bca08ec11e886aa9ef120c26d54f5869646c2a79d495109553c610f81e2a9df1d143b054ed89b61c8c439923ea6cf4c942749366a9d74e6437848578a62215aa74c1410251137632f84dd236e0c82a73d21f09b153969d1923d248d538e36c93790d35538634993d8a9bf532c31554dda03e536e8238363205d4e0e30685310afe4e0a925c863104a18aa273c4e707f6492a98cc6872631536634793d8a9af162434d53d98daa4f62a6ac86f10261a6a8f3c67b23cd527e2fb82f103aa527aa69c57b0c12491aa68c69b2702158aa67d2350b860c0aa66c69d2997204c41a54c9851e0932989c2f12625491e2f89246a98f17141808840a98b20a43c0477d904e1df2a61d3ff2469530628193a4a97f0bc41538841109a1a72a5ec4ff0e1152ee11081e2a973195424486bb296f0f6c1cf54b58c160d04a1254b3874a48fc27b887129631f5421d54afa60a0dc2a56c28f06e152ae1178302a95315e495354a78e2a20aaa52c4752535528e1f783f9073d5266a4c8870902320444195413a82621baa50c589293f1514a4e869c8a8716242a1549d90222132a4dd1c3246920f63c4883ca933209431654978caa1b02a4ad1c30de1524e336832d0db5524691d86f0a91f05a48dc548d873a1272a45c35702514fde1d983af24164fda354c6b90d520b4c2b85489822a044c33054878c3e09eaa3dd47b0e3952160a28128884f16b49e285b28843109c2e984208edb03ac3b6846ca9070eec1bd811d28be0e2aa40c56103d151fe0758769036d51f63e3877aa8f71d5409054798072039c38e545581c600e402581070e5d116e1f0945488ab115422d47918c361c4214bc72b0f220a5aa3bc847054151d61c587bd0e79469634983570e1942e685c91a4a7d302249f45473824200540f35471908e0a6aa37c2a104460894361546da29a0da489a546b890e057c27054698c96195424c54678c460d6438754658d261c22a31c5cd0bb6108aa30c6932419517e3de8752a8bb04e4a19545b8d261c32a2cd1f128af1eac1b954558d7216c2a29c3c10e59514604682a0a89f17b433683330db5513634a861f03f615c2174c20b007a012c098929485c30ba432b82e0a897089c1f086b90b65512624884930cc1511e2548898a88b00b405e541581de5052a21c1170cc1510630e86950ae150fe083811ca87b153c0ef543b8aa216caa1cc2d505961982a1bd3ed023950d622283aea867042408e48098e8a2022221c443075d1d5e39b87570e9a0472a18c00f016150b6048942ca85f4b743a05405a80a1d0aa16c0c30e824b74058542b82a61d7439a5429813203bc06846f3a38647c437954278f5a1eac8ef91c30de550963669423104e1e8c43886f2a84718fc3229421a46a507e8f08302a83b08740ef541b8d1e0b8aa0cc7430eb2048a94cc0452531505e19883251669505604c80bca827204c34e51d389e6474aa08c7331095503e97a8542a81b190c181540b81be037480f5409812e030aa03c0eb01c23a8aa02c75902413c7e01d803f007a3c7aa01c6950aed50061188268a3830f3c8e053ff902621ba9fec3a109614fee2fd86dea7cf0aac9f353f981e203529fbc61d0bcd4fd630b86f8a7e71e5c16153f185560b929f7c34f046e496432b8320a7bb0aac1a593db27b94fb639d8750a7d70a9c1928304a7d3020c15053e7868e4f9611b832089734a5425c47ef8cfe1bd225cc7ef09714f8e0fd82eaa7c3039c23992df01654f7e2fc86dea7bb1a4c1a5870aa7b7177419053d9855619829ebc1d50cde15129eac5c906154f4e1968844908f1a4c3118846a7a3075416053c38bf24f0a9e7c5f30bf62dd297fc68b25fd4f36311834f0e214f2e38f86e0a7930fac30c8440a78f1a2c38653c58d1a15da9b3c5f926cd4f0e2fd8b40a38f18648e353c18af215c29dfc73310b54ef616093bb8f3619229dcc5790aad4ede2df86f0a76b126424b867b073d4ece1c98494a49b05a492651eb82d247aa9d8c327045e0c1a9d7c6250bcd4eb640987a0a7571c8c43986f4a3a719fc33291d2a3db0ce48f653a9847608f424553a787de4a2292bc59b24ad4e96348861b0e114e8e2fd83350db5474e8e984d30b76170436c922b0de14e868e184d30b821bc29cfc6bb0ade12cc1d084aaa73b15e41d0856ea6c70fbc300839d26c6144420f539b89661a6a9ccd22b0db54e5e0e281daa72b03d413f53938c0a179a9c8c37d075d4e3e05d808ea71b186c34885770ade086c2d945a1898e168435d538b873e12529c4c11102510e463dc8390a70f493c26953858716) (ReplayFast.packedGroup 6 0x17acaee8727295557861988287045a4caaaefc7170d161c2aaeec1d5045e5322959c61f289a07ec2bc92b2ab87216c2e195c2abb7418ca2695d987aa0eba952c28b2549135e1f384e909ad5316144822d298a0942a66d4cd0c59575e9ff856cabab0cdc116828923ca574e995878910cd4e669cc9234a7a7524c95a93d2a9570a9c19594aaaa9314c4aa451bb8cbe46ea8e8c6c923a11ed607387b4aa8f0eecaa3551d826a5472a5cc49129714e0e3449382a93f19bca4f45cb8bde172aae2c3252b89567e2f6959eab3717b4acd5529864e54a2404c0971011461633f9184aaaf038caab5535812e54d2a63c12f036d51560979454a9671854a5945c78b8e531a22dc22708b5508e2df942289770f3425d52d780a64b5aa9bc0e12a6d54f6070953caa8b0f3caa255d1826a0472a16c0db2859520610394808b431a342d053738d024dca97fc71725fd56ee07c95baa87b0884a1e543b844250eaa93c3f52a4d150e2f5854290af184c42b540b81c2502aa03c0ed280d4f0e2f693c2a4af19cc92b53cf8bda4f3a427c685109d1cde0968736907f1a1441f4271842e09c2ae7c223103556c607795b0ab9b1c649bb44c38092130aa89c0ef2a251aa61ab86a88f231a443c855cb8c0646fa9c8c3cf27210ec61e783b0ab9318940668282a3a314c48e8925aab8f0c9414595c4a62f0ccc1459317289d4c4e3349312ab8b0cfca57952cab8747c418155c1a3de1be2adfc5b50b7a5082965c223259556f630f8572a88b51141cf55bb843a0a8aadcc21d03b556de11285b28e3b0f24076871cab6b19ec2ad55b38c061bb2ad8c0992852189406741d7837e075aad7c6730aad56b60cf9356ab57174c22c55a98c4a115aad3c13f0e5912ee09f84ba801b00fc3dc872d001a0e2aad2c5dd0bca117272fd38d0b5102a61128e5e814f02a405385e6ab0703ecac1409f813e02f2207c5f907ce13a420752d782824b5aad1c33305e24c8c9bc9372ab4305940b09240ab3f0a3c9d1959da47a18c2acdc28b0c59566632786550d7d565e5718ad509e22bbaa02c6d10c461c2432985e685035024087940484f30a042ee8278ab2b183c13455938a621824414459b8b365132ac8cba120c630da0b3c5ff02cd563e2ea86ecab1b21d437b536b85564daaac5c0f126ad464e2f69492a30b1994a754eed9dda464c2199184ab131734388507b83aa41eaaa7c3a50afa1e3a983c107260d50fe096943e8f6b553c21887b4ab0f4b74ab555858cea5222ac1c4190179201e4038596a8870ebcaa183b282330464a215581881255f6048957caaff16a48f3c60123cd55f606d80b0aaf706fc0f35579807e0f0c94a415782ae02c2abbc3d3011d54de04b95369ddf069477744bb8d3212eaa1ac3d1286906562278195285155d694a876b036d55ce3a19408a8eb101ca3a956caae31d9c0db444387a2110aab7c14b2ab12026070843509a2030c40484faaadb039c20380b0aad7024c0585555826a55823dac7dd0fb61ed496e9555077a0e9aab4c227011d559e24384e4a60f04b498355658ba611729c4c18727110b761b290be85af0b5c16e8660a60f04743a58755260d558e1e983aeaac3041ca8e555f832e54c2168c2d12abb0b243305557a5ba1edcaab48c3890e138245fc8c3117e023aaadc6210e1d1d5e2548756aab3089c17e555788160e2caaac0130161514e0279452aaa7006c011808eaaa30064010808eaa9f0ef4218846c8337066ca98554d881602c2aa5c37f073d5526420881d0acd551e027837b270955161be91c1075e550e30e8570aa8304d4a19409f813a027c2f3553f8e5a002c08e553d886a030aa9dc263018154e610a85b8aa6f10cc061553584ba0302397c03b0e5d54ce01d813907921cba0cec19d26f554c60a293888f830eec1bd83a707161edc3e0552f8c421c42a8bc45507da114ca3186252a2d54b6192833f108954ae33286daaa530d0411786f2aa4f142426f427784de09dc2f355258212520a12ac19b2711092e12585bd04a950ee1ed943a8a9f153c0ee52e3825e043c97181208fd7042409c811d0fd612daa91c1150251548622783ae8eaf04b40838756aa3f03d41ee844501a651341da551d836e46cc08e51f9879e113c9c84e5f820247e2729c0970181375e6eb836b06ca397a6ebce5306c239526cdc0a12481365e6cb8d9b1bae0af46a04d2f81ba34baa8dc6291b154c1e083812098db15ec6364da986d635026a8cd51260e36a2a8cc0ef2a2f026406755158a6e14f4a0e4d9f81da037c6974d979b2e351415b8d3a9b2f0ae415d8d9e9aa308341038d969933175c2ef845319323542a89c09901a536eea888dcd040636eaa88c211040e36b2a87c3d31d99048e3ad8122993314e46a98d4d1a7e34f43148d490862158464c550d904e1e8c184550b810a020c17e55098116023417e47e982461fa425b415782ae06daa83d1f10f2554166b68d69057634daa81c12f02454ce6027804b1ac1485611081de9ddf111ca144ed58a6e14e49ba92bd125d201e403872a9d9b14e429d83b29d770f5c1cf4eb390da477c1824d339bba0dbc6e64a6b8cde15041604a299b0235e415d8d38925f36546ef836f1ba1059e33b86ec82c7059c0b180348d53188428691b08adb182c33f92348987012c2618ea08ad7485425b44c3809e01347728ebb0986))) (q (q (ReplayFast.packedGroup 6 0x5cde33f928aa3df47bc98c57358c164c62985d30b26555cce15382c4ae6313bc0d75421868a185c1189420ae5f0a2431642b58a8a0ad434e572da3e2203ab95c86d23be52aab94c61907ca20a2b52c3eb2d495c9e06681b0a3b7476c43757258c2e526ab91c6172309533e8e191f1299d5c862f285db03ea5852b3dc5312cf55c7e2be93d68acf18442b3571da6d654040fe53bf854e4efca49571b8bd6209ab09c17f030a026c0b8560d83b65834b09571981e20342b3cc2ad2cf11e7e1a0879eae2f54a43c0571585e219fcb7d4645a3be19148e75713a3861e02b88c67f2e155c3e17893c0ae1b47c4a55570b86865c028e8c61123a15c2619086570e215c1e432934aae0b033413c47f590da05343fa46498d921922b81c339063548ce2f89232a75713cc9d584d4ae03185c91a56ff82d24f9ab7ec60b0bda4e62b7dc33110b1508e3d094228c9317143248843251e508e43794ce8b8b1714a1156f9819602aab7bc2ed10b15bd60d881ad0142034ab79c5fb066a4e62059c09101b602cab78c53107d659eaa28c08728a15bbe1789316addb05a48db56eb8a1652bab74c35723615b9e0e7867727715b960d4870503552d4654286a916a12df65ba857d16f95b8e14395c4adc30ce49b5510f85e2443ab6fc61b0add5b76145962ea8b30cfc19282f128b254b2a65c6090afe1a04a6556db8cee5b662ff855cadab0a2cb6a56d785e2571ab6ac60f0c615b4e02280430ab9443e198910eada3188c1ac8710ad9f0fbc21156658bf64e8c143822d2cca218a921c353290d1e6e3cd886682d7194c1558349248605b4975816b24815b363a787dcad97050c95056c9842255d2b63d2b529555b168f88644ad870d4c95956338a0a58ca224d5db08921232322c5c50c8a0c0ab60c45f0a4d432686f90c8ad7f01040be56bd879655d2b5dd2df0161525e3279496ad730f2c39656b7a35e0952b5ac62508b15ace11694c8ad6315e41c48554ad5f0f2c236563388ea58cab56c34d2c015aae09d9574ad530134024826aad4f0f9441356a58c32209ab51c57928991dde02a80570aed1d6e0f387770eb558fe304963e8ebf1d7c0a856a1950a0a1c54d568596d60a1c5e650dfad0a437ab4fc14d09b14b7e96f846c838307040fe45658c1215fc3408564a95b4e8c93594acad3b4bcc06141578126038c0ab569b86c60dbc82451b3a36606dab4cc57f0d021a72b4bc6010ab157ae22f95eaad2b0aac1a593db29e952b619a94acac130d2cb045693867a1e42b48c60d0c595a3e09d83cb0ed95976298965c89cb0ab4272568d87ea13f4271568b87ea49f2b44d44d1a055a1e1a993e2ad0b0d948105683867e08c41835681871202b4210567f82be1404270567d8a62184c413567b8c2620a21cac033072a57fab3cc2af00694c4e1178325049a4c8498954cba996491aaa2d5450ae944de31283f509fa123c11a9136acef1a542ba567589b2172418356738c1a598ab38c62507ea179ab37c325262559b60fd82e2abef5134afb9062acd70b3413f566986d20dbc8215667811602242d956658f0a0942887c5f103aa162488785450c862052b31c4610c5559861a99600acbf1404a57c15f29f54f0619394af295520be307921b104a20bc9e09246acbb1a244214267a4362094133862d278307949e052b182be4ac2b2dc231051652bc18156598c361a442b856578c4258f2a3fc72d28fd595634896538a0654ba958c4ff256158f61f6963caca3188c1aa91b08803100431850e9a1d214748734c698bde17ac634564f88ea0fb4211564d806205c2b25c11902e1592655983271511591e07c80bcac8b17f4413437f86fe0ff2b21cb0505162a7ab20c3eb09b54a0e3069282ac7f15fc316563d88ea1162b1dc5891a0158e620b841d0bcd4f961a793e4a9432094318510f8bd65282815d10f21820db481556378bd616242a188110c5958d6399880eac670fb493e56318b9a176c20f54a58c065292ac7d58f063d58be307862cac5b1a342b8562b830a03e499a536b868e4daab14c0710fc211b2b0cc2f1161557b6af696191711201e1e58806a0f70cc483d5627843207f2b03c15d0a0e581c92156258af63412b11c5eb0af6534c40893d6ac433b0c21c90f4a90f07eca43561f851e5862af6c28f050e2f8a9f1c69527c544deaf684dea25744dc7d684a92255587602980510361217642e85e509c5586e6728ca709e23322b0cc28b1645585e2788cc4ac2b09ec9558282ac2716c42ab561183ea09e2b07d0910b621552b06d5ff011a0f6cb05c1db0aad0c760ae831cac13478cb03c5dd2361581634086090afe15949c0869cac0717c41285255a4aa47562ab91d50ab9532ea65869a90d753d42ee926689cf21ac2738320ac03141406681aeabff157484881daa4fb189493e55fd846e0d341905387a632120c279938710d957ee92395f9905220c2afbc22707aa16caafac143025157ce2bc862ca9330a2ca4c55f18b12566a963c1b90301139611a81f503991126a26906307aa4b1c22484e4abdf1404247559b8c1e566a247c48d02c61384271848f07f600d2246c48d07f2137aaf6c65b0bcd57ae0da852688f711f423d55e98bd6162497b88250a86101431555e78b125796a09856caa1b1b34a8654998c1617ac2b685892931541e19281d52956541c98955e3864a) (ReplayFast.packedGroup 6 0x562abeed3792a55575e33f95d6afb70ca41a09398abaf575ca6b54d18afa53425d8cbbd09ee2ec2becc60b0cfe218c430885b104a204c8e1862d0d3a0d8c2b656638b12598ab25c8252c955f5e12980e504995f561948bfeafa75f4c28e851f20e95f4e8cf852120cd4e863f993a0abd357a49c357d18bee471abe7c6150c2e2e429ffc67f2e6e4ffca6b57cd8cfe0d0437a57cb86825032be4c61706861bda915d22b0ded5f1e343970aa81b1bdc37a85c32819112e2f2844b05055f1611896a4af8713d49374afd8af62bf2be0c60b0ded5efe1449594af7b15ec42b57bb820211fabdcd5f72cd95ece19491ccaf5b0ca4b4192b52a555e7e1ea82210b6559b6328864b2cd95e5e027804d0acd592e1b4862ca9c71a042f6857f29c5570630a84f50de1135627995c109a955a61f597b2aa4f0d44283870ca82719fca099736a9bf18343078bbaa8cf218c412959a99eb20d49148564986f15fc2bd8cf4986718842294c3187a60eca613c28b2505307633c849c9823029cb254c0381fa0a8a5f9c66b27452e662968419092d2cbe33d839d0842424423d4aad87be55a24aacaad12aa141c2828c372f3e300a4aac955186230445cc8c03186a3074a338c370c164c644388785104a549c5f985ef07ce4e1c59794df0e3230cc14792472bd218c42bc8c270812059c91783232f2d537e4aa8b99180630d460e8c3128ce30dc3058c110d0e4c6443888252a4e2fcc0dc85ef29be5eb4294546792aa1c548d24b9992aa30c4608979f186e52f438a9467183a2e642788b2f05360a24885579f982230c4306923f10e22094a938bf32eca2cbaa93cc312f3e549abdbc2f10cd21a72bcfc9552b9a30ccbcf8c30af6b1c649a357b38c2a4e1abd0c3f52f094ade95b882aaecb0a3c941569f8d0e4a2aa93d247165d49ee34786c0986b121ca934955986a06e44aa8c370a0e3044bd98717186230cc341866506ae49ec5cc86230e22192c32a969f17e65ed4431886125ee204cbb2569f92aa30dcbd983570a0e49ec5cc86230e221954bd097b324f62e644aa8c370e2e30cc1ab86651822120c1f384e92f5e4d2c601885b2c021fccb4f527b92aa30dc38b8c330cca141c60886a92dd2300c2ed927b17e65ebc9448c1ca4f7255461b850718621c5c61996e90bb64abc332927b10661c7cbdad3a3165d49ee2f696d52be2117c93d8c26af67255461b97b18a0e4692bd7c4f12685255e34786be92ab255c5f989552cbe3072bd5c4bf0a5925564aa97ab18055eb625f8c3292ab3044343848312aa309c33584f3037217cc30a83eb247e53ac4368323249e136c0a6817eaf5730443438955184e19ac279895717e617ccb198b99165e185cbd4c33529d5255e4ab8955184e19ac608938f89e64d0a4aacc110d0e255460191f5183a13cc9ae8bf324724a2c618495592aa2fcc3d98957ae9a30724aac67b073a18049b19091183a304424183eb0c2a13dc343895512ae1bc4436924f09b606e40a6849702fa130425e938eaf4f19fc37857a58cf6155abd1c28b06e9537e9a385290a56309c259845f29ae1624a6f57a1acfe3072bb2d7652ee2309abcfc5790b124a9c61354a78e2a1c242e694a6a8e74ffc98c47598eb21dd4a39579d81220302bcdc6710dcd5e661ec804500a203cc965512586ce4492b7cc2372df15bb610b828290a35bb442853af846e4ebabcbc1cf04955c1e3919706a553120c27892a8af2b5bc442d536789e24d9abc9c14d02f95e4624b8489073d5e0e083872eaeb70f9c413574ba45e54e42b8571f8bee5c7ab78c6cb2de1581e1a49606872b18041ca56718da659c2a4cc343293154d606f9534a6c719ec9b1568b8d0e5d2a2b3c6850acd05ae2f0816a98d317b463445098a125a2a9ebc5f727ad4bfe33a92fea97b1c54a5e4851867205a418f86512f062142a3dc04d28f55cf62be975b26e520562fb93d703aa2052a4ec5f70afa4f5ca4e9372adcf5bd407981b08d431e5c40982c12dce1a82a5ec4ff2f221b9cb9e864b0bb652f2bc8c4ff0b9a174ca5e865509bd5e3e2ed84dea6ab057c2809354adbf1a44b6f578d88be108abc0c08b2f015e2e38a9346af1317fcb6957878e4e0c0abc2c0cd23e55e0e2e986ecaf03020c23f577f95fe15fc58254118a5e5044a6b53bd83aa4ef2bbec15f03555dee1188302a50717bc9415779a512174c8df575ba93a5d6abbbc32505815dd61be839ea7ab477c92793d4aee7182c31557718cf64a9c1ce857927374e6c24a47e982661fa2b58c62b2d621042bb7c499093a12f41cf53d5a7aa136ab53c5f92d4d4d8e9b193a6aedb0e7c24e576b8bb61092bb4c6cd0c2e08c441357678d9a08bc2f88826aecb150ca6b838909661252a6bc66729ad5d8e4099422aec30f6424e575f829a06aaba6c15f2e995d761c4849caeb7199c2fa8544ae9f1894ba75759a46a496c30a8c9aaeaf4a3c43a87a50e46120c27986f92eab170426d57538bca09f2ba8c57f10ad5d3e066827cae9b1404461535589c2138c3279354ae97185427b86f8ae93182c30a8aceae8f0534b00574582b6032c0d745e38bc609faba1d5bf2731093e1168289049d5cf6b9e86e6ae8317b436c573f883e0f7cb0753f3a7e62182b95d72b0ad95cf632784dea73b0f94315939d08755cee1189728863b0ce418e564587ca5912b9cc57f0ac5)) (q (ReplayFast.packedGroup 6 0x2c0ac24c05100aa0a0a91ec62d247a5fcac22d8451bf5610ec218d88b08f10a41d858459c1215846db58439af615846c95841881602d2c0cd81919e55cb69eb972d295560fe17895c4b07714dc29c8227307560f629b85390b5160ee1ed85aeb07334546bf82451af15f76bee869c9adb35ac6b6836f1acd60de34095a2b06b086c0fe583386662e341938c42b06310641cf582f8cb6193424e5665866a5992c16c32106755896b128cf8b05703bc0475829854e0cb41604ddf8b9e19340bc86ec9b5736ac6ef82bb1aa9609e10d9252b04b11d41d858238cb6193424c5821867225526e8c6291ba1546e6c9951b1afd5e1e11782a706de0d94bc3932aa6430a9c337822f03aa4cac99082c0b03f196c326981d87b21262c0dc00f2ba160660ea8b889b3704446cd581787be5fda967c3dd259d60562fd952ab0070a2c87255ab8b9a56aabd3c28f204155961a19316aa9f0a1c1478924a56f0ca436f51d38e3220aa8d4c48323a5254e4a9954f00e6015c02880792352573438c89492aca4adc4a255658e3219c4ab251a992a6553c02b80510cf246a44a284550a3a559637385cd2ac946a64a980791292553c039805700a210a48d49349256f4adc23f894f09e23bd28d4c9531292259cbd384b30e2a25c491f8cfb90de204c8e4495392a6014402b954f19f6538c4a2896f096625248d4894f09e212fc4b39803232f465c7788433231146a6aa793a719f5254e02880572a9e33eca71894512a6222c4a484f12cbe253a4a9c51d00a2015caa78cfb29c625148d4888b2cbe254c4a754e388ea115267dc96f2a9e015c028893f19f625c4a71894508aa1474c0a91a909d2222c61a894eb02b25148fa894f09e62522a71c95f127e553c03980790852118423f981529c6467ac0ac7b3129e553c02880530a42605a67dc96f12be24fc03980790966604c4aa981519f6251423f846129c61c5c4b3866527062522a71c05700a2485e7758439230533eec09895512be24fcaa7805700a212cc22a8cfb0a3a253c90b84e912ce1994a715815b02625544af893f2a9e01cc02b805500a201dc03c9815128a115467d851d129e13a48d458158852118423f917f216a467c2b0871730293bd68cf918f08663bd2c0bd77d111560562d8919c99f70fd467d57d987ca52cabd3c67f0d0225c4c098954af0b1854bd3554faa9e253c280888aaa9f5e144a297d90a2613bc4a9508d83aa0bc48464953897e259c02b805500ee01e425989490906600c4b793471056254c2d985cd2a9e15cc4aa5803890613a449f980312e2604c4aa83a50c26553c3c794a912a5604e30d86910eed600e33286830c2a4c6443788130d3615e4953895f27fe254abecd7d92f0a2512becc88b0a0e14044b889492ad2253abc2c5051115592e93e98032f09399e33285ed0c1619fc733964b06ba0d7ca66564b9cce19942f6860b0cfe15b4af2964b10e1399e2f686652fb254aa3cdc79b058939067208e67059a3962c06c22d0bf60d0c30b86c909d20f9c41b886310b6209c8e1863f2e014ae611692b8ae7f26ec4dc8034ad3b6034b4e973f02d22c1cb46981195ba13dc567580f88ea1082c06d73f09de4a141a4973fad3a30f4b9f980b980a13dc609573fad1a057c557569dad3a0d5cb9f8aaeaeaf05a4b46573f86965a72abbd5770e115a76b4e84ef25095a769588aaeaaef176c94448498d1e2122684c0912d3933c602b957699bb0fd42714cc182860952638c86d23be2e161a094aa8e4f418c96295da84d754b439395e084cb09ac2e1826496072c0c5c28d0906ae31c264fc14d06a606ba61cc6170f392f7e3439756970b2f7c61c8341193e21b48ef8bdf187252ac5c24c9fae7e337464f84f319812f7e1a48c7124622f7c684834919e25c0c14d871b170a602614390e4b00f13a49a5573fae9a2c0a9eac2e303320b9a638c6ef0d2631c2683c4ff091d33ee310845c99e333c41a18bde99e348c45814c9f8dea1a1c660430b89e6120cbab93d5061621b42e186f898e33424c048c39300e1b346849653193e1c343c887110e2a33ec2e685db0c0e188c683853117be0ca4118833f3016218c42d96a723e231c4bbd93a72e7e18f466e8cf10be65b12c05c23119f614c4366932319e25cfc63885f92d4e1b6c3d1863d2ef55cfe33d839d2e7e4a9ac04cd09301205745815809ad2a601e2838b02ac83120cb2056b587da5ad2c02c7972845600e1e883b2b00315e442b57ff8c7a1b6a3f3c6890fcd5ff60fc9402aff752acbfcd1e12d155c6e297971aabf717c4afd56f189061b34b2e83012de15b1636686db10c6216cb6297c48ff714bc2f987fb26454a069408308afef14e429b85aeafeb4bdc9eb541f845e0cbc1a0879d8f3a5fd431e941eafeb48d431b879cafe717b436d57f18c7a0c22be5c72310e61ff494797caafdf15dc2b883832bb108ee158823b0641526e2ea91bea53f185c94f926b0f5618dca4d57ed872e1272baad1c30fe6120c279975526311f9e30987e6a7731b949dc862cafd71a1ca7557e9813600d2ba1c6470c8218ec19495c3868256fcba195c30db55e7e0ee85772f3e15c2bf3c28f14e9553e309954eafcb0dbc35257e38a0e5b42a68c683074a184ca68526ba74649ac94f56638c1a598abe8c52f2fa15cee366973aafc3179420f57dfa1de1504842558b8312) (q (ReplayFast.packedGroup 6 0x5554c1786ed07fe01c46b08d27077a1932329c0f90a7a14dca0e982f1c0e608c1ec8071008a194c69497992596196c0298d391ab20af46af4d39aaaa01c2698c0710cb655546b14d2f877a4a52694c53d0a6e50746cb4653b05e608c07c83d900e201146a2865300a64b2c6d4465380e2351469a8da900e204bcc1798231c0e353407c86ed07fe0f6402297992596015c6a483bd0ca5077e0ff85370a7a077c6a84d2381e6605a690d5870e51346e07995ac9a2f606c05847d98fb20b4c99c4d1582121cba689c01103cd33a61139298969f175c2f085390a7a08640fe9203059a04049ca4a2986de346a41cc0e901c634623ecc04f009a36ca3e1c5070e0a594ca144747836a14b239ad2f31ca5196e0758d2e8ca734946a48d4d0c9b10cc3b64599807600f469d446f9b8e0dbc6ed4163813202840c140c5821e1fa2038c0c500e21484c114071818a01c4c178d2902c611bc29dc6b5307511bec1780c500e234a40b183db0cb6193423797f70d661262237c2211451058e0b1865b0c9a147424c41639b26362c1e58d3902c63454073846f0a7604dc09c8d812f32363229dc5991af209cc6bd804d1b26083401e80450e521d3429d94331acd14ee1398d7b00a214f429d80a11b3600d46ab810528f511be6c581631a2a039c69c8d93079616646bc820d00a20114a8d983911da05f46cd85ad1aad058e69c8051008a14dc29e853b01de026401a810502c604dc09c8d811b1a0f64bcc839f1afe546c23741639b1616640b180ed1afe573c51441639b2616646bc820d1b160f2c0b180510a7614f40228099006a04143978d3882c7013c0b145af80a201142ef85370b9e14ec1ec814b073e60ac21145998a6e14f40f040c580e203146ca446f87fe362c6c983cb0a6e14e4076821108e61f743a787c3023a04ac09b808f1b023b3410c821f308635e4674859903aa2df2062d82f3046147c37680450bae177c2e785390a7a14ec21185152382114c6988051013250a401a865b0cba06340c4811a80e360bc03880c5305e194c32d864d093214e421483b130b214546fe40c58a7210a41d88d89086610e46c58d910a6e14ec1eb839f07fe381c68a957d0e721d3c32d864d1a7212640be943f0336355a038d82f00e203140b1d8311b110316c1785370a7603141eb8e07073e0ffc0b1942d1a41058e29b853b07ae0e7c29c9824818b196c32680c5305e058c29b853d0b5e352490a81791b420af46f3416382c602fc2eb85df0bc2197429b853904e2115c6ff85af0dda0ffc0b981791bbe35cc6f3831f0e6a11bc64d8955065e2d3a39acc95169a0cbc600446f879603842bd846f0fb24b94a0442718cb6193406241638cb619346fd80c5aa1e1262038d82f02c61cd406286531c120f042ef83a10bae02fc22b85e10a7235340388df904e21d1cc228db70506098c5d9474785a64c1c6b142719bf2376c13883631b8d09c66ed88391a9901c66a685df0bae02fc22b85390a7a01c413898450e8e376c41cd515057636923a3c539136e0114c0f883880e3382402480bf1b8e367c10880710b5a0b3c6b140719c12084401d8ddb026e01c43f88e0b0a4212ec70146538cb6193428f84988b5b04b4bc142998ef21d1a062c3db018a036c06f85ad1c0e35a468c40c58a6e14ec1ed839f07fe031439c957d0ca5031629b865b0a7a19340628091012e16b47038d1302ea126435c92151b2d031614c85370a760f6c1cf83ff018a1d0496e80b10ca716b432985370a721934291851f0b524dd435f45ad9a4614dc29e8179242a37ac6a682bd1b490a6629b853b07b60e7c12b98270b5a36dc12e8dc7044a177c2e7842301ee0a622d6c257304e0f6c7038d690b5a00e468b825d1a3135a629b8539257916b62d68257304e0f6c0248dad1ae236bc1078d690a3e36e26b8c5370a724dd22d6c25d0b5935a61df95a68b5b14dc1ed85390b5a4dd495e82211b7a366415d8d3e8e6b14dc29c853b1b160f5c703839f1a2a0ffc01c809101b602c439c873525ca031412b8d69304e35ec12e92bd1afd35a63a780491b260f0469c943f1aae35a46c0813704261cb26b4c2d31af6098c1678d8682c7058c6c78163305e117c2d781791bde353c29b853d03c20af46d341638742117c1de982f0a6e14f4c2f81630b5e05cc0bc8d711a6e078415e8d689b0b083439746ed8cb614dc29d864d303916be2ef85370b9e14ec211981f073d058e6b3816301c2345404884092d75058e2ef85d7017e117c22b80450b9e19340bb86ed02c62724929815915a5058ec2e8d571a72177c2eb80bf08be115c070853d0a7636542d781631b0a13a4a1f96cd08d916be2ef85d7017e115c29b853900f201dc02a92ef136e610c35985ae9b0b05dc6c289ab2b425f52c2fc65b0a6e14ec326985f07fe6076c0e839eb0bf0ef4070846d0fb24b94a9b58318a7247026e8ce0d1ba2382a703c5370a760f5cc184dfd9c0e10cc6fe538982824e22c2ec0530222494ac2dc6b30b514bbe6c58d8d017e175c2ef805300ae355c22b92ef1b11616621a84391bf502bea1780aea9df53bc0a95857886650b2c2ac04925295fa64aa8c15074a301a929c53d0a760104bf44273842e09cc929585384ea0a6ac0bc27503391ae611386b9302d4dee0cb937ab0a303ac0db584f809a081c394584d82620a02c25c57d0af6) (ReplayFast.packedGroup 6 0x1ec03f8081139a285c1f384e9300e218442d88130fe6274433d827f146e16cc269944d0c82568c52949f580fa01ec021804500fe02042bc85892b6a4b424e8c74f263a29a4332807d00f6011403f808104fe134c2408641273527363a7931d008a121c4e6867b093927365348a710cca29744e8974110c620942f78a372cc647d44e649d1890e0ffc52e8a6900f60104022807f0102127433d91f5146e16cc4e6847f0b1211848b8840b1ce926a602180450816102484d8511212d24be0208043008a38e471a8e3b080a144471b488f890e011460e47dd8a5e4ba2123c24721011d3e022874f0fba125c447892f134b13fcb28492f8082006c00c93148e9f1d3cbf1489d808a4c0244ac5ed0dbd223e28a965089af17e426b4839a00e0af48144801867606123eec045092e1d3c92c851327991d3e02287498c96195424e46b9841a0f1ca2a455982763d0229dc0cd2b4a57221fac5f30bf62382057c09101b602bcbce427f8a76023c1fa87490e9e13bc00f827f050a594406683532c6615644cf8a5d146e1f742f786b90766294c22a95a50c12117c98e95c90c5e29a40f28cf48e9f14ec04783f50e921d3c066801f008a13bc2ac87d90fba0eccb2584550ba64c74400882b0a3a125a400c80109e627f45018a0b1422612c733480193c6277c4f489ef0afe399a3eed44d263a16ca2acc3530086011433d85590aba07ec2ea95c88fb3276427989f884ff0334312835304fe09e42f281fb2c951e9e4bc84f312fd1d6e29788290f024caa3a7c0cd06a6007c27797a1076607ec27647498e920fd429d808f09de5944326865309de51aa3a4c3f50a76023c27796510c9a5d3450b46eda6f21a9235cca5d0af6294a359d2d109ee26ba32dd3d706564c2a329c9d109ee26a2326c64d09e613c44e6464d8c9a27d22acc01f00860114b2585d32da6156433985b08c9b13d44d244ed854609e21fac53b011e13bcb2884ed117e19341fa84ef2511193644784f71129177e33b97888b5f1e9ca5544ed8a76023c277965109d914ee27796510a76014402988bf06a606e40d8453b80a2014c277853b0b320d4c0d881b90b33226427b88908a77015c02a805109de18948f983f52b4a0a0c1a9889909e62282276c8bf113a13cc44a446faafa10cc96f4423879e5dd2139c0e12af109c634992d8837f0aec7a7412188ea505205ac75b024101c6038982f037e381c1398839016a1bb41ff82710e9a077ca1f8d1908de34441b382cf1a3d09c603880b5026a60bcc1181bf1c0e09cc41c8271084615e401d83d9008a13b40a58b4f1b761f6439483c10a3a3802276c1bf304601c40da82730a3a24ba237c27300e228a468c442380e2608c13981b50a6e14e4211846f30b624ba237c42300e209cc6994423b04606fc35c851d1c19077e96e874d1a2d06fe139982f0dda177c2e78423037e13b40ef846f1c123734329820f1bb911be0ef827308de14ec10982111b7911be0ef83cb08dd14ee0df80b500e214ec005951c8a7702d4c1781bf00e2077c2e786ed0bbe108c09a827307fe06d429d8d150b5a19343598d6c83bf173c27681bf305e1bb42ef84230b3216bc0ef86538ca6013c1de865a8b5f09ccc11982f0bae178429c853d03fe36ec2d7966b03f9196e03880b5026a34542d68d7730ba35920efc5990cb60ef402798230296173c13984ed037e60bc37685df084601c405a813507fe0f6402280bb2406077c68a85ad0c9a35ac359d85d1ab5196e2cc98230296173c13984ed037e60bc37685df084601c405a813507fe0f6402285390ca602ec90195110c9a47046e14653b05e608c1ec8ecd1bfd193601d83cb0c5211cc3ee874f2a7d1666c11814b0b9e09cc276982f0dda177c21183d9008a14e46e38e09042202ec9018db7009a14ec1e091c11bf514ee038982f037e173c37685df084602d409a8d150b5a35d4c2e8d6289db60bcc11807107b206d429b85390b521acc76a446f80e209cc23741bf84e601c407580e91b8d02d6c178539238260bcc1186ed07fe01c46a78d49016a35341398d3f01d20ef40df84730fb6200427686d70b9e177c21183d9008a0dbc1b38d411a8e35540a5853b0d6e1c6c05d8705240632620dfc273304634fc29b85390c523554c2d8d52816b01c413998231a7e02d46a986b906de350205ad82f0dda06fc6a0847d016906fe1398d3f06de01c205ac3c104e660bcc118d3f0422381c6878071009e03a437683ff036a01140a581bf1a4a0144967821f1a76091405a817d025e366c69a41bfb05e608c1ec814b008a480c69e85611a1e09cc69f86ed07fe175c2f08539017e55f412e827d0e7224843ba808f2902087c0df8d3a84e754542e7982f30461bb42ef82730846147426084bf254236aa236d3ed2ad509ce29e8537283a60bc703982300e209cc075865b1a9a3694bcc82bb1bb509ce3298177305e381c37683ff00e219346a68d3704e634942cc874925ca1f843b281b700da11b4c1884331a911666c1785392a6e5024c238d4884e714f429b941d305e608c3268d3b1c0e35342cc83d900e209ccbcc8d3d1a820134100813b1d9a35241de947e8c9b60bc03880450c9a014404c9241020a5472326d82f1c0e01c43268d270a7a14dca0e982f304603e402283d92596194c0bb95049a4f0424a8e464d80e204d402980571a62))))) (q (q (q (ReplayFast.packedGroup 6 0x477ca96492f8bd60d0c30b92a52476496a201c2b91e4500de20185f500f6010c03f8037054225d48424037806e2964145889c880700dc52c889d051600dc47d89a912ea00dc52c889d0c2e1b242fa807b0082011403f822d0be2075414e8a2f21de39446e78673130624bc41989970806473a4d4c03714c623ecb8a889c9307010c02296d30ab617a4af949798812439a4bac6ef263a1c6a4a6c2a7284122762fa89250bea00dc49a85df123622740ea88c4913b17d403d807f054217d401b8935118a17d42ef891b0cde010c147910f210a1c6449641bf856e06fa447c043008a5a5a3ecc3290d670d144d4464d8e3e5fca01bc041006e007c021804500fe020444786b3113a125c98e864d0fb2479c21085b308be11d428e85112fa60ebc8d690a11cfa3dbc8bc8135231e083407195468fb3011424b84b3111e1acc44e864d263a25343058043132219944bc93ff0af21e9eada89828d671acc33d8675111e2534022849709661f6432687a723ca23ca3d3c67b0cea4ffc4ba89828c9b010402287a7301e19323ecc94d10c2216c40991c3136a19fca6b87d92e6d26d64a6860b13d24c6450546b38cf619d44a6804523ea125c25989d910b61acc8e189b493b3198c48bc3332fe5223e447944f1299244e3369806911f216c8e18045263a244c33d888f122e47d424b84b30d6626d64f4923f137d1ace42d91c310c2204c4a686ef00fa01ec03f80810cfe5cdca6b86b28ad704fc2b5488fa63a244c33d894d0c161f8c36b8045092e12cc4f4888f13b1244e98e885b2386253430585f5113a245c3f189132e2227a248bc85b238617d448b9711141525364f185f5124a185c4a686c90fc6280c44e91f50cf626e451083e5247e23acbe88870935308c461c494d929a23aa4b5c32f0f3925362fa8043124a262c11691e70666479414395d31441251e1999398925f010c02286010ab9236e305862c91ab43bc2038e50919f182c92345ad809616b2359c6b313b117d698e85f490f7182c2f694ea8e9f0d04a834653a1d243ba2fac045092e233c4b5874f0cf621ec51781d50bea194c03e807b008601fc040827f125e26a417882fd21111d3e467865312d617d446d91e510b647c48e1886325ee19ec46a874f23ea25344fc94ab2e3e2d3a3a7c74f0d9226d430a83e5247e251c4ec822f065a1fea4dac74f00fa01ec00f807f010209fcaed92ad1369236e3a785f512d619ec467867f11aa277c4fc949f0afa15e446d49df8082011424b816902fa145446148d592d6198c3a785f50ca6601c43192f709d246a433d88cf13b223549eb496b8e9e17d433f865313be25ac33289ef300e218440982f10d3927be2fa896b0cca233c4fe93a292d72274467887b0ca61d3c50889ef07ce13cc2418a2912d608bc1a08327236a053445b81b92d7d28a643d889d1422194c1f385f513de120c3a784f327ce053426d872310e65cdc52c49fd913a1d3c2fa807d00f601fc040885b238609fcb9b8a0293bf011402185792b6a22742fa88d513f215f446dd44d13f9235602280430af256d443d874f0bea194c46a84f3268a28a246ac045008615e4ada85f513b215f4a2689de919f21ec2fa86530e9e233c47d84e923522352467c8cf0cf6227446d48cf90f617d43a7867f11f60fd446d866523ea233c30a88d5130f13dc4bfc33329d5137e243850109bd223e333867f27fe535c279884d0e3e601c4f7487b90f6223c46d887b008a125c259807f0102177c2d985f512fe238243dc045092e12cc33c849d090201fc04085df0b66223c3a785f50cfe194c03d80410bfa0a8c4c383e712fe21ec51089d90fb2182cb9b828f270e21c443788250fca491c31884ad0b22164c204846b0b5a38624bfc74f0cfe199c4bf89e309e6513451f857d29aa4ab24bfc74f00fa01ec03f808112fd261e3a7807d00f601fc04089f9140625fe13f93fe8beb194c3a7804513d217d451385df0cf6298c24e8b03090e182c3f18a0a8beb27a4329874f0082011429785f512fe298c33c888f093a2c0c50584810c160f9c78784f3263221b492784db029a23cc0c1822f0672258a4bfc6530bea27a43a7866b11e625fc9c78a0a92ff27a434391f5137e185427b97a88fc70f9c27493868ca71d3c0208043008a01fc04087e31322479c3298a268fc71d3c02180450fc625d44c185df2b6a19ec4cb85791316199430589798cfe011424b849d096625e4243869b28e625fa4bac6ef00fa01ec0208037003e010c022807f0102479c24b842108be147428884750b6628844ec83af0d6639f4be991ad1ede45e48c7813501c6164caa347e38e9e0104021804500fe020429f87e30ca7125c210851d0a2211d42d993a70c9a4afc8d6464d8dde193432947e38cce14bc3a7867f193212cc3f1884b29ae262a3f1c9790e9e1b248e187e3247e25d48fa897f0f4e120c94886f5255a1ccc08f833d130e0a949f14c99808a125a5a7c33d0e9e27f45358341129929ae11b93e7055607ec34a95c9093d294e53591d8945328bc2be944d149527d630a94ea939b199415e82bb2fb91d3e021807f01021d3c98e8a6914ba27d44e6899f23ce16cc50bc041008a125c210851d0a2211d49d38a170c9a46b24e6c74f263a29a44e685df146e199c52e910f1201274617894cc939b1d3c52e931d14d229c433289f500fa) (ReplayFast.packedGroup 6 0x8ec24545e18bc20c82273c2eb05c60454afa44dd803205a426e84e6926b5cdc4348542925b0ce40b344578b9a174c22b4925820e04b4a41491b9c5a41942039054921b4794468490983b648ba480c13d02761a7a47dcfcd08663f4a479c05700a2419c755843320bd23ae5418a7b074a29f2470c47526a61154ad8946291ab006405d808f03762e62228c22f065e5fc436d444d88a211342f348c5834e04a245bc1432a4650e2456c0191559223e01c8d20903f0374693473581ba1cd23e2ce5d1cfe1a6473c47458e8a1f140618013074d20561bd83bb071d1e9e22280d085f30be4a0d475b810e02142d846e18ac6207c21d46d9819a18941a6937c8beb13dc56b45df81c655aa21ec3c3079645b2206c60d104a1f54230939c87eb0f94306843a857f17c4b594261865608bc15381d50cde17dc431886110b64bdc3c2879723e2476412697d730520b1418483c7041e04dc68a41fd8cde0cac117865b102a0d8cb9640818102413c1b1903881030dbc892407f8f4a4a3c391886709b216ec36f407d846e09ea03dc019011e4b2c11286bc808b40bc75284332059010e00c805325e1010601f8407006f0f0c9c2401f8a060eba00ec5070f21006e43186de8033177c00f808100fa00dc0fe82610af2006452c8997111e28bc2bd8a4b075e5b7a00cc2610af207f4021804500321e9c0fe8019131617d4484828b04c201ec03f82a1006e010c02285892fbe1c5c4c8401984c215e42fa807b00fe0a8401b8043008a223c00c88eb118a238414585892fbe1c5c479401984c215e444785f500f601fc15080370086011400c89251236553c2c497df0e2e24b200cc6c704c215e444783f5066e0064307866d00820114acf845f0841006611682610af2223c2fa8037003201f400d801d003e5cfc51086192a9e1d6c1f58a032dd622b2130c1fd0086098415f898b11d64c348f38a20857f09840fe85df00860a744cb88fb261a479c517429da8ce513a130c5f500fa177c49a8925121a19b430694e51189097e76190e304c6429a12ccef722d2098c85e41fd84b201f42fa81fd121a26e430785df138a17e401b8043008a513c1458863104a18b42bc8717137e57c4ada89ae84b317d403d8041008a01fc12c825f0542235212fc07d03fa26e42fa828b1219096603e81fd137217d4486828b00f617d403f82a100fa01ec04083ff08fe43fa0fec1fd0bea249430685df126a19b4230959f118907f60fe85fd045a09641f280370bbe17d412f846114b21b1c19b91e510c6219cb3e8725147e1e449d2833d0e2e2c0c178954f06e1097e03d85f500fe0a74040807d07fe11fc00c80d300820afc1448261048a097c70942bf8bfa08b403d85f500fe0a7430c83e5010201f41ff847f0bbe010c6e48f3120fe371415f82bd239e591441988630c621b6c52c425980f617d403f829d0c320f94040807d07fe11fc021804509de10f412c825f03fa08b41438dc921ce3cc483f8dc5057a5914431840c83fb177c47581fd11f510f601b85df08c22964475866d066e13fc4f1936714051036021807b010201f41ff847f20fe3cc415f8dc51b92177c022840d08161d6c8e788330dc22964517862f0af256d212fc0410086386c71b8e490576097c12e8e4084b301ec2fa807f053a18641f2808100fa0ffc23f801901a6177c0208043008a3b5c7098eaf1d0e0964760843f081a091415e82bf0fa24f2c47d42618bbe29642fc866d0d8e186403d808100fa0ffc23f8037003217d40698041008601146d190971d5e38dc20588ad2696218c42d96a72e7609844ad8351212907f623085ef00f6020403e83ff08fe010c02286c70cda07f436d86d9087a102c84b82bd1eb110f602080431c360af471b42598082011476b840b1c2507f623085ef0c320f9403d808100fa0ffc23f8037003217d4069801d00fe218c42d87d5104a18c43158579116e10f469683a12e525b7c12c81fd1d6d22de23085ef0086097c12d825d2e5236d46fb8d4b1b460b3415d8dd880fb01f401bc03714ba177c53885f51276513c43188252b3615e40218045116e56d451b48b7806e17d449d85df14e2513c43187852bc2240203ec8b7136a01f245bc07d0bea553c475407d8d52177c45b807d123f1a2c38b92d880fb17d4310807d1606249417895c512b6140ca7a407d866619b42fa944f10c2219c409872500fa24b4178969906e2247c19e965480fb513c433872510b647c443188250bda01fc03e82fd066617d403d82a108520104022959b2daa54b41e589631e4e430c7218377080e04d43b6496385e2258c4fcc6930696594a4f7c48309b127a6349834b25f5277ea5581d523e246f24ecd0db1ca2092484249b58bea553c14588c4933f19bc9e841bf837e445415e8f428bbf4c742ef80370bea01ec020807f010226d438a893b146e29a452e82a10b66183c14585892c6e285c8828e4f0816267a4dac5df0bea01f4021807f05fa26d448d892d211a23124dac5f525f201fc03e82fd0bbe26d451388e105e20a1c86749b58bea4be403f807d05fa26d447982f111d60a2c86749b5808648724d4c5f70eb500de98e803693070c8c44ec6710e321ba201bc03713062274b8a88ea806f260c01b85df113a5264b8a88e0930722744c1970b0d0e27a24c1c0370bbe289c44e88710f0a5784479497590da)) (q (ReplayFast.packedGroup 6 0x26749ae89f310ae272a002c80d2386001c002806300c21a14ae093192e16213c41f83a728fa079a00dc039007a0a3c12540038d8e17e41f384130f92006c30495930bf2104c3e491c309d21f2c43192b7106e5d0431b83e70fe618ec26c84d3000613bc3e6883b0e621d8c4f94003800a000c000970b02a208cc3b047638e2e247c97f93510af25b74315846112151cc61f384e90bf2104c3e487f30f96218cba0863b09b220dc95b87cd1076001400180010fc605443b187312dba15e497f88fe8037006c19a88e88f0f03ec23f47838a8e094c3c184872cfe22ac1998071007a00ec42482a50cda1e6ca2747838cea114403887830cda1e1c38b8a1514021a1430885ed2fb653644a54787866619b433a84bf007a00ec500944f10c21e5c16382ed12ad1e0e25f845114020ccc336803d007618242f6944f10c6218442d88250f2e470c16382ed292e56642bc87170c5a28541b1925a8bfb0cfcb2d454784a6114447888b10a8e5d345044547866a17ec01c8547131e19b4b3289130db624ac51288632c664a9c41089bd3002279a2a3c5fb09d2104c3e58863106d006e2fc84e90036104a129c45111f2094c4788b03051e19e42a38a670e2a5e2c3748a250672612c32d89608a8f151c8df832306720b144b045478bfe2c0c4088a2484a7094c38c95cd268e23a446f88cb0c121e64407881723861f3450d88cd123e47d447f88d92632234a129c983123a17f425f87190ce200e401e97b50f06287c938854710321e24129822f067225622a3c03d007e151c2bc92fc8f0700e401e828f04961e0c3c08787100a1f343cc8a1b238618244d6891f146a1a14a94970b12a25b8448c491d8e32573401c803d1312260c147824b268e1e0c4c088050f3123e653084bf14c2114401c803d123a247c53791f5141e23e44f684f314ae0a3c95688710f0a0cc412548118f322044a6947998bd61e6248ec9c308a227ec4f6891d0d1e28f433986bb0e2e29bc52b923f10e21f2c50d92a7132928f6516857b14ad286e01c803f08230f942f78461082127ee4e18451007a00fc52b89fb145a17ac50d854693f711444e1891d0ce64bf438b89fa9437203c406885713d924762bc89c308a224744fdca6f13da26ce42b9245247d247638b97b111692396ba995a8882700e401f83e709d2104a43ec03d00760cb4b994799807a00fc2bd8546858b08bc1538039007a00ec5c283410f461e843c2879704a60b1431b95be88a31144524803f0f32059c9388a1b11ca28f438a889d14a22914305828f2c6d1e662288a490f3219a43378a452f6a286a3ccc32308a2292401e803b0f320b1415398208f330c8c2288a49007a1e643c2833911ca255411789e31479114669c866d11ca17ec53488630f0a00e401e8253045a2474117895510fa27ec42d91c310c21e5c22889b300760b14163864305da5704528936b27ce27a40bb95391c2d21f653488630f0a23942fd8039007a21f4129822f045a2554b7f891c94d347944724985873a4c6a489c5f326464bd42a4401b8f96006a228c4511479152601e803f0cd6152243ec32310fa0cbc692895488a311444c2891323ea27ea228c5ed07da29a44aa8d3713f6239401c803d065e08bc12987810f0a47c44318451029a559a534cd3d10c629a49d188e494d30fb42f680710cd6286c3008a6911ca247469d883d049d34f61f68071104a34f43358a1b0c0234ec534891c9a7b1e1497b83ed0bda00fc038803d0a92286c3008a69123a2394127c039007a093a69dc60f0bda4a9c2bc972f11c934e619a88e4922717b401c803f09d20f9c20987cb10c6244a69bcd37065e239269bca3d0bda00e401e88e5045e094c3c2886326461b7c50d84e926ba261269ac033038658e41cf410d821a04723e9c689074a184c27883eb09061f4c21d401980324b3a683c0191a0d33c600c8cf0965f0064597485180322142699c01929f134c600c967882d700640b54d2f803258aa23dc01908f534b600c9136891f00642474d29803257ba692c0192499348600c92d6815300640544d1f80324ea268cc01926690bee00c82fa9a2f00648db4d11803246ea1fbc01907ed122e00c848a9a1f00649014cf58032480201ac0190069023e00c808e92f333d44bc90f9080e43aa4bcc40b12f133d67258e49080a391a64ccba5050e2cea61cce63048a424a5ccd22b2fe52d3e00c83dd257528863078a208e8b013c3a244518bf611420efc0e303bd2b5e07194c6955b0c9cbc347fb8d8e1fea185c687061529c633394d089ab1a1c26a4a6b8d965f1250bc5eb142d28462fb8a1087eb11841fa4a698daa4eba139c04904e5196e117865a94c70cac9904a5d8cda60a23e1c6fd0f8529662ed97ee82db05b4b7c444b8c4a112a4dcc66713711e9e07a87a694970cd4c0a4a3f868e29aa51bc2012af528be06e8e529453182ca6f4a2781b65e720c4c18929fd28862f894c4942f18249524a11864a5772505c2a72eed280e36596a493fb19a488749e38be253224e2d69b21bd26fe33f95e4937319fcaf349b58c9e52e24d7c01907c2089496d4997a5e654f2020c407001a1ce40588009002601023a2c0eb1a5d048e096810709521d140914991ac920ca419a8a76931741141b2911692c71c7c8ef82a7292616f4181495b8d0e570a49dc0190cea05ac934815d29b2) (ReplayFast.packedGroup 6 0x84c80949fba02a081481b4815a8be20524f9c14519e127b610996b893cf418caed9391006657fa376c66506660bc4376952a8023097400849d78872048a3dcc12f025a3c2a35fce9508663e722e7c1370e5d0b4679f8f4906d23cc2140c4390f71051e0dc814684cb279c4f68e7b080a39ba0a3c7130ce21a2c37385cd0e12145435f86bb044e051c17685cf0d9e254428c95df0dd24d1cae6891f037a05e40ba8339054633d442382d101aa26d4132897913ce03b414089d713db101c204917684cb27b413289df21fd09961328a7893db2e8c5f595c7188d0a0614089e7a2e639dc205919a8503279c1408407080a39ea140ced91ffe3d747e381390501279e73c840722e9277e762843321ed276677a843508623b924ebce15086639ca4e5c3c3008126f64ec8e3f187126b6a3690fe932b3a347b18f6f08723d147468f09309a3c02414c2311051156e1cb855a931f03747674989865e08bc2fd97ff060525ae2948525028e03fc4564803845e25aa3ffc3632655006602880188f73036c091438b89d6200c3ff87b90eba0e2c00981529307070c0ed47bf8ca2197c24a44b9827204f409f8f0c819f00a409380ce88e3038caaa8f2a8757129c099804f0072039ca3c84b908e21efc2bf83aa930303d4028814b115925ce08083df08fd15462a881dc92c70444afa45df81c6055c2ef806d25bd256e075840915ae1d943b3875525ba50c4a814957875e4e44244849a92a35224a74494b8d8e4efa49dc2a7064a19b44ad43a7867e0c941d3492ba96618a44d9483b8a5e0a9c36686892c6a20ea48ed053081638aa48cd2230ba6559a489c0f3011d23fe2a894ba91f3014c02a82e091c7015410d808e91bf182c30b8b1c838b07140f044798656277a23bc60f0c1a18245d9445d88f211dc04742478ba61734028805708b9090e7308247048609247264247848e38ea43bc32b10ed150612485410ebd23667f990010c52400a466ceeb144e39da458c5d50b9a612243bc2a72e5a52ac2bc87a30f421b0c97b879705da294a3afc75f165a22c41a48a808ebf2a0443b8b7b0ebe2a045bc88b106a62c6443b8b7b06524f3c35948b190ee2dec4588b79119a2cb446c8b77150205749f382f116320d0c98b8b7491b3238c4668b2d102e2a0246ac1691a2e0c82466c8b116f221dc5bd88d516ce0d045ad868709e6233437a48d591622de443b8b7b11c60ca446a84ef091e00ac46c8b3f0bf21acc58c91f52e9a5c8494448d9acbe2a0246ac87716f60d044588b7916b64a1c466c78310d922c646683391161234e1fc83fb006923368df85d523c622c6596887716f61d7c540487790ee2dd44668b730e2e2ddc2bf88b10e2a2de433286932ca62d34469969910a6208442b8b5a91a721dc38b82f116ed233645887910a0e2a02465c483096121de43b88b186ae2a0243bc847163221dc349870b0bba211c58c833f1502499c59648ab8696516a183c231068a0c1a3afcb5b2e9a2d9c1a086790d0e13cc2418b750c164c64438886f10da20943f291df03720c9415383032b7e19242e4866916ee12fc8e987190b9a14a4296850508be2d34a59862b16e615e43af487d87ce136a285c50b28d521e61538325060521de12b8b750536600a427c0710cc11fe6a5887f883fb0a9c0fe483b8af64f5a414c60f105120dea5088708803182c117828f06820c9ca948741284a20c420048198c3e08dc1a381fb27ce28fcb0a80a10505205e1a4893a90230f141c7480f86a617941fb81f52b91203615387dc846b07ec11a47cdaec212623e4c341246a47849f5479b873e19ec24c47998bde209420088268f13039cab545cb8a620e942e54783865a258a3b1c3e70c164c64af488708eb308bcbb387a3060d09961478287174d02d63438685016a0994b818cbc84cb1a1434380b506921d8c3ac82ab0cfa18dc5ae93a310c6216c433921b23861c943c193e71782185c93582870dee06d413297308f07057405a4763866a2d723acc6870d0a02d41a19231178102d6343868515b5004610187590e860304007801101690eb606d92f3144d08d630e9403075a03341a98283047208d46988035024e5a1a3b0c34527e90c1632383048ebf1a349cf4741845e182c14797172c05085619f82148e631d7c3a045a787ce601c27494e68b4b5eb42a4c5fb16bd151e60b8cc72dae2f1a133c2310652183c14585ed04ce1e8c431977b082718f4bf9421586525b120e0c21503810e9e1ba930510890bee33781d5155a298c50583672e1a1e4a0f3ca2f0532079a132c0bf06e2099417681e505ce068c1714253851258ba127c6cb2eb508ce336887c82a317c4127400384a6151c0018782800b13a49ef400388a200140018a1f0be619ac2a4880510c24e8c47440078c224c62001c003130a2622002c451000617b425f8005101e1e042a480070466006c0a84233866a054624b839d1195001e003833511bd001e00d88de800b114401f803b000e001438b92ff00c64dd41ed8f5c800b470c3048005263228d440888fe800b27cc002857b13ad001e8e186090006001c97f92a7133a4c644bb4007901a000c2bc8005000e018c48f87170b4a169c2bc84bf007e00e40a8885710ee25cc1ce82fb017639ba0a8c977007200fc1ce8e6f10f22352002c6090009018e33a84bf0e2e018634586be800f))) (q (q (ReplayFast.packedGroup 6 0x12cc6e284c10a3a144c05b47579f063c4cbe9875720b502de38a80711bb637246fb808500e602dc3ad85b31bba47f26fbc579282a1c5414280bd1a32238c04d830d04f2352c6f7d33b176617b43764ddbaa161a4c9ec833b1a313726a0a8b5b050a01c49098def010a37243c891c114c1372603886d10e061bfc330830d02fe0c5c9cb80710da237242ab839f091a5ba46084dc996b6174c22c93911b92376a186c715061a0cea6f7c285242650545ad8715017a3464016833b061a1e441d98dc929b50c3636886ff061a1982530cdc920b63e0c7898a6120d137ae37d94489bbb0e5c6984dc98c5237225adc0ed16b537161ec84bf1b8a07fc260851d05fa27ec07c8ddd202e50ec105900493f707fc5a689fa9bbb019c8128d892a7248126e2c493097e3714260851d0e2a37747858d61287655646f3d0050576405a6eec0f91bb9377e1128b4c9b8b147424987151b8a03646eec26f1a31376e789903f057a402a2dcc2110412083c2dc908a9bb339b43148e6a9b9f18a472d4dc38c5244a21c8cf590c523d6a009c03f0e5a1ce4205954d00264e12004cd77009600247108f9f1f420e447cd4d779b8635da006c13b12f2373c01f800d270a1da439c80131b3202c47244dcf9c8e223c7f64d859c4a40747bd90591b0a407a524cf0b203a3dec52490249b9b16e46de4dc9947a0ef48304d159a2a36ca6e3c45f01ce358229ec1c503c214f43304dc5a82a35322dcc1ff0b7228526e1c3c3079643b26dec20b0426420a6ddc369207936e61b48f469b6f449c7d59133078e08442d64db59e1618a478d4d5b88be28f43148d609a2b03acaaa8f96947f36cc5048daf01d634540bb8d5b0c5228fa6adcf9720f243340258d5a9b673c9c3148f429a2b36bc0758a091a2a18a4aaa8fb29a2b03ac7cb9079219a3fa4025820d079634526d7d0170c5240da6d6c36b06de434a6d5cf130576402a6d4d66906d643626d3cfab222244cc89390871cb244bc025812f04920f1c10680e330811ae67d58f3f2266449c84386b91cb10e0e1c183ae9b4b0d54170426f84de363a6d1d0590b5a3e0a6d0c42306fa4fda6cfc04f009a3e426cdc04d00923a4a6ccc13b30a1362e0258d8a9b2f015410b808e9b2336447c482bd1f4920e641c82b905764022137c0710da205dc14d94150676188c13793e52c724c426cacd951e86083478e4d958416084c7914d939b260f2c2328d950576396c6848eca9b2b38f46848eb09b27364c6ca95611f6608347c44d958416084c9838f8e9b2700ec2d68d9305763ebc74b8e232b0201249764d938b5a00ec70f8e911f1a102402481df0e51364615c82bb1f1535e6187833a93f707fc6bc89fa9b1f0a6c40d833b0c46085c11b834f0505363612a8ff28723101cab680410e7216341c84d8b80923a3a2acc4b90ab136267859011204a081c6b04d4f81d6353a504c137026a04b47be49fb941227ea174ce951d863af47568ebf078e0ba26c3c3c3071d35d679890fd21ce431c6ba8f9e9b0b04c402045838b2616342c18cea9b033c9c1b58f289aff0dac7a3491380a2244a6bdd551017935e602a808e9aef43f41e390e69aeb084c5244d73a04e436c1b590ce9ae335c48d083c1230535c61e583bd232135b66b680e301d639226b6ce2501ce407a6a2cd451d46036c7124d6b9ad635b407380e11c1d35b671580db1d5135ae07180eb01ba384a4adc95b1e4d35a6863836521b9359e26884ea8dfb1c6c37f86fd0359358e6b18f129acb11ac2338ab69ac73a0478b8f1910123c0a6b0d01f204a3dec1e585ac88e30d942388e449abf3e5c1b28f9892b70d9479547b99e6e3ccc7988e191e163cd477d83cb12b610243dc84a90eda3cbc2148a569ab7041c1e58d849ab3144cb28871a9aaf04ec0978efc9a8f0d640d847c19e663cc477d8f351e5a3cbc6a3840509521f026aac05101de023a6a9cf051e663cc474188091e693546368812915ae1a4c9084d4f81ba3baa6a6d40b280e3b026a5c50703562b5c0d74d4986ae06c26a3cf351d0610e47974a5187ae29426a2c0e301ba38426a0cfe11e0a3fbc7ba94072aa934fe8128f371d86207c7f841bd837606f4047463586ca3fa2319c6350b6a18ca69ece451e56406c7cc90dd01ce555269dc5ed0cca48f269cd0cf204e0d948724d37a1ee3ce47d187572215345e76290271e72207c7f94cf1851e0a2c58b4a5181f62942623d3230cd6503a61cc28f05162c7a5e0c28f17812c4e147828b16252f061458b1097670a3c5434b7b968611845a94b79850a2de23bbc61f0eed2de699b836d16ef0da481c4b75829a0a3c1458b73963e2c4458b86650b4d2d9e29081848c0b152c30240a58472029413e4b5d8a064e425adc0df1d512d362d89813011d2cfe302809e965b4b741498728879f015c1e7808e96333c1c7b284d11ecd2b5e368948b0dfe5222556cf692aaa3f52540c75f0b1215ec5bf4a6f851e1d7a534c0491d31299e06f80e51c1d29861e085ac94af4e441d78385870a1272529d6d101a5231e147828b118d2946aa8958294930f1c2d64a4586d240fa51fc36d222928f678d85ad1f0d28d601f9384945f025c0a94a25880a54921bdc3c306f651d250dd03520460da48204a15942a286c10882032155286e50a90a3040e433250ac2050426083c8534a0fa15a080c8674a09840e) (ReplayFast.packedGroup 6 0x2ec1ff8d8b13f6072c0d88d470e060a6cb1e8b5b03922d34110883923ce3c7c99d8e5f06660ebc411903f207a0de45048036839705dcae580bb03962d6c0e4857911c62d34110883923ce2ecc72f85a92416186c20f85d50bd209f4376933a839705dcadd829b24ea264418a40ef81de1c5425f81cb0d5203bcb289518862f594414d40ef813a4e9c25f96e501de147438a849d02fe1bbc19d8d8f1aa649fc0e28317036e33c43b3874d16325504a1f8f76893b5f4c832902f1fce1344114c2f115d503beb7284bf096608a438a80ef093908fe03b9813047e2d34953449d8dde05fc191833b24fe117c18b86270c522ecc99d86650db6218440997e48453117c04e80bb016e12fc3778d8b04520f0c26084bd0e2a27ec0778b5b1ac6282440440ef9b1e05fa04ed41501390266077809914a650a220bcdc321850fce7bd8f7d06d23dfa174d0210c5241c20e5c0ef013250a406986fd2fc5048e3549518813b12f405b84bf013a130428e87570246354c0e2809b02ee1c540db87670ed61d3420b842923ea188422c845507e61bfc2f28691039615a413e8a491a5e354c0db87670e9a1d94972876b093a0ba4798449daa3a50fc00780c31d290ba67968f271e4a0814abc41cb9aa6072ca9c87c11b2a0b446d98d7f072209cc1744417813605dc0a68737082e2ab402a88e304361d6c2d9867b093a1204243848b03ee1d12556c0bd147f02143ad85b30d22186c2bb867b14ad105e0bb8a3f0e6d0e4631482731d1500fe6a981b70ece1d343b49659142a0ed420b8abb155a2dcc1c88f5f007e514a5b9d43f1b6e0ae47dc4abb836e1dacabc841d00760e4251fc1c5157654e451f4abb82ee34640428d53038a06dc3b3874d029a596450a83b5082e2aec4c181e30cf6583c24e85cd0902121c13e87449577354c78f87c1083a0b4239bc1c50e6e29ba3e0d43f1b211cde68c80850eb616cc348861b0cf6295c2bb87c10e6e54e46c84a6f9aa606dc3b58d771aea345453795391e3e0ba46de985494df354cb2c8a15076a105c3e0803b0839048e05b809d0a3a1d5c5ad81c902ee1c5425f84b3024647d4310845908aa1bfc2f2856904fa20e4524cd19010a16cc33d849d09022dd499d48399ef64c1c785412382ee2d6c0e48d19010a1d6c091861b2dd11d16145828f16e64cea0e4c7450619048e5ad81c9149215e42d988390cf62aec230846914ae415c7538f8120a2048c7884a49a42629bc5244d2f8096366a51fc36f147e36dc79f4a6f8c5259a46d747578a3a02743ab871514dd341e7fe86291ff529beb7286ef02fe0cec93f81c51a82229e14597e68eaf5b9438a851d013a02dc25f86ef096608a445387910dfe0ed459f8a6f0ead2cfe5608abd0afe20e2453c8a702fd2aee0e48a6f88c21014bd38a7a948b09bc2308358914f1c541a5833a907329e45608ac30be21bb2404c72f0b5a04247b94745a0b2484c6ad8da28e5b16c42d482212db1072680f8a45205d02760e4809c8dff188422c83b388aa0fcc1d9409d90360a6cb2382170c46027414141c9816e072220ec0eb036e1da43b5872d0e8a10f220bc04b1b3d0d665608abd157629c455c426f95a62b345689837159508fe45488991166224453888a68453415c753905520a620247f241cba88611541fe41c98e0603e4add86d110360894ada871500e22cfa05bc513016d07160748d4c816f02dc1c980b90176124c1ec8491097e07140a5822900e21b4437f955c838b02dc9d381c90726107420b80b9083202ec1ce807109260f6424884bf0da213040e58791238216a411f805106b2355468381ad02b2071401a423f8f22470438a94e303620e743c893a7072602e420c838904de05fcb288477047e54040b08035118e22ccb1b88a6847f05fc05c80710da2584c0178119047e20e24c7c0eb131d09be377832302ee09bc19d831724fe2ecc99d8a6f0bda16246234d07aa2e50a20e4c51303910c366da8f12839302dc1c980b90176124c1ec8491097e4e9c26081cb039208a617e8d0f0d260bac03b8d30839302dc1ce84bf0922124c9d381cb0f2216a48e0871509820e4c20e84170172106405d807107b21b444fd830d2c3a06c40d6808f02b200d41ac81c5839208a40e28deb1a69072603886d10392071ca2488398df658e21acc27705350c369d380bb2a2e50a4186817f2c12584c4c8802f03c20c5641c8822861b1bbc0bb8d8f1ac62d6c5308d608397107405c80710da21c0c37f830d2c7219840bf8315039630441ac823e96b72d6c6a64117822e0a546a6411794c2362205bc49307b2124425f80b70a3a144c08b475581d6037476447379b021336a1f81070e9654743aa80eb0e6e43c425490fa822f1c540388ddb022e1e448e08d07099a34bc6abcd5f06de0d9c8154d079aa613346978d1901b206dc3b3874d287e3604475c36f06ce3cea266c791282a1bbc0bb8d8f08aa06c418b836f051e0d9c475911a862f35346a0411780e21c546ed86d10dfe0c34330817f1a5e346408b83170136021403993971a0e05c4bf184cd1b223bec77f8333267513366a98d1901b205fc04d8117010a01cc9cb8d0702e206dc3b3874d2fc634bc38a943f1b024cec678833316ea3d2c2668f4c9a0f47d46839289294607242e98a5923a9354e09a8d569a83354c6938d40816f124c1ec8491097e)) (q (ReplayFast.packedGroup 6 0x4e441ce938c83bf077cab8458186c64062009c04b0025096e20e825b2ae9157631187030c425bd2246c48d0c09150686489c506ce448229ec36706de395221ec145087913368e0874885df0894489403f807e0bba24ec487091a4e9cbb64471880e450221ec6d102521a4ca44441f81ba3ba2168c48b05a1105e2c4857f18c500366a9800c88070f4c1da43838da25964b6f8383241d0ff635186370d490e5e1cb836306de412a1cbd0e106ca408a1c3c22f2a190c5e41c8d4d05bb357caaa84028013148400442d18cf65fb401a4171aaa655440b8415b8c4609f2091c34b27e1002609180090d6e0b4c0a292a10da2147425e85130e2a542cab782fd05961a4c16796512362596410f952f0b9a17742ed85d7076a0734a2495b5083e31a40ad953101aa12cc0ce8d3f05162a7437682d082b746c42ed8053024e0b740ad809982fa02640d742dd806a122c1c3425b878e0f048b541238a26048a01fc03f223a0d8488841238012048c38182dc837f53746b4836f06ce4472091c1bf04b654e4091874905c5096e0388009028a124c6a8825b073a0e5c18b817d282a352a18bc0530da2056c3498d312891096e0df849309221b44349853c8483090412d80ae85d3588488441bf837e1c0c00482dd828a1c54a45811102fe53d419d41bf85d212fc3c881bf0b5219ec26642d197ca2ee45ea8bc714e22f7215bc2b705a23d2415d908e837f0ba43a487110c46177409195b50f2212fc004851d0e2a06fcc16817e837f54c40ae833b037e0b7420b42e98e2a002425f83170f220ff4174875b0b52479c68c833b02ba05f4a0a81ae880723ac4ad43919bce3c2a174c3fd10d60ba215bc2d105720adc79042e987fa002425f83170f22124c28e840306764abc2ab841707220ba48344417a22200fc81f4403897e002418b83fd0926594420b41bf872206fc201908a87230ccc1c844178f220a6c19d92af0aae0b74199933b072240941b590cc85bb0a6c16e9043222a0dbc86c42dd8c52406416e90d087fb00240388493028a35421f9c5ed24960c321c8cc372c7633b218bc0710926051456b430d8cda5fca174c03f05a3421c79f82bd2221002625f800905a2052c10f82fc822f00ac08b42d180120b44a9c82e0847f0f849494217a6be0f8439640098a26002205bc217047e01068c083bb22e100fe1b2836b2275004e0278a68801b282477c81311e19002600482d10f2212fc01f800d029612cca8592a10d2659448d8952f0b9a176cb7a851d0e2a10944538390801b12442498071030a1a4c9ec849c80130b44009803f0a3a10f4210831707fa12fc3c885a90e2a12cc1868661001205743a486b92a5e2912004c03f084212fc3c885a9096606b405b8009033a2cfc73a9199081645c2004c5a9001a19841748008802700fc28e843d062e0ff425f82d10f2216a424e801307e602dc0208dad1b4d02de2d480b6808319840208da9082e272c72d40418cc20f2c314804108e2355a186c5a9061910f618b83fd097e0b443c885a9097a147401f8493238210f2234c0712a964e4a1f9c12f0276388c7c48fa71f6615047d242efa08e40bc1ae903e816f16e42c182ef2199003600680b68083430c0208e4285df16e46e642e99aee0f0c232846905d2177c683400d825e04ec7cb86291f65002600484170082373c721400986de1984004800c85d3376472340138cb6157482c80130b0241a2009d21307e636bc174862900960bbc6dd80131c611ae66ba836f0d7119860748d6c8cb735b407680e51c550c36186865b0c5236ac817403d807600f401c8e168cb7403481b82bb1e351816016964c8b0340fc8298e2b0a82402a2aed2131ada361480b453788aa0f4c37f43fd85a219ec1fe84cd8aba1d24ac443fd807e05f45b38715097a0b443c891e70cf614dc25f86d109220e5c8e0849d250a05940b083130622198437d84cd0c0a16c492a85e700ee07341fb83fc899b12f428e867b0b0210f621e84cd052a0a4c1b38a60899b0c343dc84cd1abd10f621e8d3c8b03356414d449d8e2a0cea21ec43d01d212743148f532aaa3f0224ecf572aaa3f1221ed04d0c52411a186d213061a407c6e38e24872325e459f42d18e2a00fc5b38d7902f906760ce8af50afe2bc211fc3bd0879085e2c585910b0233aa0e5cad1154a2b2c53d85890cb50726a8c850d2a2506762c48afc824719449884117805e05c2077c5d52fc102de097813b1f5500fe28980b7097e00fca84814b2a16343c950956f05fa59640ff87150a3a026437f83b501de05dc04d81171a924a840e2950b1a324e9cb04950b2a1205c40828991042e54740978efe813359443498123013103be38a9695013b0cec0bf403f816e12fc259809d017603bc3a484c10a3a12f401f80992a5e59440ce403f82ee02e405d81c92cae072c6a3829b038a00fc0478b4d118e29ba0e5d5cb2cae354c9d381cb038a08fc047803f9aa606dc3b3874d07220b441108a6f2a7200fa168c7c105a10e460ff8d53036e1d9c3a6876b093a238ca9c8a6f0f820e4418a449d83fe354c0db87670e9a1dac6979579062a088401f8a6e862b1f047968db91e79085e0db876b02e2264408295532a3a07fc7a48e8504e63d1a0e5d5bb1036089410b829b1e3e07fcb2c8d2f24ea5ad41da817113221074082898f2a3a3d220e4c1772b96) (q (ReplayFast.packedGroup 6 0x2400693a508061b440e683e1307a238c10d862302b6175404f41cd81420104a148009001a4e94201841f03b223640848d37039a18a41079138843734dc124865a839b00ec0098d71131e07640e6846b0e5d05868ab8ed1208a3d447df91552292058406e89d683b335c477591831fae467c87f80df13ad07364ec9629033f03840768ec4814703ec29540a1801a002436880a301420104a42869302261c242eb944910110286051819f001a00242958475008211f425f93a513f605f49ab92a70141067e004800d0146067ca3241bdb0a614da0c1c745269a475a08dc009001a5182051c0a300820024006818502fa046c9a38679294e0ce432a848d2edd046e0c288ab0675040e006852a81471c4400482710145039607280e721fd02962d685cf1f69028e004800d274a100c05184bf0a3e010493881832a62562c052823f08b626b44de89d916aa0ccc98f40a58d4a1c0c14089d908122ada051c4bf0a3e06d40208009001a4e94259832300e2028c14284bd244e02949a3882b0cf20ce4a5385cd087a0a6c33e87490e1e09d48e0833d0a6e0a044ec83750f621ebc3c288132392324c6038a1116a50296051800902ea1bea051c00d0012028c2e8882a8147003425f817500e2147c0208009274a1b44081857907c216c43ad85a9043619ec21e81bd241a188429b86570caa1d2408d91c10a96114c05180a50bca07320dec4bf0082002400693a50966100c0de928d067506f66f78d36820705d4038851f0082002400693a50206483431085370c96195c32a874900a210f408d87cd238206f422985d32a960fdc0ec855682070024423804127f2002400693a5080612fc28f841f02ea2364084807109660b4421e88ab28b60b3c33d8493067a31a408142d18e061a9469b828113b21024314862718961bb462442cd86a2549c387865727b50a066b88fd71cee3dac8c1919f05023baa124c9d91625072e2f6959d2fe507264758d44833f147ca314161878e0f048b741038206099489a8f6b230645cc09b9482820709944ec8c4b17464f4c5f540b788723b9a03dc4c9098e01ea04dd309280101060068009234900f61248407213100de20484051c510036004803d0392002405b84bf02060f8428a803d0336026c1ff89fb0d2205dc05d85030a2213042c185b9169a238c02094bb289607fc1d783791bbe07140068f1f1a5e26b40b091b3006e0c520b0d04516ee409a04dc0b7007a026cb2384bf001202dc08183e10a2a00f404d80bd02ee1d6c28192c1147e0b3439b41178f521d4a081c117254e002425e84c10a22145428380b7007a12fc0cd810301f2365cb2c80a0822f144428a80b7007a026c0cd96470012040e0e286a3083e555441c40a1833a3bdc83b8fdf1ee20374aaa403d816e00f40cf80090a060b7201ec03d097e02dc0048507014227ec28a92c1030a0c3c28889fb0d22186c29c86d10842040c5ae804082071084300854d2d9e3042050c511001212fc01e83ff0a0e028428a84210a064e44b6f8d6b1ae206748d08e7f1dee11bc8c840a1a54e00f625f80b702c213fc28185070c0a558c08b82d12f16010401e80510142122c33c976e80830f8472f403d816e066c25f851109fe140c283851502c21814168978b0012558cb6f86052ac6045c0f0803d0966130425e839f00820a141328359039501066b5810302e207fc3518013083e04d402042dd908e4da2168c1610a2a20020b0c5150a0612fc28880b7033600240b2818502c20ce4187831106264b0420181cd062e56b468d80d92a161a8c04082dc839b0f842d88e5f047e01dc10d81cd05a10c5e28a84bf0a22140c00492c10806141c27f80b7033612cc59f826507b212441bf83172ade489c040841c862f145425992c10a0e2cfc504826507b248246b586d12892124c3838ddb08d2179c00680810aa606dc18b803d0eca0a6c43592e504ae36546c988cc941338cc839840920d510767d1825ba60e3ce2020c41d2aea096c020486b802635c44358d4f2ae927ee1f085b1044255fa05bc0b70a0e14544fd8503285205fc0049349013a363c9f788a71a2d27ee28a817c931f04b409b8fb492b70fb4ad4482390464432489c6090c1e2a620e4c847039123ae0748a6690d704bc09d8fb490733f7c7d186291fad208e854856121ed20262e6976a838b07145ad465ba1fe42dc89a8fd70cb63baa008c0df0021196e06f865a8f833ad421990a4816f02dc28a817e8f7303e46ef407b80f601dc15047578ce21ba23a2c27523ad1cde5bc8d728e230024a3846fb85364fbc19d46a59ca239fc3148e76883f1cdc79c40b78d4a12fc288800900e214542818507098212f43888679268e20ac21e8a571cbe17349c6874502fa4b0c95180f9288a35ec78f81ff016e0034009819d0df6107420f95748df71bec6b28a3c8e8b4aac8eb8275005a1c2c32a976e8e231a9428a817d282a363a352c4bf00121a9433c93470a2a01c428880090a06141c25e8a57087a4e3472f817d285206743888f71020e3f7a39bcf710c523daa352c0090d491c462d486a3038a0674a8e8f708e07466c883862923551bfebef910c8dfb0a2caca46fb9f064c1c78946b98b5a3f7a352d3dd06751a8e8ff90268cc30fb4969465b826200422efc1992a610fc604d80bc81570fc405545b9a3ce4d64a9c8a588b07) (ReplayFast.packedGroup 6 0x10848e0935287b31a342d183d88dfb08c419f86fc937b199434d48e38cfe1a1c60a42358d2a08d22b1c6810ac5217e23a852a8ac718242bf85650ac607941d0853a846b1ddc11a4305a0c6238c9f1407fae860d0403f885f243e0c124d6c263279115ae3d18556874717b4332857f0d025fcc69d886310c2208441288130aca158c31596990d36080c1d184670ad5265e42d91c3255a218c41288210d0a158c2189772932b451c8a284a51f6d07de30f81f70aed263e1a08825243608c414596d52ed210bcaca498ba47e2ffa15ac8130cd217ac2c482b50fb9262627b94ea92af470cb9a4267867e099a4a5c669297d249633489d0860b0c14b3a48d98c02236248ec4810931246e1d283f491d71874b1644d78cda135a46cc39d11b1238e08f93fc91b319ecaff482bac4e0baa0b5c349055605ac415868f25d5234eb8995e0919b16249eb416f82de53f4699440d8bde1032455c4612fb10c4e1d2831287ab1a54831944d0eee08d41ea8956911f4c8c36d85fb0ebd21f62bf8d3a907f17b4332860b2fe653ac43188611042204c2bf883f09461a6a435c66d2fd521a6336894a90cb0fac99e483d86823acc37b465d8e46219444a45e1931644fa1b6c36d143512be415865d0bc10ece1d9927c87b307ccaa1438587b212bc845820921990dbe61891c107090db61b6911306de435a2e7c205041e42a20e1c1c32879037e10780df0b9d20ae33a94d9055620aa257c211095d20ae68f8320901b5e449324809843e076a31ac80906ce18d2404cfeb06de3fd211ccd0f288502ae11c80aa8f4f125c1eb93b48cb71e9c016943486db0db41b590ca8b03196c81d858120512006241887c8fa74b9ca0447cd8cda0a9c94047b182661ec23dcc3811d751ec609f8f7c8f5f04ec0978fac8f0f468c7ed84a723151d6e24183eb29d91d16a9c89832b911cde32a849485c307ec1704731878245ea098c1311f091c4633f94f30d391c2630591ef09b51c1e366880c8e070d0455746fb8bda182ca0f46ed8cda11b2370c6110da717eca0f46b990da1a8e8ef871f13111a8632786550d7519f6a1c927a8cb7196c1af835d202d196e81583692035195e33a93b2821f043c39846538cd653aa2a0c52f0bd63c3a272d75510b5034e4e28541206500ae01584e501a5189e3d192f72eba4762311c67f06820a9cbb191c88c27052c95045f59f9e3f7c2b08f948baf4a3cac645d180a2015c22a4583867e2a6a2adc34106862a322acc6c90d0a4dfc9564557867e5dea2a9c34106862e6a130c86304c25fd229cc86923b114de2f594cc89cf55f4a178a2689c717b4ace8894899b194417144c98c16182458044c7aefe2c22257c20d042628540ee9078891b03740db447d81ce272a237c0eb132d11b63058b9888d3197c273430f826a0c3a166c5070599116e09a8558887b17cc623441d844a0a8a20cc71923ed094e2f88252880317bc20042c586620b1220bc4f50be90fde1a1929e87c3140cb2b41238d26048a1ecc20f1b790ebe33d855a83af08040eb437f8bde5ac21acc5ff0d410c5e33b93b8862b199ca0843138c261b82188c0e3111d0c3e0718d0885bb1b4c69642d192aa15ec6164081810234e2164cfcd1fba15847c941c7a7ee071ca2142b7a6ee0cea140c0eb2a3909eeb46933309c509d6073846c84db19eca46424986860d045c74223872e432c8918367206901ee20b807a83b3586c0ec84f509e632020eccc8b09ee32ba0e6d2372476236a01bc037123506f62e685d504f500de01b891c8307452c898836b20cd058641e862c82b70a2c1478b14829341bc83384091c5d046e34386f124c212ba081c8d32acd02de20284091c52395c1b28e64814b1a1c4a640a3a92218c2050c5eb0be21d7a03dcc6d18cd010605b917c80270c94604400d8e22004c0508009001a01ec020851f08321d249a4870d0bbe028a020c07b001200349d2804113f6004c0a286d11ba2040ca4581130d260292081c009001a516a051c8ab013901ee050800900f60f74138878680f70104050800d0012469442388ab04e2002400693a5080650a410d8ad115225b5c552404180260514004800d0da21a2c9e3934f2916175cac2401382360284020801300120034051852b082a106c14d934d04da5012020c11b0012003405084bf002601049d284b30806028c4fd807b08be10641ff9429020605dc99f816113224a3445381491e71040e9d294fb02060a3c69b410394fa2a0c53d87d314fd028e004800d0142004c051810307ba11fa0a4c65321ee24947d14103802601ee004810280270024a3880130a3e002400693a50da201ec22d8dd128b61a4c16480a58e125124b18407b80260104050851f02e6002400693a5097e27ec0e693a5241a13344704013814203dc004801300f6088ca3b407b801209c400480a10292010400693a50026116c28f841f080650a40ec8d71097e34dc17e862901da07fc35c40138a3e0024006815b00264e940de955a8027002400680410142056c9d284030306052407b817902e601ecadd851f24e212f43dc8d71043635ec0ff801304920ada009c013132a02942d681091ef10926070846b1da20ccc625421b93b2485c77a407b8d164d44263807b1b2e1944173415b81420034004815b0a3e4e94a0a853682b7010405080f7029205cc28f84bf2852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x575a135c6cd09660a9c4fe8539062a2d920fecd1f199233945c5848303fa09ac41d85792d122f9a68fc2a70cde0d04af18b6d19f72d8434384830c9110f629785e90baa10f46208bf718422ccc60a88e30c16588c1f384f32e6a255457e8871173a2094b61443d93fa2cdc595843d1649311e3b18c2b185e303c60d867f19f65cd23b1c75f051e1d8c31182f12dae19a49e08d4529960cf4677944d2b6e521a3b1ccf70802319a2d1c5cd0966168c310876315562bd45e9c62315f11d8e3b18ab113fa29da5dfd6a312a91d8e259870b8e162c2c5608401150d1c2e31189fd151518865818aaf0c462c1a2d1c00d16062bcc349870b067a2abca838a848a732dac0068b70887b1d8c594431589061a0c18a43e187d61c22197c9e3039e0c5a0c9c19f01ce546472841898312141414f9349153e0624282819326ba47d49e78d1f065d06260c4829f10be06e4a8c843c8327062414f86210a060f84387885f032654620c4c29f08ea168c210838926924d748fa818917c22f545e88bc717d22c8429c97348b4711d428194c10b45062623a84210712593c2f4829f05364d748fa832f177e13bc42f95ab0372062454a8a9b051e441c2688ff2977f4794431885b25ee470c8ec8bd717a65a7c5df432fa6ba47d45918b170ebe2c5446f84f30cd6311a14fc29f1a960cbc6a48a9e865f0cbc5cf89f90e35352e197935d23ea5734a52871507124a5c5cd8ba1172a2e4c2798b97126a2e7214fd35d23ea0a7c48f8d491a3e29d26a4c4751a7f14140dc8a149a3f2a5454d83350bf62a5c5508a930cd634fa619c4ef14290a7e36b832f08ea0fb438d850307c230cc68f86d70e36470434885030f220a7c19e8a7515360034293866d036a351e19a93a3051e49b214fc5030c42064c14f852700122e6a68fc3e10a061884197847501de1084a8c81b90a4e00245cd835102ba5c22466d1e525ea233221ed35d08ea0fb447084592b56481c2ec85dd1a3e58c2197d35d087a573419793490e2a11d433080ad0a0a06e429384b31a8235145f387411605351631182f117ae57b45314d419646188c58f4d3f8c161a1c27994ea887b0cbc354843c907f1a0441f443d88ea0cbc28281b90a56285438d432f865e2a7c53a84750cc24d24056871515421d0454d432f95360cbc550860b0da629d2197d35d08ea247c1f0951908420e2421e8a9b065e2a74332888f10c64bdc2a18a96887b2c743af8b1f0b120cb421e4d3d894e12948964d3b868629d21d9c235019a0eca69ccadd09e62ba2504d5971412565c20b84f3158d34de0ae96ac9a6b19749544cf199e25a125b9c23513cd2b2e966856c932b26545658b729a672f441458cde9a5f32841458bb89a5b1a241894a09882e2b22038c07114111a9e03886a6838f01c40e34d1f80e236824a8c07112a1027e038809e916f01c445b444d80e2113268dc071287121260388848814f01c40534d1780e259c213bc07104ed046603881189a2b01c49ec4d0f80e24fda684c07129b1341e038944899d701c490845e780e2179a663c5fb0bf22d1a649c0eb2c51323e03894e0979734041d28cc68d3b2f2c58342f58d020bd42c3869c99172b842798aec98d3120c5714ae795ce206454a49cb93961a046344c8198c211846474c6d86822aa2634c6092e71318ea2689548cfb01c433e4c4786665faa61ccc7908c2329a61bcc0708c22fda618cc0b08c22fea608ca7d09ee29ea5f2c67f0d0e2b7a5e5cac508c22b5216bc07105ad1abe03886af116d2d761928b5c8e1313cc38447cd865a1f322ebc6170bad291630b8a4480ff0ca403f46578912195a3cfc3290f3d188e19286228e830c9c3a044698caa11a2269c4e924724a2c31b83e70c825c1c26945b9a6b616e223cc5f708f10d66334835887570ef41d5403d881200f241dc66f10752cbe3008b2e8abb1c042ae42178cee085a401c5fb10052ece27b84f31355283e199941691cb1894472424984922eb419f8bfa914f229cb50482b891612622e7c5cf141d0b9641582e48f632bcc542949d15f51ebe9a48679268e4e2a098c7b10f5e04c4818449b8916126a5d8c67f29861a7a5d4cba9026a04f47b64ba9a0da04e478d449b873a19ec24d4ba39e56430415d907c8c271adc3094b998ad260d229ec53d1c852de609f81331f2d2dde61c8b0289730bc45d44041808210c421a8ede88b7116c25c8b768f6304f43d84b77a06204dc09d8f1496eb121c24c4b73a29e129c7de4b6798820cfc5f34b5d8cfe0bc41538341299e515a5adc07700ea0bf447c4b3f8686286c8e29700947f0a6c51f4b19845e1b34b3d45d7868a175cbbd43b788060eda57ec6c90c2e08b49284ad7aa72495235ec5790d792b2e25184a91f7529260c88a488e13120c3844abb957613d42798c7e9577322427b8cac955b21c43c2825090cb120c4324a6f93fa31aa31ac6351fc529a65d884f309ea2eba533c2eb05ca54246874a61850e2d7a529cb17179a2f3c4fe8bca9493063422c4a4586865c0490c9302947f0d0cc0443b7a58a0eda51ec287045a09320b7c50102dd286e1a1929c942b12fc2934a1186864342504c675091653624fdc5890ebd2766073962893af04ecb14428987d60f9c5f542518be20a2411682508ab314c42ac49d193fa325a4e5d3812d312716a5a8631015a0f8cbc645a3a8c6) (ReplayFast.packedGroup 6 0x572cb8196e105560a6c18f803f009734e4583403f86da53c4a8583f1048500f625f8037160610f438a85210a2612cc5af8b89007e059cbbc875f16d6199c24184f3007900fe19c8623166100f6ae58b4107ce00f459883410fde1fd40bf403dae065b8414d88df1a760db41768bb0806f10f438a85130a3a12f425f84b3009600dc01e8339125a46fcbbc80a10ebe00fc5c58b6505e219a42c486830d3e214c41296e12dba2c8a01fc5d50ba61734496875f0672182c01f845307420254aeb833d23c502565b6811b16c100fe19c97030556304418f93ff029a2db45b083e116a500f659b8b3316520bc4334860b11c62ec434f834310962c3c53b91c3076648fc5934037809610f438a85210a26147425e84c1097e12cc1478095006e254c6208c1906620bc433489fd0d06532c34f8c2f12aa214c42a88250e4a0dc419e803d1816187401f85790b3e094c0478ba10192564422c81fb089500fe34a974a807b0a3c2f897652d2252a45fd4037851e0ce449695cb237e5de42ea814f006e0524230803d244a282201ed0fb2542060a01bc5d30b9a56ac22994150846060401b89791a464a84961803f1bae02dc01e8470829f31ac4fe8c78829327446534095809610f438a85130a3a12f425f84b3029e0e840a48339125a46fcbbc85cd0ba60254229868702c221bcb8597352dc2294a0b0c68706720a3c40983312392076486b96e1053505260a783a1009610f4289851d097a12fc25988e302924e9c04a8161035a21c443788251026233c2bc92a70be20a3c30588250c62238c1d086c9042e472421597e91856418cbe88b9c835b5cd44c54161ab960c8c9d394e311c258cc33081ad053e02b45564149897e012c471814f0742182c14785f1087a1484289851d097a12cc0b091f508aa0254a0a81ad10e221bc41287e5102618c48e48bf718420f9c23584f30e124a449718148835b5c2cb9a8b95019a2aa20b0c8e30c1619e40b081ad0de2085c27b809528d62a9a10bcc0713fa30020d6c28f0be221c44378825102618c48e48c3682c317fc471828f035a058460a41ad8742182c14785f105e219a4b8a91c9299a532c429884b0af2255441291c3245e18c4b9b9539086256f45c84161afd2301c61b89e709ee0a6c87d414f809610f4289851d0cf212f425f84b3029e4e9c243928911864d94b3f85d302d2127452b81ad02c230520d6c161180e30dc27b917e82c3182c178866913962ec44aa89e70ab5053e30580950236053c305811b0d0e0bc433497152392272c5d8884b067a470c91f816115522ffc1d98b9482c347b40ae8ae6829f3084b818aea82371a1c98c84f30906476a04ac09502363054b818ade823719fc4fe97152392212c8e195c1023624b45538bfd07662e4a08dcad92e06303a04acc0d195e24b44fe8caa809710f438a85210a2612fc2598359029e0d043058161064e17c4147822f0e821004a9494b5284e00e43c08831012a0dc41ba824d119e18c410580e3027602c439c873d13da514c3f0804b2d5e10b41f5811b13a5058630583410c462db45b09319064a0a9c34384f3090621bc18585d70fca2a1c0a68d41095a047c1a981ac829f0d6421e87150a26147425e84bf0966053c0b08b8b2dae35041d98a8a82c312fc21e851d0a261c541ac814f097a12cc10b826b02c25b5c4fe8bd307663512135c22f051e0c9c25987a30f421e14409826d04d6472c65c426da65633da10bc22f051e0c9c25f843d0a3a144c38a8359029e148425e84b326ba085c1368cc919ca31e424183e702c21e8c3d28785104a1c8cb018633015a1024bc984d884db08bc1478327054e0bc433483fd10a6213442a8785104a477c3ca87252c0618cc18482c306ee039c6934217845e0a3c2f883270af248bc0e7824d0f0247c4989816185fe52ac58583b316cd053e33c83e3064e17c4147822f029e195424484912ac609b42ff95ff042e5b6c9b081f7039e15e45148161049909b633c83e3045e0a3c19386cd0966137c1c9414f8cf20f8c117828f064e1b340a7826d072733946538cf707d618344d4426d845e17c4259826d183a0e4c26fc26b2dae19a46a294cb2bb633ba136c6cd04d6335464b8c6b197213c41f5860d08c20a9c33484830d0638143be414f845e1b34259826d029e339465381d907d6329c30685f118f230e4bb28e052bf1053e153822f051e17c419382f10cd24c4c0e791e7245e15e41fe8853109a21543c2882523be1e5439296030c660c24161837701c632040a7951c87c712cc5c58b6516ae5b5c334938304d635045c1875f0bfe279a1acc43d0e2a144c33c84bd097e12cc9d384872512230c9b297792cfe0f8c0a68323093a137c54585f1051e2b8c56a860d0d3a2c2c31882a705e21a0c1ac883489bf0d0430585c50eb2304430582a7107910f633c84bd097e12cc9a393490dd21b9c19c85d30baa10f4243928923ea137ca5e84ef0a225dbc01981e10c42168c38587628b472aac2d18c4113fa2cda2d1d3ff166630dc9b8443d8cf21b9c374833906464d249a384bd097e168cbd881fd896607f4581843d19e614e63118c28887b2c0c18a8bf51662304c61e82f103aa5c543438b9b293e5cf45df43159606199c29786cd062a60646708cc5054e0bc450584830d064eea18ac623160507f62ea84b3188e10f40fe826b0682)) (q (ReplayFast.packedGroup 6 0x50a40ca8a3703da113484281c310450bce12d8fa30322258c15cd0cf087a51747f982f3057205d486d42f3887a433c01d84b304b63e8c81385290a5a57441fe83f1001606dcaba876905e61fb221ec4b304b63e8c3a68767087a409c29483fd036d10f6867843d1ca205e415c90da889728bc762443d8ea61fc425d874d0ece096c7d18413087a01a407180db096e409c7628519031a196c88584a321ed10f688683df04b63e8c0db90271a42088415d908488271d4439d84b3220e096c7d190ff0a5a149420481410f1236321eec0e301ba3944a0a8ec4857b50dcac040b181ca024c204942b0161031625380c48297052c1ee80e30826394410f8177210a3ce415e90da87bb0f7412d8fa3059e065c8728ec5087a1d9497282d3215254ec13180911ca203ec02181ff018110f60db842b826a3ce2209c0eb01ba43fc00c8ec4877b0ef41e190f723f243ba1fec0eb01c6037487f8e511dde3b121f8c3c5077e43bc87b837d08850f8e17892d487c3089c67a4225844a089c8678221210a0aec79c43b39a7a44aa1d1c8fb1d3d0e4e37782570e3628fa1b6c0eb2d790d667b08e1d1ece615c74441578812055a060d2e50ee2344c060435189fe181400f43458afe15ec61542f792020bdc1b9432f8cfe2e149d697b6863b461c2508fce862b5b1c525409b867e026c2ab431188ce119496a42438802090a04ac689012908561948231042a18e431e8a030ad50c0618084da86170c94366822f051e26a214fc5f1051e0a263c28825065d09b61a081ac84d717bcb39424982ce1d7a10ec0dd01d610fa0c0c60910f90586145828f162203245a38181051e29e2064c061051e058459c923f10da1c7c0644161851e47d40648b3d12ae216a064c07b289e2d1203dc0610d0e03240b08339043a48dc43888750e4a227449683392dc220948df82490b9a0a3c467833100f60dc434a882f097109265a1875f29322c4210ec16100c21a1c19c889d16060bc4b708ba72df62d020b0c21d02c1090e30585f1064e08bc3a0828f2762278c1b8863106ea082c1e5813b0621087606480610d0e087412197b518ca1d7c6389236848719c4153832500c21a1ca1187070902120c1248b4104862cf2124c6271709090e03086870c161f240a68719123108763438679043a06b631184b3035908763438b43170a5fec9478c4910ea1bd427784f326ca31720d6c2a7064a19a448e864882c303240308161171e06b45fb9715164906b634397b517e22fd459288d3246d058606480610d0e05845fb866905e206b44aa925b10de204cb4c8bf4835b018434380c902c22fdc5fa82f10cd25a8c4df4161af6a2fc45fa8b2501420a3cb118bbf0399032603083410686032419e86ef04922a8c0b0821d17d618545929355268e2fbc5f8828917ea17dc29781ad1e1e588c438822b12aa2094959421d964a08d44aa934717e2588c5fa416186822c9437782490d0e058210bc7452a720874b8241618e322fdc5fa866905e2182c2f8828f299a15e42bf8c6281930ce418d96e1151d018605b8c5702c231640308341068603245f64061816e315c030871918aa314c0b08c590ada21bc40987970cfe19a417897b7137215e4627922f125a073c5058bec81935b845d240618192018405b96e118ad03260b08c59016e315c5f680c918aa4d1c59d874f189d03265f6868f054e058462c80b718ae0d04338934701922cea030cba518a6090c5f6821700c23152121cba502c2316405b8c570672227459d971518a9085e0b08c59068a5cac59d416182c22ae205bc0b715710526332867f2df902de0a48bed0652058462c974306821b5c05b866d054e1e0c324886d0d0a3144ba68235189a5f0c622414982c231644be815d27ce2e9459d9715102e3152064c479189d018617f80b7174a314c338828b01923164389800d04860182064c28b0d1e19c438c80c90bd21b9a064c6710292183c19f8231284e1bcc1b8883105da1af4b6e40b797da2e9462b8329016e313c2f9821718aa1acc0648c58842f17cc194952b10c62094af88c52816f315c5d28bed016e315464c983e816f2e9464c8217016e090e17695c4842f0ca42bc8c532b3620cc0fed1df0e3e104c2ab40b78ce649ec0fe80b718b107f60068c5282c3058462a871718a6060e00691fa82c35ec40c18c5702c22fb459d8a4b10c2204c17883510cca314cb4c85070f2231420c1c1fd03062fb20fec351063a0ce4a4d41838e2a05860b08ba503031a4cbf1416198ae0ca44bd89770d52311430c81610c3631441d18c5282c3141cb74414f8e2e141c9e34149864e2cea064c7172f622ae205bc617068a200c59d4095874a14c4366848307d62104aa4877d0fa226b42db403f8cda479419b93f2807b17ec36d4037887a1c5429085130a3a12f425f84b3006e2c0c01e803f06460ce404a8c3d198a08bc34182f123920a9c42691df0f2a52ac184899f067a05345838cf302fa06bc05b9414812b00fc19c803d097e00dc581843d0a26147425e84b30cfe025460991c92e2a212c5cd91c3247e30141d98aae816f19e4953935b26b20e7446c872d14ae176cbfe4095897e00dc58184b30c4500fe01e84bf006e2c0c21e87150a42144c25e84b32b9646fc0b39779007e025429c8315155e0cc40fe4095896630f418a8cf2807f46fc2ea977902ce) (ReplayFast.packedGroup 6 0x1a0c02982f12f6e3eac3148f968747014c48182c985e20a3c7cb42bdb026141c454404180ea015c028805300ee115402098130e2e0af41648a43148e002422989e105fa27fc17884f106b30ecc7d842c980a2015c22a8041057a01d4039807700f21c5c5a6835908560b2429381b9115e15fc45942c980a2015c22a8041057a01d4039807700f21c5c5a68359085610f48bf83cb1dc2038402a90b1040e0b240238521001a417c43f812f2ae90d6603a807300ee010403c8717169a014402b8455057a0b241ac8439086a0fc41d1805709e21294225917a86b301d40398077008201e438b8b4d00a2015c22a82bd05920d64218844509e2129476e844b801a22bc2268a06888b014402b845500820af403a807300ee01e438b8b4d06b210c477183a393ca15fc4f5435980ae015402883f11d6e158476d42c980ae0154028805305920d6421c84311d350d6602b805100a63f2421a8e98857b01d4039807700f21c5c5a6981300ae014c4db89bb138215fc00489a705fa0bc41d98fb280830d642258459088a01044fb84f50f6602dc15e88f30a4e285425989eb0cca19fcbc2886f10da204c38f869f0d3615e495389dd06d64c8a15ec1b911310106225835908b2015c222805100a613c41d1804109d21c6c19984bf142a265477684a7057911662228a7309ea0fac028805313e248fc241886d1176493c0dc975f09b5112e1ac844b14265d3445d444b86b211142258a1913aa13dc450805100a606e40d5814d02ba1e7c4a7444b86b2111403a807300ee01e4226844b10b6470c45f923f1131112e461816908a6254c25f93a70896268cbd98a6c8897230c229844d00ae014422a85990895114e24393a7004e01e49da444d80a2014c0dc977c889705340b4879f12a51116028805708aa273c4e4844513565d344618599029a05a43cf8944888b014402b8455139e26ec4d3973510da1c7c486443d80aa01442b08eb9086642d2215c05700a2463477984332339104e346877687fb17fc33b802500ee58321f8c05700a2460421c8ee886b31c6438a803700a2015c22a807500e601dc03c852703720d642cc88be86b32264457805100ae1154448807300ae0144029807700f2010477683a3094e45fc23082bd02ce16cc8c68629054643ca15ec05722fe0144770813302f20d647388107057900ae039807704ae0a2c01540418082465a1eec29b2bda00521deca6117850e360bb842486f3514491342f385e2199434183290f061eb442682f706e20dccbdb91c901d20f34b6442cd865217f41b8863d0c9a1eb2165cb7705730a6c00a427b90665b52139c60d07ca118421f4173a09205cc734426d8a9e213a04ac2310129096e0ae82cc84870e948b042258f4621c4a0642018982125a0f6c60b0be20a3c1179529064e1d0441889c483870054961900e835b572c0b3839e834f083c109862c83472ac44aa8a7715560bc4a4e419f8cfe09b20c9c22d053d055633f81ac82a7020c9ab414ba3c202e630583410486491a055c0b9015504761f3870881ff192c39b40f59d1a014c9838ea0816314fc40a811c80cf0f24a3c402b8542005200cc33106662a2200ac0150032440409c8f3880330054058842b204d005612d8fa300ce440407f9027002a3fcc0cd852b003206640a580808033096c7d1806722020054a988ff2802b03fc813825b1f46019c88091070326144488584d1002a054c76280190346439401580f5036e1d943ae877f02aa0d0427d402b803203fc813801502a600ac76240f5a04e11d41ee401980ce440412d8fa3028a064c07f90270a22442c00a81531d8a00640ff80f5220e13440a6819f04f611d4222889b113e43dc112910d07820f74aba415381ba1f4c2464015a20e019c88081930a22442c26880ff204e096c7d18429002a067c7628097091a1d943ae9485020a054a0cfc0f501a200a4a42401588520054015c25b1f46019c88080ff029a064c288910b220e13440cf8145003203d40d180531ba6049c0d382cb05a60b54456821f0aea208c01581031a0e56d437f8ccc834f03fc040419f8346558c016951f1302020200ac429220e019c88081930a22442c268814d01fe409c12d8fa31d8a06bc04b848d08721d9487b875d0ee2100c0a9855f05b60b3c00a90a90b9e07aa0c9c0ff204e019c880910704b63e8c87f852b01d6055cc288e510eca1d9c3b592e50f6e1f7c0c98429033e069c0d290e51d8a277c72995632722095c131803306f243bc854840504e60f0c1c68b9908e61634886419f8852051409494290062558c4ef419381fe409c88390ff30a21d9497281571ca203ac29594091d8a0ef43b683ff282903fe033910101631454885851f21fe096c7d1910700a64e247f984d11e72042407f94e9005e123c87f9107016239440bc90db066229fa07fc18d1d8a067c04b843529de030a033cf390966096c7d182b90286019c813852907fa54740848d8c80cf0ae4259825b1f46014c033910b0a4a25ac88683cd01fe441c12d8fa327123fcca2e810909a21fac3a584a30eba43dc1e88193031a112a0c9c14329d200c416a823880cf096c7d182b90076374c28c8191116e43fc1e482f31fe65174084874b0e9a104c3b88e51059e53a401782d321520134033872f309e0804886943d2109019e8548dd300ce064c0cf8257037a))) (q (q (ReplayFast.packedGroup 6 0x76c12cc07300ee0a8c4818243851e00520edc041005604cc0ed807300ae014403b82a3002a231c147895b11a1076e039805700a201dc10d84ef05460054463807300aa014403b82a304f20cf40a7c3330dd904ce0998a5b00e6015c02a802500a201dc07a9347054623bc0ed8a23002a0754143909d213e24a421988e51375051e0ae816a826704cc4dd85d10a0a22ba099ca5f06222792015c041302601dc03c802b0b62053c8fd813311660964454857f028d053e00681338266141c4574133848604cc0118021004a009cb9f800d302604cc4db8027004a0084011973f005627042bf807700f216c44d3814780ae015402991912172129c2fa402b8266008c0108025004e051cb9f8847005624420a3c14f028e0d5c457414784b2046cc09805700a600348fd888b115214c434483a50a5a051c45d831d0bda21a212cc9e503062262121c05700a2086a0a7c2a1029e604c02b82591132090c45442598266224208dc6930696046a0a7c33d029e2d6c19e868b023507164638014829f604c02b805100ee01e4209814f0d2e16c40e28929124215fc07a9191234210cc44486a91221071603b981300f2053c34b85b100a210ac12c80f504c60712215c33f12bd053e209833d085622240a7893088570cfc19e8967278e141c4454259b02609642bf89b7085622a212cc33d00aa014412c442b8a1a1742209c33d00e60154028807709d90b2649e8341120d0a8628381b90a55071602880f500ae01548598433216d04ce28185d082370aac97540478cda567c46b4045a54e28ca020c041038a0a8408d842b1606104c2158041038a0a8408d84ef255a21bc40980450a0a10c445d40458856104c02081c50542046c27792ad10de204c43887d50c221a1428d807500ae011c02880770862220c4e4866905fa0bd417897b7059247240228585026622ecaba8501043a0fac50944318abe009403b82f126e6112c511442b882601040e282a1023613bc956886f10261a14215857f2f6d10ae532855f004a01dc215844b145510aeb1188f6882701040e282a102361b5c377871a87fb283c8e6411b89de4ab4436855f0046008401280270d2e1c6400183fd14b6104cb9f811b140e1404457411b8d2e4ab443787e510e220843ea86110d0a011c1f589e51366120c1d287e72966046c2588441040e0f2c09980e125a9104e38f924f09de13f450389e5264a26349ad8a2317e623ba1fec4ef255a21c441283fd0826233c47e44138af215ec51986730826266c4f8842b11562722215c057004a014403b84572c15104e2bd94a914650ff627792ad07e321b415ec71f289d0a860e2804109de0a8438b871914be29cc2f689f7289e19b443187d5104220941f88a3b057a15e495389a32686286427e891b139d0af6a278863104a20842f6860900ae0154028829d10ae0af21f8c60900ae01540288a172f7a15ec15ec93d139e18b414288e4854301040e2855f05420af452f8a7307fa240cb118a3a857b1c5428388ba85430714020851b24f21c142818507116601dc2af80790b6222bc33280570c1215fc1508891074a272c830836522bd0a86a7288d6838b071402084ef05421c5c38c82bd07e226dc28288a887e3015c02a84130d1a15dc2ba861d0af226ec4e489110686566c91d97c0857b015c02a89cf14aa18749e242a1838a010402b80550542604c1f882bd139d0fc6020805700aa10c41f889c114ca2c0c30e860b088a15ca1f8c05700aa008c0108025004e0fc415e973e87e313bcb9b8871104a009403b83f1139210ac2bc8589121226c2215c8cf11a10fc602b8055057b1874a0142a189de26dc5218a470a06295433f973710de204c1509279149d0a8622997b6838b010415081c5057a13bc52a861507e2291c38c8a4f148617b4199866d29d611b41a080b512a90fc652a84ef2f0a21b438f842b07e2114e34b802500ee290c2c48a1d089717fc33b960c885713bcbc2886f102619fcbdb43f1949e19941f841c580ae0154a0180510082146c039807709de10acc09871b0896114c03c85b30546071403a82fd125a15e402b86070c3e23e41ad81a105e219a4022871125c657b47f4445380ae0154b3b444bb026015c02a8a6d0c2a10c45329677088b2c0c03b80790af216cc49688f712ce10f6a948831119d10c6c0992788857604c02b80550e32104c34685750af21ad42158a7314be0a7449e442b80aa014c47c82e7067a0aac937886d23be1c7c215896f2a5a24e2215d44f13ca24ec4af43f1a746239a164c07500ae0144029807705e20bf47d58fa908663a5a150c04105921c5c38c84ef0542279452f8a5b062348fc436871f23ca23ba150c31100ae0154150944f10c6216c41291c3247e2954209868d127a15d42bc959a854301cc02b805100a601dc5278413054224e4145842a862327dc4f889e10666104c336846d06862452164c07500e6014c03b831113ca0bf415189eb0592235a188c041057a0c4452f923f10da477c5818a5f00ea014c03b871b11de0bf45c2833105e2257c19c8fa48623010415e83f114da48fc43888250082144c218888100ea01cc02b8055008e0144029807711ee0bf4151828f119e2de47cf87c1040e0c42218c05700a2014c7e88e9d08663f2a215c6bf1f3d0fc602082bd00ea01cc03b82fd05460e8c91f886f1026) (ReplayFast.packedGroup 6 0x2a6008845c81470044674408f8022137203cc011169d01de00889ae80eb004459740738022214202bc0111a610156008847a80a7004416e4051802234a2023c0111a49011600880a88083004494c403580223442015c0110915009e0088034804b00440474023a49654aa010c60b0145004600880c90082008452d893b13c9008602080c900220d0417f81db016e01041a0802100464a3c43a92370d0e27c2011c0410c160d04015845f00e6015c02a805100f254b443c8939045616f4bb986310af20a14ade827d149e18942bd804508fd00861a0807500e601dc03c8833104a477c112952d04fe24e2008c0c9002201cc03b805305460084011896f02d622ea011c0410c1600ac22f83f1008e5a7cb9a923f004613bc4a78cdd1289008e02a80510d0e48dc94597352e160cf4277827929fa217454a40218082032452d895f11de2794010886d0e3e4792010c68700aa008c0108025004e5c2c91f8929115e1b64b9f40b78bda0104305802b08be015c02a866d0666072c9cc83f324ba0a2c343857913c256f448a405380821bbc064871b00e601dc1518015016e004403a82fd00a60bc49f3896680a7014407a805500a63fdc7da90ad012e02f2064c011008200ac22f80370192043c5ad833d023623244b3895f051e17c430588370ad9046e33c80c916b60cf4020802b08be055458188f70c1654a44189232821f19e401380790672563c0d687be819300dc38c80c881b7180c0f640bd821e54d205bc8c711de0a1c4944011802202f408d802b006e01cc03c852902ea1bac99f8132802302f40088171016e053402080db134e13d40b9815d1131036e05b814d0082275422681690b3205ca05bc02b08ea27c406d84e9016d05c6008814d008200ac0b8816902ba062c23a81a11426296c08e899a8343228402084e92eaa263442d944e831705c40ae8169029a01043778023004200940138a091176062c4d5975510b6513cb9f418b808248fc438886d104a493c0c594f71141062e02086150056117c2dd83eb140e18c414788dc82e302f40b8844d031622ec05e844d008216640a6879f1115062e05e91f502e30104343814d005601d4039807700f205c40dc961d067a062c23a81a109e6120c37a886d249e136c1f3899b0f3e24fa0d0c041129e24ec509418b9766068205ec14d008213bc05e850502be05740c58173034306841a0879f142606ac4e441a1929e1d6c4a2418b817a05740d0815f0a0a00ac28b84ef029a01049a3818b04360d0c1a0890711625e6c5ad421b843626ac4a797fb11b9086e5ef93eb128a06ae432968a831727544a489a711ae27741f58615054e0c9429785f7070d02f605e801082e725243cf89f0817b00ac28b80410dde01d4039807700f205cc0b888a124e622ec274888d08ea143a008c011017a14040b940bd8022053402080bd114214140ae89ab129e27541a097f904b102f601580110a22145c05e802b0022145c28281a102ba010410d8041068245920b9c4ef029a01040b4888b068205cc94788752f8222ba0b9d3b11109036e8fa89d4802300ac00881b50356036c0c5851f0a4602f605e889881b7015c028805302e63d548b18fc322b63b4c04880db020e04b425484392832030a0d5c01102ea01040d5815f02ba0cf4377805700aa0d0c1a082c9129e14ec10dc9452ad225220d5c343068222249b5888a80230104039805500a201dc0d58011067a0d0c2768888802306ac02086ef00ea01cc02b805500a2014c03b8079043622840b4824706b6418c13f88a921763f64778918920de15840978011234e1074881424780ae014c8b18fc3288e456a10dc1ab029a226402084d50c1622ba0d5c14d008258740af815d067a06ac4a7894909aa182c4af41ab82be0534b0e833d048e086c9478867008206ac5098a07065222520d5cbdf0355086e94788750082099438c82a1043627942b689ea854328342b68a0684cb00dc2944247ac3a0cf41238259a7622372123c04104364ec446b421b8d0e4eaa0d5c07f13e1046e015851d00ea015402980770e320bf4a34927705cd0106015807500e60144029807700f2010408d85170a4627dc10d89a3048e22fc226961d0356286419e814d02ba0f9c24184d912e21ff494793ea8437046c020802b0a2e086c08d802b14be11d44e7860d0082147428b845f04b25734539866d2b3e240a12cc9f709e229b402b805313ee01d403b82fd05e20d62123c11b008200ac28b805700a614744fb807500e601dc4d18247143213a4539871914da297c17e82a305e20ecc1d14247808200ac28b807500ee01cc03c811b089a22fa10dd3a71431046e020802b0a2e59440398041023600ac02985170a461c5c38a981308be086c2ae96e8843722bc4458913117622cc44483290cca071614581ca8083010403980770546211cbd881c5115d076e199832512dd04ce123847e8193015c02a802700ee01e4bcd93470f5e173421386a0817b015c02987868083096452f402b808200ac099807300ae0154028807703b602f41518259002a231c14780c911ca23443d988dd2e9a2244ba6860b0bda015c028821b09de2264199886a817b04cc0398021004e01dc03c82a3017a096400a828f019223f49a3839f04c9076e020802b026601cc03b81db05460054147934911f9076e020802b0266)) (q (ReplayFast.packedGroup 6 0xec88b813d07c6445c10290af05b61782032c065212501be07580e301ba45347318eef1da101b601d8f5080830f24020806b88864532032d117040a084c857855122ad017e02784c323f2452202dc2d3215d01061df83c522920df48a1402984ea50ca012c6010cf60e7484892a707da109494d80fb07be16c401284c5092d005e2ee809e8017350c00593071ab9002e00b805b1b62017c0a182cf1bc200a46f1800b03fe081c1018df11b7e010407e80f301f2360c6958d1d04c60eb2005cd43007600a46f1805f0286016c6d8804d001637b400b85350a6614c40f5877b0ee21de43e38065043e01ac6df806d1bd20f24a3c872b1a3a036407580e1079e360c6958de5031a50a421483a880db0f5c080804280d7017c032821f0a6a14c402d8db103d61dc46a1803b0052378c1678de1009a002c6f680170e3a37a41eb8d2106ce360a032c5350a62016c6d881eb0ee61dbc0148de300be050c0058ded0a5e36740eb806507920f346f48df1008a089c6df8a51048a3472032c5350a62016c6d881eb0ee61dbc2978d9d03ae017c3bd880b0ef2350c01d80291bc6050c02680170e5603640518df10b2e165434b82912d9636fa014cd43001637b41e2805f059e378402d8db1002e14d429880290f761ef43bc875303d607bc101825704c636fc69580f326f601aa02fc05b1b62002c6f685350a62375410281eb0ee61edc02f80651bc5017e6ea805b1b62081429a853103d6350c15d8d9d001637b43bd880b00be23fc6f840658a6614bc408405f8a6214bc34c8213079a165a02dc2d31a86375415d95391b3900a6299852f071d002e68680651b06002c24984911a360b5c0148dd4801701946c18d430a6a14c46f1800b05a601dc6d8806d03d61dcc3a695d1020a5212005cde3001601946c18d430a6a14c46ea806f00be192c328805b1b620b8c0f587730e9a55042ef8d6e80bf378c00580651b06343402f406f9a1a0814109820b1b6237c46ce82d905be09b2005c0651b06051400b85330a5e0454a4280771baa002c0ff806f041e0e3c6df87b700f21d9cc288de880170454a4280770912195432f864f00ca360c6a1803b028a005c299852f01a20e3c3db87bd0ea65504ae88d6f0016065c39480dd1a55034629a83c3078e0eec6f48df11bca01141b794351b7e15a46958db127aa09740f38d6e80ef01946c18d430a6a14cc298852f059e0b4c6f08db100da07ac3b987750e9a1edc3a195412ba20e3c6b7800f00d2065ca9d8d2a80db080c6df86131be50196686806d1be201dc6df80d10f7a01946f184930922346c16b8dd506c63782068c1111a8501b60368d4301a2378c03287bd02231d4c08893891add044600b943281a3343429a85310926124468d8dd5042607ac6d882d905be213a036cd43002e1dcc3a6938900d750cc6b740658a6614bc6c3851f1bd1017e16b802880b70b6c014c3651bc1005e00b8d83026a350a00bc0171bda04e46a14017802e35740968d42802f019403585350a62005c0c3818f031a35bc6f08d2b012e00a46d881eb053254ea014c2d300d9005e02f805b00d614d42998531005234aca748105022235bc6a18097026e005c6ea877305a607ac6d8402981e200a4a74406d9baa04dc6a1402980da01ac09585350a6614c40188029019e034412b8d43085204dc6ea82d305aa36c40f4877b0f8e0ea46f283d307c208e21b4c60b0c1a32a20e2c32903890c4e2bd831286b318942f3412faaea04f40979290863b1824a664311846a576a173c66906820bc44df42e1a722125a16ec68316c90b26a2686952bee0b8411a96672cda0a8e675812885430d8c126427fa0f633ca13ed613023205fa13cc499136a125a085c57d0afe30a205dc0bb004902f60318b930d0619a40858ba104f22e543658483173602f438a8b9f289e218c4308a8d25ee204c15a86a92f6e2e5c5c885792f5e4a9c5c7427980c6042c5d094bd173e283c27f8b930d0647d494493a71722174c2f28b8f239a218440997b70af22e6c0c5858912aa2e5c1c1867b07361552085c06305e219a45c9810b172a47d413c8b912f9e2e3c27b871126c62e5c2c48b9a84f3042c5ca806317261a0c24391f5172213dcbc2886f10da204c38f91c9096649941fe8b9e82172e6c0858243161d042e5c984f300c61bbc17886690d061a5c4828b9b0e36182cb9a941310e221bc2bc85890b261644412879710262e5c8e4922f096a073c9538167171e0c8c2f782c70582042c397846b052a18c2121c28f0571018e5ce8063173e1c6405ecb0f0536090c5cd4063973a018c5c980bd17222e8491f886d0e3e513c5cd4265866611b205ecb93173a018c5d08a8d186a2e542798189171e134c5cd4063a5fe018c5cd800d0e2e02f42838a8c84b3120c2798558848f0d0455841558cf2055210dc1cf02e5064e191819283fb1a1c52241db8c1610f20e9c6670cfe0d0419282a705e22d743119507129a533c0b9813d0f56212c0e983712f6e03a42c78296835b073cb3741ab865207f20d0c6932ca5062e2f686652ea20e9440e922913961c7c41a97f306d258fa0b9c2a706820c94c028a0a82e319b42fc894682d71a3420641338516005208dd42d25710046008880e821f004424d4103802220aa038c01100e103d600884ae8193004408140bd802225aa05bc01111a9) (q (ReplayFast.packedGroup 6 0x141c00b80d526ae4f9200bc7172546010c380851713f20aaca85950906961b449168033064208ec11e80ed02fa005c077939111b24e32076c7172546141c28986932a165424368936f05ca589c45b866302fa02b400b80ed0e2e229c087819d1fe2097c8128ba90e6a3b0a076c715150a2a6cb328b0480671c5c1a580430e0213fc283851309de1c544fc82ab0d2654240a6849f0432125c076971d00660c8c0788ae9160a135c55f40f196060e743d840ed83f2029e34986d127224e34b6f854b0a9a029c64781190702009a019c7170d260aac1a580431982141c24f821903ca05349518701245a13fc28b851309de1c544fc95092e3a4dbc1da82e508ee0c8c019817701da125c3cd80f10902229c07984c715fe2b4c57083a521e903ce33685a70396118456440ed88420e7407640f180c22af45618ac103162ada076c389014203b4334960501e21b6c57f40f190c6216c97b87f30a8633346489641196503b65438a9d1612575457a40438e2e5a541a5869313f20aaca859509250a05749ab80ed2a72087c02182ea81db1c5c95191b10b9a54243c8936f2ca2002638a8717114e00245818acf15d22a6c5828a8515f619a411685fb2f2a4e8a004c7150e2e002424b97a5076209bc0ce82e881cf59444fc936881bf0a6c4538fe9202e3c9c40f8ebc81bb15e41a28c6281b30cac005976680f308ac36780d916862ccc5a9860300f216aa06cc22b0d9e08bc1168bf700c6301c301807881a317642f1402f95e60bc4332944f10c2204cb4c8af101a22be4433872510c620942f688a3114a1a5c0178a9705165b54acd83770796164c075957515b21a0c480402f8d221b441aa81fb289a57dc6d2802f2cce0a8a068c5ed0cca182c0a4867f2fb60d0c5558819152d02ce1908177063102462c4853680cf004493e404980920f240488287051a019c5134091812200e4070804901662cb49f040cfaa12030e9a393491019030628d85190d861f143528b02816f1ee424b40b1ad3a012a051cc8b1619019e9728066813f0aac05b4097a356466c8c58fdb23460eac73d4093951629fc2798a7c80f30fb41ac40778bf61f32037c5f70ca501b611787cc80d71a1c24193a110b61b7c2da85bb270d01a619d8a0f001d01962bb95d90ae1017e366882880bb056c1de405b85160b3200bc5d5002d01660dc8d36808b201415a40418d9a252a01dc033038d00c630a8996805f192c266400f9ea2003c9838fbe80531024071847d2aae1f6c1498472801f00ec0179045006201040db8f510ece1d343b292e5005200bc822951d2a82003c7fc80c32abe3b42020c02f00da4112018c0eb229a038c06e80311cc604847684029805e00a4294802f008254c40bf4041805e41147a88135085200a48aa80410332065c89f8ed101ba10d421c914d22920f441da848d0eca4b94294951d001e0614a9d80fb215e07cc4f94041805e41147a884291ff204240208f511ff20424017904505024532020c0312a3900ee01780290a5100c66fa80e901c6037486d8e631da25054a898415083609da017c02f22a200a48aa93891ff206e4a748031022a3d4401d915328ba1d4c3d487a707fe359a01dc0290a4a00be0dc9153005245549c48ff909a2147c8a68df529d20414089811509c212fc01791431a0e0b541149116805f00a48aa84d1078610141c540298076145401d8029005e398c0738076805f00a4020802f2291010601d8141032206540948ed100620384035402f8082450c01d802f222e01747fc8f5122a2454c09f8a2500ed010601d8191005e445c02e80291ff23d4408491510082436ca2e87530fe2050428c914d01c212ec768915707b60bba020cf5100b201a406f80ed1da245340b184472e3100a68a880291cc601747fc8f51021200bc88b813f0082452402783bf0e5e083c105806521b6424c8a180b12585010602e8ff9021200ec07b802f222e04fc0a081950082130c39781ff042633d48ab4029805e445c8a8813f00ba3fe401d8141032201148a48041025200c40828f510886453401484072286017c032872e808b00bc88b9151027e0efc01c804f008a4a543a8805d1ff250cc7a8404580ba3fe4049802f222e00ec0a0820f0426019486d915700b601148a6402f85a642bc167913f005e3b4402e8ff904c600ec03c806f1ea203043a5945d0a2a454203cc0e100ef14648a6406f807606446fa8141040e455c357955880bb4e2401d402f8076064407893891ff253a401780cf1ea20b4c12b90af0a2a4544a2e874b0ee228dc404909280b70dec8a1403ba08a01dc8a4803b19820b3c7fc913f00ba01e4768805b00db04d47a8405b8e6a098c02d405da08a00ec6608ff9059e44fc03b914900de454409e81b70eca4b9402e8ed1012e54ec02d405d889e0694a14817a807701dc8a4904500de445c09d806d22a2010404f844f034a47e432d942922864534731803b00ba11f204fc077229201b48a88041208a01bc261803a80db411488b813b00ee45240378145033601b47fc81b70eca1da4972807909863b4404b94090852100cab18031118a44fca9d8511215e45342b489ed22ad01e61e981a52a4200c4a42407780ee066c7fc8f5102124114037951c80ef45441df9045009e01bc7a8803b1982349c7fc403b9ea200ec8a84065a22e082c032403ba08a) (ReplayFast.packedGroup 6 0x19a4178867f06822d74311832f058a05cc9e080e9027a0f342bc81d12aea5134520407780da5b84b8a9703153501b603b8167067201dc0b385f1051e182c33f80830ada073443885790afe01b40c9822f010f318c05e40838be20a3c305867f06820d0c05e808312aa51342bc8924810719fc2bf963f106a204cbdb407780ee5b84b8189fd2e2a2a5a03bc5f1051e182c33f871905e20cc43349715299a2b2c1a080dd017901b62f88323051101761648726809358cc0c44043a59a1bd201ecb6b13f62db2019c0090e3500b60198b09005a2c2c543803d1562100406d8ac0807b00cc5848a87051e00b4585860b0d9224b40398af515d600f456083e7066226a411696e1153900f60199297161100ce019802d24f100ce019803d0672003c1988a86807b00cc0168b0b048e2ac49a38af52bc62a1a019c033161200b45858ab112762b7a019cb090bda00b4585860b0cda00cc5758adf17ca13cca758337150d00ce023975706462b7c5f2898915a100b60048847059500a602e80148047002434b871b0cf2067c583401f854e19a44214017ad82567a004c01f2ca2005c00487150e2e008c014802d153e513c33688610f2e204c1198a93153a221c17882f32d320cf43c88a98805b00a4b6b952d251e219ca278b0880532c0c2c18029160a2b74a2c93d30bf21a0c3328329036a00b4b4187a1251e1e5c409886712021b7415382f10b6e0b0c241810d022e13aa016c14d013900a65f0892712462f0c194866d05e21e0c34187ad109a0bdc1b883732f6e47240748211079a0c5414b40238046002400f80170e2a1c5c55786932ca60cf4b2880bd15625bbc55940238012005c55787170e2a002400b801f2ca202f45588ab300525bbcb498954803f1c5c38a8009002e144c28d87050e02007c04e84ff0d261b4419d80230cf609f2014cab115662abc553818b1549008e0d184ff0c0a140c349802d00461efc1cc8028805b0d449c64029a72252dc2b74023810e022c12a8a66803f008c004871509fe4cbc2818705002e1c5c4c88029003e0cec0054029829a00a40168a85045e01da016c6652fe6218c4308825102617b4bd6866505e21f34b4c822b0b8608bc54192b314e900a65818a870bda01b2011c0090e2a146c04e401f95c22bb45848b0515a62a2434184830c1a0fac11785f1054e19a43be401d807a2daa00bc717003e005c0a68357003a1aa40048029160606e41ab92b10d265f8c28396e9005a117c02180330c0e020c024895500463012041cbb500462f62024c32909065eb4118833f0b7617ec8da84f116a1010e5e68c1f2f5a17ec5b5402d9606141cb7485db0d265f8c29384b3005a335c6568bcd1912307c53897ad199e17e49ac8c5a805b2c0c1ab802d180a2ed4bd685fb16a100b65818665005a00ce60985a5178500b61f58683090613c426d87f70fca204c256869f023e5b9c1cb4029803e005c0a681b906ae4ac428396e90c0e1a4cbf18715003a1aa40048c3b19fa328466f8be1067e330c1d2802309e2457422f84030a4d007e00b814d03720d5c95885072dd2181c34997e30e2a1c5c00e86a90012007c006852708be151c014802d0046255468096d717b900b65e88ce32dae308a014cca517725b5c604401f829a06e41ab92b10a0e5ba430386932fc617b4006852708be00a433280330afe007c315883510265a641ae836b005a0de482640338cca567c2f689552f5a2c6a014c5ed0066010c0148955042a2f6a021cbcf184219b40e240338bda301c5db833f27a500a60118c15042a2f12011c3eb074a13c43fc94f6803f17b4011401783720d5c28380988013581c1a5801705da27a438b80090f2207ec28d829b2a72007c014402d85da0c8c1b5858080530bb40194009805227e400b82ed02460024380802d0a360d2c00b82ed13d254e4021402d85564f94b5b802c80870bb414d803397460d941c8402993f2005c176812300121c041428029005b0aac9f2933102a60952014c0170e2e007e1788b768013005c17689e90e2e5944a7a81c10b9a002433d925480135a54a7a85cd0696594414d8717002e0bb409180e713d2070404f89f90b52002200bc0170a365a540ba9608802f00a41a5801f0f2200b400b815d0066010c06280d3044605dc45381c91c86405c75e8f27061e10e409a81df0852431420583b12185010e14d8033803e5942014d695003f007c9f3802d0e020d2c00f922d235e005c076401f8e02145c289802d002e0d2c38b8033005203b40458089010604ac9f480d3037e1d5428189e9008606dc00f876706ce4b7472195811d7900a638b834b002e00b428985170e0200cc2818ea5205e00a4024825501160224041804313d1012600b85130a2e40bc78690310792140c7be81070fd2129c170902c805340cc71384092062116c7868049260e405c7be93e904a9007e7639121223a447c86083c91caa1024c2b8029223644641be801e80870aac0bb80b32a025c7468c80a701dd00ce283802d002e037a016c017069603c407985130a2e141c28187c3105a4da406b80d523ae04c401680872a4206fc06986350066010a079d695002e048c073c19701cd03c6b28801727ce140cad6808301db095409140c58b0240ac1b08367217d010e7f18f7d205a417406290308067055c29e40178e2e542c15589f90086))))) (q (q (q (ReplayFast.packedGroup 6 0x340c29885cb2bf652a463c40118116018c00884290e3201b458180530be20a3c01c803b0646182c0698343017a035443887850faa209491988cf2eca30dc2bc80dd2cbe513414f8317184217240e784f50496139cbf4844081ab48fc60a40d392ca258406288e3246d0316147860b10e221d441287252466233c1ba837101670f2c07582132d55022e0368719010700b45814063867200ea008c03b0672018c38c806d160600e4603802d00da1c6401c8b032c66141461a8bf7184200440a6811d1829018e38c806d1606014c01c803b06460a6c0168339180e30d4610806309e63052031c02d0be20a3c3058c07017a14141a1822d2f92372c43887852436093c08d825080a700e401d871900da0ce4599403980761c640368b03068200e4029808300c602ca041c0c500da1c640418b77160600ec01c80530dca1b3c11585c91a2e2d4c04583ef0bce2d8430f892b16fd022e036871901062ddc062803b0dca08ac68b8b030072014c5bd8b4316a61724145828506821b8c305802d011648dc43887cb0faa20941bf80af04e613dc5b040c580da1c640418b7716060a1401d803900a60d0437286e306462db401680c5168617bc1f394b50456022c91b88710f961f5441280d30abe035456b974e81ab2d0c1f3860b16a62dec27a843f04820dfa069cb430bde182cb618b7e818b01b438c8b03007600b40418b770072014c371963316a60fac1ca8037073a4a9c46c8b6101fe576449581f716fd022e342924316fd020e38c806d160600ec01c80530106022c0318341016748dc055c86d23be21e2045c3410c1616f40458831295218b2041c71900da2c0c01d803900a60d0419180830117470c031923681072d0c2f788f511e20d0430587ab10620dd41b8862d00f318c409d81a706d9014e1a086e50646182c1179529080207b414f94270f0220c44c987a3017100e601d86e506461c640368b030c1600e4029822f2a5210040f687812656319a029c06d0e3223d44788039160602841a0803b064617143058063246e0734438886d10ea15e4540921b104a477c392944d0c620dd41b88b1f01d604ec4f68307131e55cc37e403980720d0401d86e50e3201b4581828f16ee1d7c5b68063246e21c4029828f16c220845a984f72f7a2dfc30f906303f61a54224840d272229641c6816080c71a1c5b040398e3201b45818039051e1d7c036871916060a3c036871900760c8c1a0866f054e33ea01cc06d0e322c0c01d8323005a02841a086e50c1600e403183ff07ce50942d58083029a06e403c4083823a2d8203cc3532c022d845a98b7b014d018e3af88f511e202841a082ff0646182c031822b00f216ac27a8225104a18b4b618a8080c70d0430594270de652d41ba837110620fac0d3813b0c5a18c42c58c9280730d04305822f0e82076ca94840103da509ca5a80391062264c633837506e20fac919858b0b1a038c4eb403b8e3201b4581860b02ce0284041828f011600ec1a0822f03b654a42008327284e52d4418837506e20facb47923280771c640368b03005a020c18d828f02ce1b3c61583312c46255434a80ab17ee180cad9806306a60a6c83d94bb03ba07840f19677011a00ea031d7b90536284403140ab8e3201b4581802d01060c6c0b38c2b2c462554198808b051e182c36486cf07ce26a411680370cf2018c1a9805c811701b438c8b03005a0c6c38c806d1606020c147802d02ce02840458c212cbe30d461b8c07182a029e34384f70041022e20080db00f5020e0368719160600b4041974d16d9020e0368719160600b4b818b33054e0c940b3875f0cde0d04ae58b430142182c36783e7284a16ac1a980370cf201745b0825916fd01de0ea91d92d02092a036c67f00da01dc00480830116029c58e970b10da493c43788131662059cbdb8b7d05561a545af86792b9646fcac78d15168217540a68487244a2dac0588800814f4dac598408b80da01dc47688e90106059c0e9875e80ef020c0b3806d00ee1d7c2c482e680ef029c041831b00ee029c041816700da1d7c333860b0cfe022c178835f012101de041816700da01dc3af40a78106059c036875f293229d49b58a7681071b8c0cf806d01060ce4598408381060c8c19c808b80da19fc178866901165edc4df941310a6212c19e834309de20848e180bd0156255411a80a68157158c053cb27247e2ca2045c06d0b1202643af82570686022a04fd5392a8902662bc857f010d020e19c86e300da020a045c56d10de204c33f82f10cd25edc5658579051648bc10d80bc8107067c53b40778ada21bc409867f0b125eda036c08b00ee01b4041855302a9022e03b80832e2a02f2044c0cb015500461a98625019a58040d98523024e004452440838106022403b806d05e20cc4a4e808b068216ba045c66905e20d4c33f895d1852022c2bc8587245e073c10b8c0530165d3495392ad183e304c5fa886f090609641d297d90f2e1f9425582a908c654cc163408b8cd20bc4308867f2f6e1c44425969d2386307c0038c12811301dc036867f0e06496c17883310cd221c4437886d10ea20843cb881323be1c94bcb97b705ea2e1417b837306e215e4085858512b203a49178729039e1d3416082c705525742041c07700da020c0118aae81070bc4334808312aa513411a8579180a602c30a87108107) (ReplayFast.packedGroup 6 0x117c230808726d630045558509181e1f8c60d407b802200bc19a800f00661a5c039828f0c1601ec31b86850d0e5fcc0e594e51a8e52b4431846b0276084c3c2801b13b6201a03dc60b02e101ce008802f051e17c403d81db11b620cc38f8073289e01c2039c28f0be201ec46d88312386076c008808500e65c2a03dc011051e182c2bc807b068608b404586d30e8254a41939427145a28c43c08831057e286c1b89233011b082c071813b2d79022e008857900f600bc0428c2d06362bda042c6ef04ae0a6c1168343005e0a3c2f8860b0d920cd400590d121aa0214a278bf106b6218c42d965f104e470c60d84cf2f910216017833506860c6c02388a511462b94062808480f70044017807b17aa1bec043c0bd06362a5a03dc011005e4daca26807b00e22fc4a27885b2386021c95684ef155652bcb198c7d183501ee008860b0da60d041179529064e509c5188ced24b61e04418814a80e330b49b58bd4805f0044038802f0646182c5168a31018a48d4039c687196d01c6017834300220cec57b923117a900be36b833b00e20c8c186866d005e216c01691c300f6342403982ed295a0cf40478ae5010b5cd456c407380e20c8c186885b238601cc54b97c715b101ee305828f064601c433681cb08be0c34433872510b6470c36b802f005a0cec155808500e6090c54b86ab07ee5f240da84ef0a4d01ce191828f00f601c418688630f0a580c42d91c310421b5c017802d0c1619b40e5833b055617c41a393e71032506c0b48af103ca2b9403992ad0ace001c3da40858c9e1b5417686a70d621d1c01b40718dae0cec0ae926906924f9c11d824300e200ca03dc011067608b4115808500f6499c54b4085802208ac9338af680f708ac9338323061a216c9f38819238605a405a928b15ca13cc56c404183aa4bdc3c293d7057e15e4020405780ae2122039c5310c22093a036c6c923864edc3994041a89a02f201bc331051e0dda008c0370022010400a97b1108e229a020c037002251c201ec8a7002900de045806d00e600f4265804100221b3c01b92710cf24d242968525092e108c0679469018606e40bc807b12a202341dc83db0a1e078c6018385018210a404b808508122c0c89a91950d324682045c06d00e60104008803724e219e49a4852d0a4a12640dd81b902f2548c24484970186033ca5b808d0772078c601838501822c1c042c41f107203942d6406d8cf200449938041006e02dc24c405d86820d0c05e403d802249cc020803d00ba01cc0368aef18da05540454073808257343388011006e09e2036c06d1841018e046808508fd017601b867916e900f60089355007a5c0c612804119aa00440dc8b7103aa0bec670828f038500f6b81801126aa00f4305804100ba02446678a051402074a01ec07306820104048867f246a21bc436881323be018c33f86972f6e2e1401e4091808200449aa83410022022c3ab83232b9a004403d91d30b9a06e41a0803708325eac277850508be02445b58b5916960894bec816b16d102461a0840110ee333a045cb0319a2578c5b6407380820176031805d00db306c60f89fd1655017602e806380224d5202ec0111836307c61080390ce2474c59585cd0baa588c1478955002a1684a2681fb06a646bc1778282808300449a3403b853633c400a4039817a008e14d81328023002400880390076017461e86790d9a008c66286832e9a2e24670848300c617fc1788669054e5b8c5f18b7319fe14c402087330af21e4c0d697a480c7004402e8009007600e461e8023198a5d34670848317120c9c34186cd19e614bc33382f1054e4ef202ec03905e200e433480390012022c03680110e321b3c01b86792e9a018c02e868316ca0a3c5318cb880bb0284039805d16c901ce050805d16e21d7c241852f0b12010202ed6d7051e298cb87807319de2f5c19e805c80c717fc036974d0cf2022c01c801100125b5c0318b7116462dcc5b28b830d06120c298857f0081018e04580392dae17fc33c8037001201b400885f1051e4c4c0e7922f0af2126424080630d021a0c65f8b731791022e008800900762cdc01c89fd185e17fc036866905e20a3c2f88679006e51a424b8c190d0601cc4aa808b0af2027cbd2408b966e17c4334807312aa53343078b73017901ce2bf831c80db00ec0088009156a19e401b8011001201b45ba8aee80db00e4004801115160a3c2f89313039e1c64b0c8a6315f248bc2bc866915c61a0c2418063a99a16fc02040538c821fcc26d403b807200440048339237e17a4ae5892d00e600ec12482f126d6199c5c495ed1646183c16e8090807700ec178833126d657b414d90bf29e209fa01dca6f26d60a6c147833113fa002c86a8dc119aa2f5c1f3860f045a28848e7840904f500e600880090e322c0c01c8b8b051e0ce449691bf19ee1734b118d0326d61a5414d979f20f500e60088719001219e401b8b030d9e310401c816719ee2e2caf19623067a2d9c02e8d0280731c64581802d06461c640088009188200dc581974d19ca00e4653850503722e2c293828f0be208bc153845f08ea31e41f3803b0c12183c681823517cd00ee62086cd0c6220cc8ef864506120cf4ba38b6680731c64581860d08521b94191801100123104366867909960fac66481d9171608bc1858cf7053e1e8ca558b6716e6)) (q (ReplayFast.packedGroup 6 0x74456a815306662b3c56386870cda5bf20f3c153159e079c56a8009108e090c0ed41e7954a054c49d8ac683c7054c33685ed29d60cdc53d41e1836a00da0efca9310322b6a0edc0930d8e076c5c481df006619d425f866d289e218442d91f1093212042448b65028e2cdca9682a7164659741888b8283bf076c04983dd03bb48c403441db8302024a0b2d3230ebd040e9f3834702ca11a40fa810283af219c43a91dc8127024c54581d70066074403441d783ae29e40498a8b0666002400781d1056d075e53e80931516075c19984e903b62a1c48f8a851a6a29ea0edc09315160ccc53e81d7001219949b3827114f5024e0498a7f14fa0ccc0ed4093812629e453e893b291e29da049ca7d0d0e0ccc2fc8093090e47a453d8c110cda27d2049ca7d0dde29fc04984e900d5076e34384f3150a07662f6860b0cda53aa04ac3410129075e01d81d7134a002453a80231509075e285803b801200ea023c323008d060e004818283ab002413841a18d120c4a056d1e510c6218442d87850f2e47c405694aa80fb208441285652c7e0794142807c812b1e0c436832d281a4ad48ee403d869e0036004884700125ec40068095007a2ba204ac1d1001a002496081a102462a6c57d8acf15ba2abc30c84f10129074e57484e9157d0256196866d054e0252006c29b001900f600484ff0e1a1c3c32a978e801b002400691fb001200f20e8c6930012496412d80878012021a0e4c033059500a60198028838f0f9c274865d13dd03965fa81c9154601c45f78061038e2fec34380e50cda182c2f681d0839303940e38bfb17ee19fc33281c917de182c2f6806103a313cc4bf41c997ee2a8c0e48c3517d5072603080e50cca071c5fd867f0c1617b44c341c783022a8a0e1c00923f5060600497b081fb03f4a37409f8d82027c35d40a381462dc2056c22f0bf60ccc1508a5c814703e419981c310b647c40c08c25054e028c0a68aef045e03c4431878519c20a3cb0180ad258d06060c0814715dd060607c833319c22dc41478ce5006606041218cdb046e499c40c41c583aa0ccc11794ab0ffe29720e1d1e501f1063e0c782b8814708bc19383088023004405141c180224cb20dfc01106d106ee00883928033004400c41b3802234ca0d6c0111a5d06960089758834700445e5419f80224b820cec0112c49066e00889908333004450741978022131a0cac01105a1004e0088012813b004404e4193802260ca0c8c0112c85063e008933a831b0044987418b80221b120c4c0112651061e00892c8830b004445c417f802222d20bec011138d00ce008803282f700444e14179802224ca0bbc01119f105ce008893682e300444cc416b80222f420b3c01117b9058e0088ae082c300445e34157802230220aac0111905054e0088ad282a3004454f414b802231da0a2c0111949050e0088b088283004461f413f8022305a09ec01112d904e60088968826f004457641358022308a098c011196104b60088cd882570044559412980222bfa093c0111935048e0088b04824300445dc411d80222fa208dc011197904660088cca822f0044621411580223412089c011198504460088ca0821f00445f0410d802232a2085c01118f504260088d0a820f00445c64105802230ea07dc011191903e60088ce681ef004466f40f3802233f2078c011067503be0088c4a81db004463940eb80222eaa074c0111585039e0088c5e81cb00445fc40e380222d1206fc011164103760088b6e81b700445b140d780222d5206ac0111511034e0088b34819f00445c040c980222e1a061c01115ed03060088bd4816f004464a40a1802233b2013c2b3004d027e35686b716e9025e0088b0c81230f2c1e68730811f000c228857d0afe287a045c66d06860992034c01100d1021e14d803c80530a6c014403b908e00ea042c5c9060101ee8b3907506ce0052039c02f0ebd01c60af8849055e0ab4064404d80e200bc03d804d0022022a026c011005e01c4191807b00e60d0c3059235148a21c4026878502a2021a039c071064600bc039828f0c16190c3438085182e1d04a16809a810b00bc12b824300661a3c377807305360d0c1478c8307b218744178871010a5f02045c323125e52640018a4d0d8a021e0398343051e17c43059235039a2cfc42c88710b1a162c09d8785104a09444ec923280f700bc497807106461b24305828f0a5e01ec4388343246e1a1c0088cbd005e01cc20083430d92182c147852f00e20c8c03d8871246e1a1cbe0801104ae090c3778c1700660a6c64183d9010b5d5c0f180a303aa0d2483e407b845a1e143cc825080e30044017807100e708b41a1852f0be2182c36480732daa20cc41891cf23861e2cbe084372f7d01ce11683430a5e17c430586c900e621c4be0842d086a473c3c692b880e708b490d97d1085e5efa038c073005e0d0c3058c830d0e01c2039c257053600bc147860b00f601cc2bc930c80e75104039407b83ba41ea039c3430d8a01c64699234805f17c4017801100e6100403d8c2d00e24dac1a1822d048600cc04288cf2eca15e464a808719da47441f3804719a5021e47581e503fa32da042c011005e01cc200807b185a01c411683430be2182c36488331062470c91b863f008e473c1f38cd280f701cc200802f0c1601ec1a1808524660af441940858c16) (q (ReplayFast.packedGroup 6 0x27c3368b0300ae5e14436871f0666044201ec00f037200f429484bf0a56117c04f866d00aa015e0ed809e80ab2c0c01e85290966003c00e83eb013e13d430a97850cfe41d4438886f0faa204c21d821d137a1a7c480804f04260f044749574807b00f40198147001e2a1201ec00f008a00f2023c047013d011600e809f0f660114436871f008f2d04199805502c9011630a801d26325f0c1a08c12807b002461e809f006612fc199803b800a216c3f9886308520074265809f198a032499280470a5e17cc535803b17c5001600e809f26460014023403b8852007426580c9198a0fac04f87f3264a53dc0238c750be619ac991865710c2576cb788cfe801f00741f58429013e17ec01d8103008a003c0048033160e2f8c0438675097e216c0a38c3d163233fc346861f03f6418c9628064801f011401d800f00ae00f2043c01d013e4fec99180b0807b2a6c01e8b0680af096c9188be2801f040c078800e808b040c022809f003a13d430a87b30da6015a022c01d09ea18540228b030206027c2fd8147013e21ac56e4057813e304c5fa868700aa01bc6144045813e17ec022403b845a186400e83eb013e015c043803b066660343fd81088077015c0438429003a132c01d80c90c32027c1f586870bf60d0cb79863915f9021e01d8257053657b404a8087028e30f2058c4e9008d021e04f85fb042a007201dc257053600ec143809480af095c14d809f003a0fac21484cb15ba229c2788057010e2c1a02bc5fb0dde1a1c2878dcb15f9012e04f810f279d011e63a805519e500ee25f81c2803b011c025809f066632b4336801d10b600ec60f815d15d1007600e809e8097011c656809f0666012c42d9323199e015462d85f90cda1b6a025d1c30076307c0e893e701da338201dd1c300763384343923f2e160d045748c89179a496c0794047813e011c199804b013e46e403085f923ea230cab3811318fe13bc1fd83f9198a015c30a91851605012eba6809f090e05340898cc500961e7c0b48c12808f5d340898047160e027c49d8aae808f027c1998b070556212458182ff0162121c04f91eb02d22afc9e193e72d1a011cb918bb482271a4c00484ff2aed044604f86db111e043e02a93c28213018402a8cb4820b2f0c11a8c7e82070ccc04f40f78a92027a036d1c30d0e027c943806d255a0cf4152830515f503ce11a8cd681db1a1cb858bcc801b0cf40064055a3ce4a9c110839d0e92125c25f84c1047e01542dc40c99576585c65140aba7ce063a04fc0ab013e054c084409f81e603dc0768105013e0534089834117be0322079c09f02be048a076c12302ba027a055c09f029a044c08880ed021213dc055875b01ed02ae0558169013d03b60e880ab8222027c0a68113020a048c05580f709e20faca7b872310e603b40c0810881db1a1c30a83410df102ae0af809f813e042400683570245027e0768113013e13cc07b8c350245027e04f80f302460d4c1a48105021e185c055811281934ec406440f381da027c0898687024614140dc81af2c0202fc087970b0c2e21c490d92b9019103b604f81130d0e044430a84f702461be4438886f0faa1f940c8810f01e60d4c0768441017e06e40d48103023e232c07b419182220644082809f0c2a044c27b80ab84621a1c05586f88323048c1a493e7021e032407a81ba813f1bbc1a0809e81db0f941f580ed237203da079c11307420e9483180f28207140408141538d52048a081c15f035d02ee33a84bf0206126204fc09f27ce0412025c04b23d2604458340a7833e02f41a18116813f04241a1810e812f010c04b40938126035204ac0330029022eb8a80d4808f18542fc84f7008e4612022c3332309010e0218009031d010e1aa800c801703c40054031816a00c404b8163008603a42f78461014e0a3c06a40438062025c0b181c1016a011491f88711042010c09489b32f7a15e495380c2808748fc43892f710de12fc33a86870d921a3492b80c3011615e404f86c1026e0bb424183eb0e12150438387dd029a08ac09582a5063e03d4a268323067a0644021408ba7ae0352022c3ff02c61a1c3648185010619a4bc2887110de4bdc410882510265d44094808b018617ac2c4893527fe0114bb988db0a8a0f1425a848508ce082451a408b8cd219ec95391e70c020e7484897710af216744c180d52bfe0e5432c86551a1e094c0fb8150806302d40a98075006202ec04583f12d3d022e2af8095154e022c0ef40bb89de4e9c20b403180ea054c2f680b501762b6c0f38ad90af600c40f141e78bda4a9c2bc803123ca29f205dc07502a602d491f886d0e3e079c9538579136602ea0f3c075016a48fc436871f03c647943af41e386664c8a05dd1e5150501d60f18ae302a602d430681e715f219ec9538601073a42440f4859d040202ec03a41e9816a4d8c5778ae309064a9c2bc8a09073a2c041d2878f0966125a0f3c66b03ce2c04bde881d0e3e245a0f3ca8b2baa206455041e3956a054c2f680b50c1a524c43181e315de0fac0f38a8a83c717b4a4988c126c62be41308a8a82a7054c34e80b50c1a078a0f3c0f101b1078e336959f1515054e0a980b507e248fa0a9c0b50c1a0184230866d2b3e29f205ac1e703a22b540f483431522206405a8acd2e920aac0a98333159e2b1c41f8ad1109228240f141e983ce) (ReplayFast.packedGroup 6 0x576c33a92c4802b00140128007002a0094017c147000d0056019923105360052016c3430051009e0ae823b2b7257f411b97a5075e17342e9802702da032cb76881a802b2f0400a402581ca009449d8060804b001c07180612e9a039c279802501ca0d04193802d01d60d4c07897fb227a1414077402d804a039403084f30d0e05c43b0887110da21d43c2882523be1c9405c8004804b018434382ab000e5d341a492310636039c075832301c613ccb8a872102960794b7b941a803300cc0c74017850a5c12008c181000d003e03482432462001a006c60b2b7e0dd41b88079039900260198068800f0014003800903a20034a278861102619b40088b0b0066003a008c00903a20034003944f10ce1c9443188250f0a22f446085ed066600bc05d80f515420cf4049829d2daa5e8c98b8a3d011a0942007d6192d322c0440c83dc801b00343058007001e5394049400f8cda001a006c009000e0ccc006800f068619b443d86870d0a077a007c00d029e001a006c009001a001c2f683330cda513cb7e803d10c6219c34388250e4a225c44981df2daa559405997a2801b00241a18055000e19b4277860b27ce4dac006800702ea005c049400d897e182c00385ed066600b433f9185000e17b4016800f10ce1c94430881309de00cc17891c9096614a40da8037012500260038011289e216c8e188611026002455880192f6e0264b8596ef001a2ad200cc0110d062a9a004c4bf000e0044a2788670e4a216c8e18863104a17b41998009156a00641a197c92daa5e8c27795ea803300440048ab50d1e001ca27885b238602f400c8aab0ce6166c4aa92ad09de024c305944f10ce1c9443188250cda233cacf857908be1b0429382ed03c100660038011289e218c41283330126534c02089548013002442380bd009604ca008c09305fe004400480688023004400380050df62c0400c861d05fe01a4019868d04ce2a8400386fb1182513c130859b15f1006600380050df601d2008c005000e1b84298855f045e0ccc36384c9051e513c056962310c6073c57c878523ce580c3cc8ac4800f025c003860b0009001e003804300620012003c011029a5a3404b8007028619fc0218011029a0094378886d02c604dc2418669008a04ac2e382a703360062022c033015500460088045012e04ac43691df06824ec4049404582c60044022800510e2035409488251042001c0a19751032e17c405a825302a20d1c312807c808b025c40c8151000e022c0a14011812e001c0a1867f008a04ac00892ad0de204a430b881902a1004604b8163247e02d402197570021011604b8163247e02d40228097000e5f340a14045808647d4008401982c6025c021814d00320c0c94788752d1602d40128097000e1fbc0a1402589de337400840198682025a003c0050086011409b8163012e001c07483e7000a1c24b9a814d003204ac2008092803306140bf809701ea0cf406a80190189001e02180070186001492b80250061001e028812b012614fc04b8163026e001c094881902a201340024007800e21c441294d3000901460b180970d0e010c00883410dea21b48ef8097170a024a022d1f5006100be0ae81d10cda05a4577814d005e2a840228051158a31a42d3405183a24d7454595d515f101160e88030805f05740b481d115de0534336803115c6120c2d38ac526ba2a2c57c88cd0176020a014c1d1005e00a4022402f83a2047406f802902c20d2400285f1051e090c019816f02d65cd44388785104a0cc4467857924ce08ac2ea824d2656073cad780c08053001430585ed066601440148b1502b619b4a2794e510c615e43c2926704561754126932b039e56bc01740518692057411d8051066600142f6860b0d0e19b4a75805709e62c5a02bc005048600cc34381b9066617b4305959f29d6117c619405583a22a840e88055154213cc5494055952a2a4c27b97570169009e1588026806b022401a404b81fa51bc080852c8047095c01140478666072a01ec33324b900ee3238084803b0cfc02d40138666004a007c3332a550016002803b24620a6c0dc8349013e00f4199800f003a051c0258b03006600a4279807b2e4614145da403d800a00f401d9231008b051c14d95ed01290016022803d000a00cc04f8b030cca00ec0dc801d008e141442f8057198a31d424185a700aa0f7202bc033007606e4023850510be2c0c04f8665001e007402b80f700c20d043ec84e924be041465d4057813e2c0c332801d09e64e3c5a083410d721fba022c03d000a00cc04f8b030cca00ec0dc800f003a30f46028c13271e141442f8bf4800b027c01d803d0372003c00e8005187a30146098505097e13cc199852700d611d427480e4800b12fc01d803d0372011c282809f0a4e11d422f801d066601140028c7510c61f2c2078389092d011625f803b0372011c282809f0a4e11d400e804501ee01843ec84e9178601fc02ac14d2cc101161a0809f066600742798044808f00f4007801d0996027c65180c918fe0ccc1a0804580d64a1c274886d0e3e1a8c023403d830200ee00780b503aa2b7404f8333160e003c05a801d0996120c279868700d6074c9ae8a8515e619ac03793230c2e218442d8a9b0fca01b2007c00f150a003c01e84ef0a0e015425f809f008a0ccc0a3803b187901160a3804480ab)))) (q (q (ReplayFast.packedGroup 6 0x1414014c47510be2854019402782ba00240008d4902ba05342e08c350022002c1f381350f921a1c098402180660772001c025005200cc34b80030cea06e4ba68011030200041db802d005600bc2bc8021021a046408a800b033a11841d2834d004e456482d836721e1008633a8025076e00040c0802d005e02442bc85ef037e006c0c586f110e221bc43a87cb0faa20943f287250062008491982950526035c21d843f009e02bc20883890f7e03fc91086c105da036cbec812d12aa04bc1a0832506e500c60c08025000206fc016818b0de221d43928871104a00bc2308629006249dc910403182fa055c0098341054e0032017c1bf005e062c3788871104a491c13580d6805f043408c811508c234b2015c00103025d340168029006606e428b802b0d6a25cc1a98222805b061c086811909e2028a015c0290a2e117c0198675037200442f78181004a00040df802d07ae1efc24a92210902002c0c586f100420d4c438886f050a5d143ea8825005618ac0fa9611037a02fc2aa843f032a1c1c05b402d8cea06e4bdd847f018e0d4c068974503625844015867c805306e40c08025000206fc296852908be5e0403184ef005a0bf401483d72f760d4c04040298f7e00a2016c0110bde0004347936d0af248c4315800b1062062ca4a4029a44201a2012c029005a00cc25f8024805b0774014c0010302006c08e81210052029c0b080412ff6037a00dc001005e060c00d8035005a00c201ac33f031625d40d2402f8306006c17f8001005e004c0aa80a5021900be0c1801b005e00c617f8008805f060c00d833f04621b34307800100e200b40118871104a5c6c613807324ae0042016c33f04621b3417f860f0326002c42289850f465c6c0bb4023830e49ba00dc2570002003c0ab82570002003c08b80a7027e48fc09e813901a60664062400f8002051c00c4001866619b4bf9885b238600040c1974d001e028c91f8b5906665fcc43188250f0a4bdc306828f2b3e5394bb2845f0af20044953807700e5003e016815d066619b4bf9885b2386000400797c327ce008a007c1db001e00cc016815d066619b4bf98863104a000430684bf0372076cacf94e52eca117c2bc80110a4e4a9c277801b006a488200dc0010cda1834acf846708ca0cccbf988630f0a006ca72828f07d621843f281830bda1b1c014829b238e28f4be88d7d0c7e083451c812f197100b6199866d2fe6218c3c292f700021834214818300d203c401981b9005a0fac01781db051e0364acf845f186201dc4c28c2e805f00041f583330c1a13d401f814d013900b6199866d2fe6216c8e1800103065d34051923f181a1bec5ac401d930a0042000d74d03060004051860b066617b4016801d0cda5fcc431882524620d4c5ff83410f3a00f411592b3190d00b6ba681830002028c00b801d8cda0074011c02d00b9007619997f310ce1c9443188250c1617b49cc846d0d0e13e45de877f05165b54bd187651b320dc200bc0cd00b214140dc8353003a08d4b9385e52b4a049493e8069238202a4017851d00661efc17c40018002005c0118333030617b4b19801109d21b7c42d83e703721b1c00e9661046a08ac0a69593038e32fa011c0170002060c363944f10c6218442d87850f2e47c433681db2462302c0348c85054e071401984832cba325c2cd8c9c803b0d4c0dc85050062598200bc023000200e40a681590c1606e41998353006e1414b938067005e005c00e403780764794272803680772c9c3cf84f3006d00e6011800103720cccb3080370d0e13cc0ec403796921bec5fe4023a46200060008029004600dc000401d88be11d427184e9002100060c18333007600045dd961f05360122000c001003a00cc01c401d8076010c000c28b0c1e0ccc2f6823103560cfc00e878d0f5a20cc0d396a904d20dd4318862d01c204ec1e581b72aea1d94000873e80870a2c30781b90306302c25f85050a4e19b422f804680770ccc2f6805d02920724022803b0d66010c22f8d3f164e250c4a08bfd018a5cd201dc04506665d3402e829b00760126024801109d203c486a40458c160a2c1478b13009200443f18b148087182c2f696d5008e20c431b97248077010430583330bda1e74485890f175e29a434397cb044a075c01d88250e4a0032020c029017900fe01f863b0c6e492426d403fafe621ec029885a80635c9cae4815900ce00be0f881250151002e021800b0c1e04740df8609022a08d4003400b8086001c017811d022e00440188193001500c6118974d01f217bc12787a32a5900be003801100865d3407c83e7022e17bc1538193005e053408c8031021a08d408a8531070e041a018c3e7002a13c41fa934129ed00be1a9974d01f206e436685ef2c0204640868461002a13c41fa87cf106200c40178114806351342bc862f051e041a017c5cb045e041a00ac3a1074a418c08a4011805e0054008810a805f001401f8033006200bc072403f802200540078b46806f051c019403180c2005400880052326216c8f8952d175a2184153866d006219d425f80072e9a318436384832cba0f546374031800e004400a8c79133a2684018833f05e60182018c011002a2eb40308011002a5d34630848318f21a0c0188c6f289a15e45a38cc7054e0bc405689cd007d00c600880150a62331c4344025a0c6) (ReplayFast.packedGroup 4 0x640c1974d003e17241f5801d0145007e00c82ff0306000400a80a7002e5d3400d802502e605e40b5811d02ce0a9c19297c30d0a21c443a88250e4a00344958160802b000400b801903065d3400a80a3003a08bc06e401d86825d3407d8879251e21d401140158002005c00c81832e9a005408683410006172443c928f10ea00b4be040038002005c001848302a9000e0c18001002e04341a082ff00260a9c01281270d0a508c2e286cd0e0e007c05b8145130a12fc00140158002005c00c818303725d341f58025002a00cc25f85270006117c4c2802d003a0d040c595c10fae21b405f91df193e4faa00ec115023206840bb40158032060c0dc974d002e0004294802d096612fc201918f0346188c00a811880330064007d231001d0066ba680170002055c09a83eb0302009408b895509ea4ab44388821027e215ca599751032a118400e8140802f005c0dc8505005200442f780270d5230d40c480010056182c00c84bf0a4e117c01796d5106620c48e1970b0c7e017c8e7822d001e034a017c505037200a401580110002010420080de8033000400c402b8002003c0054027804e00ac0dc9660805717042dd85c90d5230d4000802b00220f9c1f481b302d6028c1a1800f026a0c9415395c5074e1bcc2eb809b027611bc931402b8372)) (q (ReplayFast.packedGroup 3 0x1bdc43780032e9a0034050811b0e0e120c096400d86821bdc19282a710e20634bb3818b10ea1c9441288212f2e036c1a089b31256023c006400b8032000cba680130a0e005c00080a302320fac2418025022a002c0bb883b020d002e00985070002005c001974d01460fac00d811d00320bfc00589850041003e001974d002e000414780dd01b60fac012892b019d000e00b80010006003c0ab4003ae9a005c00080fb0026141c08681bf02aa4c6443a872510da477c43888250d0e05f40bd82a7064a0d040068303035a17240014013ae9a005c000801905fe060c00a801d021a048400982a7030e175a00ec001002e) (q (ReplayFast.packedGroup 2 0x400984ef0a0e06fc00c800b06821bdc43691df002a009400c82ff001a000c00889850011000e00080170026002c00c80030682141c0df84ef0dee21c4412800f2505003600080170026002c00c83410a0e06fc27786f710da477c00680158b9221e2006c0010026002c0c580170a0e06fc27780190682) (ReplayFast.packedGroup 0 0x28007002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31856 : (runProg 6 (evenMask 217) (s31856,get4 s31856 0) p31856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h32 h64 h74 h78 h86 h91 h96 h106 h107 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31856 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3743,(R Z7387 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R Z4633 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,Z5536,Z1928,Z1928⟩,⟨(R u117 Z2785 117),(R Z6650 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z167 68),Z3962,Z7509,(R u68 Z167 68)⟩,⟨Z1180,(R (R Z4915 u15 15) u86 86),Z1180,Z1180⟩,⟨Z2083,(R Z5722 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3001 57),(R Z6886 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4186 u86 86),(R Z7681 u64 64),(R u68 Z379 68)⟩,⟨Z1464,(R Z5050 u15 15),Z1464,Z1464⟩,⟨(R u112 Z2431 112),Z5866,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3245,(R (R Z7052 u64 64) u74 74),Z3245,Z3245⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4489,Z7821,(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5185 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6306,Z2672,Z2672⟩,⟨Z3527,Z7194,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,(R Z7430 u110 110),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z4678 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1972 u110 110),Z5563,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2846 117),Z6752,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4092 u15 15),(R Z7565 u64 64),(R u65 Z212 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4936 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2193,(R Z5748 u120 120),Z2193,Z2193⟩,⟨Z3076,(R Z6916 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4236,(R Z7701 u110 110),(R (R Z514 u15 15) u27 27)⟩,⟨Z1499,(R Z5071 u86 86),Z1499,Z1499⟩,⟨(R u112 Z2499 112),Z6002,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3335,(R Z7089 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z747,Z4511,(R Z7842 u64 64),Z747⟩,⟨Z1765,Z5234,Z1765,Z1765⟩,⟨Z2700,Z6374,Z2700,Z2700⟩,⟨Z3593,Z7236,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,Z7450,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1079,(R Z4695 u120 120),Z1079,Z1079⟩,⟨Z2003,Z5585,Z2003,Z2003⟩,⟨(R u57 Z2921 57),Z6812,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4119 u15 15),Z7634,(R Z302 u15 15)⟩,⟨(R u26 Z1310 26),(R Z4999 u15 15),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z5811 u107 107) u120 120),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3102,Z6976,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z577 68),Z4377,(R Z7744 u110 110),(R u68 Z577 68)⟩,⟨(R u32 Z1557 32),(R (R Z5134 u86 86) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2576,(R Z6126 u74 74),Z2576,Z2576⟩,⟨Z3384,(R Z7123 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),Z4544,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R Z5280 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z6455,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3644,Z7259,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3876,Z7472,(R u4 Z150 4)⟩,⟨Z1143,Z4721,Z1143,Z1143⟩,⟨Z2033,Z5686,Z2033,Z2033⟩,⟨(R u121 Z2945 121),Z6845,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4166 u86 86),Z7657,(R u4 Z341 4)⟩,⟨(R u91 Z1388 91),(R (R Z5027 u15 15) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2344 u110 110),(R Z5834 u120 120),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3183,Z7019,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z631 78),Z4409,(R Z7781 u64 64),(R u78 Z631 78)⟩,⟨(R u32 Z1609 32),(R (R Z5162 u86 86) u107 107),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2623,Z6206,Z2623,Z2623⟩,⟨Z3446,(R Z7155 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4604 u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u68 Z1864 68),(R Z5308 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z6533,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3696,Z7295,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3754,Z7401,(R u1 Z8 1)⟩,⟨(R u4 Z982 4),Z4637,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1939,Z5540,Z1939,Z1939⟩,⟨(R u53 Z2807 53),Z6666,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4056 u15 15),(R Z7518 u110 110),(R u68 Z171 68)⟩,⟨Z1186,(R (R Z4919 u15 15) u86 86),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5728 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3013 57),(R Z6898 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4206,Z7685,(R u1 Z392 1)⟩,⟨Z1472,(R Z5054 u15 15),Z1472,Z1472⟩,⟨Z2442,(R Z5870 u120 120),Z2442,Z2442⟩,⟨Z3258,(R (R Z7067 u64 64) u74 74),Z3258,Z3258⟩⟩,⟨⟨Z733,(R Z4497 u120 120),(R Z7827 u110 110),Z733⟩,⟨Z1712,(R (R Z5189 u86 86) u120 120),Z1712,Z1712⟩,⟨Z2677,Z6322,Z2677,Z2677⟩,⟨Z3534,Z7204,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,Z7434,(R u65 Z28 65)⟩,⟨Z1018,Z4683,Z1018,Z1018⟩,⟨Z1977,(R Z5573 u120 120),Z1977,Z1977⟩,⟨Z2878,Z6785,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z219 65),(R Z4104 u15 15),(R Z7577 u64 64),(R u65 Z219 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4971 u15 15),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2207,Z5752,Z2207,Z2207⟩,⟨Z3088,Z6940,Z3088,Z3088⟩⟩,⟨⟨(R Z541 u107 107),(R Z4240 u120 120),Z7710,(R Z541 u107 107)⟩,⟨(R u32 Z1504 32),(R (R Z5106 u86 86) u107 107),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6042,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3351,(R Z7108 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z752,Z4522,(R (R Z7850 u64 64) u110 110),Z752⟩,⟨Z1788,Z5255,Z1788,Z1788⟩,⟨(R Z2713 u120 120),Z6394,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3613,Z7241,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R Z7457 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,Z4701,Z1093,Z1093⟩,⟨Z2014,Z5660,Z2014,Z2014⟩,⟨(R u57 Z2929 57),Z6823,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z317,(R Z4136 u86 86),(R Z7639 u110 110),Z317⟩,⟨(R u91 Z1368 91),(R Z5004 u15 15),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2287 112),(R Z5815 u107 107),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6986,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4388 u107 107),(R Z7753 u64 64),(R u68 Z590 68)⟩,⟨(R u91 Z1591 91),(R (R Z5139 u86 86) u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,(R Z6142 u74 74),Z2585,Z2585⟩,⟨Z3390,(R Z7131 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z851 65),Z4548,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R Z5284 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z6471,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3671,Z7272,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,Z7477,(R u4 Z154 4)⟩,⟨Z1153,Z4726,Z1153,Z1153⟩,⟨Z2042,Z5696,Z2042,Z2042⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z6852 u110 110),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4173 u86 86) u120 120),Z7662,(R u4 Z351 4)⟩,⟨(R u91 Z1392 91),(R (R Z5032 u15 15) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,(R Z5853 u120 120),Z2356,Z2356⟩,⟨(R Z3207 u110 110),Z7025,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z635 78),Z4413,(R Z7796 u64 64),(R u78 Z635 78)⟩,⟨(R u32 Z1617 32),(R Z5167 u86 86),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2649,Z6238,Z2649,Z2649⟩,⟨Z3471,(R Z7161 u74 74),Z3471,Z3471⟩⟩,⟨⟨Z940,(R Z4610 u107 107),Z940,Z940⟩,⟨(R u53 Z1881 53),Z5312,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2753,Z6545,Z2753,Z2753⟩,⟨Z3725,Z7332,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,Z7411,(R u1 Z13 1)⟩,⟨(R u4 Z989 4),Z4642,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1947,(R Z5554 u107 107),Z1947,Z1947⟩,⟨(R u53 Z2817 53),Z6719,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4080 u15 15),Z7528,(R u1 Z176 1)⟩,⟨Z1198,(R Z4926 u15 15),Z1198,Z1198⟩,⟨(R u106 Z2164 106),Z5738,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3036 121),Z6903,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4212,Z7691,(R u65 Z424 65)⟩,⟨Z1479,(R Z5061 u86 86),Z1479,Z1479⟩,⟨(R u112 Z2485 112),Z5962,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3263,(R Z7074 u74 74),Z3263,Z3263⟩⟩,⟨⟨Z738,Z4502,(R Z7832 u64 64),Z738⟩,⟨(R Z1738 u42 42),Z5224,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2683,Z6338,Z2683,Z2683⟩,⟨Z3550,Z7220,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,Z7439,(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),Z4687,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1982,(R Z5577 u120 120),Z1982,Z1982⟩,⟨(R Z2883 u64 64),Z6791,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4109 u15 15),Z7615,(R Z250 u14 14)⟩,⟨(R u121 Z1279 121),(R Z4976 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,(R Z5794 u107 107),Z2215,Z2215⟩,⟨Z3094,Z6957,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z554 4),Z4244,Z7720,(R u4 Z554 4)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R Z5111 u86 86) u120 120),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6098 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,(R Z7112 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z756,Z4532,Z756,Z756⟩,⟨Z1814,Z5260,Z1814,Z1814⟩,⟨(R Z2717 u120 120),Z6409,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3617,Z7245,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,Z7461,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,Z4705,Z1100,Z1100⟩,⟨Z2023,(R Z5675 u107 107),Z2023,Z2023⟩,⟨(R u121 Z2934 121),(R Z6828 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z329,(R Z4148 u86 86),Z7643,Z329⟩,⟨(R u91 Z1374 91),(R Z5009 u15 15),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2299,Z5825,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4397,(R Z7762 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1595,(R (R Z5144 u86 86) u120 120),Z1595,Z1595⟩,⟨Z2602,(R Z6158 u74 74),Z2602,Z2602⟩,⟨Z3417,(R (R Z7136 u64 64) u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u26 Z875 26),(R Z4590 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u68 Z1851 68),Z5290,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),(R Z6490 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3682,Z7278,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,(R Z7484 u110 110),(R u4 Z158 4)⟩,⟨Z1160,Z4730,Z1160,Z1160⟩,⟨(R Z2055 u48 48),(R Z5702 u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2973 121),Z6866,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4177 u86 86),Z7667,(R u68 Z365 68)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5042 u15 15),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2412,(R Z5857 u120 120),Z2412,Z2412⟩,⟨(R Z3232 u64 64),(R Z7031 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z651,Z4420,Z7806,Z651⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5171 u86 86),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2661,Z6254,Z2661,Z2661⟩,⟨Z3498,(R (R Z7172 u64 64) u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u91 Z948 91),(R Z4616 u107 107),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1907 117),Z5526,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),Z6561,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3732,Z7341,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,Z7424,(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z4648,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R Z5558 u107 107),Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R Z6736 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4088 u15 15) u107 107),(R Z7542 u110 110),(R u65 Z202 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4932 u15 15),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),(R Z5743 u120 120),(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z3072,Z6910,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z431 65),Z4229,Z7697,(R u65 Z431 65)⟩,⟨Z1495,(R Z5067 u86 86),Z1495,Z1495⟩,⟨(R u112 Z2489 112),Z5982,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u112 Z3302 112),(R Z7079 u74 74),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z743,Z4507,(R Z7838 u110 110),Z743⟩,⟨(R u106 Z1749 106),Z5230,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2691,Z6354,Z2691,Z2691⟩,⟨Z3568,Z7229,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R Z7443 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z4691,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1995,(R Z5581 u120 120),Z1995,Z1995⟩,⟨(R u57 Z2916 57),(R Z6802 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4115 u15 15),(R Z7626 u64 64),(R u78 Z263 78)⟩,⟨(R u26 Z1300 26),(R (R Z4993 u15 15) u107 107),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2266 u42 42),(R Z5806 u107 107),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3098,Z6968,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z561 4),Z4248,(R Z7732 u64 64),(R u4 Z561 4)⟩,⟨(R u78 Z1536 78),(R Z5127 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6110 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R (R Z7117 u64 64) u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4538 u120 120),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1818,Z5266,Z1818,Z1818⟩,⟨(R u53 Z2723 53),Z6430,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3635,Z7251,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,Z7466,(R u4 Z144 4)⟩,⟨Z1130,(R Z4714 u120 120),Z1130,Z1130⟩,⟨Z2027,(R Z5679 u107 107),Z2027,Z2027⟩,⟨(R u121 Z2940 121),Z6833,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z334,(R Z4157 u86 86),Z7650,Z334⟩,⟨(R u91 Z1381 91),(R (R Z5023 u15 15) u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2320,Z5830,Z2320,Z2320⟩,⟨(R Z3179 u64 64),(R Z7015 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4405 u120 120),Z7776,(R u78 Z626 78)⟩,⟨Z1599,(R (R Z5157 u86 86) u107 107),Z1599,Z1599⟩,⟨Z2609,Z6178,Z2609,Z2609⟩,⟨Z3425,(R Z7146 u74 74),Z3425,Z3425⟩⟩,⟨⟨Z894,(R Z4598 u107 107),Z894,Z894⟩,⟨(R u68 Z1859 68),(R Z5303 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),Z6509,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3689,(R Z7287 u110 110),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3938 u107 107),Z7501,(R u68 Z163 68)⟩,⟨Z1176,(R (R Z4909 u15 15) u86 86),Z1176,Z1176⟩,⟨(R u112 Z2065 112),Z5706,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6877 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4181 u86 86),(R Z7674 u110 110),(R u68 Z372 68)⟩,⟨(R u91 Z1429 91),(R Z5046 u15 15),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2423 u15 15) u48 48),Z5862,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3237,(R Z7038 u74 74),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z692 78),(R Z4478 u107 107),(R Z7816 u64 64),(R u78 Z692 78)⟩,⟨Z1659,(R Z5181 u86 86),Z1659,Z1659⟩,⟨Z2666,Z6294,Z2666,Z2666⟩,⟨Z3505,(R Z7187 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u91 Z958 91),Z4626,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1914 117),Z5530,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),Z6578,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3738,(R Z7361 u64 64),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R Z7397 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R Z4634 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,Z5537,Z1931,Z1931⟩,⟨(R u117 Z2787 117),Z6654,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3966,Z7510,(R u68 Z168 68)⟩,⟨Z1181,(R (R Z4916 u15 15) u86 86),Z1181,Z1181⟩,⟨(R u57 Z2095 57),(R Z5723 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R Z6889 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z384,(R Z4188 u86 86),(R Z7682 u110 110),Z384⟩,⟨Z1469,(R (R Z5051 u15 15) u120 120),Z1469,Z1469⟩,⟨(R u112 Z2435 112),Z5867,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3246,(R Z7053 u74 74),Z3246,Z3246⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4490,(R Z7822 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5186 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z6309,Z2673,Z2673⟩,⟨Z3530,Z7196,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3795,Z7431,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z4680 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1974 u110 110),Z5564,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2847 117),Z6753,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4097 u15 15),Z7567,(R u65 Z213 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z4967 u15 15),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2194,(R Z5749 u120 120),Z2194,Z2194⟩,⟨(R Z3077 u64 64),Z6934,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4237 u120 120),Z7702,(R Z515 u15 15)⟩,⟨Z1500,(R Z5072 u86 86),Z1500,Z1500⟩,⟨(R u112 Z2500 112),Z6006,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3337,(R Z7093 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z748,Z4512,(R (R Z7845 u64 64) u110 110),Z748⟩,⟨Z1771,Z5247,Z1771,Z1771⟩,⟨Z2701,Z6377,Z2701,Z2701⟩,⟨Z3594,(R Z7237 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,Z7451,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,(R Z4696 u120 120),Z1087,Z1087⟩,⟨Z2008,Z5586,Z2008,Z2008⟩,⟨(R u57 Z2922 57),Z6818,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4120 u15 15),Z7635,(R Z303 u15 15)⟩,⟨(R u26 Z1311 26),(R Z5000 u15 15),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u106 Z2282 106),(R (R Z5812 u107 107) u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3103,Z6980,Z3103,Z3103⟩⟩,⟨⟨(R u68 Z580 68),Z4379,(R Z7747 u64 64),(R u68 Z580 68)⟩,⟨(R u32 Z1562 32),(R Z5135 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2581,(R Z6129 u74 74),Z2581,Z2581⟩,⟨Z3385,(R Z7126 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),Z4545,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),(R (R Z5281 u107 107) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z6466,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3645,(R Z7261 u110 110),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3877,Z7474,(R u4 Z151 4)⟩,⟨Z1146,Z4722,Z1146,Z1146⟩,⟨Z2034,Z5693,Z2034,Z2034⟩,⟨Z2946,(R Z6847 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z345 4),(R Z4168 u86 86),Z7658,(R u4 Z345 4)⟩,⟨(R u91 Z1389 91),(R (R Z5028 u15 15) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2345 u110 110),Z5835,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,Z7020,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z632 78),Z4410,(R Z7791 u110 110),(R u78 Z632 78)⟩,⟨(R u32 Z1611 32),(R (R Z5163 u86 86) u107 107),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2634,Z6210,Z2634,Z2634⟩,⟨Z3447,(R (R Z7157 u64 64) u74 74),Z3447,Z3447⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R Z4606 u107 107) u120 120),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1871,(R Z5309 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z6537,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3716,Z7296,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7405,(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z4638,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,Z5541,Z1942,Z1942⟩,⟨(R u53 Z2808 53),(R Z6670 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4068 u15 15),Z7520,(R u68 Z172 68)⟩,⟨(R u32 Z1191 32),(R (R Z4920 u15 15) u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5729,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3026 121),(R Z6899 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4209,(R Z7686 u64 64),(R u1 Z395 1)⟩,⟨Z1473,(R Z5055 u15 15),Z1473,Z1473⟩,⟨Z2443,(R Z5871 u120 120),Z2443,Z2443⟩,⟨Z3259,(R Z7070 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z734,(R Z4498 u120 120),(R (R Z7829 u64 64) u110 110),Z734⟩,⟨(R Z1734 u42 42),(R Z5191 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2678,Z6326,Z2678,Z2678⟩,⟨Z3536,Z7205,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,Z7435,(R u65 Z29 65)⟩,⟨Z1023,Z4684,Z1023,Z1023⟩,⟨Z1978,Z5574,Z1978,Z1978⟩,⟨(R Z2880 u64 64),Z6787,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z225,(R (R Z4105 u15 15) u120 120),Z7586,Z225⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4973 u15 15),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2210,(R Z5790 u107 107),Z2210,Z2210⟩,⟨Z3090,Z6943,Z3090,Z3090⟩⟩,⟨⟨Z546,Z4241,Z7713,Z546⟩,⟨(R u26 Z1505 26),(R Z5107 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6061,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3352,(R Z7109 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z753,Z4524,(R (R Z7851 u64 64) u110 110),Z753⟩,⟨Z1790,Z5256,Z1790,Z1790⟩,⟨(R Z2714 u120 120),(R Z6398 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3614,Z7242,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3858,Z7458,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1097,Z4702,Z1097,Z1097⟩,⟨Z2016,Z5661,Z2016,Z2016⟩,⟨(R u121 Z2930 121),(R Z6825 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z321,(R Z4141 u86 86),Z7640,Z321⟩,⟨(R u91 Z1370 91),(R Z5006 u15 15),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2295,(R Z5816 u107 107),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6990,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4389,Z7756,(R u68 Z592 68)⟩,⟨(R u91 Z1592 91),(R Z5140 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2598,(R Z6145 u74 74),Z2598,Z2598⟩,⟨Z3412,(R (R Z7133 u74 74) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z854 65),Z4549,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),Z5286,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z6481,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3675,Z7273,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3881,(R Z7478 u64 64),(R u4 Z155 4)⟩,⟨Z1154,Z4727,Z1154,Z1154⟩,⟨Z2046,Z5697,Z2046,Z2046⟩,⟨(R u57 Z2951 57),Z6857,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4174 u86 86) u120 120),(R Z7663 u110 110),(R u4 Z352 4)⟩,⟨(R u91 Z1393 91),(R Z5033 u15 15),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z5854,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3208 u110 110),(R Z7026 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z637,Z4414,Z7797,Z637⟩,⟨(R u32 Z1618 32),(R (R Z5168 u86 86) u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2658,Z6246,Z2658,Z2658⟩,⟨Z3472,(R (R Z7162 u64 64) u74 74),Z3472,Z3472⟩⟩,⟨⟨(R Z941 u27 27),(R Z4612 u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1885 53),Z5521,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),Z6546,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3726,Z7334,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7412,(R u1 Z14 1)⟩,⟨(R u4 Z990 4),Z4644,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1949,(R (R Z5555 u107 107) u120 120),Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z6725,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4085 u15 15) u107 107),(R Z7530 u64 64),(R u1 Z180 1)⟩,⟨(R u32 Z1200 32),(R (R Z4928 u15 15) u107 107),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2176 106),Z5740,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6904,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4218 u107 107),Z7694,(R u65 Z427 65)⟩,⟨Z1481,(R Z5062 u86 86),Z1481,Z1481⟩,⟨(R u112 Z2486 112),Z5966,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3291,(R Z7076 u74 74),Z3291,Z3291⟩⟩,⟨⟨Z739,Z4503,Z7834,Z739⟩,⟨(R u106 Z1743 106),(R Z5226 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2684,Z6342,Z2684,Z2684⟩,⟨Z3563,Z7224,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R Z7440 u110 110),(R u65 Z33 65)⟩,⟨Z1044,Z4688,Z1044,Z1044⟩,⟨Z1984,Z5578,Z1984,Z1984⟩,⟨(R Z2884 u64 64),(R Z6792 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z251,(R Z4112 u15 15),(R Z7617 u64 64),Z251⟩,⟨(R u121 Z1280 121),(R Z4977 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z5802 u107 107),Z2242,Z2242⟩,⟨Z3095,(R Z6958 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z555 4),Z4245,Z7721,(R u4 Z555 4)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5112 u86 86),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6100 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,(R (R Z7114 u74 74) u110 110),Z3359,Z3359⟩⟩,⟨⟨Z757,Z4533,Z757,Z757⟩,⟨(R Z1815 u107 107),Z5263,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2718 u120 120),Z6422,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3619,Z7246,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3862,Z7462,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,Z4706,Z1101,Z1101⟩,⟨Z2024,(R (R Z5676 u107 107) u120 120),Z2024,Z2024⟩,⟨(R u121 Z2936 121),Z6829,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z330,(R (R Z4153 u86 86) u107 107),Z7646,Z330⟩,⟨(R u91 Z1375 91),(R Z5010 u15 15),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2316,Z5826,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7005 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4400,(R (R Z7765 u64 64) u110 110),(R (R Z621 u14 14) u15 15)⟩,⟨(R u91 Z1596 91),(R Z5145 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2605,(R Z6162 u74 74),Z2605,Z2605⟩,⟨Z3420,(R Z7139 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u26 Z879 26),(R Z4591 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u68 Z1853 68),(R Z5299 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R Z6492 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3683,Z7280,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3885,(R (R Z7485 u64 64) u110 110),(R u68 Z160 68)⟩,⟨Z1161,Z4732,Z1161,Z1161⟩,⟨(R Z2056 u48 48),(R Z5703 u120 120),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2974 121),(R Z6868 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4178 u86 86),Z7670,(R u68 Z366 68)⟩,⟨(R u26 Z1409 26),(R (R Z5043 u15 15) u120 120),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2413,(R Z5859 u120 120),Z2413,Z2413⟩,⟨(R Z3233 u64 64),Z7034,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4469,(R Z7807 u64 64),(R u78 Z680 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5178 u86 86),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2662,Z6266,Z2662,Z2662⟩,⟨Z3500,Z7173,Z3500,Z3500⟩⟩,⟨⟨(R u91 Z952 91),(R Z4617 u107 107),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1909 117),Z5527,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R Z6565 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3733,(R Z7342 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,Z7425,(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z4673,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,Z5560,Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z6742 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4089 u15 15),Z7543,(R u65 Z206 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z4933 u15 15) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5745,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z3073 u64 64),Z6911,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z436 u74 74),Z4230,Z7698,(R Z436 u74 74)⟩,⟨Z1496,(R Z5068 u86 86),Z1496,Z1496⟩,⟨(R u112 Z2490 112),Z5986,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7080 u74 74),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z744,Z4508,(R (R Z7839 u64 64) u110 110),Z744⟩,⟨(R u106 Z1752 106),(R Z5231 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2694,Z6358,Z2694,Z2694⟩,⟨Z3570,Z7230,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3831,Z7444,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1998,(R Z5582 u120 120),Z1998,Z1998⟩,⟨(R u57 Z2917 57),Z6803,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4116 u15 15),(R Z7627 u110 110),(R u78 Z269 78)⟩,⟨(R u26 Z1302 26),(R Z4996 u15 15),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z5807 u107 107) u120 120),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3099,(R Z6970 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z563 4),Z4250,Z7735,(R u4 Z563 4)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5129 u86 86) u107 107),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6114 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z7119 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4540 u120 120),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u4 Z1822 4),Z5267,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z6442,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3639,Z7252,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3873,Z7468,(R u4 Z145 4)⟩,⟨Z1132,(R Z4716 u120 120),Z1132,Z1132⟩,⟨Z2028,(R Z5683 u120 120),Z2028,Z2028⟩,⟨(R u121 Z2942 121),Z6837,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4158 u86 86),(R Z7651 u64 64),(R u4 Z335 4)⟩,⟨(R u91 Z1384 91),(R (R Z5024 u15 15) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2321,Z5831,Z2321,Z2321⟩,⟨(R Z3180 u64 64),Z7016,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4406 u120 120),(R Z7778 u110 110),(R u78 Z627 78)⟩,⟨(R Z1603 u96 96),(R (R Z5159 u86 86) u107 107),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2610,Z6186,Z2610,Z2610⟩,⟨Z3427,(R Z7150 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4599 u107 107),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1860 68),Z5304,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z6510,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3690,(R (R Z7289 u64 64) u110 110),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3951,Z7502,(R u68 Z164 68)⟩,⟨Z1177,(R (R Z4910 u15 15) u86 86),Z1177,Z1177⟩,⟨(R u112 Z2067 112),Z5707,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6880 u64 64) u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4182 u86 86),Z7675,(R u68 Z373 68)⟩,⟨(R u91 Z1430 91),(R (R Z5047 u15 15) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z5863 u120 120),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3242,(R Z7041 u74 74),Z3242,Z3242⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z4479 u107 107),Z7818,(R u78 (R Z699 u74 74) 78)⟩,⟨(R u1 Z1663 1),(R Z5182 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6298,Z2667,Z2667⟩,⟨Z3506,Z7190,Z3506,Z3506⟩⟩,⟨⟨(R u91 Z961 91),Z4629,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1917 117),Z5531,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z6630,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3739,Z7371,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,Z7399,(R u1 Z6 1)⟩,⟨(R u4 Z978 4),(R Z4635 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,(R Z5538 u120 120),Z1935,Z1935⟩,⟨(R (R Z2805 u86 86) u120 120),Z6661,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4052 u15 15) u86 86),(R Z7511 u64 64),(R u68 Z169 68)⟩,⟨Z1182,(R (R (R Z4917 u15 15) u86 86) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R Z5724 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3010 57),(R Z6891 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z387,Z4199,(R Z7683 u110 110),Z387⟩,⟨Z1470,(R (R Z5052 u15 15) u120 120),Z1470,Z1470⟩,⟨(R u112 Z2436 112),Z5868,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3247,(R Z7056 u74 74),Z3247,Z3247⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4493,Z7824,(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5187 u86 86) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,Z6310,Z2674,Z2674⟩,⟨Z3531,Z7197,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,Z7432,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z4681,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1975 u110 110),Z5565,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2848 117),Z6781,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4099 u15 15),Z7571,(R u65 Z214 65)⟩,⟨Z1235,(R Z4968 u15 15),Z1235,Z1235⟩,⟨Z2196,Z5750,Z2196,Z2196⟩,⟨(R Z3078 u64 64),Z6935,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4238 u120 120),(R Z7704 u64 64),(R u91 Z525 91)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5103 u86 86),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6030 u74 74),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3339,(R Z7095 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z749,(R Z4518 u107 107),(R Z7848 u64 64),Z749⟩,⟨Z1782,(R Z5249 u107 107),Z1782,Z1782⟩,⟨Z2706,Z6378,Z2706,Z2706⟩,⟨Z3595,Z7238,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,(R Z7452 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z4697,Z1088,Z1088⟩,⟨Z2010,(R Z5654 u107 107),Z2010,Z2010⟩,⟨(R u57 Z2927 57),Z6820,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z304,(R Z4122 u86 86),Z7636,Z304⟩,⟨(R u26 Z1313 26),(R Z5001 u15 15),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u106 Z2284 106),(R (R Z5813 u107 107) u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3104,(R Z6981 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u68 Z581 68),Z4380,Z7749,(R u68 Z581 68)⟩,⟨Z1568,(R Z5136 u86 86),Z1568,Z1568⟩,⟨Z2582,(R Z6130 u74 74),Z2582,Z2582⟩,⟨Z3386,(R (R Z7127 u64 64) u74 74),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),Z4546,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R Z5282 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z6469,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3647,Z7263,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3878,(R Z7475 u110 110),(R u4 Z152 4)⟩,⟨Z1150,Z4724,Z1150,Z1150⟩,⟨Z2036,(R Z5694 u120 120),Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z6848,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4169 u86 86),(R Z7659 u64 64),(R u4 Z346 4)⟩,⟨(R u91 Z1390 91),(R Z5030 u15 15),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2346 u110 110),Z5836,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3199,(R Z7021 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z633 78),Z4411,(R (R Z7793 u64 64) u110 110),(R u78 Z633 78)⟩,⟨(R u32 Z1612 32),(R (R Z5164 u86 86) u107 107),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2635,Z6226,Z2635,Z2635⟩,⟨Z3469,(R (R Z7159 u74 74) u110 110),Z3469,Z3469⟩⟩,⟨⟨Z917,(R (R Z4608 u107 107) u120 120),Z917,Z917⟩,⟨(R u53 Z1874 53),Z5310,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z6541,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3719,Z7299,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,Z7409,(R u1 Z11 1)⟩,⟨(R u4 Z986 4),Z4640,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1943,(R Z5551 u107 107),Z1943,Z1943⟩,⟨(R u53 Z2809 53),(R Z6710 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4076 u15 15),(R Z7521 u64 64),(R u68 Z173 68)⟩,⟨(R u32 Z1193 32),(R Z4923 u15 15),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2126 121),Z5730,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3027 121),(R (R Z6900 u64 64) u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4210,(R Z7687 u64 64),(R u1 Z396 1)⟩,⟨Z1474,(R Z5056 u15 15),Z1474,Z1474⟩,⟨Z2447,Z5914,Z2447,Z2447⟩,⟨Z3260,(R Z7071 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z736,(R Z4500 u120 120),Z7830,Z736⟩,⟨Z1735,(R Z5192 u86 86),Z1735,Z1735⟩,⟨Z2679,Z6330,Z2679,Z2679⟩,⟨Z3538,(R Z7211 u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,Z7437,(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z4685,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1979,Z5575,Z1979,Z1979⟩,⟨(R Z2881 u64 64),(R Z6789 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z228,(R (R Z4106 u15 15) u120 120),(R Z7587 u64 64),Z228⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4974 u15 15),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2212,(R (R Z5792 u107 107) u120 120),Z2212,Z2212⟩,⟨Z3091,Z6947,Z3091,Z3091⟩⟩,⟨⟨(R u4 Z548 4),Z4242,Z7715,(R u4 Z548 4)⟩,⟨(R u26 Z1507 26),(R Z5109 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6077,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3353,(R Z7110 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z754,Z4529,(R Z7852 u64 64),Z754⟩,⟨Z1803,Z5257,Z1803,Z1803⟩,⟨(R Z2715 u120 120),Z6402,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3615,Z7243,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3859,Z7459,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z4703,Z1098,Z1098⟩,⟨Z2018,(R Z5672 u107 107),Z2018,Z2018⟩,⟨(R u121 Z2932 121),Z6826,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z327,(R Z4145 u86 86),Z7641,Z327⟩,⟨(R u91 Z1372 91),(R Z5007 u15 15),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2296,Z5823,Z2296,Z2296⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z599,Z4390,(R Z7758 u64 64),Z599⟩,⟨Z1593,(R Z5142 u86 86),Z1593,Z1593⟩,⟨Z2600,(R Z6146 u74 74),Z2600,Z2600⟩,⟨Z3413,(R Z7134 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z859,Z4550,Z859,Z859⟩,⟨(R u4 Z1838 4),(R Z5288 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z6486,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3677,Z7275,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3882,Z7481,(R u4 Z156 4)⟩,⟨Z1157,Z4728,Z1157,Z1157⟩,⟨(R Z2052 u48 48),Z5699,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6861,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4175 u86 86) u120 120),Z7665,(R u4 Z353 4)⟩,⟨Z1394,(R Z5034 u15 15),Z1394,Z1394⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z5855,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3209 u110 110),Z7028,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z639,Z4415,Z7801,Z639⟩,⟨(R u32 Z1620 32),(R Z5169 u86 86),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2659,Z6250,Z2659,Z2659⟩,⟨Z3475,(R Z7165 u74 74),Z3475,Z3475⟩⟩,⟨⟨(R Z942 u27 27),(R Z4613 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1900 117),(R Z5523 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),Z6549,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3727,Z7335,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,Z7421,(R u1 Z15 1)⟩,⟨(R u68 Z999 68),Z4645,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,(R Z5556 u107 107),Z1954,Z1954⟩,⟨(R u53 Z2820 53),(R Z6730 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4086 u15 15) u107 107),Z7533,(R u1 Z182 1)⟩,⟨(R u32 Z1202 32),(R Z4929 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5741,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6905,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4220 u107 107),Z7695,(R u65 Z428 65)⟩,⟨Z1484,(R (R Z5064 u86 86) u107 107),Z1484,Z1484⟩,⟨(R u112 Z2487 112),Z5970,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u112 Z3293 112),(R Z7077 u74 74),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z740,Z4505,(R Z7836 u64 64),Z740⟩,⟨Z1744,Z5227,Z1744,Z1744⟩,⟨Z2689,(R Z6346 u64 64),Z2689,Z2689⟩,⟨Z3564,(R Z7226 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,Z7441,(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z4689,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1986,Z5579,Z1986,Z1986⟩,⟨(R Z2885 u64 64),Z6798,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4113 u15 15),Z7620,(R Z254 u14 14)⟩,⟨(R u26 Z1290 26),(R Z4978 u15 15),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2252,(R (R Z5803 u107 107) u120 120),Z2252,Z2252⟩,⟨Z3096,Z6959,Z3096,Z3096⟩⟩,⟨⟨(R u4 Z557 4),Z4246,(R Z7722 u64 64),(R u4 Z557 4)⟩,⟨(R u32 Z1515 32),(R Z5113 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6102 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,(R Z7115 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z758,Z4534,Z758,Z758⟩,⟨(R Z1816 u107 107),(R Z5264 u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2721 53),Z6425,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R Z7247 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3864,(R Z7464 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,Z4708,Z1102,Z1102⟩,⟨Z2025,(R Z5677 u107 107),Z2025,Z2025⟩,⟨(R u121 Z2937 121),Z6830,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z332,(R (R Z4154 u86 86) u107 107),(R Z7648 u110 110),Z332⟩,⟨(R u91 Z1377 91),(R Z5011 u15 15),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2318,Z5827,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4402,(R Z7767 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R u91 Z1597 91),(R Z5146 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2607,(R (R Z6166 u64 64) u74 74),Z2607,Z2607⟩,⟨Z3422,(R (R Z7141 u74 74) u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u26 Z882 26),(R Z4592 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1854 68),Z5301,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),Z6493,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3684,Z7281,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,(R Z7487 u64 64),(R u68 Z161 68)⟩,⟨Z1163,(R (R Z4904 u15 15) u86 86),Z1163,Z1163⟩,⟨(R u112 Z2058 112),(R Z5704 u120 120),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6872,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4179 u86 86),Z7671,(R u68 Z367 68)⟩,⟨(R u32 Z1412 32),(R Z5044 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2415,Z5860,Z2415,Z2415⟩,⟨(R Z3234 u64 64),(R Z7035 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4470,(R Z7811 u64 64),(R u78 Z681 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5179 u86 86) u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2663,Z6270,Z2663,Z2663⟩,⟨Z3501,Z7176,Z3501,Z3501⟩⟩,⟨⟨(R u91 Z954 91),(R Z4618 u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1911 117),(R Z5528 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),(R Z6568 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3735,Z7344,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z7426,(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z4676,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,Z5561,Z1969,Z1969⟩,⟨(R u117 Z2844 117),(R Z6745 u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4090 u15 15),(R Z7551 u64 64),(R u65 Z207 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z4934 u15 15),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z5746,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R Z3074 u64 64),Z6912,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4233,Z7699,(R (R Z462 u14 14) u42 42)⟩,⟨Z1497,(R (R Z5069 u86 86) u120 120),Z1497,Z1497⟩,⟨(R u112 Z2497 112),Z5989,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3319,(R Z7084 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z745,Z4509,Z7840,Z745⟩,⟨(R u106 Z1755 106),Z5232,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2695,Z6361,Z2695,Z2695⟩,⟨Z3589,Z7231,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3832,Z7445,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4693 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2000,(R Z5583 u120 120),Z2000,Z2000⟩,⟨(R u57 Z2918 57),Z6804,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4117 u15 15),(R Z7632 u64 64),(R Z277 u86 86)⟩,⟨(R u26 Z1305 26),(R Z4997 u15 15),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z5809 u107 107),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3100,Z6971,Z3100,Z3100⟩⟩,⟨⟨(R u4 Z564 4),Z4252,Z7738,(R u4 Z564 4)⟩,⟨Z1553,(R Z5130 u86 86),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6118 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3380,(R Z7120 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4541,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u4 Z1825 4),(R Z5277 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6450,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3641,Z7254,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3874,Z7469,(R u4 Z146 4)⟩,⟨Z1135,(R Z4718 u120 120),Z1135,Z1135⟩,⟨Z2029,Z5684,Z2029,Z2029⟩,⟨(R u121 Z2943 121),(R Z6838 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4160 u86 86),Z7654,(R u4 Z339 4)⟩,⟨(R u91 Z1386 91),(R (R (R Z5025 u15 15) u107 107) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2334,(R Z5832 u120 120),Z2334,Z2334⟩,⟨(R Z3181 u64 64),Z7017,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4407 u120 120),Z7779,(R u78 Z628 78)⟩,⟨(R u32 Z1607 32),(R (R Z5160 u86 86) u107 107),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2611,Z6193,Z2611,Z2611⟩,⟨Z3441,(R (R Z7151 u64 64) u74 74),Z3441,Z3441⟩⟩,⟨⟨(R Z913 u86 86),(R Z4600 u107 107),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1862 68),Z5305,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z6526,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3691,Z7290,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3954,Z7503,(R u68 Z165 68)⟩,⟨Z1178,(R (R (R Z4912 u15 15) u86 86) u107 107),Z1178,Z1178⟩,⟨(R u112 Z2071 112),(R Z5719 u107 107),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R Z6882 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z377 68),(R Z4184 u86 86),Z7676,(R u68 Z377 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5048 u15 15),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u112 Z2429 112),(R Z5864 u120 120),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3243,(R Z7042 u74 74),Z3243,Z3243⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4480 u107 107),(R Z7819 u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5183 u86 86) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6301,Z2668,Z2668⟩,⟨Z3522,Z7191,Z3522,Z3522⟩⟩,⟨⟨Z966,Z4630,Z966,Z966⟩,⟨Z1919,(R Z5533 u107 107),Z1919,Z1919⟩,⟨(R u53 Z2763 53),Z6642,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3741,Z7375,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,Z7400,(R u1 Z7 1)⟩,⟨(R u4 Z980 4),(R Z4636 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,Z5539,Z1937,Z1937⟩,⟨Z2806,Z6662,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z170 68),(R Z4055 u15 15),Z7516,(R u68 Z170 68)⟩,⟨(R u32 Z1184 32),(R (R Z4918 u15 15) u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5727,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3011 57),(R Z6895 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4200,(R (R Z7684 u64 64) u110 110),(R u1 Z389 1)⟩,⟨Z1471,(R (R Z5053 u15 15) u120 120),Z1471,Z1471⟩,⟨(R u112 Z2437 112),(R Z5869 u120 120),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3254,(R Z7062 u74 74),Z3254,Z3254⟩⟩,⟨⟨Z732,Z4494,(R Z7826 u64 64),Z732⟩,⟨Z1706,(R (R Z5188 u86 86) u120 120),Z1706,Z1706⟩,⟨Z2675,Z6314,Z2675,Z2675⟩,⟨Z3533,Z7200,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7433 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4682,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1976 u110 110),Z5572,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2875,Z6782,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z218 65),(R Z4100 u15 15),Z7576,(R u65 Z218 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z4970 u15 15) u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2198,Z5751,Z2198,Z2198⟩,⟨Z3085,Z6938,Z3085,Z3085⟩⟩,⟨⟨(R u91 Z531 91),(R Z4239 u120 120),Z7706,(R u91 Z531 91)⟩,⟨(R u32 Z1502 32),(R Z5104 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6034,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3341,(R Z7107 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z750,(R Z4520 u107 107),(R Z7849 u110 110),Z750⟩,⟨Z1787,(R Z5254 u120 120),Z1787,Z1787⟩,⟨Z2707,(R Z6386 u110 110),Z2707,Z2707⟩,⟨Z3596,Z7240,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3841,Z7455,Z88⟩,⟨Z1090,Z4700,Z1090,Z1090⟩,⟨Z2012,(R Z5659 u120 120),Z2012,Z2012⟩,⟨(R u57 Z2928 57),Z6821,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z315,(R Z4124 u86 86),Z7637,Z315⟩,⟨(R u26 Z1314 26),(R (R Z5003 u15 15) u107 107),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u112 Z2285 112),(R Z5814 u107 107),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6983,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4386 u107 107),Z7751,(R u68 Z589 68)⟩,⟨(R u91 Z1590 91),(R Z5137 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2583,(R Z6134 u74 74),Z2583,Z2583⟩,⟨Z3388,(R Z7129 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),Z4547,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R Z5283 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2734 53),Z6470,(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3651,(R Z7271 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3879,Z7476,(R u4 Z153 4)⟩,⟨Z1151,Z4725,Z1151,Z1151⟩,⟨Z2040,Z5695,Z2040,Z2040⟩,⟨(R u57 Z2948 57),Z6850,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4172 u86 86),Z7661,(R u4 Z347 4)⟩,⟨(R u91 Z1391 91),(R Z5031 u15 15),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2347,Z5837,Z2347,Z2347⟩,⟨(R Z3205 u110 110),(R Z7023 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z634 78),Z4412,(R Z7795 u64 64),(R u78 Z634 78)⟩,⟨(R u32 Z1614 32),(R Z5166 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2639,Z6234,Z2639,Z2639⟩,⟨Z3470,(R Z7160 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R Z938 u27 27),(R Z4609 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1879 53),Z5311,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z6542,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3721,Z7301,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z7410 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),Z4641,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1945,(R Z5553 u107 107),Z1945,Z1945⟩,⟨(R u53 Z2810 53),Z6716,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4078 u15 15),Z7525,(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),(R Z4925 u15 15),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2128 121),Z5731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6902,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4211,Z7688,(R u1 Z398 1)⟩,⟨Z1476,(R Z5059 u86 86),Z1476,Z1476⟩,⟨(R Z2453 u107 107),(R Z5958 u74 74),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3261,(R Z7072 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z737,Z4501,(R Z7831 u64 64),Z737⟩,⟨(R Z1736 u42 42),Z5223,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2680,(R Z6334 u110 110),Z2680,Z2680⟩,⟨Z3540,Z7213,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7438,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z4686,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1981,Z5576,Z1981,Z1981⟩,⟨Z2882,Z6790,Z2882,Z2882⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4108 u15 15) u120 120),(R Z7596 u64 64),(R Z249 u14 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4975 u15 15) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2214,(R Z5793 u107 107),Z2214,Z2214⟩,⟨Z3093,Z6953,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z551 4),Z4243,(R Z7719 u110 110),(R u4 Z551 4)⟩,⟨Z1509,(R Z5110 u86 86),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6078,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R Z7111 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z755,Z4530,Z755,Z755⟩,⟨(R Z1813 u107 107),(R Z5259 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2716,Z6406,Z2716,Z2716⟩,⟨Z3616,(R Z7244 u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3860,(R Z7460 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,Z4704,Z1099,Z1099⟩,⟨Z2021,(R Z5674 u107 107),Z2021,Z2021⟩,⟨(R u121 Z2933 121),Z6827,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z328,(R Z4146 u86 86),(R Z7642 u64 64),Z328⟩,⟨(R u91 Z1373 91),(R (R Z5008 u15 15) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2297,(R Z5824 u120 120),Z2297,Z2297⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6995,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z618,Z4392,Z7760,Z618⟩,⟨Z1594,(R Z5143 u86 86),Z1594,Z1594⟩,⟨Z2601,(R (R Z6154 u74 74) u110 110),Z2601,Z2601⟩,⟨Z3415,(R Z7135 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z864,Z4552,Z864,Z864⟩,⟨(R u68 Z1848 68),Z5289,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R Z6489 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3680,(R Z7277 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3883,(R Z7483 u110 110),(R u4 Z157 4)⟩,⟨Z1158,Z4729,Z1158,Z1158⟩,⟨Z2053,Z5701,Z2053,Z2053⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z6862 u64 64),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4176 u86 86) u120 120),(R Z7666 u64 64),(R u68 Z361 68)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5035 u15 15),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2401,Z5856,Z2401,Z2401⟩,⟨Z3211,(R Z7030 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z641,Z4416,(R Z7802 u64 64),Z641⟩,⟨(R u32 Z1623 32),(R Z5170 u86 86),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2660,Z6253,Z2660,Z2660⟩,⟨Z3489,(R (R Z7171 u64 64) u74 74),Z3489,Z3489⟩⟩,⟨⟨(R Z943 u27 27),(R Z4614 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1905 117),Z5524,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),(R Z6554 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3729,Z7337,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7423,(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z4646,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1957,(R Z5557 u107 107),Z1957,Z1957⟩,⟨(R u53 Z2821 53),(R Z6734 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4087 u15 15) u107 107),Z7540,(R u1 Z186 1)⟩,⟨Z1205,(R Z4931 u15 15),Z1205,Z1205⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z5742,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z3052,Z6906,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z430 65),Z4222,(R Z7696 u64 64),(R u65 Z430 65)⟩,⟨Z1485,(R Z5065 u86 86),Z1485,Z1485⟩,⟨(R u112 Z2488 112),Z5978,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R u112 Z3296 112),(R (R Z7078 u74 74) u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z742,Z4506,(R Z7837 u110 110),Z742⟩,⟨(R u106 Z1746 106),Z5229,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2690,Z6350,Z2690,Z2690⟩,⟨Z3566,Z7227,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z7442,Z35⟩,⟨(R u117 Z1064 117),Z4690,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1992,Z5580,Z1992,Z1992⟩,⟨(R u57 Z2914 57),Z6800,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4114 u15 15),(R Z7622 u64 64),(R u78 Z256 78)⟩,⟨(R u26 Z1299 26),(R Z4991 u15 15),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5805 u107 107),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3097,Z6965,Z3097,Z3097⟩⟩,⟨⟨(R u4 Z560 4),Z4247,Z7724,(R u4 Z560 4)⟩,⟨(R u26 Z1518 26),(R Z5114 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6106 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R Z7116 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4536,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1817 u107 107),Z5265,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2722 53),Z6426,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3633,Z7250,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,Z7465,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R Z4713 u120 120),Z1129,Z1129⟩,⟨Z2026,(R Z5678 u107 107),Z2026,Z2026⟩,⟨(R u121 Z2938 121),Z6831,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z333,(R (R Z4156 u86 86) u107 107),Z7649,Z333⟩,⟨(R u91 Z1379 91),(R (R Z5021 u15 15) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2319,(R Z5828 u120 120),Z2319,Z2319⟩,⟨Z3158,Z7010,Z3158,Z3158⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4404,(R Z7768 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u91 Z1598 91),(R Z5147 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2608,Z6174,Z2608,Z2608⟩,⟨Z3424,(R Z7143 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z887,(R Z4597 u107 107),Z887,Z887⟩,⟨(R u68 Z1857 68),Z5302,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),Z6494,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3686,(R Z7282 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3930,(R Z7488 u64 64),(R u68 Z162 68)⟩,⟨Z1165,(R (R Z4907 u15 15) u86 86),Z1165,Z1165⟩,⟨(R u112 Z2061 112),Z5705,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2977 121),(R Z6873 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4180 u86 86),(R Z7672 u64 64),(R u68 Z371 68)⟩,⟨(R u32 Z1413 32),(R Z5045 u15 15),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2418,Z5861,Z2418,Z2418⟩,⟨(R Z3235 u64 64),(R Z7036 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4477 u107 107),(R (R Z7814 u64 64) u110 110),(R u78 Z686 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5180 u86 86),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2665,Z6286,Z2665,Z2665⟩,⟨Z3503,Z7182,Z3503,Z3503⟩⟩,⟨⟨Z956,(R Z4620 u107 107),Z956,Z956⟩,⟨(R u117 Z1913 117),Z5529,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z6577,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3737,(R Z7352 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7428,(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z4677 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1971 u110 110),(R Z5562 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2845 117),Z6750,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4091 u15 15),(R Z7556 u64 64),(R u65 Z208 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z4935 u15 15),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z5747 u120 120),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R Z3075 u64 64),Z6914,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z493,Z4234,Z7700,Z493⟩,⟨Z1498,(R Z5070 u86 86),Z1498,Z1498⟩,⟨(R u112 Z2498 112),Z5994,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3331,(R Z7087 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z746,Z4510,(R Z7841 u64 64),Z746⟩,⟨Z1761,Z5233,Z1761,Z1761⟩,⟨Z2696,Z6362,Z2696,Z2696⟩,⟨Z3591,Z7232,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,Z7447,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4694 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2001,Z5584,Z2001,Z2001⟩,⟨(R u57 Z2920 57),(R Z6805 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,(R Z4118 u15 15),Z7633,Z281⟩,⟨(R u26 Z1308 26),(R (R Z4998 u15 15) u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z5810 u107 107),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3101,Z6974,Z3101,Z3101⟩⟩,⟨⟨(R u4 Z566 4),Z4376,(R Z7740 u64 64),(R u4 Z566 4)⟩,⟨(R u32 Z1555 32),(R Z5132 u86 86),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2560,(R Z6122 u74 74),Z2560,Z2560⟩,⟨Z3382,(R Z7122 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),Z4542,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),(R Z5279 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z6453,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3642,(R Z7256 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3875,Z7471,(R u4 Z149 4)⟩,⟨Z1137,(R Z4720 u120 120),Z1137,Z1137⟩,⟨Z2030,Z5685,Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z6839,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4165 u86 86),(R Z7656 u110 110),(R u4 Z340 4)⟩,⟨(R u91 Z1387 91),(R (R Z5026 u15 15) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2342 u110 110),(R Z5833 u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3182 u64 64),(R Z7018 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4408 u120 120),Z7780,(R u78 Z629 78)⟩,⟨(R u32 Z1608 32),(R (R (R Z5161 u86 86) u107 107) u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2613,Z6194,Z2613,Z2613⟩,⟨Z3443,(R Z7152 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R Z914 u90 90),(R Z4602 u107 107),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1863 68),(R Z5307 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z6530 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3692,(R Z7292 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3958 u120 120),Z7506,(R u68 Z166 68)⟩,⟨Z1179,(R (R Z4913 u15 15) u86 86),Z1179,Z1179⟩,⟨(R Z2079 u120 120),(R (R Z5721 u107 107) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3000 57),(R Z6883 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4185 u86 86),(R Z7677 u64 64),(R u68 Z378 68)⟩,⟨Z1447,(R Z5049 u15 15),Z1447,Z1447⟩,⟨(R u112 Z2430 112),(R Z5865 u120 120),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3244,(R Z7043 u74 74),Z3244,Z3244⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4482,Z7820,(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5184 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6302,Z2671,Z2671⟩,⟨Z3524,Z7192,Z3524,Z3524⟩⟩,⟨⟨Z970,Z4632,Z970,Z970⟩,⟨Z1924,Z5534,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6646,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3742,(R Z7376 u64 64),Z3742,Z3742⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31856 ok31856)
