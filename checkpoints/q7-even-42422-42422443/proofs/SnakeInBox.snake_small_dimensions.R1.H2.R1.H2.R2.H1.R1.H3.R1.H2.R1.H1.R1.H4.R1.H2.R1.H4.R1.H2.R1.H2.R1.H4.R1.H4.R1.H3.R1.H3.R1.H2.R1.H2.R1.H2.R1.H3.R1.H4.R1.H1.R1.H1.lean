import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s35550 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 16107233392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044470) (lf 1022407284896333838) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644037) (lf 7231862348601457147924) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1646745) (lf 3211609) (lf 1646745) (lf 1646745)) (node (lf 59926403915789) (lf 113261375242286) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 1022421579755667488) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 6493992588950267789338) (lf 1958059) (lf 1958059))) (node (node (lf 5570256915) (lf 100064484048940) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 1144014369366638646) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967751) (lf 124808529936464) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 8117360117232259432486) (lf 974931) (lf 974931))) (node (node (lf 10805797005) (lf 963872583764852794) (lf 10805797005) (lf 10805797005)) (node (lf 9076653868811560468630) (lf 1026940568519524436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 972895731106496662) (lf 5534689832924518449166) (lf 972895731106496662) (lf 972895731106496662)) (lf 1108019664322756792))) (node (node (node (lf 1138823) (lf 3375413) (lf 1138823) (lf 1138823)) (node (lf 96218610196643) (lf 1135033558861054054) (lf 96218610196643) (lf 96218610196643)) (node (lf 13624729795) (lf 1022405086275698708) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 8117423157731438084116) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13624369291) (lf 3506533) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 8486529190285791756334) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980291) (lf 1022431475628900388) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 8117306070738196004896) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645284720644) (lf 139646903238700) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103915996995749) (lf 8412643141396086767674) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396716465226540187664) (lf 1022438074846249028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1728691) (lf 990895283926433840) (lf 1728691) (lf 1728691))) (node (node (lf 14832279693) (lf 1135019265209892940) (lf 14832279693) (lf 14832279693)) (node (lf 32439015923739) (lf 139652339056726) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 6493947546356924235790) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 16980353213))) (node (node (node (lf 1351813) (lf 3506491) (lf 1351813) (lf 1351813)) (node (lf 7046766631) (lf 1144013269854748716) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 1022405086409916438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 7010483406417541988374) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113811198697611) (lf 3408241) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 8043699249423435006004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 1022418282294476848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 7674674284960909033504) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 1144009971924451374) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 1080976068271833164) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 846758103201513484) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 8117504242315940200504) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128783) (lf 1089620) (lf 4228128783) (lf 4228128783)) (node (lf 9224227823600260169882) (lf 139653412798566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846287716428) (lf 8117306060842591354894) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3416479))) (node (node (node (lf 598041) (lf 3260743) (lf 598041) (lf 598041)) (node (lf 15637881001) (lf 15435874348) (lf 15637881001) (lf 15637881001)) (node (lf 127008023109831) (lf 1022418280818081818) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007725) (lf 8560117995003019984918) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (node (lf 97318457376912) (lf 9371972909123995729972) (lf 97318457376912) (lf 97318457376912)) (node (lf 130306960629901) (lf 1022421581366280248) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488242360368) (lf 8560226086891635212320) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877013) (lf 837769595174993974) (lf 14563877013) (lf 14563877013)) (node (lf 135802505339063) (lf 9372081008709192351820) (lf 135802505339063) (lf 135802505339063)) (node (lf 51132995510293) (lf 846766899294666764) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023657) (lf 7674737355146901635140) (lf 2023657) (lf 2023657))) (node (node (lf 10805772432) (lf 14630821978) (lf 10805772432) (lf 10805772432)) (node (lf 1040447) (lf 1022408384273760268) (lf 1040447) (lf 1040447)) (node (lf 1576329144852725838) (lf 5682272796012252938260) (lf 1576329144852725838) (lf 1576329144852725838)) (lf 3178773)))) (node (node (node (node (lf 548871) (lf 3309863) (lf 548871) (lf 548871)) (node (lf 810740302977712260) (lf 17046683653) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4228325409) (lf 103363623280654) (lf 4228325409) (lf 4228325409)) (node (lf 134705543946405) (lf 7674638249566820237332) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1006739467) (lf 3342681) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 11677630510) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027399365) (lf 1022435873407041568) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 7010555466210603302938) (lf 2056363) (lf 2056363))) (node (node (lf 14161191059) (lf 119855693643820) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 125356540198966) (lf 12550824083) (lf 12550824083)) (node (lf 131405532684431) (lf 124809335242844) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395718072385586) (lf 972880884745830438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684845205) (lf 1026922978548154426) (lf 12684845205) (lf 12684845205)) (node (lf 3825655833) (lf 16912449620) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 5682272792713718054926) (lf 1777753) (lf 1777753)) (lf 1007675))) (node (node (node (lf 1597579) (lf 3522869) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 1144046255673950320) (lf 127005338427555) (lf 127005338427555)) (node (lf 1613893) (lf 1022418280415428628) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 6493947550754970746902) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 6863008549512073887796) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698537163) (lf 1022413883576811558) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 7674593220167616217120) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 837765197128482862) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 119859250413626) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178595529) (lf 1022438074980466758) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566549) (lf 8117423173124600873008) (lf 8389566549) (lf 8389566549))) (node (node (lf 990879889287708812) (lf 963883579015348302) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11585104749883086422042) (lf 125358956118106) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 120410684874907) (lf 8559982882616152113166) (lf 120410684874907) (lf 120410684874907)) (lf 17114783935))) (node (node (node (lf 319495) (lf 3408193) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 13690830892) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 1022418280549646358) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 8560009908611962896406) (lf 15638257893) (lf 15638257893))) (node (node (lf 927837190414786694) (lf 3539313) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450033) (lf 8486430114392524308532) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 138001327194160) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 855787294031331360) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 927840488345157684) (lf 2214797333) (lf 2214797333)) (node (lf 31339772698647) (lf 8412697194487219961932) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 5903633720499123699724) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 936853188714823742) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228079639) (lf 126452763508820) (lf 4228079639) (lf 4228079639)) (node (lf 16980091061) (lf 9371981942711529554020) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 8117315068041846112270) (lf 16980353229) (lf 16980353229)) (lf 3178761))) (node (node (node (lf 1187975) (lf 3457357) (lf 1187975) (lf 1187975)) (node (lf 3020251171) (lf 1144039658134208556) (lf 3020251171) (lf 3020251171)) (node (lf 8486466157489704943750) (lf 1022424877887946778) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 972880883672088598) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3506557) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026295952) (lf 7527109351664846848054) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8707854109071898132620) (lf 1022431476971077688) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177937) (lf 7231916400593078714404) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269787) (lf 963870384741597238) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 8855401038958056620110) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401671) (lf 7231916387398939181068) (lf 5973401671) (lf 5973401671)) (node (lf 16577798329) (lf 7969930297422576746566) (lf 16577798329) (lf 16577798329))) (node (node (lf 11476967587) (lf 1080983766262743130) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 124807187365900) (lf 4228341807) (lf 4228341807)) (node (lf 811043) (lf 7010438369321756573716) (lf 811043) (lf 811043)) (lf 3293461)))) (node (node (node (node (lf 286739) (lf 3440941) (lf 286739) (lf 286739)) (node (lf 1026919682362613892) (lf 1035953267681312868) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 175926021652512) (lf 1022425976594284558) (lf 175926021652512) (lf 175926021652512)) (node (lf 9003056068993060733092) (lf 855787293226024980) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9597722763) (lf 3244381) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 117659421818926) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638077641) (lf 1022413883442593828) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 8117360110635189665818) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 1105964) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 139650191573046) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074416656526) (lf 936853182742134846) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007219) (lf 7010591507102250238000) (lf 2007219) (lf 2007219))) (node (node (lf 14832607387) (lf 1144016568994218042) (lf 14832607387) (lf 14832607387)) (node (lf 101717107974297) (lf 1144040757645852756) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549287205854838808) (lf 6789077437138304417806) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2056379))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 810743593928343596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 1022424877485293588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 7231817313704694988822) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758472331) (lf 3309929) (lf 13758472331) (lf 13758472331)) (node (lf 131403519221903) (lf 8043600170231632674868) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 1022421580158320678) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 7010555469509138186272) (lf 7584211047) (lf 7584211047))) (node (node (lf 118209782161559) (lf 963865986695086126) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 138550948364346) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080978823360118984) (lf 1044959922079203408) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852433461) (lf 7674737344151785357360) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282853150860) (lf 13825531982) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 103916399648923) (lf 139652607492186) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224362949183415074970) (lf 7010483402019495477262) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089201))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 688172) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 1022425977131155478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 6789194535126662774806) (lf 16175145189) (lf 16175145189))) (node (node (lf 2214731791) (lf 3473779) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672361) (lf 117659824472116) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306155323589) (lf 936845486160740400) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 8117423164328507850784) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 12080685108) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 125358016593996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369429) (lf 6125039685380314759180) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023639) (lf 972885284268736580) (lf 2023639) (lf 2023639))) (node (node (lf 516123) (lf 139647037456468) (lf 516123) (lf 516123)) (node (lf 4228341807) (lf 16845865059) (lf 4228341807) (lf 4228341807)) (node (lf 745559) (lf 7674638246268285353998) (lf 745559) (lf 745559)) (lf 3293449))) (node (node (node (lf 1187973) (lf 3244369) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 98967723868206) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 1022438072027676698) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 8117504223624242528278) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 9297996782744185028662) (lf 3959857203) (lf 3959857203)) (node (lf 5436465227) (lf 104466221916222) (lf 5436465227) (lf 5436465227)) (node (lf 132506789224625) (lf 8117396144929766834212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111123) (lf 1026920779524898870) (lf 14698111123) (lf 14698111123)) (node (lf 135802505322663) (lf 125358150811726) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 7674674273965792755724) (lf 119311441748167) (lf 119311441748167)) (lf 2007225)) (node (node (lf 12013887651) (lf 15301640199) (lf 12013887651) (lf 12013887651)) (node (lf 69823216672815) (lf 1022431474018287628) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 6493974571253223391252) (lf 1859747) (lf 1859747)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1144039658134208519) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4765294659) (lf 1022438071222370318) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 990895282047385620) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 3375461) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 126455514972206) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107537483) (lf 1022421580024102948) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 8560280126788628873242) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801122323) (lf 131950321729580) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363716796102272647188) (lf 9372080996614564446262) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 62127843434573) (lf 1044959920871243838) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056419) (lf 882808892869345328) (lf 2056419) (lf 2056419))) (node (node (lf 12684894349) (lf 13691314252) (lf 12684894349) (lf 12684894349)) (node (lf 12416622761) (lf 9371927891819419615318) (lf 12416622761) (lf 12416622761)) (node (lf 119311374549144) (lf 7969669057857863204878) (lf 119311374549144) (lf 119311374549144)) (lf 1711436586065756252))) (node (node (node (lf 303109) (lf 3359035) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 1080959575597105196) (lf 1384489) (lf 1384489)) (node (lf 97926681115943860034904068) (lf 1022435872601735188) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243913) (lf 6125039690877872898070) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5301739535) (lf 3441003) (lf 5301739535) (lf 5301739535)) (node (lf 105015105872015) (lf 7896044232040197341236) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132727140421) (lf 1022431475763118118) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735143) (lf 7969786161343779700768) (lf 8523735143) (lf 8523735143))) (node (node (lf 7896026202252887867526) (lf 1035923580733145134) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 963882476215369804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080978823360086160) (lf 5903597691702104670220) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16980549861) (lf 936852088934760504) (lf 16980549861) (lf 16980549861))) (node (node (lf 270363) (lf 1144027563976278094) (lf 270363) (lf 270363)) (node (lf 102816351084699) (lf 138553766936676) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 8560009904213916385294) (lf 68725718605909) (lf 68725718605909)) (lf 3195139))) (node (node (node (lf 204817) (lf 3293509) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 1080981565829988396) (lf 12416524453) (lf 12416524453)) (node (lf 118211393167559) (lf 1022405086678351898) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175145129) (lf 7969786155846221561878) (lf 16175145129) (lf 16175145129))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 7583703081) (lf 126455917625396) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323533) (lf 1022438073504071728) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 8117450185926272122912) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393367) (lf 1026919680147488820) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957927) (lf 139651667968076) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076821) (lf 7231844329804901122060) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114783927) (lf 7969876249829001691198) (lf 17114783927) (lf 17114783927))) (node (node (lf 516111) (lf 1035945570965700694) (lf 516111) (lf 516111)) (node (lf 516151) (lf 1022399588180606988) (lf 516151) (lf 516151)) (node (lf 8523538511) (lf 855787292823371790) (lf 8523538511) (lf 8523538511)) (lf 3244301))) (node (node (node (lf 1253521) (lf 3424597) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 102266258800686) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 1022413883174158368) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 7010483408616565243930) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 95666437472263) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 8412634131997808754742) (lf 12282405043) (lf 12282405043)) (node (lf 5302214671) (lf 124807724630084) (lf 5302214671) (lf 5302214671)) (node (lf 958563) (lf 1044938478649671716) (lf 958563) (lf 958563))) (node (node (lf 120409073868947) (lf 1144014369970962486) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925158) (lf 139651802185806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 8117423153333391573004) (lf 135804250415255) (lf 135804250415255)) (lf 1908953)) (node (node (lf 55528894308389) (lf 15435874311) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866543) (lf 1022398488803180558) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 8117288049742616723476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178789))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 88255274414894044227608580) (lf 16912523388) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139650796044462) (lf 1022408384407977998) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644005) (lf 6789194534027151147028) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1646761) (lf 3227993) (lf 1646761) (lf 1646761)) (node (lf 11068262641749675245580) (lf 8412643134799017001006) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027399367) (lf 1022424878290599968) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 6494001596149522546714) (lf 1859787) (lf 1859787))) (node (node (lf 10134659219) (lf 102263507337260) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 117659958689846) (lf 12282388643) (lf 12282388643)) (node (lf 114912858267791) (lf 118759873077336) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 8560081975002093977638) (lf 974899) (lf 974899))) (node (node (lf 12684894363) (lf 981886982274367546) (lf 12684894363) (lf 12684894363)) (node (lf 1515577) (lf 15301640276) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 5682263785514463297550) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1024123))) (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 1144040758115811430) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161600707) (lf 1022407285298987028) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 8117450179329202356244) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7453250302387237781643) (lf 3539301) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 9371972905825460846638) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698520779) (lf 1022435873675477028) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 6494001599448057430048) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147925139) (lf 139647037456428) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 12482936890) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396716465226405969936) (lf 1044959921273897028) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9224480056518695862450) (lf 1044938479454978096) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607381) (lf 1144026464464650316) (lf 14832607381) (lf 14832607381)) (node (lf 11585104751532957909034) (lf 8486529212276024311894) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733439179) (lf 7010456380421731205134) (lf 121510733439179) (lf 121510733439179)) (lf 9335178535360133824700))) (node (node (node (lf 1613957) (lf 3522875) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 12214255660) (lf 3288670245) (lf 3288670245)) (node (lf 1026930679425286276) (lf 1022407285433204758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960348811304) (lf 7674566193072293806102) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 783705509597364358) (lf 3441009) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 112162266251316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939107644646129676) (lf 103365904982064) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194343) (lf 7969822190140798730272) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797335) (lf 819754097288069172) (lf 2214797335) (lf 2214797335)) (node (lf 31339772796951) (lf 1144026463994544204) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698602707) (lf 7231790286609372577804) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 8560280143281303289912) (lf 8523800663) (lf 8523800663))) (node (node (lf 270351) (lf 688135) (lf 270351) (lf 270351)) (node (lf 12685107381) (lf 138554572243056) (lf 12685107381) (lf 12685107381)) (node (lf 139103053766861) (lf 846767998940528654) (lf 139103053766861) (lf 139103053766861)) (lf 3514795))) (node (node (node (lf 598057) (lf 3293511) (lf 598057) (lf 598057)) (node (lf 8560118009301034123428) (lf 16107044908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7896134315035445444742) (lf 103364428587034) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 855787293360242710) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 131953275027624) (lf 9371981916323250487348) (lf 131953275027624) (lf 131953275027624)) (node (lf 8707854109071898132676) (lf 1022424879901212728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312604388730732592) (lf 8560280130087163756576) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416458905) (lf 918834388467810358) (lf 12416458905) (lf 12416458905)) (node (lf 101717107859607) (lf 963883575726997582) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 7674584201973245181964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023641) (lf 7969930296323065118788) (lf 2023641) (lf 2023641))) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (node (lf 34638576148527) (lf 1022413881831981068) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 5903633724897170210836) (lf 827491) (lf 827491)) (lf 3195157)))) (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 1026913085091496068) (lf 17046741118) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4228259873) (lf 124807187382286) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229124) (lf 8117360107336654782484) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812045835) (lf 3359067) (lf 1812045835) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 1026916379263664174) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564270277) (lf 1022438072430329888) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 7231916395095520575514) (lf 1663147) (lf 1663147))) (node (node (lf 10403111059) (lf 360453) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 126456051843126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071971074416656582) (lf 127555966140515) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023669) (lf 1044938478783889446) (lf 2023669) (lf 2023669))) (node (node (lf 14832328853) (lf 1035930177802911802) (lf 14832328853) (lf 14832328853)) (node (lf 3825639465) (lf 17046683732) (lf 3825639465) (lf 3825639465)) (node (lf 12691760790363645214744) (lf 5903633721598635327502) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2072827))) (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1144052852743716988) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042021443) (lf 103364025933844) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 6789095455934860443670) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887797105876965343236) (lf 3178857) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403519221927) (lf 7600878312461798129716) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893197963) (lf 1022418281623388198) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 8560036935707285307424) (lf 15906676941) (lf 15906676941))) (node (node (lf 3691175955) (lf 918829990421299246) (lf 3691175955) (lf 3691175955)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595473) (lf 1044959921408114758) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566517) (lf 7305793455477668479024) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853200020) (lf 981897977390645326) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105016045559987) (lf 126458467762266) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126020867820241098) (lf 6493974567954688507918) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 17114718399))) (node (node (node (lf 581639) (lf 3473729) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 1035940071326973996) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 103364160151574) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145191) (lf 7674584207470803320854) (lf 16175145191) (lf 16175145191))) (node (node (lf 927837190347636870) (lf 3359091) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3288719405) (lf 12080283700) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 1022421580829409328) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 936852087324147744) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 98964972666932) (lf 3825410069) (lf 3825410069)) (node (lf 65424767508503) (lf 8486484170782192386124) (lf 65424767508503) (lf 65424767508503)) (node (lf 14698569875) (lf 6493929530858903093260) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 972881985733853246) (lf 7986667575) (lf 7986667575))) (node (node (lf 221207) (lf 131950321729620) (lf 221207) (lf 221207)) (node (lf 138551150198964) (lf 9372026978707803340900) (lf 138551150198964) (lf 138551150198964)) (node (lf 138553297944780) (lf 846773496498749454) (lf 138553297944780) (lf 138553297944780)) (lf 3211529))) (node (node (node (lf 1253511) (lf 3490125) (lf 1253511) (lf 1253511)) (node (lf 3959791659) (lf 1144040757645852716) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 1022425977399590938) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1044938477710147606) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 131953274978448) (lf 7600896327959819272246) (lf 131953274978448) (lf 131953274978448)) (node (lf 8707854107422429315212) (lf 1022435875017654328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177905) (lf 7674638258362913259556) (lf 16175177905) (lf 16175177905))) (node (node (lf 6107389979) (lf 981884783251111990) (lf 6107389979) (lf 6107389979)) (node (lf 105015642841239) (lf 9371909873022863589454) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401623) (lf 7674638245168773726220) (lf 5973401623) (lf 5973401623)) (node (lf 16577667257) (lf 8560262142076933308496) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013838499) (lf 1135026961791287386) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 1022421578413490188) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 7969669061156398088212) (lf 1876195) (lf 1876195)) (lf 3326229)))) (node (node (node (node (lf 548883) (lf 3457325) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1080989263820882020) (lf 1368103) (lf 1368103)) (node (lf 175926021586976) (lf 936826794463068174) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074083391570215076) (lf 882808890990297108) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403029131) (lf 3244383) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 8855401021365870575662) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638143177) (lf 1022418281489170468) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 855787293628678170) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 125353251864620) (lf 14161240211) (lf 14161240211)) (node (lf 64324987297813) (lf 8486529194683838267446) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071971074416623758) (lf 1022431477373730878) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023651) (lf 8117396151526836600880) (lf 2023651) (lf 2023651))) (node (node (lf 10805747853) (lf 112159112200268) (lf 10805747853) (lf 10805747853)) (node (lf 12416639157) (lf 1144046255204073556) (lf 12416639157) (lf 12416639157)) (node (lf 1549287205720621080) (lf 846759202847375374) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 2072701))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 963865983540641836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 1022425976996937748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 7674539171474529533974) (lf 1908841) (lf 1908841))) (node (node (lf 13758505101) (lf 3342697) (lf 13758505101) (lf 13758505101)) (node (lf 105015105904807) (lf 100067638165556) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535388921869) (lf 1022424878693253158) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 7231916398394055458848) (lf 8523751535) (lf 8523751535))) (node (node (lf 118209782145171) (lf 981880385204600878) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702322458773) (lf 139650460008506) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 1022438076188426328) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2072821) (lf 8560181059691454447664) (lf 2072821) (lf 2072821))) (node (node (lf 2214813719) (lf 1080977169192976462) (lf 2214813719) (lf 2214813719)) (node (lf 105015911276715) (lf 9372026973210245202010) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126020317460381850) (lf 7674566188674247294990) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2072817))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 131948912214060) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821735768226848774) (lf 1022431474689376278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241481) (lf 846773497035620374) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473615) (lf 3506547) (lf 3288473615) (lf 3288473615)) (node (lf 3288702993) (lf 8412679166894570913844) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 1022431476434206768) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040714415) (lf 8560145022098342395936) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 12080021511) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407757334) (lf 126457528238156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995624981) (lf 6493974566855176880140) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023607) (lf 990899682778251332) (lf 2023607) (lf 2023607))) (node (node (lf 4228046863) (lf 981902375437156438) (lf 4228046863) (lf 4228046863)) (node (lf 516155) (lf 15235252347) (lf 516155) (lf 516155)) (node (lf 8523571279) (lf 8117360104038119899150) (lf 8523571279) (lf 8523571279)) (lf 3326217))) (node (node (node (lf 1253509) (lf 3260753) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 9371756733043346669614) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 1044959918455324698) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 6493974574551758274586) (lf 1941731) (lf 1941731))) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 918834385179476022) (lf 3557187603) (lf 3557187603)) (node (lf 5436465223) (lf 124807321976894) (lf 5436465223) (lf 5436465223)) (node (lf 16174948529) (lf 855787294299766820) (lf 16174948529) (lf 16174948529))) (node (node (lf 12550627467) (lf 1035927978779656246) (lf 12550627467) (lf 12550627467)) (node (lf 135802505322647) (lf 126457662455886) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 855787292689154060) (lf 119311441748119) (lf 119311441748119)) (lf 16443580633)) (node (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341879) (lf 1022435872064864268) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 6789122476433113088020) (lf 1876069) (lf 1876069)) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1144039658738401380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 1044959917650018318) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 1044938477575929876) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3391845) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 131953073193006) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107553867) (lf 1022424878559035428) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 6493992592248802672672) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836929063844724740) (lf 131948911886343) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363716797751741415444) (lf 918836584202731578) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 62127843434513) (lf 1022425980218163268) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 891816092124102704) (lf 2056403) (lf 2056403))) (node (node (lf 14832377997) (lf 1026932874152804428) (lf 14832377997) (lf 14832377997)) (node (lf 12416622745) (lf 126458199326806) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 8117243010447808053262) (lf 1794139) (lf 1794139)) (lf 1711436586065690716))) (node (node (node (lf 565253) (lf 3391803) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 1144009971319816236) (lf 2751782949) (lf 2751782949)) (node (lf 125907840311491) (lf 1022438071625023508) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 6493974572352735019030) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5301985295) (lf 3457387) (lf 5301985295) (lf 5301985295)) (node (lf 131404458745999) (lf 102266661453876) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 1022435873809694758) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 8117360113933724549152) (lf 7449927727) (lf 7449927727))) (node (node (lf 963870386017198214) (lf 1080959577006932014) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9002839869819446395028) (lf 13690896460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080978823225868432) (lf 846754804666581004) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16980549813) (lf 1044938479991849016) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214780943) (lf 117656670355540) (lf 2214780943) (lf 2214780943)) (node (lf 9224227824150620029098) (lf 139653278580836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 6493992582353198022670) (lf 68725718605901) (lf 68725718605901)) (lf 3227907))) (node (node (node (lf 335889) (lf 3342661) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 14630469676) (lf 15637749925) (lf 15637749925)) (node (lf 118211393151171) (lf 1022407285701640218) (lf 118211393151171) (lf 118211393151171)) (node (lf 8855486620552901755048) (lf 8117360108436166410262) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 7583703057) (lf 131953475846196) (lf 7583703057) (lf 7583703057)) (node (lf 130306960629957) (lf 1044959919931719728) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577312605488510992464) (lf 8560172043696106668064) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877015) (lf 1080962875541815348) (lf 14563877015) (lf 14563877015)) (node (lf 101717107957911) (lf 9371972922318135263308) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 7674566187574735667212) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 8117450202418946539582) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 1080981567239487574) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 1022401787203895308) (lf 8523341879) (lf 8523341879)) (node (lf 712783) (lf 936852086116188174) (lf 712783) (lf 712783)) (lf 3260685))) (node (node (node (lf 1384593) (lf 3473749) (lf 1384593) (lf 1384593)) (node (lf 837765199679471754) (lf 9371783754641110941742) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973352521) (lf 1022418281220735008) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 7674566195271317061658) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 95666437472300) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 113261912113206) (lf 12550840499) (lf 12550840499)) (node (lf 5302181903) (lf 108864268427334) (lf 5302181903) (lf 5302181903)) (node (lf 958547) (lf 8560280132286187012132) (lf 958547) (lf 958547))) (node (node (lf 120409073868939) (lf 918836587491065914) (lf 120409073868939) (lf 120409073868939)) (node (lf 9076653869361651925142) (lf 14362001492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 7674728317161321299980) (lf 118211661586583) (lf 118211661586583)) (lf 1908921)) (node (node (lf 55528894341157) (lf 16107044869) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551833775) (lf 1022399588314824718) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076771388835266596) (lf 8560009907512451268628) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 16912449543) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796011694) (lf 1022413881966198798) (lf 139650796011694) (lf 139650796011694)) (node (lf 128108474179749) (lf 846773496901402644) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 3277145) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068532859376786292772) (lf 8486430111093989425198) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564270279) (lf 1022425977802244128) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 6789194537325686030362) (lf 1859755) (lf 1859755))) (node (node (lf 10403094675) (lf 112159112134700) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8486466144289054965814) (lf 12282388627) (lf 12282388627)) (node (lf 131405666967695) (lf 124809066807384) (lf 131405666967695) (lf 131405666967695)) (node (lf 811059) (lf 8560118003799113007142) (lf 811059) (lf 811059))) (node (node (lf 14832378011) (lf 12483338298) (lf 14832378011) (lf 14832378011)) (node (lf 3825655861) (lf 15435874388) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270018969750) (lf 5903624714399380570126) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1040507))) (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 1144040758250029158) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161633475) (lf 1022408384810631188) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 5903651740395191353366) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 9372026949020989390894) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 1022438072698765348) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 6789149504627947126816) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147957909) (lf 810743599364210734) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 1144016568389894202) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 1022431477910601798) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007157) (lf 7231979457584931782704) (lf 2007157) (lf 2007157))) (node (node (lf 14832607373) (lf 113258623828046) (lf 14832607373) (lf 14832607373)) (node (lf 11585104751532957909018) (lf 9372026971011221946454) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733439131) (lf 7231817309306648477710) (lf 121510733439131) (lf 121510733439131)) (lf 2089087))) (node (node (node (lf 122887) (lf 3350935) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 12482723884) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878448541828) (lf 1022408384944848918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960214593576) (lf 7969714098252183502870) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 927820697673220230) (lf 3457393) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8781505959783715618958) (lf 9371864822732938641460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 124807187660848) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194319) (lf 8117396142730743578656) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410071) (lf 837768495663366196) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930791) (lf 117661435084876) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 7674512144379207122956) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 882809993186279486) (lf 8523800631) (lf 8523800631))) (node (node (lf 516129) (lf 1106004) (lf 516129) (lf 516129)) (node (lf 139100906021045) (lf 139654083887216) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853197) (lf 7305658328797149446158) (lf 14832853197) (lf 14832853197)) (lf 3547567))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 16912449580) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 124807187480602) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 891816090379272214) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3441021) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026295952) (lf 9372026952319524274228) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8117504253868195217548) (lf 1022425979412856888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194321) (lf 846773497975144484) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563942553) (lf 927841587722567734) (lf 14563942553) (lf 14563942553)) (node (lf 135802102669479) (lf 13825114190) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 7674593209172499939340) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023609) (lf 8560226106682844512324) (lf 2023609) (lf 2023609))) (node (node (lf 2617548835) (lf 1026940570734198874) (lf 2617548835) (lf 2617548835)) (node (lf 4228341815) (lf 1022418279878557708) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 6493929535256949604372) (lf 843875) (lf 843875)) (lf 3227925)))) (node (node (node (node (lf 286731) (lf 3375405) (lf 286731) (lf 286731)) (node (lf 8412526037914533249156) (lf 17046757502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 3825606689) (lf 1022421578547707918) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229092) (lf 7969822183543728963604) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5033271307) (lf 3473755) (lf 5033271307) (lf 5033271307)) (node (lf 11068532859376786243596) (lf 1135002771931168814) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15638012101) (lf 1044959918857977888) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 7674638252865355120666) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013723795) (lf 1089580) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (node (lf 936862535504150670) (lf 127558584074344) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007267) (lf 8117423167627042734118) (lf 2007267) (lf 2007267))) (node (node (lf 12684845197) (lf 1080966174076698682) (lf 12684845197) (lf 12684845197)) (node (lf 3825639449) (lf 1135032458745249876) (lf 3825639449) (lf 3825639449)) (node (lf 1549287205854937112) (lf 6124994650483552600078) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 2089211))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 1144052852273938439) (lf 127005875364007) (lf 127005875364007)) (node (lf 55530505183301) (lf 124807187431444) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 846761402407534614) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 819754093865517108) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698504387) (lf 103365233893414) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 6789194540624220913696) (lf 16980484301) (lf 16980484301))) (node (node (lf 5838921751) (lf 927837189676056622) (lf 5838921751) (lf 5838921751)) (node (lf 134702591025317) (lf 126456320278586) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 1022435876628267088) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852564565) (lf 8117450194722365145136) (lf 7852564565) (lf 7852564565))) (node (node (lf 990895282853200012) (lf 981897977524863054) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105016045559979) (lf 131956025983066) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020867820241050) (lf 6789122473134578204686) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1148555360443678910))) (node (node (node (lf 1171591) (lf 3522881) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 13825065004) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 124807187447830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 6494001593950499291158) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 62125695688749) (lf 1026919677798547508) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793849485) (lf 1022424879364341808) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 1044938478381236256) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 981883683739484212) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 8855419052257054507084) (lf 34638307581975) (lf 34638307581975)) (node (lf 981902380672499858) (lf 5903651734897633214476) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089207) (lf 990896384243367998) (lf 2089207) (lf 2089207))) (node (node (lf 4228079631) (lf 139646903238740) (lf 4228079631) (lf 4228079631)) (node (lf 1564735) (lf 9372081021903331885156) (lf 1564735) (lf 1564735)) (node (lf 6107619407) (lf 7010555459613533536270) (lf 6107619407) (lf 6107619407)) (lf 3227913))) (node (node (node (lf 1384583) (lf 3457359) (lf 1384583) (lf 1384583)) (node (lf 3020251147) (lf 1144046255204073516) (lf 3020251147) (lf 3020251147)) (node (lf 4899528773) (lf 1022431474957811738) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 8560145016600784257046) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 7896044233139708969014) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1022438074040942648) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145169) (lf 8117360116132747804708) (lf 16175145169) (lf 16175145169))) (node (node (lf 10404369013426299748362) (lf 12214902838) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 100617327796375) (lf 119860592590926) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 846777894411108364) (lf 48934106488855) (lf 48934106488855)) (lf 2007273)) (node (node (lf 11476983971) (lf 1144034161046044762) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 1022424876948422668) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 5903651739295679725588) (lf 1892579) (lf 1892579)) (lf 3162391)))) (node (node (node (node (lf 548899) (lf 3522861) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 1135032459349426276) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441185969377509408) (lf 1022431474152505358) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 936852086518841364) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 119858445107246) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 103365099675684) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 936852086921494554) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 126452763508780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530148) (lf 9371972910223507357750) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1071970524325265550) (lf 1022435875420307518) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023635) (lf 8560118009296671146032) (lf 2023635) (lf 2023635))) (node (node (lf 12684894357) (lf 112155823800327) (lf 12684894357) (lf 12684894357)) (node (lf 12416639145) (lf 1144052852273938516) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 7010438366023221690382) (lf 14564384969) (lf 14564384969)) (lf 14020088513050675347548))) (node (node (node (lf 106501) (lf 3309881) (lf 106501) (lf 106501)) (node (lf 8486322024707362447494) (lf 981880382318559276) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 97926681115941660810297348) (lf 936830092997951508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 8117261029244364079126) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918813498284261508) (lf 3359083) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218744414351) (lf 8486322028001467220020) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 1022425978204897318) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 7305703374689027883040) (lf 7584211023) (lf 7584211023))) (node (node (lf 819738705199775878) (lf 11678031918) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 6936804533563976614036) (lf 9372026955618059157562) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855378520966094717072) (lf 1044959922616074328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007269) (lf 8117540266714912718896) (lf 2007269) (lf 2007269))) (node (node (lf 2214813711) (lf 1080977169327194190) (lf 2214813711) (lf 2214813711)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 7969714093854136991758) (lf 1810525) (lf 1810525)) (lf 17047716080))) (node (node (node (lf 204807) (lf 3227973) (lf 204807) (lf 204807)) (node (lf 15637749927) (lf 139646433132588) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768159698950) (lf 1022438071759241238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241449) (lf 7010555464011580047382) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435957263) (lf 3539315) (lf 5435957263) (lf 5435957263)) (node (lf 7583703085) (lf 119858847760436) (lf 7583703085) (lf 7583703085)) (node (lf 130306960662733) (lf 936845487771353136) (lf 130306960662733) (lf 130306960662733)) (node (lf 1974385) (lf 7305793446681575456800) (lf 1974385) (lf 1974385))) (node (node (lf 10268893333) (lf 12080701492) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 131955086458956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 6789122472035066576908) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 972886383780364358) (lf 17114783975) (lf 17114783975))) (node (node (lf 188431) (lf 14362386518) (lf 188431) (lf 188431)) (node (lf 8523341883) (lf 1022395190134030348) (lf 8523341883) (lf 8523341883)) (node (lf 745551) (lf 846777894545326094) (lf 745551) (lf 745551)) (lf 3178765))) (node (node (node (lf 1384581) (lf 3342673) (lf 1384581) (lf 1384581)) (node (lf 11745452171) (lf 6863008546213539004462) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 1022407286104293408) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 6789122479731647971354) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 8043699250522946633782) (lf 3959873587) (lf 3959873587)) (node (lf 44535523106831) (lf 138001461510206) (lf 44535523106831) (lf 44535523106831)) (node (lf 8892402629997261095088) (lf 882808892064038948) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698111115) (lf 1080963975053443126) (lf 14698111115) (lf 14698111115)) (node (lf 135801968320663) (lf 131955220676686) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 7231979437793722482700) (lf 135804250415303) (lf 135804250415303)) (lf 16443580601)) (node (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 1022438071088152588) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 7674566191972782178324) (lf 57731139018789) (lf 57731139018789)) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1080990363332509798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713411) (lf 1022399588717477908) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 7231979442191768993812) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 3424613) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 138550143057966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107521035) (lf 1022425978070679588) (lf 6107521035) (lf 6107521035)) (node (lf 7315693613) (lf 7231862355198526914592) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981044251920580612) (lf 138547391594540) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 112162668904506) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396576851988690042896) (lf 1022431477776384068) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 936852088397889584) (lf 1859795) (lf 1859795))) (node (node (lf 14832607393) (lf 1026932871938015239) (lf 14832607393) (lf 14832607393)) (node (lf 833265998702641304) (lf 131955757547606) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241869899) (lf 8559964868217642598414) (lf 6241869899) (lf 6241869899)) (lf 14020088513050675347548))) (node (node (node (lf 1155205) (lf 3440955) (lf 1155205) (lf 1155205)) (node (lf 3288670247) (lf 918833285130780716) (lf 3288670247) (lf 3288670247)) (node (lf 125907840344261) (lf 1044959918052671508) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227497) (lf 6789122477532624715798) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 9371783757939645825076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132727140365) (lf 1022438072832983078) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 8560081971703559094304) (lf 8523735119) (lf 8523735119))) (node (node (lf 963870385950048390) (lf 1135002772535476270) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857884217955877012) (lf 1026932871938080844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 7674485122781442850828) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 8117423177522647384120) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228128791) (lf 119855693643860) (lf 4228128791) (lf 4228128791)) (node (lf 9224227824150620029082) (lf 131956831289446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556749) (lf 846766899428884494) (lf 68725718556749) (lf 68725718556749)) (lf 3260675))) (node (node (node (lf 598033) (lf 3162439) (lf 598033) (lf 598033)) (node (lf 12416589993) (lf 1080983764853276716) (lf 12416589993) (lf 12416589993)) (node (lf 127007486173379) (lf 1022408385213284378) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 846777895082197014) (lf 909421) (lf 909421))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 138550545711156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121509793800333) (lf 103366441852984) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992432) (lf 8560181050895361425440) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780629) (lf 1135006071070359604) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091751) (lf 9371981929517390020684) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 8117288045344570212364) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 8117504245614475083838) (lf 16577781943) (lf 16577781943))) (node (node (lf 270361) (lf 1135024762768031830) (lf 270361) (lf 270361)) (node (lf 516143) (lf 1022405085738827788) (lf 516143) (lf 516143)) (node (lf 1040471) (lf 8117423154432903200782) (lf 1040471) (lf 1040471)) (lf 3326221))) (node (node (node (lf 1646737) (lf 3490133) (lf 1646737) (lf 1646737)) (node (lf 24741897609229) (lf 918829987132964910) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094345) (lf 103364831240224) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 8117288053041151606810) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 98964972404780) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 8486430115492035936310) (lf 12148170915) (lf 12148170915)) (node (lf 100949364581849158054887438) (lf 124807858847814) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958515) (lf 6789194543922755797030) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 927843786745823290) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076626847213796245654) (lf 1026938369496236116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 8117450174931155845132) (lf 135804116066455) (lf 135804116066455)) (lf 1777849)) (node (node (lf 88253503491431971867082756) (lf 16107217008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015844192430) (lf 1022401787338113038) (lf 105015844192430) (lf 105015844192430)) (node (lf 130307766132933) (lf 6493992585651732906004) (lf 130307766132933) (lf 130307766132933)) (lf 3227941))))) (node (node (node (node (node (lf 286727) (lf 3211559) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 16912539772) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228325425) (lf 1022418280012775438) (lf 4228325425) (lf 4228325425)) (node (lf 130307497435301) (lf 7010555462912068419604) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1138699) (lf 3293529) (lf 1138699) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 8855364992568851546158) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638012103) (lf 1022431475360464928) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 846773497304055834) (lf 2056395) (lf 2056395))) (node (node (lf 12013707411) (lf 8926167084) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 119858981978166) (lf 12550824099) (lf 12550824099)) (node (lf 113813078204559) (lf 120958896332892) (lf 113813078204559) (lf 113813078204559)) (node (lf 679987) (lf 855787294433984550) (lf 679987) (lf 679987))) (node (node (lf 10403094669) (lf 12483354682) (lf 10403094669) (lf 10403094669)) (node (lf 3825655849) (lf 16107044948) (lf 3825655849) (lf 3825655849)) (node (lf 1108003719927611542) (lf 6493920524759159963662) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1007707))) (node (node (node (lf 1335435) (lf 3473717) (lf 1335435) (lf 1335435)) (node (lf 100617059360931) (lf 1135039056419192944) (lf 100617059360931) (lf 100617059360931)) (node (lf 8338874188302428700867) (lf 1022413882368851988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 6125012669280108625942) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217707533) (lf 3424615) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155303) (lf 9372080992216517935150) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893198019) (lf 1044959919126413348) (lf 13893198019) (lf 13893198019)) (node (lf 16175177933) (lf 846768000148488224) (lf 16175177933) (lf 16175177933))) (node (node (lf 810731505810817156) (lf 819750798618968110) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 117660227125306) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912858316945) (lf 1022435875957178438) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 7969849220534656024624) (lf 8389566565) (lf 8389566565))) (node (node (lf 846764701211852940) (lf 963883578881130574) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11585104751532957843482) (lf 9372081014206750490710) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733373595) (lf 8117261024846317568014) (lf 121510733373595) (lf 121510733373595)) (lf 14093884496544902529086))) (node (node (node (lf 188423) (lf 3375425) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 112155823800364) (lf 7046766629) (lf 7046766629)) (node (lf 1026932878649892996) (lf 1022413882503069718) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404901) (lf 8117288050842128351254) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 113261777895476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301387) (lf 103365905178672) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194287) (lf 8560118000500578123808) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893719) (lf 918833288956182580) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930775) (lf 119860458373196) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 5682272791614206427148) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 891817192441036862) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127759) (lf 125353251864660) (lf 1812127759) (lf 1812127759)) (node (lf 16980091067) (lf 139654889193596) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 7674593210272011567118) (lf 16980353243) (lf 16980353243)) (lf 3383707))) (node (node (node (lf 1106053) (lf 3440973) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 17046683692) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 1022421579353014298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 936852086653059094) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3473789) (lf 11879456911) (lf 11879456911)) (node (lf 131953275027600) (lf 9372080995515052818484) (lf 131953275027600) (lf 131953275027600)) (node (lf 8707800064226900869260) (lf 936849884207251512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194289) (lf 7010555471708161441828) (lf 16175194289) (lf 16175194289))) (node (node (lf 14564139161) (lf 100064484294710) (lf 14564139161) (lf 14564139161)) (node (lf 135802102669463) (lf 117661569302606) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 846773496364531724) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 8560262135479863541828) (lf 16577798361) (lf 16577798361))) (node (node (lf 11208532131) (lf 1035947769988956250) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 103363489062924) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 6789077440436839301140) (lf 811075) (lf 811075)) (lf 3277077)))) (node (node (node (node (lf 548875) (lf 3391789) (lf 548875) (lf 548875)) (node (lf 1026919682161262724) (lf 1035953267547095140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 175926021652528) (lf 1022424877082640398) (lf 175926021652528) (lf 175926021652528)) (node (lf 8707908163813707907236) (lf 8117396136133673811988) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1812062219) (lf 3490139) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 1144009971320127534) (lf 1433647) (lf 1433647)) (node (lf 14564335817) (lf 1022408385884373028) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 7969786158045244817434) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 360455) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781587041621250719886) (lf 1022424880303865918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 846777896827027504) (lf 2007251) (lf 2007251))) (node (node (lf 14832328845) (lf 1135009369605242938) (lf 14832328845) (lf 14832328845)) (node (lf 11511025036863824265240) (lf 1144039658134208596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691760790363645214744) (lf 6493929531958414721038) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2056411))) (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 1144052852877934716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 55531042086981) (lf 1022421578950361108) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 7010456384819777716246) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887797121270329483268) (lf 3260777) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458762415) (lf 7896026217641687826484) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698504331) (lf 124807187578918) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399366860) (lf 846773497706709024) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 84023517546404981246148614) (lf 95666437783598) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 131953878499386) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579089) (lf 1022438075651555408) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852564533) (lf 8560172052492199690288) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282450497676) (lf 13825515598) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105016045559963) (lf 138553095848026) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020867820175514) (lf 846764700405596174) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2089213))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 117653516222508) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 1022424877619511318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 7305658333195195957270) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973581) (lf 3424627) (lf 1140973581) (lf 1140973581)) (node (lf 7583703087) (lf 1144013269855010868) (lf 7583703087) (lf 7583703087)) (node (lf 121510062301381) (lf 1022425978875985968) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 7674701306558673305632) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825475609) (lf 12080021509) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 9371927886321861476428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 6051252709085342334988) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023655) (lf 1044939579771912254) (lf 2023655) (lf 2023655))) (node (node (lf 221199) (lf 139646433132551) (lf 221199) (lf 221199)) (node (lf 4228341815) (lf 9372081023002843512934) (lf 4228341815) (lf 4228341815)) (node (lf 8523571287) (lf 7305703364793423233038) (lf 8523571287) (lf 8523571287)) (lf 3260681))) (node (node (node (lf 1646727) (lf 3211601) (lf 1646727) (lf 1646727)) (node (lf 3959808043) (lf 1144052852273938476) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 1022435873004388378) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 7674728322658879438870) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 1044959920468590648) (lf 1695823) (lf 1695823)) (node (lf 16175145137) (lf 7231952429390097743908) (lf 16175145137) (lf 16175145137))) (node (node (lf 12550627475) (lf 12214919222) (lf 12550627475) (lf 12550627475)) (node (lf 105015642742935) (lf 9371927887421373104206) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839052823) (lf 7231952416195958210572) (lf 5839052823) (lf 5839052823)) (lf 2007257)) (node (node (lf 12013854883) (lf 15301910628) (lf 12013854883) (lf 12013854883)) (node (lf 4228309039) (lf 1022425976460066828) (lf 4228309039) (lf 4228309039)) (node (lf 1859779) (lf 6493947549655459119124) (lf 1859779) (lf 1859779)) (lf 3211543)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1144039658604183652) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 1022435872199081998) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 972880883537870868) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 8855419035764380090414) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 124807187562532) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 8117504225823265783834) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 126452897726508) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 9371981917422762115126) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1712209) (lf 1022438074443595838) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 855787295105073200) (lf 2023603) (lf 2023603))) (node (node (lf 14832378005) (lf 13691297868) (lf 14832378005) (lf 14832378005)) (node (lf 12416639129) (lf 119861129461846) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 7674521152677973508110) (lf 14564384921) (lf 14564384921)) (lf 1711436586065756268))) (node (node (node (lf 172037) (lf 3326265) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 11677319212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 1022431474555158548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273498665) (lf 8559982887014198624278) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3391851) (lf 1171471) (lf 1171471)) (node (lf 105015105904783) (lf 7600896326860307644468) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132458688525) (lf 936839988602601510) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 7674638256163890004000) (lf 7584210991) (lf 7584210991))) (node (node (lf 963853893275631750) (lf 1026916381478387758) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 113263388508236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080978823360118928) (lf 1044959922884509788) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007221) (lf 855787295641944120) (lf 2007221) (lf 2007221))) (node (node (lf 4228128795) (lf 1135020364721520718) (lf 4228128795) (lf 4228128795)) (node (lf 105015911211163) (lf 131956697071716) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398294605) (lf 8117288046444081840142) (lf 51133398294605) (lf 51133398294605)) (lf 3162371))) (node (node (node (lf 204805) (lf 3260741) (lf 204805) (lf 204805)) (node (lf 11879653541) (lf 14362001452) (lf 11879653541) (lf 11879653541)) (node (lf 113812943986883) (lf 1044959918186889238) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175145161) (lf 7674638250666331865110) (lf 16175145161) (lf 16175145161))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 125356405981236) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510062301325) (lf 1022435874480783408) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913489) (lf 7674728328156437577760) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805780631) (lf 1026919680013271092) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091763) (lf 138552156323916) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133264076869) (lf 846764700271378444) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114783959) (lf 990910677894529112) (lf 17114783959) (lf 17114783959))) (node (node (lf 516119) (lf 14362402902) (lf 516119) (lf 516119)) (node (lf 4228309039) (lf 1022398488668962828) (lf 4228309039) (lf 4228309039)) (node (lf 1040475) (lf 8560117990604973473806) (lf 1040475) (lf 1040475)) (lf 3195149))) (node (node (node (lf 1646725) (lf 3375445) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 100067235512366) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 1022408385615937568) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 846764701210902554) (lf 1941707) (lf 1941707))) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3691405347) (lf 112162400469046) (lf 3691405347) (lf 3691405347)) (node (lf 5436465167) (lf 107764756799556) (lf 5436465167) (lf 5436465167)) (node (lf 974965) (lf 936852087592583204) (lf 974965) (lf 974965))) (node (node (lf 14698373275) (lf 1135007170581987382) (lf 14698373275) (lf 14698373275)) (node (lf 7010591510958326464662) (lf 138552290541646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 7674701295563557027852) (lf 119311441649815) (lf 119311441649815)) (lf 16443449529)) (node (node (lf 29140078338083) (lf 15436128358) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551866551) (lf 1044959917515800588) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280644) (lf 7969714097152671875092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1080990363466727526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161584323) (lf 1022401787740766228) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 7969849205141493235732) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476885643) (lf 3457381) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 139649654702126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893214411) (lf 936838889090973732) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 7674584212968361459744) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 138546786959367) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 113262180548666) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 1022435875822960708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 972880885416919088) (lf 1859763) (lf 1859763))) (node (node (lf 12684796045) (lf 1080976069681348684) (lf 12684796045) (lf 12684796045)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 6241869851) (lf 5903651735997144842254) (lf 6241869851) (lf 6241869851)) (lf 16980484285))) (node (node (node (lf 1220741) (lf 3473723) (lf 1220741) (lf 1220741)) (node (lf 3825541159) (lf 12080021548) (lf 3825541159) (lf 3825541159)) (node (lf 918844288368394372) (lf 1022401787874983958) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807456308923179341512744) (lf 846764700942467094) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113811198713999) (lf 3375473) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 918833285667848244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132458639373) (lf 1044959919260631078) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 846777895753285664) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 1144009971790233646) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 1035940071327039564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 5903624713299868942348) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 8560145035292481929272) (lf 2023543) (lf 2023543))) (node (node (lf 270359) (lf 688133) (lf 270359) (lf 270359)) (node (lf 9224218816401005428890) (lf 138553901154406) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1567303803656110156) (lf 7674584203072756809742) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3293443))) (node (node (node (lf 335897) (lf 3211591) (lf 335897) (lf 335897)) (node (lf 15637815465) (lf 15301640236) (lf 15637815465) (lf 15637815465)) (node (lf 127008023044291) (lf 1022413882771505178) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 7674674279463350894614) (lf 893027) (lf 893027))) (node (node (lf 5436088337) (lf 3375485) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849681) (lf 139650057355316) (lf 132503030849681) (lf 132503030849681)) (node (lf 130305886822541) (lf 124807187726392) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510795824) (lf 8117504229121800667168) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393365) (lf 1144013270325116980) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091735) (lf 9372026965513663807564) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327403610133) (lf 6493992581253686394892) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 8117540274411494113342) (lf 16577650871) (lf 16577650871))) (node (node (lf 270353) (lf 1144031962022789206) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 1022407284762116108) (lf 8523341871) (lf 8523341871)) (node (lf 1040463) (lf 7674728318260832927758) (lf 1040463) (lf 1040463)) (lf 3162383))) (node (node (node (lf 1384601) (lf 3178841) (lf 1384601) (lf 1384601)) (node (lf 26941055082509) (lf 112161863598126) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 124807187529760) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 8560009910810986151962) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 98965106622508) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 12214501430) (lf 12148170899) (lf 12148170899)) (node (lf 114912858300559) (lf 114361826566224) (lf 114912858300559) (lf 114912858300559)) (node (lf 974947) (lf 846773498109362214) (lf 974947) (lf 974947))) (node (node (lf 10805797013) (lf 102263507550266) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651826838) (lf 14630469716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270019068102) (lf 8560172032700990390284) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 15638143161)) (node (node (lf 88255274378863047984037892) (lf 16107044871) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196298414) (lf 1022405085873045518) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 130307766132901) (lf 6789140490831622602772) (lf 130307766132901) (lf 130307766132901)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p35550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c4638826a1cb09ac83450e38e5e178c34e82cb04ce17e41428811913a236440850d38596434a1a7c2ef070a0d3a870c81b107d3eb67d68708a1bf00fc02082f921bd205e4778816a1bf0e4c19d50dd847632fa858d0b100c9436e15282ad0781436603290b1015d435e361862ca1ab14dc42350d384ce0a72305c5eb0c15434618083788c171cd4328860aa19f231c44f50cd8f1a1e441568402a1971ae430c47cd91ae1f3403250c98a42423e8478064a18f1c9c34c85e3067607d42fc8797218b227446c88e4a187056404250c1854e08c285fc87f0fdb236c3f6509b82c6426a466c8e3119a1c223e7c7cf00c942f685a811d217722043f1c8dd0fc542e62dc8bb0a16f16ec5ac50b588ee164a859c065015242c63eb87caa15f2dfc2de8b46a15b16ec2dc8b3a8b9b42b45bc85cd174142b62e785d316cd42ae5b685d9172d42a65d78b570b6e2e22853c4670a2942961a888f3105b236441648cf91b2233c384482391c6208a441c8d711051f7e46d87dea147100415f4af187aa0f6c57850a190de1f5e46e87d6a13f100c1bc509d82ca426e0788084a13303cc042509793de27cc0425095907620aa3e7c7cf023a22f43f34fff8b2601947ff8884a1270194291908fa11e1f32848c47b02a2164c2918883211f235c43847fd91ae1ff2846ca1714360212845c0e9010942267be840ea10f059c042508584d60e9a841c6c7058542062a1842308c541fe1c083790216056409b507d8f1e1b3c25487ad0e2a16aa835c78f0b5e16b433f906aa0f703cc0f080810a7141e60c181911da141de07881e0a0eb03d40425073909e210a454c8c71151404e3c483e7202541c6165829ea0df118431548ed91da20e43d3c7850f4e1c0c1d1506d8a6e237a835c7150f5941a63c483cf20253ede3c483d302d6419c1d2866d1f6d419e1e98f80a0cb039c06250638d061c742d850618c6a1b7282fc2cb0825417624680849eeb1e447ba83bf1eee0c1c18490388fef236c3fb505b9ffe01927bac7910d1609dc13c8f74906b225441a47c78f8e203245dc8bb0cdd416636382bea06f1e443908307061240dc2d948e18f2216b439083c08f831f0447050578a321b7a82ac2730d19414e3c8827307f21b443d687170781222e477888aa0a311847b8504f8f061a84165879b209b104c825c8e111c62122173c10b02790b8e173807b05c5161634f87948443088416345818b0a1c542c050498d7e1e143a283f10f4d411e25584a700611e563c28795208b2074820504388c21d6c31885150a160ae407480c2a0831e143a086b90f4d18762f2861ca07f17b436584610eb618c281ec255049e183281dc5ed0be208c245ac7c7116a19ba45bc66f053a22dc4718818911f19bc46f88ef11691f0e3e1888ea0471e448115039895e40de2568030a06b02842128113006140ce34b88ed0f8e22fc818c2d50db9229e45388f2a05f17bc2f88030a05b239c434c8c710d140ae28b8510a053238447188c0a04f3dec45f50258d2e405c36e881711de22fa811c3c70f454086359901f8f0a1e9a80ec2d50dbd406e355868ca03317ac39c86a90c19207680588ec8f8b1f1440e48a791b2229a80bc267059a0a727c2cf850cdd4056337888d118e22ea809c2f5074540460ad8134a01f3ac472a81b31d114036445900b91de237a40dc8c71035402640d88c711e9401e06580c9004a01e409b5005845e1b3411950038206049a800c06510663ffe45e87ce9ffb0c14391810f06f53fee20d84649ff3010412781e704190cfe1af839c866b0cd4388833e9fef014412882a7045d3fd62a185ac9fe7042408387229fe30bec1dd4fef826a1d7c09b4fed85f20dea7b8c75d1ee13fae38b87210afd3fa67f48ead049a3af27f4c24904963b1a7f3c03f02be0212313c5ed0c4e1a327f2c1e7041608247f1c73d06713f860f3820a9fbf1cdc19c4fd79fae3b6c23a8ee09fbb1aac353865a9dab3b5476e846d1db53b5623984791da93f6e15983b71fb307b413d4fd788fa11e476b4fd582ce124c7e74fd38d963f4624f868c9d37092c1238e9a9f9f014412980849f9b0ff436884009f97128c3464fc980a6121c0424fc78c9208327e2c5ed0f1a1d543914fc3873a3f0639b833c9f7f05fc0c1833c9f7b064c0cc833c8ff723743fd4fb9849e3ee27ddc16303c13ee602881e70465000600780030002019422687c910bb236c42e4fb78e0e16827dac49101093ece7d7879d1f63237c3e3883911960e8c33587089f5f197c331870907463eb646788d910793e563c78f949f5701e42cc4fa98da614527c4c5430f1e3e242d984ad08c914de47788388a6314c403e85369ee73dcc2d94fa79e8a35cc25d8f489f17178c397869d1f153e961c284109f470bec19e48779116150421787c710ee158a7d0c5eb0c153e7e3af87229f3b1e3c25185b0909b1f144264f9b8f36198c1d14f99887600c27cbc78f0a863e5625485aa9f271e3c7c44f918e561a843cb4f8f91e220ee471883a9f1b0bc41d14f8b83f617ea7c4c4a90a8616ca7c3c7850d7e099c3d3866f11e23e1647188b69f07106c240873508853e063c3816b074d3dfe16586bf07be103c3d38f7d908e3dee47788ec9ef31a843cd4f778b621c841df4f758b623dce2a4854b00613dc62f686cd045a18c27b7c7590f593db603c807f05d5) (ReplayFast.packedGroup 6 0x1a843cb51738c9240f6315862f0ce21b3481e9173045d207640e8796a2eb07ac10448e990fa23a28b9c1e70c1945c6178916f8f2e45b683683a4a2d70954117516982be0e728b3c73707394596218884500c9458e1e38400887b1aac21e8fa0a24f1aa489351618132030a8afc10b22bb056409a515b87860efa8acc25d0739455e3e588090431455616182c504e208ca8a9c2730775454617883a4a29f026406550438d36410a8a6d00d0f39452e350879ca29300a40615147825e1fb43de51278e723e8286dc09920c9436604c80c4a1971a7c3ce50c781d20322860c2570421429e12f865aa137042c09a509181ca0212842c5810afe151c09a507f8a8616aa821c42f0bed409607380c88a1b19fc28650178836119a803c7b70f793f9636590429f8f00d486c4fb38f06431a7d7c2591f8d3e6e3c18fb29f1b1e0c7cd4f89809a451a7bfc021214d3de688d907e9eef0b348124f738f1e3dca477c0411fc919863308fae91c71e147bf48dd81be424246dc0531f1123663c88f768c37179430d48d78ea2449a46ac79121b5234e3c48f8c91a3179486548cb80a24302463c25d213523163c49084917b1e0c7bc433f82b20cfa45dc6b7202d22be0279006844309c4110489b81da0baa1d3c789074d17de2f185f6823700dc08d46198bca18620ffc03903fd080601c820083fb00e40fe4437807610da219c03b086510c601d8430886b00ec21a40ad806a02b2054c035015102ae01a80aa815f00d4057412f808e04ba08fc037023d02f602280bc8437012410d421d8092087210cc0490431087e024821e824300dc0904439807610e2101c0390405047601b811c889f012c227445180961142226c04b08991156025845488a7012c229480f91c6203a44bc8e311351f4647787d0802f22f400b4857917a215a3ffc8bd0ffd1f6e45e87da90e722f44574861917a21ca42ac8bd10c11eee46b87ba909f235c42a47e591ae1f92414c84f10512056427881490fb225c43e486b912e21aa459c8c71175227646388c4904b2364412487991b221e242dc8d911392116422885a916321144594889908a222243ac84510e921964228864912b2254458481f912a207a404c8951011200644a88008f7323743dc485391ba214a3dbc8db0f6d201646d88048e13235438448b991a61c223e9c8d10e111f4646587088cdf22e433740658fa601923e5c7d100c91f263e580648f7b1f2403240178f7a005a3dfc7bf002d1eee3dd80168f731ee400b43a38f120e8a1d2c78907490ea63c483a88f3b1e0c3ce479b8f061e6a2d0c7870b4117e62f185f88bf7178c2fd513380a644ca898c04d226140460279010a0cb013483250d78bda435a891c5252245420602990809fdf013c7f7500580a2401281ec5eb2079400e01f90029ff7014c7fd42e7809e0b9a7fac78f1fe93fc63c88ff09fc3093c7f04fdb813e3f6a117c051045d08c6028823084670144119423780a208da233c05308cd11a6029846888cb014c232446380a6118a3d6c78d0f593dbe3c68f6e846b014411a420b8082082a2d7c78f0b5d16b63c785ac87831e441e045b38f1e16ca2d5c78f0b5516c63c785b083e717c40f944278bde109a063c04d018d032e02680ca8c6317b43184137809e04da09cc04f027104f6027813c8277013c09d40c9809a0322061c04d0185031602680c4816b00f405a4127807e049a09ac04f026918362f5860c8c2317ac308462f8bda18ba316c5ed0c5918ae2f6862a84130104104421180820842106c0410419083e020820e8883010c220443f808610fa222c0430889110e0218442888f010c22343bb8f220eea1dec79107790efe3c883be9f231e0c7c8460f8bd6183a309c5eb0c251e8e3c587a2a26b013489a460b8d4a182a831c78f20c540ee028903a9f07010c7c147b78f6e005a8a3c0c301360274346514580ca046c3f187caa287119c2f784230e4545063918115227544fe342827904ee1c8c89ec5450a8e00c289dc685227542f60a6803b217944ee34180a3205d44e677f8f0f0692394a89bc1b10356024c05a461b8d72186a89ac0e909fe44c2899c42108c944c604e80c4a25f013402882c0a01717b4116900aa25b1a740fd8284a257175c5d7506f8ea21b142f6864b20dd449689280530b0144761cb911ca2532ddc2ec8b9ea24f0e5c098837ca23f04c488f50a7805212ac85351258ea216042c1842308c9448e3629121893e144288fc5970b0144761ca8084a237013c0288380a1d739f472381c71b6d210e421884f21d544562f286bb0e92445288cc727222f09bc889c3eb2225445610b861aa2271afc476c78311d920e64bd85bd12fd1f1e3e38838a2231c9c34c85e30f06226441088df0bf60c642b0879ca21f1c9c34c87978f061e5a886c5ed2015442e1ed83d512c144264138813918e204a883c3db1201441601f8041220730b464b831119bd44061e190ff807e010439b8fa2a1fb09bc83447998f061e627c6c26f1f19402e325874f21ad23b63cb900b11d943e687c8f4e90db231c43650fb87be0f5449450f98bea3d1287bc3e1208943d6475884d081d41163c190450f2d42f62ae90bca1e715c439150f184260afa874c1fb21d1438e0fd90e2a1df0c2c39150ed92ba437e39b90dea1d723dc82050e98d3a178c39782ef070a17e4873c315113f)) (q (ReplayFast.packedGroup 6 0xb0a9a5c1ef06154d260c28f92a68f1cdc80153458836110a9a1c4a90a214d0696981348afb15ec2be8722a67f094c119500382aa400a99ec1e704114cee14d8efea6730c1c13b83baa66f18c48b5862aa66b184c12d8fa0a66703b407a84e6a6631d943b887229eeb05dc2e28f74a65f03948b050378e4240da996c68b04ee09e47b9532b87ee3dba994c745203d4c9e25185aaa64b0964108532380560832990c157026d403680685a0a63f45dc8149030a63b056409d531b91ce227436d50378b6612bc81b53198a8615fa98bc4610eb615fa98ac7c10f2d479e3a991e69fa717b47e951e78f22479a989d07311ee407a988c3db203d4c3e31a86b120614c360968e62a617407c33483a2a6130b5414253078eb618aa982c301077540c634b9030896f12dc14447d391661f4a8d1d23d05de468a981d0cf11194c0643588a0a5ff096c10852fd8d660f5492352fb8c921e0297cd0d5081d4bde3c6875925eb0be439152f385aa103a978c26b07454bbe0f3822ea5db10a42754897912e2302975c16525d303cc0f052e7902a2322972c2ff02460ce232ac6ab09c613ac7d080ef0caa194c04252e38e2a1e027f6c75307263fb2970c1610b314b7e0bb92dd8a86462a8e7c791239d4b6e5288a5b0b72299296cc5310a7603a428a4773821a043c3b3c7730ece1c8a96bc31103f94b5609c92d3821e043439152d184e208a436682bea59f00ac01380e502ae030c1138134a57b4af43de526f82b649ba966c55d01f6047a965c6710cfe139a964d1bb0cb513b6276867709c9133627084cd0d194b1e17e830307394b161838277077d4a6e2368419023a4a6c21852c38c2e086a960c00301554afe30b821b08a621944054fd1888610fc3558fd0a57b201410c828f01854aee01a80db0f7917f624684ff0d1a13462fe84d108814ae6310857508cd4ade33c868b09d14ad6195812683f307e421a52b38e7a184a7eec4870c4a3f747e884648a2721943fa450d8a1a144a40fc6c90f590b763e5881f05b949ee93d87f8a56310c442287dca55f03d429d52ad89ae14ea955c0ef0a714aa6041807f0b314a9e940853aa3ff01fc8ff52a5a5360472951c16503c144863679120a54319c433f84e8a53f3db40f0529d8102078294dc8450fd54a66041807b0a714a5e31a8432a52b01fc0f052938daa0b8a948c4730f994a3e04182e8a51b3e94825928b8d264a263958796a50f0be491d52858eba1b34116862ca5071cec3d1528189921364346437f848a00e4023814520b50dde1bf871706ed49fe0a680fb0ada04ba93ec5fd088549ee402821aa46b038c91a527982221c8a93bc0fb023949d60f5820c8667096c0158ff3066649ce301820ca4e3046c00580a8a4df15dc09b526d8d5649ae39a860ca4d3159c2cc526786ce0d6c39152658c0a110a931c4cf087d498607e811ca4bf1924220525b8622496a92ec00b0155496e03080630402495409052598402495e10e88050ff1495640087e8a4a70d240f2821ca4a3022405e524f8c02110a926c09101c603123d3cf7b0a6e1e9a925c849108e20ec7bd87a6a4931c7c389837ca48f1e2437f88b3107e23d43d346ff8dfe1c14922d01f24873e3c1d1524184ae083291fc259041548f61778385062948ee3a98378a47303c47dd505d8086417291bc47b01be432291ac091016948ce5c285b9175548c62a18582a45f1534391522d9f5a234a915c0d301a23ada914c0df01aa36aa700c037007600e4700522786ba0ae4202522588f634c2911c25d242532ee6938cbb0c2e34d2910c5590239433607382ad219a3e2290fc35f027548763e588950c89486e35087290f2d234689e8582914f1d0482088a711a14866137829ea42f024406150178902405a90ac1e503f910f67d0843d202d484e15680e705c14846021803d09cd483e3c883011f3d47f618091fca1234244161520d82ae04ea905c6cb045618c2904c6cb0d19481e0e38db0a3eb0f648fa520585de46ca901c30106f5452e394914aa3a71a6c8e952018fb61f9a8ffc07905d147f61fa91fb84e60f028fcc4230a9947de24c84c2a17f42fc2c751f5825a1d2c8f751cb86020fd48e551f38d3e1e6a8f8c10b026d47be1c282ef06a147b61ee82672355472e13991cb22a547ae1c991dea3d31a041e051e786021c8a8f2c4290c25478e365875b08c218aa8f0c1fb0e5e17e28efc2f91fbd47763948798a3b70be41c98336a3b305ac1d451d783f60c528eac6d107f21eb28e9c42f0bf547461e18ff0a39f0bec89f8ff0a39b17cc21951cb83220f028e4c3b10e45471e89f83bea38b1d6c391517d8d9645f28e1c73d1f41470639a9172a37f1cac8a551bd812200c28ddc74f0c6146e6177872b236546de0aa8134a36b085c14e51b38bca1d2446751b185f60ef28d7c6330c5946b626d868ca35702ec360829ea35304f4173810d0779469e17a83a4a34b056c09d51a390521c228d0c2530469467e319860ca33b0b2c207519b80f214ea8ccc2fb0671465e0ab8134a32b1f8c3e451938d56110a8c8c1771ee9463e0bb918aa31b14fc2b1518b894617142d8518985f61c8a8c3c3bf04e61012847d08f0a3d461647887c10f39460e34c87270f3946062e487a2a2ff026c06551738e9e45ca8bec4610a1545ee365870f0e16118431587730afd45e620f843ea2ef) (q (ReplayFast.packedGroup 6 0xc34196854702263a1c85f877d1e3d42fe7e18e5300c6017c85f84811e32157496694538fd622242c9545183c23aba85fcfc31ca608e4016940b08c602fc7d7c1c71b9523461b28fc31ca6018c02f8239003600ac0168cc519921da424387750efe50f47f98f1f1dfe381411d8ee524ca3c642ae88d11f5e0c3496687eb111242fc2c748d19f860094011801b005600b44688466a8771deca1d543d8c4a08caa1dc39b047200ac791824704123b9285fcfc30ad6394a1b2c0250046006c015802d198a3324182943b1dca08ec1238eff1e460d9485f8625288644f43ba8722a17f50ec772823b1dfe0d7478b8365048e3c8c1828fc31ca6018c02f823901f233146648f1b072e0e4c3ba877f1fe63c7c702856d217e1574a1e8f1883f3018c02f92cd0aba07e2a1ecfc31ca600b46628cc9091a110c300943d0e45513e26e942b1acd513678c944b891a110aa1dc753287551169328f18a887121c233543b99923314182943b28861c8c0158239065a1cd410654439e46090477f835d1e2e3f0c729943d82260724743543b8726331466483331c0a0c147e18e53047200ac10686030c0a1c8c78c854702263a1ca1d816303663abaa1dcfc31ca6018c02f823901f200b4324877f0ca63c7c233855d1e3615b485f4fc3847233146648fc3287a3c3c1b183671dfe090411d8f2328763b92a1ecfc3287a3314664823f048a093477f8ee51e460dd4a214fc38472511478781591f860e72a24c0230036122484c544790ba11442b3813aa88b0914772824d1e4633146648239005608fc77f82330c464b4c9f1c73727c5510e9f192d2a8831ddc969543d82063f0c0868fde9f87510c791943d047233146648fc306c61d7477f943b04763b927e1d43d021e33146648fc31dfe08eca208ee49f870564a218f23287a040c0868239198a3324311943b1f85510ea1e810f198a3324123824d1dca3c3ca20c74f065950f611c802b287a3c8c120824d1dfe4edc787543d998a3324a1e873725a550fe0628dcaa87b040c086870b0ed20ce2a1dc10f00564b4c1969272a87308cc77f54378aba50d621f8f18a867106c240843ea863122c2cc542f83023a1aa16c0db097602aaa15c08b015550a63ab93eea84f11bc226542584c20212a10d4211b95508e0b2942181ca0782a0fc363283b094c1ce541b83aa372aa0cd2d3026d505e1b583730e4550562428462a82715bc2265411820604da1b0c36106ae1c8aa07c25b1f91503611f823b1e1e0cac772529180964a42a05c01b00460212a04c1eb0615497600c802101090cb6196831d0e45233625f80aa914b123c07985328c3b2334452861c90df21c443787e50fae497408d540789ba10faa02c7510e9e119aa01c04b0832459218fc127063e0cbc39150178836405c23194018d9618b204bc14924c1025604a80970d1949962469264a67b093c99e53ff80f6020c05a8029087d1f3e01b87cea7fb00dc0a6847b0f9d4fee20c8617089d4fe626a86e927e54fde0ad91f0a7eb00f4075808489ff13fc282868ca7e7123c29d53f188da1064226843110a6217a9f7c6cf0f594fb6286849f0a164a843699216a7d70f4446950af87aa09ac3d350a98e8a0f6c1c29089203d142620f84448a0f141c85790a88a0f42b485442b18a0e142434642a5854a0ac434653e981fa158494d53e781de132404b80b4a7cb03f4188811a851b00bc22e823085070a0c331828ca7c7180c7fc53e1809211cc30b87cb27bf202410e53dd823a42ee85d858aa7b7042c8084fab80fa3eaa9ecc23b03ca08029ebc5390a664f5635384ea9f6b03d47da51cd892214d432d84b123994f4e01d847720b5498e2449262a7a3171c0d653cf984a185c61953cd8bea2e0a9e5ccc5081a337a9e4c099205d4f1e1c99388a78b013c0289248a7872c441e78b32a7830f6c57753bf81a230529dec6d9190d4eee610814d19114ea62fa8c96a74b4e9469184751a6143769d490dd194d4ee60a8814918714ede1b18232a76b1f9c08e53b381c6485a9d8c0d7275f022c05452418bd617c492053ad81c2034c60a53ab885e33e29d4c2470482323a9d3c03b0072326a9d2c47d08f234729d1c4bb1f8d4e7e9cf87c8a743035c06f8bf0a4e31f343e487d90fc649c29cfc7e302414e7626e8444a73700dc01d8c30a733039c15682e8a72f0cac9c45395809201146015393a726336c11e8cbea727092c1208ca8a72301244fc8cbea71f30cc2b68c1ca71b03f485e538b9a5e1b6466c53898bd617c49b0538798c2316c1888c1ea70b17d4641538390ae1fc2628c04b008e31429c0c7130e3a160a9bfc5eb0be2096c106537d99061574644537b8bd617bc2215377a6ee31da9bcc8950f954dde30b8c84a6eb0e0c2075373899e1224220535b807e4d6a9b8cca7187a0c44677536f80ca211421c536d891203bc269853aa6d733bc2068cdaa6d3324c2fa8ce293ff322c676840d19b127e62f585ed13e227e431a89fea55b03bc956536781de14ca0b3c7130e3e17b42f8807f02ce4d96118837ca6c7177c5b3536184b208329afc72f0bea0c52855c7a50b9a42aa9aecc7b18ea0c44610535b820a024c81753598bd617b49abc08100fe196a9aac0f50a714d4e39c87a2a6a305d40b88030a1ab0f3c87290d508254d3e050811102f942fe1ce8341217e04ba9a6c6710cf2) (ReplayFast.packedGroup 6 0x1f647fed43701123f8e25880aa9f5f042c0d3460181d218021b2c6d50a610a061408eaf06ca0a04444cfe31d5d180e3b7876325a50a067d78f1b0502394c02380b91e46180c78e847d02ca1fc40fc856f09e622242458f190832113442e92bb1ace072ca1748898046006c4444faf8502394c0b2802300361214444c08501ca506a140c16505023c6c24283328503042c74380b91e46180c78e81650fe2381401b81f90046006c01682811e32122c9fa80851ace033404592910fb202ac258843e8503012c0858e8708fa00dc0fc82811ace022c06d90b128590a060858e8705024fa496647f19c0a05040a6814b1ca63c7c3e98f0e8c07123c30147d3998a3324197c76b28810a0625c92cc8173381401180b9050205240a68eaf065e3c7a310c15702c644e22c7c18102290a0605c8e05005a0a043bc8f1f0b1b15742ac8f191e421234a03428185021de478f428181f2381408e87eb111202e401682811e3212342c9858d08e211ec2b38f1b1e3a510c269925e8503381407c811d0fd6222485a40b98eda38148e68d670172381407c80230036047414080cd00ba035c06d80cf1d5e3c746e584910c06021478f81570b1e188478d458f9ca61fac444856d0b1d188601286018a060312140cd67017203e470287f103f200b43e7846b050212c43008477286918067028d6701720a0425887f101f207e43e7846b005a3c7ca1a846b005a3314664846d08ea3c6c78e92b90c064b4c216ceaf06cb06fc729430f896211ac2f9842d08823c62140c7f101f204743f387db198a3324055800f011602247438dcb0216044c0888e530e460a043b38f1e850303e40fc87cf08d6047401b802d27fa0d9478e8f1b0a06188423240b98fe202e47728e05006e07e407c802d198e330c6628cc90ef23c7c0a6855d0abe15642a88f191e421234221843f0c0212c42678f1d01b611ec82d87c90f9a3f1c3f387d710e20a0413e811b01560c3c045808d1d0e044c08887230e7e1f4c29186b50a391fc602390bf1ca50cbe249832e8a271574a1b84dd1e310d9623885128173381405c8e5306ca00b46628cc924ca3ebc78c43659c0a02e472991cd217e3ff475781570fe207e407c802300360d943e78f19019a02147e484911e363c7494d80db270712e46b392cd83363c828e6c14d02963c7c3bf8f0ea17f00ac016804b009242fc78d8eff0266121c3128466a2e7012c3e750bf8096012478d943d1dfd3ff605c8e531fc7042c7e1c1b91d0d1dce7298cc519921dca7d7c55d0ee63c7a3f8c0b91ca611ac3f88f1b06ca3c6423b8f1f02b60cce2bb8598817302e478d848706ca3c64199847708ea3c7c78e860311a306fc757460382ca03cca05433380560ccc3bf820904160bfc7f1433380563c7c10483330c0617cc70280b91e360d9478c855d0282011c01b81f9004a006c18682ff259a0ce43f3885720b610e406684b11f9202d40b18d6701ae3aba199c0b91e360d9478c8e050282011c01b81f90056083418682ff259a1f9c82d8fdf003603347e4802b0736083205cce05005a1fc41998f1f0172511242ac0db1e3902e62b68141008e00dc0fc8025005610642ae8513259a0c3410685f3086a2144429885d01721f22289c56d008e07e401287e10fce217482d80b9889a033427780b9287d0cce3f883330056215410682ff0a2521561a0812900561924119877f22711fc623683651e310cce7028141006e0ccc78f83651e3215bc20c8493008e07e407c8023003604bc1b887ef0fe21854429885520b6113406684ef010a059475780df1e3a1bb48e645138efe3f7a1b8c12f0a2611421b2c02d24c90cce015802d288a49fc3f787e30282234496685f3061a083210ac4ef018907e60fc8f0f049a3c8c1228ee5047e3bfc7e18e53047200ac6628cc9042a04141998e870c4608cc1b881c91e2d08560fc8f0f049a3c8c1228ee5047e3bfc11c802b005a33146648e0524ca3c6410a820d24e617cc1b2823304620c1485f876703f23c3c11f8eff1f86394c6628cc90e2a044c7fe8e8705723eba85fc23903f23c3c11f8eff005608cc1a0824d1e463f0c7298063004a008c00d802d1e3e234478d9443227a1d7c2c148d18aba106493f938308690d960fc8f0f048a3b941268f23005608e410a864904190cbe0b293f4842b07e417f8fde83f33f0c729802d11a23c6c0fc830d05fe08541978e0528760cf49328f19217e1dfc78f432f842a07e417f8365047200ac6628cc902120cbca0687231dfe188c11950bf8ada018c02f92cd0aba42ea10acf2300560d9446890bf0472090477f874f046507e64688365047200aca1d81f91e46091c1208ee51dfe08348b9823283f350ec4688f1b06ca3f0c7298063047200ac0168cc519921dfc78f856d03f217cca2682331dfe08ec77292651e321064a2a8e050aba10d4428885d0fda114410a927ea8ab1da47f9544d86ca45ca0fccfc31ca608e4015802d198a33241068ee504763bfc11986150c463fcc702944d0832018c2b6845110be1f8c42981f8a87723441b2802b0e161dd485fc2391e46090477f8233200a18aa468c2390056234479182471dca42fc39a8737041942fe11c83650056234479182411dfe08cc3a782471dca33146648ff30412381411c83650056234479182411dfe08cc3a7822f048e3b94a1d8cc51992)))) (q (q (ReplayFast.packedGroup 6 0x17f63108f19061e3c7c00a8f1b05020cbc6638e530206381401b810b1d0e02e404181f9005a3b942fe8855286e15642588f2109ba359ca1587d90fca1f349f280491e1e094c77f45fd861e3c7c00a8f1b05020cbc6638e53020617f470247678d4a1832310ccc71ca60c3c78f81031c0a157400a8f1b05020cbc2fec0f927b90cce2fa8b7c861f18cc00a8f1b198e394c0818e050172020c0168cc519921f4c2bb8f0f08c6119ca0286cb25a618b47c187350e6e093c78c8ee50bea0c445694281998e394c05c807f01060a04791847f06663c7a140c02d198e394c087810d05023c7402e832f020638140858e87017201ec07c802504aa096c1308eff1dca3c3c18884531e3e0d2c08f87e70fb61ffc9ec830f285611dc6b3924f1e31114e6638772802b331c729810d021e3314664801508e211cc78f87671e4500566638e530206381405c84531dfe094c787824f1dca0c44197810b1d0e020c0fc802d27ca1f843f3885d0ffe18842268015083217f41004621817201ec01284ef09f650fa2fecf190be6110a229d25f1e1e0cbc6638e53020638140858e870172114c12d8ee527ca02e4229825b1dca07946638e530206381492f8f0f062218846e5807b004a031406186d3051e13bc224808303f200b46628cc90fc21f9c42e88050ffe113410c93d908320d142f98f191e2e110415b849f0bfa142a229d25f0c42372c05c807b004a03142778213065e331c72981031c0a07e407c802b1e46098c30b845310be218c3f1889502360c3432085f3041d497e3108dcb004a02e403d80c3051e031427781f904b209847728f2303ca4afa310c4fb198e394c025832f0206381401b80b900fe01ec0fc8621002a113442e87bd01a25142310c04b065e331c72981031c0a00dc0858e87017207e43108453089a185c20c8f231e32096c1308ee51e1e497c82d87e727c9497e05c807b004a03540678f1d1ace493e26980b48c43331c729810b1d0e023c025832f0206381401b80b9010607e407c802d10be21743dc87bd083203540678f191e3a18846b3432f998e394c0818e05198a33240a6814b1e3e0cbc7875173818a030c277828f257d44e69bc86409ffb118ca0084668227044c93c4889811222221a5c0b9010600b42ae8559286e0d2c78c4cc7837e3abc05c88d180fe01ec0f04889819e02aa3f8c6ab0c19187627994268b1f00ec23a905a868713bc231433f890a0212140c46b08fa11bc7918f1b198a332423a847b1e323c7c92792b90e4507de3b587771fe502e605c81031ca604140e58e86817307e407c80230036381405c8f230fe20a0478f847f0686163c30e815703ee3c740799449010a3c64241855d22e63c6a0fbc3430c3a055c1408f1f1c0a22242ae8f1903ee012c0228f1b1b961204072940a83ef38141a1810b1d0e18741408f1f1112163c05c8f2308fe1fc401b81f9005a1f243eb81f700fa03aca1b8d67096250aa0fbce0501f200941a1810b1d0e18741408f1f1112157478c85591e421fc405c8f2308fe07e42c7803720b61f9c08d830d0f921f5c3de880502ae008c00d802b005a02140cd84811ace3c6c04580ab015212c422282091dca0c440fb8f0f067e07346e580c3051e4b0c77f8363238208ca19fc33f1e2d22261a1861d02ae163c05c8f2305023c7c23f87f11c0a07e407c802300361f3c08e804b008a000c00487e71e36372c3ed885701ca02142408f19285a4e0c218461d91120d0a2c7c34305023c7c702802d0b1e15742ac8f191e42187475780df01ae3c746b384890a2518760ab9449033618722c7c58f1e3602e479182811e3e11fc3f88e0501f215a49ee458f85023c7c702802d0b1e21562ae85591e323c8424094330a26133c30ec8551acd163e3f88e0501f2047405c8f2305023c7c23f87f128a5157e241850308c50d0e05c8f2305023c7c3f88e0501f2394c1a18f190aba15ac23f93dc8687394c1408f1f0ad60d0c4684551a0b60d1e4428590868702e479182811e3e11fc3f88e0501f20d0c6b3819b1e4215649ee4343868e3c6c2408e53008e02e479182811e3e11fc3f88e05006e07e407c802d06863c3c0b1940b019a03943e487cf1b961f5c7fe43439e36120423f803703f203e40168cc719864f742af8551286e110c2f983430ab23c741a5c4cf1e410d0e02380db25761f2c3f68895025e1904322834306920d2c358861c868f394c02380b91e460a0478f847f0fe238140fc80f9005a0d1c93f87ef0fda1f8c08e85591e42066c6b392bb1e3a12242679436868f381405c8f230fe20a0478f8e53008e11fc01b81f900560d0492f83471ace163c6e591391e3a13d406a8453239b21940325139805a42fe244862189a610fa2c7c02b01723c8c1a0925f05023c7c23f87f11c0a03e42c791390c420e74186924d023613bc3f0885d08a5163e1a080b9089200ac80282330c561c5c38a858e868f00ac05c8f230682497c72982811e3e1fc470292cd045e42fc06d80cf1e3a372ca2482b902c63c5c1a38f0ea17f011c85f847f006e07e407c80250f7a1f3c42e855908a63c8427791cd287d4b361a08e53008e02e479182811e3e11fc3f88e05006e07e407c91390c4251241ce8f1d061a036c8a2525f8c2a185ca1c51cd838e061474350bf88fe00dc0fc80f9005a01f406680eb01ca4a443e78d671b96) (ReplayFast.packedGroup 6 0x12cc36f460da5661834246843ea9ab127c27454d3805a05f27e5c6a71f954c0e2db9302a9a301fc03c82e0a99f03b405a5015a02a1682a66ce73039638eaa65c6a3116536d672281d51b6953266d781d51c7d36de08581f89b5b36dc0ea8e469b2706fc0e18d929b23364471e81d51b5936460df81c31b21531e2ae8eb29ceb39d40e58e3c9b0b378c0ea8d84a98b04d4a61c07922c1415e35a9056a98306fc72d54bf83763952728c1cb1ca152f60df8e50a9774cb481b83bea97316b42d787210d160efa7ccc73d1f31387e0e18dcc89bf158470f44cb8996137c34651fb87f247ea981c72d085e4c0c2d0c5410b4152de3a885828b4312642d05303a60617eaa5ac48b088552ce35b86dca9631924a57c74f0c5952b60d880ed226d3e663558fa11f321832a55c205006152a610281f286970fd41a5441d883a10fa8c3d1870779529e03288750a39529639a86492382524630686110902106c355843e954b2a94a488a6ca94711f489c54a182c2049a22fc05308be00c2a4fc67f0b65225e3488635261e225c8f0549d8a2e13b2a4dc15b026d526612f82ea954b0b541658aa4a8e751cc2d554978a821682a4ac0f505d5524e212854c91c3238434585aea9230b3c51d548f857e4194163548d9fd640442c35305a60a1a047b7548b8d2e0a22a44c0e705d5521e996903707813e661028f98a66b184c99a82089e5b0c048fe854302f615247bc82270061382e79a8e0b0aba3cb2a42c3db2651520e81888b5117d520631986dca0d31d147bd8537203e19a4834547f84e2089c0f9547da21e237c29b8f7b0e4e1a648b783a70e0619a480f5039894616ba17fc72105fe40e42d948558d6e2152a3dd47526a216b42d7854b28f312bc0185477845607caa3ac549095a16aa211c02f08464cdaa39c71d0d1951c634894690f8e5172a37c6b305aa42a2a36c2cb04ce44b2a35c26f221e41b4834546983f609ac98454678f2e237c29b83d50e8a41a4334881ca883237c3349440a0c30b3c830546582ee0c041df546384ce0b347c8912d28c32054475481d903a407aa2fd28920da234aa2ec2f125e14a9e07792a68cab1cd432a4fdd84aa3f728e3c791238d3f962f68fe4a89b1a1ca2651858d264612a1cc6932871500e2369402a7c309049f0431f82be0c7aa2dc4830b3148de0a89236a27f1e4489f514380a6450a989c74526252dbe3948b6e95a71a4c56948558d26215221ec6ab08791bfe33286fe9eef1adc7bb48ef849e23ba99bc6c9266d4ca635993288243052c0905099809e42629f2c14b27c94fee23c93faa02f120480b545982920472961c24125854b5e12292d6a837056ca0d522184b64882268c49109a114062438500998f0f24663527384b649caa2bc155282150f612a943ca80f122ca0354558eae475290ac23b2429059e0ad8166a56b057c95a528787264a1a905c75d241549460679250a8a7095c105522b81aa48aa914c0e12451487e0ac921e8c371d0430d48cb84a2232aa28c25d11355036071940ca5df093c977534589024d12a27c48b26f5207e3aa881e9ff712047fd4fe180823f82989c3e72626404a99bc755266d513608980a102f9511616790f5251546168c29328a4ef0bfc93b5439903a4ca2420d439170e1a5c52847c390821f0c2d053dd829a4f72a20c537074550fe25185c50b5d50eea19862aa873294435094378f662e22922c65d0cc64912a1ac75d0c6150be0bf818701ed421e12e9086a84f095c175541b8af204e23f8c43f0fe2110aa09c47b01c21ef2a06c091249a1b4c061540b8da645829fac047028e1f328e1c2092386082a9f4c2410bea4e0e0f281fea6a71b1437a86770a214886302820c886303f40a69220801300ec42787cd001210c2966c0e722c14afe340868b0a2904861888120a5730adc346527f8ea2161a927c0ef249d3ed612f8fb4a4f3028404f868c8c3f03cc29d45018c3e1404232527785fa00c292fc02f0415464e362849f231b1a9c34651899ee605e4018509982ae426285dc2f506aa42541d14eff8f224622664c2fd05fe411a663c5c925052e660b9816f205d2df615280e71f112dbe2de918c96d7125c2604ad385aa45dc81486de90ab0b3c36e47d38bde17b438e87130afe1dce2418464858b0b145b585d517310b162ed85d116dd0af6162868105790a7e35b829e8c43179435888b48b1b192494245138d524d4a272d19309d1114e27284e90d564d121a5c30122a50d0e07290d8865f07ec772430f88ea106427994128503050493b41f982b20d7c09a40b9887e50cc20e850a802b33146648cc71ca600543018f1e802b00542b3832f198e394c0818e05006e042c74380b9010607e40168281061e0d2ca1b85591e3a12c479085131ace036ca1587d90fba1f3443a804b0a3a0d0c78d428188e20a0478d430f865e331c72981031c0a03e4a29811c802b0cbc6638e530206381405c80f9002a3c6c140830f1e46096c13084531dca3c3c78f83110b1a42ec08f458d81720c3c79182551dfe012400a8f1b08a63c7c140832f198e394c0818e05006e042c743808303f200b442a858d286e1f246b384b10bfb1f5ca15430f802a3c6c140832f198e394c0818e05006e042c74380b9010607e407c802d061e3c7c3108f190bfa093c77f804927ba2154a1b85590f9212c479087d7289d)) (q (ReplayFast.packedGroup 6 0xa1a8e2c5ed2389586e5da842f16a558663669306a07b1d6c81e552385f6548ab05c0232c15585eb0983a2ac2b4394b09d06d0f390836093807f041958463599438ac1f209418a52118d4e010c01e958f24215836349879cac1701ac093560984ba3f9a8c0c6ad2301581e34a82cd29ae0a1a80ac6a32029581622d842682f30c240bc83bca07b3e84a19903ca38b150c8e2531384d64c4ab01d2d3027946163599184ac034c5c7c955ff84de57aaafec26b243641b41d154b9878e52e2a65c49729954c5e3ad8461262e57ee9ed85868e771cec1e291ceabf33f841be55f7902244b2aafc75d2abd57d60fd91e1113e0c62907c543241d4a0e1e49282abe71a5c34a8a48abe314dc44c55efab7219fc83f55ed83863762af5c6c1092e22d29ebc6c70f1e1a9c9eb55e9ab9a452a9a4d3491f2d4c9e2e29326abcf1c84a7d84ad0b6510ee21d8426a8f351d4a3c85aaabcb05d425785b2a22709ac3509112abc713a459b55e1894641faaefc691116557760d581b1012605f2aedcb5716ee14645e155d3aba62b0aaecc5bd219553ee18194faa7870f549e155d78a1657560749160aba72b6c28c8ac6aba31d5c39155cfa15e2032ae6d06d1189572e35e95a0ab93177c59b460daafa1832190c3210e45571e2d581910b6546d613382cb236952e60bb85c7297157162a185b2ab8705dc7c955c1808200fc19e55bf8a322d9aadec6d12b71412e825919cab7714dca2e55b98eae1eb2adbc3df2b5956d61e087170f5947b616591eca8771b0ca1d48b78bca1aec10b88b6a877191ca1d8fa0ab6717745cb55b1ab16298c1658a9aa30f0bec0bb9186ab5f1b1429286f48dff1e1437f5467a48a519a80ec697203956b635f901eab5741045cd55a98eba435a9b1c17723f94c2e0bb943e8e1317749b146ff8cd61c24467907311e64c2a335c66b0dfd566eacd8b3307be29e2ad2d5a52b4f177c2eb8b6cab4b2ec42ea8b78ab4706440c684e8a0ab1b1c82a55a18d422072acfc48d26f55676271818f09cd566e1ea83d1153d566612882e0ab2f1e343689054ab2b128c2e2907ea51f01f49474f7587863dd2ac9c52d088556468258410aa2314fc33053d7894617148c590630a92152ca88868ca42301dc021803d00e24f5c908515385f60f0c8a9558f8a4a127c273558d885e2caaac5c2d5059e28da976c0a525d95626089927902f90d2e1e3834aa2a70fe48a9439185f204941c88338ab0f1b243155585859e52caac1c48b088d56061e888c1117e232441d8817109a53e23e1c26b0f8555fe16786b70dbd55f602180410c2552ae2f5957c8c1b52ac306557d9dfe0bec2a291c70c1a05cc102913caaf71d5c2bf5579816a069aabbc4a309d155d60af8126aae705dc139915aa9e31a848bb82cb04ce53c4473557191be55be29b9300aadb04cc2a38114a33b0f5c8ce556b8ebe44fa7d8c053227a15f408a47e58fca21c25a7c5bd0b722d3a330c783079e0bd43a586611f621e5aab4c2ff2acf1a0c3914f9b85ea1ca47cd556588fe1542ab1c7510e6e0bec89f915a85ff0bf417f5561885e18cc2b185892ab1557e365862aaabb49dc39154118e6e0be41c98fed06760494a0854ed8a7e53b2382c66b0e0a0e8a7cdc53f1f35556e3db87d4aaab11f4aaa55598ea61cdc1c987809e27542478955578bea10caa4bc5b9292d555606d90a1a14202aa99ac73526694b8e38792e2aaa706cc72a515b85f6456aaa8c47d0f992dae2178b6aaa9f1b4c288554d84ce4c22aa5c47d049a529aaa4c4770aa1551e1c292f2aa8b29a431a8a6aaa871d3c31542a18092011415051f7885e47daaa0c7110e2e1e02a9fc51715a554f68369176952f1ca42dc8a970f313e6e3a58f9aa0030e3c23e900095fb1ad457e463180a2014c31854f9859e1adca8394f924313edea7e88de952f237c29b888b0b723eda52eca5d05962a5aa9dc73d1dfd54e61ee91aaaa1354247945537842e22ea850d0a10a3954d60dc85a0aa67079c11855318eae4c62979d17720964bcaa97c177297154b6203840d1da154ae3558fa0aa5321c44278432aa4f1aac307552587ba51128f4c30107ee47a499555238e7a471a982c3f7260954860dc8410aa3f18cc3c0551d82d250faa8dc6b50db954661359066a9db1794a76551787a60e8a8ecc53723b1545640487bea8ff0c0ca3f5513895216ba877c02d005e43baa88c27504e200c2a87c51916d5543641f9066a3ef15948fb8117014a069a36bc42f0e5a178c24c85b70d2a433c43488b320861b5c26051db8e6e476aa85c765063d54262048ebaaa0f0f4413783a6aa0b10a405284ecaa071a742fb5501879e469a980c3d328b922e698091f68f870f4c3e1487d8ac621f445c54ff8a861c8aa7ec88b0a6e3eda8fbc5b723ed53ee1828030a9f306d420954f78da612a434654f5888613b2663c6ad198d53ce2068ecca9e3204c14452f9a5f25172a77d235035146be35b881b113a22ec8d79030a9db1d1c46754eb9036227414e86dd235f084c8d754e9907e14dc40d8847053a103c109838306f1539e36487550c5953960828126a9c7122c21f45a18b6e168280ac5b709324052a70cdb903aa392286ac2d521a9537e138822903e55376276848108a5536e36883fb1edd3e0605980b101851f0e2a0816b0b6e12643e18f80a9b3144424a88b2a9af) (q (ReplayFast.packedGroup 6 0x55bc17156d3878e2cb29dec5eb0be2083c2f585f128a64ef2ab7c7130e3e0ab41548378a77b17ac2f8820b0e1a5b541c8807b03c24eae9e58c7ea71717ac2f8945297974e2c69b4bb3991a4ef463c42c58a160b1259acbb3166a2f2c57293ab0d0a1c7c339870d0f6a0f141df919903161e8a9d5d6d317972ecc59a87b5061a17ac5e585f114da083c0fd83c7192d2ece9d5956f0f6a0c342f58bcb0d061c742f88a6d041e07ec6498c970f4258e463a81830b622ecc62d563984d60bc420684092c7244b29d5cae527565b561e487b4abeb17ac2f8969aa75755bcafa85eb17961c34ab787130f022e4c3da9181289e4eac5af56d387262b92884c2f10e5e09ac0fd912d22120c52b68cca50bea3482b67c4e9088942c66418bed18d2035c0a490b0976705ac5d956cd80165162ab7c3830bd62f2c1c98ae50e5e0bc453681fb062a55bc41053c982164f22848c67b0d0a424481d55f58c6617ac5e585f114da5a6c34e91db15ca1cbc88182f1022e57d2b65cce11996103464054358d961184a1a56c9891e14e28e7c7372b82473a845c48f21155b1e5678b9114aa2e4c44b8b8ead8b0b2c16a893aad870ca41ce4f9fa9f63e7a32cc6570cb2021293fc053009e150c93f56c18eae150cb5f56ab89525aaab5ec6cf093e1452b3ec06f00d61662aa1c485091e142aa07c64b2a8535de350967c9ae30104a074d659aca35dc6b8835d04a608ba838c26720e10d3e3a283db069d5a3e2ef8b74a62f2cbcb4793172d795afe02780530b0d16164e587290b0926d64da89b3006116164cf858514394c5e5e285df2b862dd28bdcf930a864c5c8bd920ead7b5a3c5e296bb8bba2e72a46c71729195ae63af83030e455ad639a86490d915a3e59796b50f5e0fdc58683f913fa280454d968f02ee2f0c5c3872922b62b6c825c3852096298ab5ad6b5165d5ade2ed8b9cad6b27f45009486ad670d2410e51b7820646da19fc053067d521e0bb9486ad63571433f95b89eaf150c98b4f5382b247c270ccf531c3215747ab56afa7d61f1ca3650fd8d7643f2b56c6bf11d9432e2dd90caad571b3c28a56a98906119ab0bc2f10e56585ab53c6fd0f2d42ee09690baaabb1cdc3c78683095e557219ec1970679559e3c795670b6555a639b878f0a861d5cab495c4ad4b14fc3a186fead47515cafc563f8a92152c33b963eabbf178caef56a1816213aa447c5e30d32223c8875651a7d65944ac2569fabb243148e9524384d60f54476c8ed2d3e1bf4921569fa03e1bdc476532987ce4ca2b4ec6930f2d43f61f190fd042e438414e569b84b6082ab4cc30704ee0f02b4bcdd91d9206ec73148b784ce0b2c45b569584fe2f728cfc79f233e1b72b0ec3d91f4953fe1eb94448e0f024c01847018f1e53fa37dc7070e021beca20c3d5248a5874a208796ad2700bc0418442ad231cdc020803f06754b9639b92e5024648fc7d14fe5893e3f92b1fc4af09461832364c7550d92561cb1f862c9c2f385c2b08f50ac87127cb21506d918a41b4887568f876e4cb2b46c48708c957fe3c495fead1707a413d568789c606942735043ad0e410ab44c0e7055256625b7c3f32b4123a621795d911d22dbab43d0c52bb1572e1ed95caad0b16d47cb56838d8a142ab40c28b01b20a12b3fc45b0a1509f6336827cacfb099c7c2567b82d209ac1f683a6a4171d6c230917d241604cc82356798aba384294ec07d25393e06292849f0d8a448c2858f81268a563a87cd0f91de522e621788b923a5404e3ff88329f5b1e1417a8fad202551f61ea947ca05b1a442de842f205a5762a87c2cd053d40a681490caa05b40b4a8756778b7a410c862879ca3ef15048fb54678e8a519a825d04b22ed59d63638fcaab9b573490d56738d4e41529bcd4d120ed130e473889d10a909f613e84c28c874de432156718b8a3e5ab37c6cf0a1559b62428466acd703c41755029a05255fab34c10b2ccf02640be542589225092b32c2d520ad598e13894f6acc30b3c20941ed83da0df2b2fc1f520314c463a29310acbb0e14a22565b8e9a1eb2b2cc13b026a1d4496956578916010c02680e7210d047e0a680fd023d15d62ba850cacab127c29284e2aca7049c0d3560fa37e07ecb0788e4a16342c49d85651913a20fab27c0fb0f9d54f6a9e90e4ac9b12644595637a0324cf4316527b847649ea82ac79120a9555e23c9556a9ef1e3ca7b4fcb8f1e3f2a8e2c78f238954ee2f5953aa3a71cb48e955d98e525762ac7c6a72b1d410e3969042a8ef0c0ca3b51e18d3a478246cc5c7078e05dc1df87112c6e236295ec049257945ce1209172a1cf1a748f081fb21cd592e38a85aa8cdf46cc33756498b7a3e6ab23c239043559162478532ab0f1d54ac356438a4a142ab20c51709d158563509614ac7f4bbca48563da0fe3e5c899563b8d5255f2b1cc7c7074558de33b87a2a6831a4c8b74feb8f1a1d5c39185871fd6056c9a05635912a1efab19c83b2c5709bc1d150578d2a415a8b6d16d0f311d6e3ad962aac6312a42d9562f8cfe13aab16d235299e46562558510823f465408f527b83ca49ec100562b88c2161aa33c2f507ce519ab14c75b0d9a18b2b13c32b0361589608294a090fb178c217887c85ef17a417b87d0ac4702c425284e8ac431d6c2c1561f82aa04e239ec6a50c1b1cf4306561da48a2072143c267059a) (ReplayFast.packedGroup 6 0xb141198cbf1a6a348c5628c3d0aba2e3c4e889cd14aa2e440fd8a8f159e0e6c04282df20d925e63d98ac4928325e4512821712812b162f885eb247e2b14aa28cf90bd64e8c64b554599462b1656293cb8f421ed2562c7b50ef617ac2f683c92d8e1df45628d231a6a155c69b4ac587921df42f585ed2d8e2f1434186732a8a0b54b7484eb158a4f2cb758cd7199a155c66c56eb84ba5252b74d451033e5b8a9bed37d18415b9e9c28c8cadcb341467c855d18595b8eb728cd6ad2b4e3462f55f18d0a1c7cb754b919722085c5804b35a3c257c4a2e42c5858a1ecc59a53cb8bd62eec9e596d0acef1724275559984fe333466284bf2dc54f2e8e585f5097232828e5cbed097a3472836c67b0ce61bd466d85eb0be201ec077820b2dcd0bce3e0910e858b0bcc1624cc18aba2e2a654cbe919f212ec6804ca38ef634325b0cc57036631ca5a1cbdd18f209fc63a46ed81ca3eea1bccc5f18c2103462c42c58bd6328c65482c506f24eac38f870d166a4f14376833b168602940c68a67079647f45b08cc1179a438c5534cc19f221cac47394f1219e47845514b6195c22b9c539872729e12d0e654871f0e1a2cd465193c5058a0de4376833b275617ac2f683cb14ce33048e58c791922309c20483112d962b845718ae7075e0fd4887906d14e6239c0da86bb103641c2376d3ab007e068c0cf935914ce27fc34186731982472c66d8be30dda13a466984bd16c22d3c5a151cb881a5a5463a4c3f987e2ff40dd8c58a13f0954118506d98b6317c13f8bda934723947c8437999462cd48368ca9278a1c4c38f870d06f20f2cb48833b0312048c0cf913b2ade427a1bcc9a3058a328c59a83790dde31cc0dc8c8c86f34f14389871f075e2e641bc80712b31268e9e28ca3166a1a0c34285eb07ea47f48e891cb17324844515895f142e268c39586992cee2732848c71f0e1a0f2c0ca833aa0db1bbc68642c5858a49242fdc15720ed0b1616296e9278a1c4c38f85fb06f6055c0f0807d00f601c484845fb966a0b14b748ca90d0a1c3438f8337278a328c1e6836f20da0efc20182b927961bb42fd910512bd17ee33986830e3a17ec0c981970b6213a4b77c5071a1117ee386871f066e1c4c38e8719220604548a08ae7205e02c40cd85fb1a1141b6386871f066e17ac0b4817f22062904570895f15ce41b45cc8abcadd34f14389867b0d0a1c7c1bc837d02ae078403880e505825bac20142c599520b14342871f0e1a5bbc0ca818306765ba2b77c71f0e1a065419d83cb07ea234481d42c5a78a2cd4389867b0d061c7c33985ed0bde0df40ab81e100e203cc07280eb030606749ac86f5227604cca2182c4a7c33364652827f17e933066608c9304fe2f929bbcc9919c20c446174ca999522cd433d86732bea4e2c37a4ca9966a43d49758ca8a1eb1c4c38686ed0f0132a659a8ca319521bb4379936a99531bb46464ca38bda0bcc65190f517821c3431987130f0232a424787130e3e17ac2f8820b1fc201ec03f837d216e07849bb4ca98e2618cc3868781091e2cd437987130e3e17ac2f68fe106fa42dc5e093e1081a333c30b8ca8a7c332ac30b8ce4a1eb1c4c386863305e6328c3c092eb166a1c4c386863305e6328c37996ed0f02513c9b49385081a32442fa8ccc99475bb459a87130e1a18cc17987810cf619cc37a924902b6328c85b938b289e19ec3398633166a1bd49e286d50bda17c487a825104620b7c5058084a1eb4da431993a5068241dc87a50b78bda17bc2bb846699471c4c31982f30e1a1e0433d8673166a1bd4924815b2dda4f1436a83410bda17c403b807d010611ac2458485216e328c46581e127164da487ac24d274e4e140a78c8f009243d46508c9d01be185c32150f58bea079468e8d1b01be4f82647cc8f0bea32ca651c5eb0be2082c6519368a16f1a0c33985b509c64d642834ca3a16e17d46908d0f194633e285bcc9719323294651c19d08124e122fdc5b526b242da18dc48926f50c5687a910e85e70e4c9e38bc70efa0e0cb76910f15be1c9c34c8a6711ca209447390cf03f6328c2fd831506360bcc85e56ed8bd62eeaa30d17728c251b2b75cb99077d4926389871f0bda17c41bd88cb2491427eb44909ea70b4e1463a56e987820f2ab73cca704fe2fdab6dcbcd03f629ba85bd0b717615a8634186732d414f2e62b8c73038e306a9acc5f10bde5b6a5aec1510aa12d6e1788314966b4d641c98b350bd617b49e54ac58bd617b45ae8b5b112e2b12b72cc270aba3332b71c7a119b15b5e339870d0332066c3d153cb97762f0456f889714cd4dc60cd84e2a6b31ed4b7187a12dae4f2c9b896e126b2078463f56e38f6a19cc38687a3166a17ac2f68a6717762f0444b83c915bd5b862f585ed2dbf01f403d865aadbb1ac498f5013871e404c90a56d78bda17ac9b8825f214e01f41755371966a1c4c38687812dae4dc2b6dd35120c55b5e2f585ed177618d45e055458bd617b4aa253bd992233349d1c5f517754dc69de8cef194e5b5c9b88c8d02ca41dc66d8aa51836336c0698045048a19ec34282c305820dbc0f08c5700fa03cc075814526f634c45fb8d23274a09fc9d1537199de4ef4653824506821c4c38f85ed0be2053c9b5840905c6346414788cb06fa32fc0f28219100a20bc1c7830d20064dc2b6bd6d728465b669b58c8cadaf))))) (q (q (q (ReplayFast.packedGroup 6 0x212416d8bbb0f82443cb6d42f382ca41da101c2f70202290408f87130e3e17ac38687b50de61bbc3c083cb289e0bccb48820285e7286c517899112461c9ca9e4203a716047c38f870d06761a0c2f5867303465a1c9ac85071a6e5b445dd4101858a0bcc1018a7b02021002101c2030203040417b82db87862b7a101c2f714820bcc08085f7058a047c4a082db04060e2451d42db8c66047c389870d14de4e9a101c71f023e2b841e58a73058a250431987130bd61c341018a690f02513c9de42038c66047c389870d0f02513c0ca86330bd63a6cb738c7918ea320c50c847905b6080c16a82d324390b6e40187fb11621f2416d864495c35a444af4a69881a037412581db14d20f2c539c11f058a1c7c3868941067529bea27878094d31c4c319811f0e1a1e04a2786850cf644bc08f86830ce6338c23c81a3033e06244ff935909d62f946308b4f0116233425f80090fb1288e62081c717fd2506342867b0bda25022fbca4102022b9c342867b05e60bdc16285ed078617dc4a0cfb9214517de17b8a4102022b9c1e1811f058a424420096ca8203290408f85eb0be20c340808bcd041e250453741018bee040408f838519dd17de3898101023e1c343c082ef070a5bb488788e5104a4d7ca278ce282030bcc162863314f629cc186937f0c661de4395878305de0bdc08f85eb075e0e145118c61192633ac5708a690d32443c47388e5219e20948d985f7062e040485e4ae183f62eea551c03f0be217bc04c8105006129ee33d8685057e29ac68c4a73870a047c1628a3b88023382179c2f305ee29ec1e18a3b0bd62a8c08f85f1041e25045394a7b85e6290455385eb15461c9c53d953d1475290617b83c9023e290467082f7058a458a55ed6e12931290617b85ed14820e145714a418bd60e141e38a4094d717b42f8825504650bde17b8cf294832af45208ae121ca1ecc41f8ae5113a4c3a17bc11f19be29ac5e482f7220a57c217bc2c5023e0bdc66f8a6b12be57c217bc71f19be17b438682f697930b142004a6b809e01446514a2d88020b1a17bc33706723ee48db8ca285e70b1414782f307fe33cc2f685f1058a0a3c11b82f307fe32c410b811f19c20e1457182f707922f3a17bc5ed058a17c4147823705e60ffc65885eb042e2f24a358a2c85e7303417b938b05e6085c511c5ed0bd62f2438f8685077e047c1e18ae314d625061c281fb19250bce38f868505ee0efc60682c90bda17c4162828f046e047c2f58cab070a0f1c1e18a4115c62b8457382670d760a74179881885ef17b42f882c5051e08dc17b828f058a17b44a0821714462e62606c28f023e0b14657906d080a5b2c665932f052e3032836c2c5051e1a1438f8405078132be2f685f1058a0a3c11b82f6994731341a48cae945b2cb410b8a7a941319ec341850a8acb0204041839c867b4f3c61e411f867a047c1628a090102020c1ce85eb0bde331c222433d823e17ac2f784450ef60b144bc85ed067a2f3c08f8a090912120458b87b5289e32ec235807d0daa28b44e690dd096215947dd8b14962f4e246924b15a3063212504d37b023d0cf608f944f023e17ac9a2833c91bb237423f847d1a5923769128d34867b1ed419e88dd0592097408f8383058a282458a839c941317b42f58bc9058a2c5c3428315079a0f3c8e88b2c91bb047c3bd867b0ce60c6c37a433d8f6a047c16289790ef632ec651833d11ba0c6c9c448dd88e2012c36a82c512f21dec4e690dd023e19ec341871f0bd619cc2f7870d0a2e1bd412e937b01020e7422284b109d215947de91828acb054406f8a0921250cf683685cb0cf619cc3bd87b5023e4dcc37a825d058a25e436a938926f602041ce906d0b6a11c402589cd21ba10a438f85eb0e1a12c42b29183033a0cf22b2c8dd01be28242b253738bd617bc9b953899a62185c65c518398ee185c646506d823e17ac2f7906d217312c4222506d8b8a2d62651c7b50daa328c08f80430bd617bc222906d0b8a047c9bd84891a4a17bc2f584450086328c83684dd17de036c2da84b1139a327401c82c512f232d4024877b1a5611fc86e8429171615963948bbb1762148c8c1854110e223943e68879029a1592836cd2926b2330685c8b8a997f037c7ff4ca3823e2f4e037937a962b02049bd4ac58be217ac10542f7880a32c208fc2f7023e28961939388823f17ac08f8bba93a311e423f8d1e8ab7057cb61411f823e0b144bc8c8f0ab6153c30b85ed178125e62f685f1267d156e38e8ac505ee047c4bc86830ab6571c2e585072da1156e34186730bda17bcb4384830a4a11922a7cd1b0bea327217bc11f144a4e5c4e88ac50f661df408f86d5058a17ac2f68cf908f22f4c64b8d05048e17d42a7855b0aae2f2458a8bcd0c8a1e643a488ad11ca237c3fd91b305ee0bbc1004b91a0c6141a512c77d023e2734b7289d18bd62e3c9d48cf8939b17ac2f8923e85bf2fb45f9855d17ad047e3be877b1a460b1469a811f05be020465196c3198230f208fc77b1a1a1dec1298cbf0092097466d8259194e08e46918d3508ee00ec2f589cd187a15745c78a5503f60b4c13f811f17ee063463949cd84a632fc024825d19b60964653823908ee0ca48018195033e068c62b8c8d17ee34dc0a380dd04fe12fc7e342df8ef60b1416f815f2d86343216fc77b0be217ac1058ca70bda) (ReplayFast.packedGroup 6 0x1c3f3804f0432338c0a585eb0be2001464d8041279231a407e811b061a083a002c0070fce148466682dd1a3a0e2417b804f0432338c0a5803706224f9408d8c69000a00449e487c9007a1fec5f6827f03f91486027821919c6052c9c58c9b06224f9408d8c6901f24f2403992cd2ade04d21c4c21919c6033407080d501b6037c6668c0f17da320c2fd809119660aa4061400785ba28ec00340a984a20aa481d400785ba347417b821919c6052c01b87130e1a416c0258d1b000e12142438780800f00dc16e8d1d05ee0864671814b20b6012c68d8007000a000c3ff87db10c217b42f7846508ce42dc27785671a3e4f7429085591a420e2496b80a919362fb49c5819b0bef06949d54389808a303c0248cb305aa5a2466642f788d611ec237882f1a3d0b7610c8ce30296045c01b871f0e1a0b7417b8c6901fa17dc186833b02364e2c3f38ccd1282303c02280d320b6103464180f303c205940ab83889283086408b871f0e1a17dc19d938b199a338c2f585f101d2103464181e100fe082a2fbc21919c6250464185f71282320c10c8ce3143627446074a1b8812286c6874a69855a0b8a4e8c94119060bdc0da8c689283086467180f3128217ec659811f249226460ab81e0928328bc64d82f718d203f410c8ce30296264408d87e70fb633344a08bed04fe2742517c5eb0be2083a4e8c08b01b202a24c8c21919c617ac2f887ef8622083c64d42f799f228bc10c8ce30bda17c4204840d1a1e333437988cb19660bdc322c28f05c50b762f585ed047209341248d23199a1bc4248865a84330b746668a69190603740a489d10c8a00dc3bd8d2304960864627899120b622143be8d1f0fde3484537c5590b251fbe0c88cf88433274410c87e3050233e40c88d210ab21fba534ca7b13a128be0c18c8294470ab48b042dd94e60b724e8c2190fae31a44e88bed145e288c6664a2f81b228bc9d74a23944648e46414a2398d227445f682dd04321f5c9d88a2f14e633324e8c94113a11916024864512f232ca4e8cc83124706e463442dd806e288c65980491476248c666823d14de320c0a482dd051e0a5c60793b313a229bc5118cb31246333411e804914d200dc5f68a2f216127464918ccd144632cc01b8049147608f45378c830292347416e8297181e0a3c4e8914f09de48dc3f742dd9a3a274453482dd145e33e45f686830ce65a1c0c6923518d206d46074a6f9246333410c8a3b0fae1a0c3398a6f17da0604b6b819b1a42138c5c84a6f814a28bc9d780af18d2472c0c28d20945f17ac2f8827f14dd248e571892315c2320a491c923181e07046878a2f036a313c6db8c6895c7248c6078cf9031a31a40cc81b5190528663418673034a138c91a4923944632cc51d8ae314d2248c641814914312d3e8e58ae78322348250ccc9b0476039c12e82e124260bac1478d0f14321ec41ed810095c70974562492392462b8667c8bed043228ec3eb8183033a31a469091cb285528ee68e80d501b6037c6078bed1246320a511ca691a3a094c81d8a2301c2035466682a9181d288e511897906c6313c07d81410c8a0d0401b8a3b228d288e129903b12f20d746878363189e2b8466682a914452b862f5824319363fe41938cf8843308644bc836306ba313c0eb8d0e871311ac389871f0e3217b43868d1f08e24e041c44a6994d2347210cc219189e072c0df8c69190629ee0c18cf894d311ec9d2877f1a3d274636c8a68843332cc10c8ccd047a056402480370ef6348c4c889d10f92033406e81e1190527460a687ef8efa347a10cc25d02b208646598049006e1dec4e88d23073a1df41208d1f029a1f243f78d1d14e71bccb7547ef8e3e17ac2f8870d01be036c6418bed28a63ef210cccb3100e0d043f7835f0ef6348c1208a73043207949e38c9a94e7343c389867b0f5a0f7c0804a6fa47e326a534c77b1a45290664d938b19991fbe1a087ef189e050407d812f1477159c2f685ef0ad615bc68f966d1a3528be12e81d52426303a511c1d3181d1916024804719660d8c62745fb8bf641dc1c187130e1a05943c045fb81e20bdc147825f0dde0ba217bc2f7027e053c83b8c8285ef0bdc2fd8645047e4e2c50cc04919364e9c0f291568bf717ec1a08349236e313a322c5eb0bda11ac32289d1189e11ac69193a508e603d43798d1b0a72140c0ea8c0e8bf70e0c9c585fb0692313c6188c9b03ca1c340a5939b047e012438982f713a21ef4402821b0406348c30b8d1b143212143c04a198bda17bc23390b70ace154468f49d18bd617b423589910c8a348a4c8c46b13a211cc417d0b71a3517ee618814b047e326c0f2831104322014417838e868b03ec8a242f79432326c0f28991199a288c1a28c83100a0bdc2fd8c4e868b0d1460780d51a3a288c64180cd0de64a7a1a2ca23190620bc50c8c9b00b208fc5178d0f068a0e3c67c8311032a30c2517c2ad26f1288e20480d101be343c6078d1d14370ab437982e294334e2c666899181ba03646418bed1283066467c49238d0619cc9b892348c8b097c377865a8bef10346664389a286346a17bc23f06920862162ca23036606d45fd410182020f641628b1085b730a42068c2684071bbc55e4101858a0404588411f8bda17c4128823282030bdc1018101070a0b6a080c5eb05ee2904080820327160b2408f840f1926)) (q (ReplayFast.packedGroup 6 0x2f4002831b26e634c406f815111ba17ac2f78d2b009627ec5fb80350f9201943eb887526f6111403e84b10156222428e8087042a306a4fdc005063627e62f585ef27391f3e07e87ce924730dc0c58c6c8fdf1fbc00246378bd617b431b470784c2417231bd0f50cb50d365ef939717c90b7602782dc863700142f585ef2896001418d834c8897037406b8be2869b02f41a688cb147600144918ac511ba29042258c1b1a6a329c66d804502a200e4121905b110a102c2c88d190376159c90f8c56889719ec3398a410dea00144918ac5069a02f446588dd0d0617ac2f689f926f612042878a7b15462ef45db89fb0c6e2b2422587071821112e27a844b16ba305a564cd251a5a112c5ae4aa3919617b45518d251a5a328466981510072091c2a882d508962982551c6d9180a13d46674a7b8bd617b45b88b730c6a2dd2520c00517a60014491834d008619ec341935926f601f424082eb0a1e27363d895a49283012c0248cb48ab729245aa8ac316a2225c5a9434d800a1fbc2ad867b0d060d322adc55b0009248e041937a9197037c9df437b8e261c7c2f685f1046208cc15c837a8ab70c6c4a0434d8a16493205ec923017a00142f585ef17fe512c18d8c8d139a31d41238039009a010c2f685f1190e11f4465944f19120d3463c8bb3148203842ad87fd27ea3104081902f01222d0c53d8253276d29ee63b921511ab0c34801455b81c221c42f585ef2172148a1a6d44f0e261c343c088cb009a17bc2f88043190e0d3406d8bdd012200c40818c41289e32244e68c75015231dc0f280e7191a11f412e8fe7090232142b69172869b273463a80a918ee079407388cb289e322408b8c8d190e11f41238039009a010c342871f0be217bc46a8bdd012200c40818c41028e4af41a683410692320463d82ad04ba156c17483bf14df1ec420048d598ee012462c8c8d190e11f463a8247007217ac2f7808b11aa1f243eb8fe308892356a278c8902a6051c63d8c4120060ca463f48cb991a321c23e8c2111962f7406d88d514de052c0a68c7b2cae3222537c9cd18ea02a463b81e5009232341238039008617ac2f787c90fae29bc62c90b9285529be0548c7701ce013404c93c918824af41a68a231901235664388cb17ba036c6108c8d08fa273463a824700720134021867b0ce62ecc37a8b43123623549e48c41028217ac2f790b91f8d235648d8bdd184231649d787d911aa1f32465cc21119623560a68a7a919701342f785f10086024401880f91842321c64689cd18ea1c7c2f58a6f01c231e40548c7703ca4ecc1478a8727922354551811b0fc2201496188ca95470c349ae8c7f28a21ecc1e54a878e3a1c7c08a8a83831a31fa537c5ef0bd6111464689cd18ea091c01c8c8708fa2a0c82d888509ba513c6458c2108fa29bc6444a838bd6012c4654a7ba89e3222520c7130e1a16243c049cd939a2902535c2611fcd02f600285ed017a13bc7fd937b09121c1a50dc69d2231252627795a4817b00142f580bd1246232e9a28c84817b001405e8a1b0636232c0c981971281232eacf831b1a6211cc34184490cf602dc28786850bda232c689894914d629ec58b8cb9058e0a6c5424a7b823e0d8c0e98c5294d7344c69880b70cf61a142f586730bda1bd466982c305322a0c5428635150d25266898683089219ec05b850f19d225242038cd2929333a461b80430e261c7c2f6870d2716328419d8311159225249c482510f02122c84e48cb986e1a0c33d80b70a1e1c7c2f685f10e1a29ac4658b17247233a49c58ca106760c445644a6b806e34c402280b719a64eb41258a41289e34b40a687cd0fb229ac51787cf18a603e40fc4a6b8bd617bc2ac84451a5e12c426e888917e12906a278a3b8e261c343c04a2f8282593a430c5eb0bda218250dc31b190d218637890a68a3f0d8c4bc40bd800a11bc43089231916567c28b80d50bd617bc9bd8445096213745ee808901561f543ee87df10ea02f428f828f0daa4a3c5d94923800a4a749bd48618a2e11bc06a8045000a19cc2da81cf124625040c08193183e2184b11937b008617ac2f885ef00de020c246848b0062082c6398c6f01f2316c0a68559048e1f3a4a0c6830bd619cc2f796ce92473164491894093a31b5432d494181aa2f7404484bd2141248e3ed81d5188121862f585ef088920be34c872720891fbe2f593448fdb055c8f847db809e042c19c470789ee13ec69245fb890a42da002c5fb1906248c2fd8c83000a30c408b81c3181d17ee0028c31032a33e210cc5b10d0619cc38682188a4348cc5df4219832606542758218871301348de42f78de64aba16ec103205d08663d18506822f013455140078bda17bcb544005800a08646718249048a2902002c2dd0432338c0a58005189e03ec08b811b1476001a08bc21919c617ac2f8830d0fdd001e07d80471a3a0864671814b006e17b42f787e10fce1fb482d846b274a11bc68d84670ace04bc1a0834914d632ca002c2dd1a3a0864671814b006e013c17b80070fce0e240028c0f008a1f243eb811719360c449f2811b18d203e419c8bed1112472c5738cf8867317c42f7803d0e0d045e16e8d1d071200dc17b821919c6052c0028c0f008a1f243eb80070fce013c08b871f0be217bc3868041145e0c3419c811b01f203f40188c6901262fb45a78888800b) (q (ReplayFast.packedGroup 6 0x302c05382190a9e160c4fc8199033603541b883331a090dc60e38c6c866717c42f59453000a4e0400387ef06e230ec611938f187a155c199437199fa03ec1b849f98896232e1628c588b07112c0c08a828a9f029c225871d0e3e0e2408a8181150d0866225821918f2322461080d301c203ec5ff8c8710ae32141b8c56d0a9d0866053871d0e3e060408a838906e2160c60b856d0431160e2b380d501a6334c66b80070ada333a10ccc05182208649d6437180ba0dc40698bf901f6153c60b4389807a17c42f783888a9f0174002855d27b90dc6002842919ae309cb71811781f64f72053c44b00b20014214811701b2160c4659381000e0dc46678c79188e335c2b6854f032e309cb7180fb2536029c527454f800a10a4341867309d60b7c66c43719196160c9c080070896033400284290bd617b43f789f906e20d0408f8fbb188232246468b15190a15b42a7437193f2045c067844b019a0dc40548fbb17fd0dc64fc88cb0fde160c9c080070896016402e805b019a00144fd8fbb191231dc58a8c85083215b4228837110c600449ef49fb93f2112c0668fbb188127e646587ef0b0628ea465c583022e036406780db08960334002871f0e1a321c6298c1519a634b40548cb91f7633a4924834903c2057461b938b0676157465083111559160e2c1811701b6112c643887582ca21d22c1c0cd2546160a3fac005085217d464793690692310a2c1c11701b2033c2258bff18f2215c22587ef01522c546468c851882001421487130e3a17ac2f685870ade153e5d1938b27090b7e25f8557167108669c08006822f112c5ee800508521a0c38e8117032e05fc10c8bf4822f045c5f78bd908962f7402e80cd0e261c7416f92a30b050b7e5eb80fb000a10a4389871f0e3217b43869143090a0b7c5f9856b27b9045e5ec811717ae03ec2a787f503aa2f523fac56f000a10642258bdd00b20174066932f21b213bc22681d710ca2fac3fa82b9025e2f841a48fbb17c921d606681e0822f112c5ee811717aa05fc0e78bda822f2f6408b854f83962f6a225c0d70a9e112c0df8bd88897035c2a7844b27421fbc5fb80d117aa02a45f0885717de185c465804d279221d2465c0050bd617b40208a0f0bea2f7a43ac0d70a9e06e45ed454f81be153c00288cb08522864680454f8a9e112c3b9c7ef14e628ea2a7c0d10a9e1dcc608800508961fbc60d85f10bd6514c60085f5007a03342f6848f10ea2fec4388c030c2e28448439249180e0d245894875891e21d400280d10a9e1dcc608841908961fbc60d85f10bd6514c60085f5007a0334027815b010a0944601861712462164aab84b126cd248e02e805b112a190243ac54f0ee619ec341851490e3014408f908724911dce002844b0fde03442a78c1b0be217aca298c010bea001c241877310e21bcc9564871800a17ac60c8f9710e21f6c85b8bfd182e167c2ab8b8090e306fc5fd454f8a9e215e28187728a9f19cc2258871031a1c340c787a3000a01349ad871d0d0616ac3ed803d012240bc07c80a90fde17c42f594530e2617b42c3887509de237442b854f183a308c6128c330bea185c2b78ba290af06fc62a454f80b2017400285eb0ac204743f087e710ba215c2a78b81171a16ec21c454f800a10a42a793fb191d23760df8c5690eb112c048906490e30244225887120c91dce2f685ef0ee521c622587ef10e206e463948718be2112c2f59453012213bc28180cd037202a400287130cf61a1438f85ed18ba316c63593fb03ca218430b88630f5a0f046338b2d101204041f592c290c30ab406147ef89222182225c0dd089606fc62387db0372317a3eec2390496091c3f745fd8fae1f8cb6680aa8637035c04b9201285502f6237905a800b0014a2780052b3e02f210ac5eb0be24e4ca2990dc817b085418d8241147602f42fe82150636091c51d851f0fb91fbe2f585f1041632423eec97906ba02f49e38c99037a310a2fec5fd272631140d98c5d037606f46018523196117f628f93930a3e4e2c86e431b842a08e451d85eb0be2082c18d452381ce288a18dc0bd21ba25e41ae83631a3206f462b4215800a0c6c9b988dd017a17ac2f782151a5a34d406f85fd273a4dec2228bf3031601f404184b118de50ac3ee88750a461b5436c82eb19ad17f610a87ef1a4e02f4002831b26e634b406f8d3511ba17ac2f793b9187200dc94887d910e2111425884dd0a3a2fcc2778aa2869b17f43e44215800a17ac2f790b9000a0c6c9b980bd0bd617bc4fd831b000a4dcc46e8a3b042a1fbc53d8a41017a05441c18ae113f20d3456487c900ca1f5c43a942b124630cc0c58c6a92474dcc571937b1246062c03e80830a461b5436c82eb18bd2b8e2778c37183e148c27a86d917f2436c6134ac9948202f40a88383069a019443a8ac893f327e40024ae1863600149b988dd147608543f78a7b09de290405e81510bd617bc01b87c900ca1f5c43a8aa3273a2b26002937317e22fbc29184f50daa1b645ea8be301ce09741754aa386360014a1580ab1112021c9bd807d018a2ff40c88c0a94f7290405e8151070600149b980430bd617bc9bd844500de13749d0834d0f9201943eb88750a3a34945f8942b18da02ac4448001182a15b49e48c52869b00dc01c8035069a2f5a520c9410a3e31424fdd39d2741085600285eb268a) (ReplayFast.packedGroup 6 0x1f04aec860b0cd6010c3058729094648442da89a90f3919ae887899a8ccb010c305910d141d186e3a2872906a60f6c2eb89330d7e56844844585885e16f45c6444d9426160c4cf4353921a113486f89c1149e0d4c3968729137216144ef8a1105f62d3cb4883830c2516162268a4f21be26e41ed931320d21acc45f8b4f0f261ecc5094353889a437c527861b05f6442c486861b0cd6243430d82ed089a0bec332835321be01c401f8041008601d43d982eb0dfe0b5443888fd1372161419a8f190ef617d479148fd8cca1134527803f0082184c1c18ae68dff11343d990df149e1bfc474d31312e919ae176844d05f6199486f89c1149e1acc35e86b90dfe5a94335896912ea259483789728dff0bec3d9898c8cd7293c3a286bd0d660bb422682fb0cca2704b5286ff0a8223a43d9866b13b523a652786b90d661ecc50e466b8e42437c3d989b32c0227a2332c353089a437c4e08a4f12ee263c57893132d4a1acc35e86b913ba289c4db906f1441186e4868353089a1cdc4e08a4f2b8216143a283db22020f244c7826b0cd64c4c17a8fad0d725a942a08a2113ba47144f5461387b60b5484494848bb3010402186ab0c25161622690df079225da1a9c44d21be45dc46f88eb109a186c1a985850bb255cc4b045d9889a5a441c18537149e0f54a9088c48b0b113486f89c1149e0bb417d896107aa57f21a9c61b0d421134527874507b654f4b0895a1208a4c5c35e83530b0a0bec596906f12f916162a187510e6e570438086832b8d0d4e527874507b65684332953d2c22186c8bb93170d42411447388a9113a1614472882d089a23a41a985d913a90d4e226835304264434ab98b2c91d32704527878505da0bec467853f13010d4e52783db0e8a11344e0969107060d4cab98989130225ec2b588e88c37186c350844d21be1cdc527801b003e25ac3a283db2a7a5844ad09045130627a435e89e70f220bec4d585ed0e9e1c8c837854c8b0b113439b80410086182c2c2461b8bae293a2e9c6b30db91136226890c8aab1ecc48e444d80e601c403a8077089a186c4a888fd03f6270439685e3149e01cc03a839d0aaa24142e98962920b2704b4f87b312ed174e01e80432b1e2ce44b285d312d515564e08a4f0f0a00fc02080430aa923f64a8861b03f621c44e0872d0bc6293c3c2807300e200fc020804300ea01dc226839d12ea15563a28385234637fc2aa8eee90e3270452787a500e200fc020804300ea1b5416a82eb1dd23b946fe856127963bb230dc9c1149e0104021861b12ae200c30587350c2225744ad863311fa1ca4359931e8c37186c48989c10e62293c03980710082010c03a807710061cd430886130d5619245178905122a24742de8b1710e1186e527861b13de200c5a7946f170225da3c9ca4f0082010c40187350c222d3c3198ba28c3701040218f9111ce22a444e8b5d0c361cd42c2c6130d56161230dcb5d149e01cc038807500ee284ca37861a8b0b1e4c4e08a4f0082010c35785850e6a18442de86331746267a5aec07300e2010c03a80770c162d7430dc44d12e1161633c86710f26293c0388041008601d417586af0e6a184432486331746161450e83cd21e2186a5d1c6b320612e368df90c51f152e0603a807300e201dc2264b5d949e0f6c3508f910e562394822882d141e0d3c109910c969f010c50a860b144d28be02189130c1624624e9c047145d210e3d288430bba274a59cc03d0086128c2e293d4962f11348834b13878e2512573c3c906692b8e8fe830120a208b43ae8f789447288c2754ae18d1e1a64349957d14252b26349879a955b072c6c54aa3879606c2541ce79240e3902527ca0b13822a0c3a68a4e95071ebc5414a8783223e4a541ca0329b61ca44b6953d121929ee3949510949f47544c24a23893e14e2508c3c521fd27ee0a78e0c93f31d5c91849df9312200c4c749b992e2200c4bb49a98d321a8448948b58bc622d4406912c8b071aac2c145d9807a010cac785d9135d232eafb91e08b071cd4abe444d8b06113404288cb1351269e4d385df0bb6277a4d3c9b90bba269a4f6c75f0e6e0be438049ad8b7a57a24a6c42f1f15232ea6d894d119617744ea90df0a863e4c7cb89510e62171c4d69327132d26b650185b502d21a7c0bb898507da0bc4b0983a4935311344e08084929b282c2ef89ae8b07113404285830bae232ea6d8a0a90e31a4c3ca48438bae17444ef48038e7258ea2c1d4db13da17742ef89d31356160c401834b1305200e1f6884310062532421c3c90a9d200e484905113ce1ff6421945c8b0727aca6d89ed20a2279c86f894d137a1cc448486a121ed153e39b82f92b811136a6d8a0d089a153c2ee85df1351153e029804f0ebe161c2a185d70bbe26b2226c053009a3ea425483898bae278a056c0d904fe4fa440187fd108a1f64aab800f01590dc620c806510ca49a4226433da5ae0cce92a93e484330c4470d40a78896029c10c8c410332313210cc0a7089608640c9819f18fd08660538583014e112c38e871f022a0e24465871d0e3e045410c80a7007a0164066868303360664b6b85b1066603540698371091e153c3f78871067a071c638433d800a10a42f685210a0e12c4b50902f00a60cf4029800501f6158494d8cfc8a9f071c62f43338712072c5fe4219814e153c2c189f90332)))) (q (q (ReplayFast.packedGroup 6 0x21342aa840f070a24d44b6945f265626122aac35307ba24d22a7c9fd00e700cc03987b112bd12d63ac83f721a101ce134803300e61ec451540738086182c019835300e601c403a80770f6224fc84689210e565182259c3532d8a0b3c47d426d84de43f2134c7af00cd086639791d68233086479d4067941600ce01990df121a019c25a826f073e153c167826d10061afc34b90af25fa203445f8495291655fc2598517023209a44cd4119807a010c35684e6806712d41cf80670a9e0b3c1ef835300e201d408c82e904da200c35f80330f4a010402183ff1dce3c942aa88bf0c1e244c98989b88c1f1a442fa95848aab12d403386bf1ef642bc33544b580ce153c16783df06a601c403a811905d209b435f80330f4a010402184b51422437c4ef890307fe25847738f25209217d481944b5921a153c34b806704ce0b3c1a9807100ea0464174826d0d7e1e1401e8041008615547728d671e32330c30781fb0bea520c24a84b5128e1ab4b3b460f84da200c4f7455584da00cc3078555078e277a307cb1304d915562a7869700ce099c167835300e201d408c82e904da1afc3c2803d0082010c0fd88b51abe3ba424a87a10f3e12d427589968a9f0d4c038807502320ba4136880300ce1afc3c2803d0082010c509854f131a28444ad891904ce1a740fd96c51abe3ba477288b50f421e7c25a849509d6267a2a7c26d1006046450980670a9e256cb5789188a9f046403386bf21be23a448c442b8d220f7c35f9061204e410214ec041008655f4308868f290109b608c87a50f6909a603382670d7e251c4bd912d07d61e9c40641198066019c13483df0232099c35f82cb04da56dc47a881b053a1ecc109895d221a437c510821712ed09b613480330e8a1ecc876897684d3046403383df0d7e00cc13487410f661b545108b4f221a51b4109880d102e434a134c06702321b5401995b711ea204ca3687b3169d0466019855480cf00cc1a9893d0f66019c1a98033127a24ec35988fb02320f1449493130c3504661a9806711f624ec3598737007e01042a78fa3124e4c4c494406786a600cc49e80670f6624ea033c353125e1b541a98925006624f4401893700e200fc020804300ea0ba447d81fb05aa3ba47728dfd0f421584776403386a6019c359861310721cf4307892f21be24941a988fb1f22239c44e8813219e23e403886d500ea0b94349803f007a00cc02082d5263e2b4c3c9863304da09a4421893703f63e2c6af8dfd085650b408c955a8c1f1cf430787950786153a421c0410086549a3cac7950bae27823cac90d00ce2544a3186930d660b3430988390f2a16d4b0688e7113a1b7c28b807300e200f4021807500ee128c27386ab212d1e5601e80432a7e13b2307c6131072019c349860f0f2a445c481479586a623ec307c0670d261acc1a9860f125209ac87d88ec8f270d4c02080430dba44b43199527126d183e39e86131072019c34986b30082010c88982cd21be25143cb946311ce262444e86ab2902183a39ec6131072019c39e879512020b3c3c948398e4a1ca439385d9138d1e56033873d059a099c30986930d6600f4021879307be45dc56995a1208a239c28b873f12e64b2ca7547938c26019c34986b3007a010c82483f111ea461444e85b5293a1b7a39ec0670d660d4c497892711f61ca43a28b6e8cd70d4c47d90491201184e39e83df0cd6019c3ca879305f65a441c188390e52259c30989069073019c359943925e624023c9c7930f2a019c4c989630e5258423cac99721be1e4e033879311e21f04aec928b12951e4e39e80670f4a408482086f70e861e4c4dd89d90b7a210c349835300e2006406189a70d964d0c28b90288f2719ac2eb85df0f2627244de89a50bda45ea3c9c79313ce26ac8f186330c92410c4f2479393ee19ac2f6917b135d1cf633580670d260d4c495892f0e5257642de88df1ef60f843ca902112721d0c2f689310bae177c499917b125919ae1a9873d125624bc49495d911be3dec335892521f60d4c49795d911be14dc438473d80ce1a4c37f873d10720f7c033897f2bb2237c7bd88e7113a1ca4349879520422cb43a18981059e215482b863323c625f239ec0670d2625ec37fc3eb0f2519ae1a9806712524ca430dd0df124d019e33580430c16186c1a9892f0c36241c033861b11fa271c13386bf0dfe186c3c2910f111e239c86794f1096a3e2c4a540678dfe12c430d806722020d4c4978907138e286c4bf406780ce006c00c801f0e7923f6395894a91a71b0ca0746ff8dfe186c483479384de5ab237fc61b0dfe1cdc4c985d9138e1c9c1a9892f05960f7c889831512fe0e0c17d96908dff1a8430d83530cd624bc4a586bf0e560f7c8bb881d11be1d0c7bd86ff137519ae4e5861b8cd6186c3c98353124e0f7c03a801d045e010c305910d12e220bc4b94871a8ba23ea3c9c353007a010c30590df10e2237c7bd8793126e24942ef892d2b1e24ac2c288fa90e3010c305910f13dd1e4e37f95b70e86275237fc6ff0e8256da37fc5df13ee41bc4d7466b8c360d4c49d89750cd6237c29b90df12b61bfc98b85d713d11bfe1f588d28cd7186c4ba90df12b63e4448c461b86a6186c49d86bf07e21d1439495a11231186e30d872906a601d400e8341045e443449c86b90e8a0f6cad088fa8c37186c021904911e2) (ReplayFast.packedGroup 6 0x3f3a4a8c0191fa9252e00c8fc8806300640184085803202124a4cf1d1e3613d46e5494788da0dc24a2c78d2ba124fe38e87150e361c3cb0144698a92150c234493d8032123c83a493b89a64ffa49cc69f205102f602580bc8bfb035c2fe493785f6473a49ac7831aed24ce390948c8cc71a6c5b5427d8cc609f2498c02b25c924be395960e83ef513c0fb4637892218da496c72b16b524ae3d28948925317c4b5c48b98d3622e2493c69b2605249639b8fbe80e312ac03840438e6e010a430c0e710c124861fa8ae2923b1514b024919860a55b21c8c7370721245639b919892271cdc77f490d8e6e4bda19bc737066d242639b9272920f19b4b03490587d253e243ec72d10f9240e239917292030f0c8c348fd881a3f0a47dd37b1fa123e639b8fb291d31a94a1d48cb8d2e4c2236bc7870dad22d63c79472911f54b4a84487187b641a2436c6832899210e01d940280370064249825f2139000e25d80090fb202ac001800f003520e620f944a904f18948a1480386c6457205ec0df01790f1625d83c48f9f1f0441d82f12512198c1d147958e8651023c9c019290d1b6e02680530a1a1b6a3bbc73320451dae1e385128e7b1ccc3d146db8db62832378cd5d1dbe12ec76c46db8bbe26c2360c6a9250519ae3bc91268ccb01ac03481e08c370dac39146138216531219ec1e506790cee39b833a8bb31dc43b292d28b0744d406480c50a7214cc04d86c72319155600c9424869b00d41a6454f806a036c3e544fd84b20cac99192b4898700d406787bc83ef058424585990eee1dac3bf81f7063e4ad42a287f0896f0e5491d44b38ea61e02226c0191f6a1bc47b642f7891e0bda1e2c0d728550ea601b80351a7d0c5618a965a86a750a418ac2b91f510c4e04c8f7e85cb0a6414b8f0c853b374c6e482951bb90a4e34b954c84d32e3c1788077171e07ec34e863304d25abc5478293104e204ca3487b317250a4e5c7872f061a48f458092850f665b1a134cb8f0d3a2e544e7928904d60bc40fd872f0d3a239c47288df219e204c41285371f160a14b408b5b06320ea423c824902961f3a03bc72f04d6232c8738407166901d6135951680e705648b3965880e309d406080a280cf146458f4043878a3e8a020c6cd0b1a52c499e94a4807b1a94328926a8067006402790c2803f3d746bc84bb1eb5007639485b9229a525a00dc03b097611d48b240198066006439b83530082010c00e89290036249c01e893725661844352801f11f624ec8728649107e24e444e86b1053900f60198353003a24a400d89270aaa1c9ca9e88fa803b09a400e801f07a2155413780190e6e2b8403b910f0f2e1bf4394962b107e22744e589c70d6e0a7200ec01d0066240a00ec3dd00e20d4c165855500ce00cc00c801d00ea01cc4c48727062a0e0cb4882f9045e09a44c686b7263e18cca73803c84d31ec4033407380e2099c165855500320d4c00e807500e601dc8878a1321be08bc4b8826d0cc901de00c88df11d614dc42683a3081e0bb41c1969080e7099c2aa86a1003201cc97987970706237cb48853705da0e8a039c0710aaa1ca439389c680e301cc1e8807080e7010402180190e6e184431992b30d4a176413382cb0aaa1a840198783131a25ec35b829d263e230437c87c1101e35dc25b879a80e30104021801925661a9416585550d4201c4039953d0f2e25d447582f9109a4dd4b4840738082010c00c87370c2218cc95986a50dfa58ac41f90df0c9222a44ba9115143901c6020804300321cdc30886330596155435b829d263e230437e96328067440400c401f86a65b1425989188037437c00cc26906a601c400c804100ea01cc4a8854f018e00cc17480770c66006c49e8a27136e268442182cf142a0a4c48e401b8066265c4868353126a01dc319884312a2006ca3189ee803701dc319884306a601c403a807305d200642a780c712a2006c00e801f008226d450996c5052707ec05d8dba80ef01cc019895100ee0a4c48c90e308990a4e03b803312a209a414889a1123a438c2c18a148523130c945407786a601cc2a7895104d224f449d892d0e561ad498f88fa807b262c31a89888067153c4d7803306a601cc49d86b512a209a449e872b0a322b4c47d4033807a00ca01fc4fb1e6100f6039803d0a3227f201ec07100e60d4c03a82e500ee153c25885350032031c4a8803d007e0a4413f82931a7900fe351826700e201cc1a9807505ca1b0424b80770a9e12c429a895104d200fc0208cd51c123bac66883131f0a532c46088e70dbe1e5c513403380e609a448c803312390a4e1a9803f007a00740208d451ac635ac1888299052e3592148c07300e201dc2a784b10a6a00641a980c7008202ec6df40338d2a25443c1872b0f2e146434a86c1092e01c403b80730a9e12c429a803300320d4c0638951003a01d447388df10da227436f86db0c660a4c27e8c13089257acac382910462371a149c5190d2a0d4c01f801d008201d414c8293052e57ac65b8d11186a327c117835d0622339a2a7c54f006700cc0398a2904d228ac1a9893f12a24a2c473889d10aa18cc02080430c26285c39a86108c2700cc1a9893f04d228ac94588e7102651b4490454f80e6153c259854f00e60d4cb6289188c1f07040e98e3a8a9f153c2aac2691405153e367895106a6153c349928b11d6)) (q (ReplayFast.packedGroup 6 0x5240a08e3c989f315c6274d1f88ea10d25ecc04d17b130ce6188c33038206f46c44d1d9f9a4ae41fe4d1b86920e3a68cc73707321e02688cd1101ae037c6b54d119aa6036c75b4d0f92be3ea267eccfd1a1e036c06a8d389a1f356c0678db299fb035c06f80d11a79334e6128cd299f33adc75e8e3b08fa274a679d3f3067e5af429c4cef9b0a070c0df8d8099d7053c0a18de6950b185c5424ce7809a038c0424bef984a2fba671cdef039e361a670d22b24523742511c4891445336e6d581d51c75183e30794be8dc712c444446e18dc619743704caf80e2260a51ac2d5059e28d2511c0ef195d1a1e511853a8ceb19d434384e899ab2e345244cb3829232ca669cd831bda06ec6f04b8f8daa2e3c53f4cd181a636ca666c6af136d332e0298481010933263c681370f524b4a65cc159197132d60288cb499730d8c09c40af84fe02ba65bc27f14bd2c9613f8b24996b260c01881e71f8132ce0a681411c8932c60a181511bd532be92e924e995717c4339871f23860cea651c603027132860748c18993f042c09c4c1f8372307a64dc603026d326607480c299270ae41fe4c8f81de14ea04fc09f0581320e6fd89d31c913206353965498eb1cd47d04c35986a1f625cccb9915bd31ce36a87b498db0594a18467d8f1a19f433a878b0f6a31863bc86f48c374d1c0818c6128ae186c8db4c6b8ce61a0c2734c698c3604d2630c3732835317e80187370c35317639b83250e451826304844698b7316c62e824b047a3c1262ecc5b1dfa090478a4c5b847e09341248f0298af09041268ea4989f3aac11f8ec698874a0405a4c3782b60cfa61ac24d2aa1269e18089a6986738bc73c81bb1b4530c661881cd036e07246c54c31950606d40d98d948c3715cc30d4c2583722ab2611c2b722fd2ab661181cf1559308e6cf81d51c49286e6a88d3f1a9235546a78141069208fc1889012802742f42ae800b0026286a1f8c3f11b950b7e25f82de983b39bc0ea8dde85bf155c16f812d15e5000e23a800298371b3cb3f47c784d643943e388ca9833122429d4c1584d61a84b5383a29827058c079855491db09ac47643218e6e0c824eac04d13a9154623f824d0aa1303e0f48208981b05340a881531be5302e01280c2980b356413f8e9c980700dc9384c0188ea54a428e4bfd8c0a3f825fdd2d32641045e2b6811697f305942cc479585e21cac3ca4bf38d9a52c25f7cda11ce606ec714481183f644b440891d297db07bc1194129825243ac0d981bb1b4d2fae76b84bf1ab52f868a18b8108cd2f6e3a287410e862c125ecc0e701092e565ca8ba10ba22ec25ebc60525fd2f4e31a8b5296df1b2c5b74bcf80a209540424bcd8ae60df243bc72d10ee16825e4c1eb041d2e6656a85cf15a12e562eb95b2971f2a6c28c8a80971b1464526489f8432227c7c54b258bea297a567cb2f14ab019c58e43f19b7a09fc69d4269959e29541348b2487c70f9c5998b1107c62a7a1f3c3e714f20fc457743e787d60f9c53b4b6f8e9e1924b1b45cd8b9a2dba5c0c02d005e0c2a5b7d0ab17612dae2fa847924392d7615b91350d192d6e35685c90eed2d3e9438fe115c12ce617e820a962f150c4a24b139f6e1e6a1d3c26f07d60e9a580c2f90ea60e4c8ed96a323d52bc617883a295cf12b44de4ae380f20e72570c2f907260cea03bc2f100ed2a3e0fa8383066d293e359826b05aa0f548578a03248e22fca6b4a2f87b61d1417a8871248a237c3cd49218e620bc4b52422d8d9a09cc1fa822d23fa2484a478099058d28ae040919a9453096c130833a944f107c2214a21806a036482d4a1d8d2a2274a6b88b28eb7150c7c9875b1ead286ea1684bb2561285e02881e7131528562f587350e45284e17c8336942300dc0a480dd0f79283e0b094309417063c7cb4a0384d61acc16a95cf291527f624c90cb0b7640324fbc6fd2d39093e1279532936f025405a464d844a1934ad446318eba1b2c318943508c2478c11582550eb625c4255917d0a2a1244074911f01091d6e8f1943504aa08ac230875d0d9618c44db857f0eb604cc0ad895f13aa1452311c6231f71208639781fb2c7244245ad840b2b7620824f7c8e711be23ac40d8537109a24124f5c6a50ca21bd24f4c2cd2965279e3c3964c93cb128421349e18ec62762143c697050d14d6244853493bf09641ce49dd87aa407c478883b0f821e6437e8f8c93b7146449c49d99fe6528216ec035007600dc6be819f1c450a1e01a8039050d006600c82dc93ab006484549cf80324f224e5c0191731272600c95f0938f00649ac4659803219624e0c0192ad126f600c955c867f006419f49bb80323e7a4dcc019232126de00c920a936b0064a9149b3803252ea4d7c01929f526ae00c947893530064af3473b80321cea4d3c0192ad5269600c93d6934300647d8499f803252aa4cdc0192ac5265e00c8f7488bf006422f499380323e624c7c0191e59263600c94ac93170064a3d42ff80320bfa4c4c0192131261600c8cc89307006493b4981803246224bfc019210d25f600c932c92f700649a8497780323ed232ac0190ca925d600c903692e700648e34971803244f24b6c019227d25ae00c913692d300648a04967803244ea4b2c0192069258e00c911c92c3006484e48c78032231a4afc019208d257600c902e92b700647b949578032) (q (ReplayFast.packedGroup 6 0x334464144a589da00a425284e4875304647d586d50ede5b24b2d867b09c628c4550924d07512a8636a8fab2d920464b2d876f09c628c43688aa1259528c6636819b2595138eb2d867b0cfe19c436a8fab2d924a84271924d18da0ea67308a8282333eac36a92a905d61de4b648c4f0232069c91a80b5004a0ea208cc7790ec61dbc3d78ca30232313c2e58fab0daa4aa417596c92cfa28c41e582ff2ace1c746648ccd1d96379a666c77d0ef21d8c3b787af1946046462785cb2cfa28c41e582ff2ace1c746648c57061a3eac0d286d525520bacb648da901920ae47658c5b044528c67d58779189e1b5495482eb2d9247a482991a5019236a21d4d49b1b5104663b787792cb619c43d78ca30b9619fc2d9854929c63e84368967d0f263eac36a92a905d61df4b64878d023206741e583a91d8d046659c8211023238245188f1c99473eac36a92a905d61ebc3b787630ef25b24b3e878d19461eac6ff80b50052009c01294e31316141c2a68bcb199a184410483211dd137fe7d58e1499473eac36a92a905d61ebc3be87792d9241ac627888e969f3fcc192820b0e4600bc2a6446f9df2068463543a982b61df43bc8b4f1956328a111cd11075211ba07bd58729ce088c15c80f7067d37267dc8bed067500fe01f8dd09b7337246dc460f8c1e37fa77cc6730d06138a77bc4071d5d3b36339868309d52ce659c8fde99d733ac7664b3996720cd2778c29b1e01358e36c8d62822b1c7c38e81149ddf260c7ef4e499c92072c73f4eed8206587a775d24d1b513ba695181aa9ce345842884d63837e39c267ccd551d96358ca66446f88de33e2772cfd719f333e46d2804706890a9e15382e89db71b541e98ace960b17b463d8c85188231dc58a856f06922c1276bd4db26c9320e67c858f1906158476d8eb30db23b5a771c48b08390bf617e833a9d57537c7554edf98b6354c3e64d7b807600d46bd4129825238d276ec48b083e1fc276cd4751bf9327e0ad8c9e9da708bc7fe4da99b522ab2447c5070b96223c2c74aa1891616640ad8ec68c7318ec31c8aa09d97362c6f586d91b0b06fc6c24c4f9f564a8a50dcc571fae0cf450d8c4f01b63f1a763c0c91505385695181a8911f223c70a8f408b1f163c76f4e6182b639821d8c3b10e3e19ecab38ec1875e596a1d8c78d0e4635dc1d8949f2cb53ab612f8bd89d5751dc1fe4ea58bde17b434184671d3935b62068d6c9d3b1b3c96c966e85cb0b9414e4d559aaa3b2a6f9cdf31d9523e631a88f89d3737440ea8e569cdf09445f64e6d96e214645a84d5d9aba3cea730c78d026e46943ac92d299d73abc36c8eca98af33ac62b4cc982b63322727c263057e392e0f4820e9c8b1b4416041199c56046471ecee51e1e0c447024e3987ee480a518c2d5059e28c271bcded103d046636c81189c6711e42398f609c474e1c0db93769be737cc79c4e159e261b647114e099e7238541888ef68233046477c4df58d264c6c945433d867a37d26e2c04b009201146e24dbd804e36f26a1c037007600d46a14d65841249d46b2484f9b2210344274d4f86b21c8c3428d4e9a2334447044df388123d2262bcc571bc605146f94e319c6206dcaa94e319d1206f47144e2b8daa574a711c40b081a3cfa6e4c1c51b9135ee6bd8d68801312fc0044e1b8092011c71c4121850204847254e0d8226599a688c0dd1a21382668880e101b2356a6ffceb103ae38ea6fec02929a537ee1da87229bdb539c7e281ef06d20c2a6f5c1b9037e38da6f3ce7b1bc3072c7214da9984a2fbc6d486d91b15377e24786869baf14342428d9696875b9c5a18a5e9b9306fc7364dc79da61b647674cdb909e336a6dfc1bf1cad36e66dc8e4903a63b4a6a7c2c3207530ce6a78245049a3bea541cc33150536f6015817c822b04544ae4dbb8bde43ba6d4c1c31b5136cea6d93b297c31e3415f94e70f522f826d3c1c91ced362e0dc8d8a9b4b38ec36c8e488b1f3aec36c8ee286ff05142c7837f1d39320e6418cf89aa3011c6a84d899b4a06ec718433d9d523b0473d833d1d3d358e36c94f31ac5357e0e18d889aab357c79c4c839fae3fa46418d549b2f1b3c2888d8d8a1a129c2334d8b837e38ca6a9c0471aa5338606e8ce0986336045f74a83950630c46cf81d31c4933e667c8df49b0f0a941714cd199a233826c2c1b91c51360e0dc8e2a9b0310346c84ceb829233aa6bfcd970db23672427c1c3109d35de3c687a907561c8a668c0e119a110e604c8600815f11e42fa8439015d00260048d77001d35f6104802f03ce3ff26bdcd7f0db235ea007c03b0f9a1f6425f88cd001e45926bbc7d9258135ae6b58f2f08da3cca6b5c47908e63caa5e4cbc9041e35962f8872299f337c436c8dfa9907145c64186d919f1358e75686d91d8d357e2068f1c9abb53cc79147df807217d423c936e8987130c3ef92509aab3f5c4e98e429aa7012c0248e4e9aa301240228d8c97a72f4c5a84d4f9de2091c7a14d458ff6080269fc05104a2021268dcd491aaa346c6a8446f8a2e3f5c23e846f202e3b7269ece610376375a69dc2e311360f2c368825104e60fe41634d3981ca2642692cd251d12074c7144d3181fa4ff2692c1cd038e395221cc4390fb1183e307884f837e363a04fc3fd013e05f221cc84f0871348e33c82712385348601b939e93f730344fd4c578296) (ReplayFast.packedGroup 6 0x78e08c848f0182024c367878d0daa3eac2cc8bf90efa3db4b2d82b322c20adc0f181b127564a9a0f1c6d50232123c04980c104463eac29d87af0ef21dbc76c878d0d9e596c1599161056e23eca9585991eda1df424f8503062a0264ac384b10ec604fc5fc967d0a2e4fdc0b4818d07963b346ef830d1306044c34796670062166c0f1836905aa297c53288f914c10da66a18c5b1aa635ac1b481df297a530476f87cb112220d42df85c1071e1ca4b4e88e711be227429b86df2a021ac459643699d6a3af471d8ea30ade240a159c0930d9e046406082232cb61b542478fab0a76127c3b185991eda1ebc3be877917f259f476c93f70f1a1454003966d1ffa3f6c31392a70d563f84159822912f60cf666d82d79b220b5420692db1b590ace1fe8ae11545088e08c848f0182024c367878d0daa3eac5fc853b0ec6596c24f91d5075e0edc8b08515000e4a9c0d8411981824fdc04986cf0daa1ebc7d5811908de4a8c3bc877d1eda06446aa8d5d02cf1b6421641199f56030404986cf0ef21d8c3b7965b2546046476c812922c20ae4a73966d0a1612a44364129a68621b42884119a3aa0ebc8b0912112d5030604986cf0f1a1b547d58119091e14ec3bc877d2cfa4aa495185992cb6056c09484d50446140c1598167018204545ae416787fa059c7c442b3ab0e1b54175878d2656414c7c48235160a562c6c242238daa04642478fab0b32056c95482eb25461df404f41298232123c2cc815b1f561b5404986cf2cb64a8cb3e853b0f1a04a411180c1056e045494081a884474ecc0d4412981261b3c36a81192cb6123c2cc815b027e3eac95482eb0ec614ec25892a30efa1de43c696bd000e088c6ff936d09b24a9c04a81ed0566348c6a88ffd18b6380420b8bef19a630945568deb1b1204a406e84790ac24592111c0070f1a1b540d492a7075a06aa08ccfab01261b3c08c815b026e469401694db0eb23dbc1b78c0b0a1a375c2428c370c9e3ff208ccfab0f5e024c367878d0daa1de43be967d25524a8c3b1876f2cb60bac08c846f01020b5c364849f2242142c19e94db01820ae415b811529ce2f847fe84cd087a0c34017820b1d96088a19ec0930d9e1ebc36a87790efa3eac95187630ede596c95482eb023211bc04082d70d92127c285912107fa030c01480252cda3ff41b4833d1f891b2662b86cf0b9602e49a192351a22069c6a183cb061a3b2c7f48ee51bcd0b5e95486cf2656414c16b849f2242142c0618029004e3b4a16bc6cf0f1a172c75293431f12213c36486ae8233024c36786d50f5e596c7d592a905d61d8c951877d0ef21e34a898a0f023244849f693b30572405c765858f1906533416b92da941f06a491a91950169213e367878d1bae3e2406186770052550cb368e9c8bef18941be44e589ca3b3c72181c91cf513966d284e30db2371c0e48e7e89c73ac40e48e7288df1664aa1837f8952127c2e5433d8b8a1532111cc5b18ae088c6ad8eb7067a09fc74f411989da4adc24f848b11f6106c28540ad838606fc6ce409f98622ab2049c09328ae4aa47d580930efa1de436a96c905d6027c0bf818921b2138a04fd2a91f56024c3bc86d52d920bac04f924d032636a204fc09f255259f47d5809302c20214235833f141e1dbc3d7877d0ec61de436a96c905d61e3466681e10192031415c8029004e00940438127061a02b4258846f2a5650fc2768b4f034635546888d7b1d960462056c0ad034633e208ccd5318b63afc6d2814506fe3b7c41987d90156346a056c1ad13160c8c283854d17961c8a04fd2a91f56024c0b087630ef21b54b6482eb0f5a1b4406481e11b51024e7d586d525520bac3be80ad25464fdc049924d031a213ca644093a5523eac36a82eb2d921de43b1877d0f5e1dbc0568093013e4a8c86c878d2cfa0464271c84f19d504660c883af079613b476c944f0916110c08984a51325027e04980ad0ec61b547d596c9255259f43d686710cfe027c0ad80850916567204fc6d51f565b2405680930ec61eb404f877d0ef24aa417590d909c6063408c44e39f5602b43b187ad0daa5b24049809f21b21df4954867f0ce21de417584e9032204666f98db90db2183a04fc67f0ce2060463684e6812702b49fb8fab0daa4aa4175877d0f5e02b408c809325461eac3b787630ef259f486c84e30f1a06c41d78ed907965054a718cab0c56044c27294db1b92027c160827112f513961fe8ca315c20be41028ed6823302b49fb81188127024c05a41199f5602b462790d90232138e0c883a99b26532208ccfab015a596c3bc877d0ce2313c86c86d52d924aa417587630f1a04642718d810c1d0466245958329c645e49358a151db254ec8ba40ad9f561b5495482eb0ede1df4b6481190752313c27280ad1992513c2fb8c6a815b1de46278fab0daa4aa417596c91dd602b20f6c3fd04f60c0c0f640ad8efa1de43b1876f0f5e04641d487ab189e315c27284b11f561b5495482eb2d921e346888ccd226203240628c2323aa0ae401480271542316ca0a952b1a86354c10581a707960c3476594cd14363b947548e9f180a356c0568ee0999b1de46278fab0daa4aa417596c91b51328e1e183fd15c20be4afc4aa1a89e46b2272c3a902321dbc36a8fab2d9213946648a31a89e3be2272c779189e3eac36a92a905d65b247758dfe89c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2862a1875128ea49fc2d589bd0b5a0284341878f0b2a1de43b787b5022633444dd8e372c7a3faa15acb590b7a2e2a08cc1190e6602647cb85430f1e02c43a885950ef21ebc36d85ab28ea19fc34180a1137a26ec391811319a224cc1858d1b226504667fa8099856a02c43a886d50ede19f408c80990c42141c3da9429075e0eac2878cf928462c12310c3c70131143e2cb85730aee282426c44c980e2045204cc119016219f436a876f0ef20ad43a880990a0e1ed41e58bcb0d9e0cf47068c30867b143467c851100a6261204cc7790232478c058867d0ede0ad43a885950f5e1b6c19e81831b7a37f4688843f099202640be89710216044c2c38c83089206fc0e28c53114e311a264c7510252143436985772b16336a19ec7af0db6165c3bc91e30cfa1d4461881a90a1a33e46b781e10aee15c422d807b067a1324ac5959b1aa513263698071135e455219ec403080201c44dd4119816219f436a876f0b2e1de415a833d078e141c3da811903060ebc4474119979630c48f4965902310cf6058867d0daa1dbc3bc82b50ea20cf428387b507962f2c6c084c90306044c2c7817d0132336c6b180ac899330c408c44539a923b2c64142b5abc202c49508595056a508c264849f08a6143a26cd1e72cb1132619e80b10cea4a8451885970daa1dbc3da84c909b24cacb2c44d9856a132419e86d50f6a1dbc3bc8183284602c427692a114621d4471c87ad20a635441e68d772d6a1aac76e84e903ea125408c852125b6332434b82670526203440b86212a6e1e0c58744c9867a1b543da876f0b2e1de415a81e100d202c427686750b2a12945188751079636046a886ab132649ac2a3832082332fac08c81cf039635fa19ec7af2b490ad605886750b2a12949508a310daa0ad40d482d78ea21dbc3da81131d8205f215ac0b10ea21ccc35684e9078e21b40d440b18b2e4ba43a885950daa1de416b80ef26da323c26492ab031a1364058891d1f2e478c15a87b528520cf438e96bf022a15dcb5e93b3057227fc1bc852103722c5219ec7b50d9e50a43c6876f0b2e4ba43a8859515421a346798515075a01b42b885bf13061c8a15ac5970ef21b542ca82d72556323c3b7936d2a5602c426c818d099203bc97487510f160f241e387af056a1c7408096bf12ba246420083e12d950ad648e859725d20ad404f85971b090ad628289d509fe3e2455082b51c9d0b5e2cb92e90daa0b5ca278ecd0a623e5c19e88f98a0e27fa19ec2d70b2e4ba436a85950ce6513c3438ecd01d201ec33d86830bd617c43bc83c904122d0c96c85770bd617b49b58d3d17c632445e9959911f10b5e2cb92e903521b543b787510b2a35d43da82d70a7614c40748f9728520ebc4368e9d0aee141c6c88cdb081a36b216bc6d51aea1ed42cb92e903521dbc3a895e1067a0ebc66894290ae6348c16b860e867b165c97481a90daa1dbc3a88d750f6a1e3408995e102fa02641e58d81067935d62cb92e903521b543b787790ea216543c5879f07920f1c3d78d750a7614c40748f971b1256226bac59725d206a43c586d51aea364a69ec2d5081a23e469e4d938ea2044c2cb92e90b2a1b544368dbd1bfa05f4ac484eb01321fc410492991b131b4c201958b2b3635ea6c2c04f2cb215cc4dd4d818f1a165cb2c8573121935be341867b1ade17026bdce1f1d6133266648a889aeb3e5caf085309adf15dc28a4a8d89164dec3bc876f13c20cc419196d51dba2512545cb4f0a424b6cac586b10dbe230445f87c1102e22ec6648a8b221e2a326b5c78b0ea2088c6add44f1d992a2e6648a8a914f1b6416a8a67114e29826acd3450fe2081e10383ca9aa7395474481c71b993546a5a93450a8a161a6a6c9c5140e16e44f14d49a2f250cc2c34d2381d25b22316c62d08c9346e0f7862c99f314348798ce18d0619ec2884cd3890a1192668c791239133360c6868699932a542dc8a9c99571a2c0f9895e856b0ad47ec4c31a84606a2448c429000a0aec15b84ca8ba7408481385d28de322443784beb98623a5a448c89117d531b67398e7f0db239ea519c2cf05aa28ca61fc59f168e2ca452d95f3149e2ec261bc0f30332377a618ce910db23a62611c257167130160a48e0e94971b545678e6d1c5618d4a388b8d14952fbe58e8a4916b22d4456183d516692f8625c84bd1ab235bc2048d74969f1a4434b8a5e96732ce41084b05960a06e40df8e34960b39f40e58e46954735340e58d48815b02b4a704aa196ba3e2253fcdeb1c91286e24c801c941f438490c49699b0a533247cca5f0c6a2982448c4bd09723562192c32504b649d2427cc0f0d1920d64c18fc082430a040908e5e8ec7303c303868c8d930ae48a745bb953a2a542dd8a7e83db09c40f6462780f60e722e0c70d0e3e1c744b442c5858a30fa2dfc3cb035511be338962e887b33846684417847e3c2a1b4cdcb1d0e071c72942e59cce376c0e38e9485670ab4812429d84b245d2111c733079227620f1c2cf053d046672d8e91038e374a060c2e5053a3bc479440938182024c0b086cf0b32550c25481610d9e1e343b1876f0b3259f4aa18683094e12ac7f989d9130648ba060c0930d9e1e3436a80c10232123c0f18fab0b322fe43be853b27f23db43b1876f2cb6088c0c893ab0b8a5622111c49f0d9e1e348ea83b5076e45847e991430a29) (ReplayFast.packedGroup 6 0xc8c38042a784660a9cac444d99262129615987a104421ebc36d87790f161d4439985950ae6180c39183232b490cf62eb8b4685670acc19e942918e50cf600086d514d21b5411082b30f6a1d5c3c687ab0ede0004179833d22424d0c2888cf91a7627642e583ab269e06a219ec7370f6a1eac3c6833c8943127cb4342b38daa0acc2a1876f0f6a1d5cb6083b105af0abc57383ca85670acc28385cb00020bcc639878d0ede165c25086d129b6596cb2c82ad01610ace15995e10566128436a87b50da20b5c3c685970ede000417994db2cb65964156893085af1b542ca87b50f1a08840c684a505ad0ace00086d5033a06443da875709421b4426c82b30f59251e3588afc89b31b543da86d10eae1dbc3d6898f12611286949800086ef1284a7a42d98a1a15dc05842c79f26172a157c5432b8d0a9e33f86712b4508ce2a184a32b8d088636a8001091e4d5407a92af093e0a9c7b68d3f04661ab415787330f1617241e383c905c65baca4a8d87284e1d443bc86d3058e0ddc0368221203209d44b887231b760c2c2218111186e2a0a157c78b05c60a8e15182af0d190a9e36a8001091e4d5416c86d50002123c9aa92af2ce203d4153903f0466127c28b82c9284e1dbc3da87790f521e343d582e3054647541568fa925d61a342b894910d1e13544a282ed015a02c429092db0d6218d436f88c1107601d459540b1816236b2119c6d50002123c9579355093e15dc119878b0d5a0b8c6c38fa884671b54000848f26aa08cc16cd4290f6908ce2bb86d50002123c9579355093e027e17182ad1f51026673c81cf1b61000604c809f0ce61c74341944f0f420004ae389e0800302640c880990f42027ca2787130e3a0004b5f89ce8003026436a87a1013e1a0cae281a30b9612c40ce8595255a165c3be944f0ef2001401d85670bf608cc69189d509de08e40008c7917ba32346108ed5190a31ec06c814b09b10006002894708f20de4000840d1852339416c8be48003112c4d08001199d251e2258005007630f46958149128d08ce04f86d501321654956867b0f421ed438987ad0bf6013c34195c50346172c258819d0efa1c342f6944f0ef2001438e86850e3217ac2f88d6f12ce4a6448c82332726250416083fd07862f245a196d906f211e40ee81b5069a2f524f0d6870b95273e389871d0e3e1c34ab385cb0e261a0c38e87190ce6161c0d181a52d0e215c2e042639a4a098a20cc41908da114204fc779013d24c64988aad037e357a16cc04b05b126860a4814f1c05136602587c900ca214c43284d88003012c6a180010f92251c3eb80ab1ad1251e02589468a4f2a1c2e542d982920b641a644d988324a5c228409f813206744e7878d013e02640c8876f0f42165c4d0857309b236041e544b5893e59ba07bc57100a6165c2ca88db046203dc1fe4231abca26a204fc099033a1b542ca8099255a1dbc3be87a10ea2068c0c889cf0f1a027c7c986cf2852172c4c784d5098e133c293868d1f42186c55083ad257e014c2b88945079632bc651409f939e02640c886d50ede14c494c8d2309aa131c04f82311b022a0a118c81f0ede02643c681910efa1e842cb83cb2d32565c11884b52cb22a0a04fc6d50132348c4e781910efa1dbc4c7809e939f02643d08c7284db0b3c13649c18d5653524dec5431f3904862b08120931f1d5c3c6815b131d2686765896914fe267e63686d91bc1263e9698c68930b271c283400381b6000a153c251054d24ce0a489fa926305a461248778b6e21da48eca0b1f25241e34b89e8916f1a5452748a78476494a447c3c3126121b623e8e32894f129c60d4739829232c233ec23b270510ee250843a8ceb1b14b21462dad822702310c04d139d186e253891c8b1f1a6c8fb450f8d6e53aa272c3c3133d11be39c919e88a700ac4d0443d8cce241a1fac3f5131d0d3606b834c86e31e1c80a435387ae22da198cb790a322d62191c5430f1e16ac4c594750cfe24a40f7862d12650c862b093f084c737346c781c91b410466239837081c7070c0e28ddc816306fc0e18d9a81331df404c81891fea1b5404c819501c61ed4058867d0ede1de40c4819f151a13b42838bcb13c2360458240e3813202c433e875104461de40c48bb30792400c76540b1813206243a885950daa06540588c8f0a7614c403480e91f2e038c3da85070f1a50a4582810312ce186a071c1890f16088c4b38103058902c604c819f0132065428b86d50ede165c3bc81890ea235ac6ad87b50f1a57844f08a8d06620c8c6c0952b08de1c8c3d68571079a18ac058849f2d7a2754131821306a62a2c58240b18daa348c04f4099813206340588779013206647fa80e30232141c2c781b917d5046636a80e30f6a02c433e85970ef202640cc87510b2a28c408c942922421b3c24f93b319ce142ca2a82b90ae216fc190826282331de404c81990162493408c85731b5104660588a310daa038c3da867d0ede165c3bc809903323bac6c084d90b7d038e04c80b1023215c40718099033204642b9877901623baa08cc099016204642bb843d01c7143407193ed246910f63d78ff52b4904660588779013206643a88595023248d421e8452823302640cc87510b0e1e7c3bc80b10cfa28c47758ecb155a13949d982b7056102663a880990a8604642d5927f28ea26f42d681770795)) (q (ReplayFast.packedGroup 6 0x8493f8021013e1ec401181770ea2088a011c021055600841e589ed015a1ca4011898712de519c50640ad8ea2008450380ac813f008400080f700022804011c0210ea202b2010c021078e008c04f820701731ec45c5409f80461ec40118589013e0c8c2c480230bae027e5d88bc70baa299c2a085b90e522de48a588e510f2158c214860b177610bc5ac86a70a4a127c4f08c80804700840008bad0bae02845e2402184421ecc11087b1013e0bcc01080b916fe175c5c54021809e0134010802302fa24c205cc5950b2e027c11087b107961cdc1d080b90b6a141c35380b30de60a94ad342d98bbe2db205cc2210f6216542cb809f07420f2c39b82f300020ec427786c50ef21bcc37582a50a4e02e4b1682d907c20b745ec90cd2d1235e47ad8ed11eba3c3411c801f01ae077423a8049211d0a962508675054a448a1d8c9cd04410c8602680530a190b5e1158030854b0a946ac8bd8844300045d682330f5e0882119cbad170e2cbc54b8bc2844725d43b7870081ef0e7c98b40ad8a860b5a04fc0ad0f62027c05683c7014300045c380a1175a2f0c39485b90ef21e64473881b0baa2dd4a14945523c60f341fb8a9b177a2c3435d91b514c5027e05687b1015a1ebc0008b87165e2f0c54b809f175902863a885430ede0ec204fc0ad0ea2150c11987b1013e0abc298867f2b721dbc3bc80a10e02263c0c881a5033a03dc2c3412187f63fb2056c2230f6602b4090854304461d44190891317162e244208acb0e5643dc5c2906f0bbe2d92190c0ad02420aae5c58b2317120c841558b6486430f5442086bd11da2942155d671013d02b611187b30242150c11187510556027c26c8913015a14bc1f085fb11ca237c4168f7b0bbe41045638b73221a084c1a784a515f502b63a881210a86136448982ab013e088c5e38b7916b22b7c39480ad0d3e1e74473886910360c84533858523da2eec54f86a520a9136609082ab013e088c26c852f0e52177c2df45fbabb2486c52445bf963e2cdca33869f15f643dc37f8b7320162a02297c5df16ed136609082ab178e2ccc39480ad0796299c4f6961516210c865ac8ee30642182c28b8663177512963b7920e864319dc33f8c60855708cc090c22302420aac1038121078e088c09082ab06420c8e5d783e10646237c7bd85df20822db48378baa8647477490d92da8643088c09085d705572e2c1e38bb10b1215045e387290b7217545bc8321055504862528121040f175c5bf4121894a088c3d98597040e2ca45d787290bbe0c8c5b6850720de048435c8baa840f1e142cb85950b1224ac1918507040d12965c582230f660e865e38b33152e2ec21bbc72b1595081e2a082070e52477447288df10f23dec2b184290c160ddc1ea9041074241bcb0d43a1966e10bc5b84377ab1a2c72103cb571662281c5bb86c520de2efc2f286b90e820ddc5dc803d0d4a194410386f50a5602121bbc5410e5a10bc34d887710fa158c1d089e710f50c8e353832116ee2db458f87290b7247741ea946711be2bec7bd904116e6234c361864b0c9a0cfc29786f486431de41594121a8ce2c1c1ea89dd0f321c0c3a088df175614dc805962b152902ce35386510cb214bc059812085934a8437a42b38d4e56ba156c3d12c550aae5ac869f0f3a239443c8563085210bc3058bba854b116c33a422380021ed43d082231f2e0a92153caa50c1d0a96b478bc4844700045d682218bae2f1208cc69914bd02b62de8b58813f149c7cb40038bae2eb2000c1190f5e02b400086d502320b8c55e83c9078e1a0c339809f000a10a4b43938b0efa1e841108ce11f2e48d415682f3054a000c0c4900304460aac6458c3f18b1000e17982a501524374a77966918ae000c15582a6800700146458bdd1842158400142ab800a17ac2f682ab09722f4a155c1c51a2d0a9e46e8c8c854b33a464384091a25088e5b08c8c844302b434182af2b49046600080ad2716027c3418673000a10a4b438c730bd617b436a8595214e1df408c907f0a0e33b469b8d2f2da239b4670966f015228642bb8cbd17ea492462a84bb06922be208cc1912b8a172a04fc09f0f5e000407a848f015a1c4c38e86d5013e5afc4bf800508524e2c38f867302321a1c61b818d033e0b8c19d94550b7d046600080ad0daa123c389871d26aa027cb5f94290e3206440d181a514d235ba04fc001015a4e2c36a848f26aa4abcb3884ef09621fbc07a8517000a10a434185eb0ce60b242b381010f6a5b543598f6d0b921df45a794951a7e1a1c61b96a10dbe01b411c818d033e257445f811512323dec2fd809f128204641108c2106423212110d4851c46175c5584119800a00ec6768c8b1a5234dc0a7844b023102b615980010daa0b8c1e3878b0ea21ccc11187a10f3e02b43698f9704420a941799589093e53ba110c00105661b543bc80ad23c60b8c36987af0f161d4439983c70442143467c851100a615c422d868b095626ec7378a2c815b1b5400082b30f3e1e2c17180ad01ce44c415240ad8daa00047b69077015904861bb84e8815b0acc3d082210daa00043d786db0efa1de43cf878b0ea2088c399859505c60f241e384a518ae13640c68ed9022633f41538d490cd6350c86083232b121b3415580b1015a36442328dc510da0934677905b0fce048419883e1149504860908c1c8647) (q (ReplayFast.packedGroup 6 0x25e69c9824b048625e49e38ca697e315749c74bef80de01a429d45fb8bf6355a5f5cbeb18f605146204beb8286053c62442fda5de0bf41174be584e20b8213dd68b05fa09ea271ce3109c638ea5f1cbe317ca369c71f4be5837a06dc7164be39d92398c0d98e9297c311b423b8d2697ab37645e4ce63038e3a4a5d9c4bb07612dc635395769343564c4d04b6b8bda1e3c2549208800300040494b618ebe0df253acc0f2036084214ac29514e92d3e7038f1106223b9a20bc24d082d2c56312909e95fb2bf40a78c0495fb3b140a58df8853308dcb498234852b0a5414c496b9e0e3c5c14b8dd88e731ce44b545f78bee12ca44dc005187631c49c68d3290ef514443b889a92d732cc4b581471bc52af65668abd1ed611e47b14af984fe07fa571c51d159b11ec5664933926630345718ec289e713dc2798dce95c7052c0a78df6959b11d423e8f66957b11dc23f8f6495632c2c586842b16112ab63248c7495430f6c3a290a526212a3623d84751ea12a2e02480451b850a6614c8dc2950f094c8024a8388f6164253ad33b1b95213e03d8ae28d3b4bfc12d86ab109d0a2e0fd869d051529a61ef8a2d1efa56b22b4c5690ade39a2119c04d00a608ca527c2cb14b1292e1ef95ad2012434a233c02f08cd27f60b489fc85af1d74aaf940108ba0b5a1ebc3d70d7646d251ec2cb04ce0a1251cc8bd23e6291a516c3df20bd286606d94a694171a5c166826705112826135826f1471280697e86df014a1254b20464f85f20cea087c10f292508963a7864f0449078e13783d103c527ee146846693e7056496a435585ea469c84a835493e31e241788731245927a67aa856b1cc927660fa833693ab0e14a7f426d84da2e124e7c6cb295d0e9e1f583a6939b443c3cb86a114bd272628b86e08cb75b7c32d894b092214321bbc72906ed27063a7873525f50e9ead68f8f074d268625193d493331d0c581430784ee0c1c0f9498f9ac212ec77a44c3808a130a112c22528011fde3fb8f16931b12ec78c49759cee072c71f496f8cae39e40eb8e2492d71ce46598df692cf00142148c6a92bb0f741e983d914e924ae01b80351a812466041807f0f29189e2b28a2b0c4e14ea476c2590411237604080790a7121f63798c1890f75254b75887784be1e023fbd0f91de632dc6b9416d8fc21fdc0b6486d891245e220ec4890839210e22189c122f11e564ab8ffc8b131e542c493528fbf19dc33f86f48f2b1b1428893530c9636323bac0912766089c018476981e63eea3b0c50b28161432164c6a705911bee3a982a48d9b12345e746b9828e05346f446758546100a335c7750ed21c8a331c6790d021bd232bc1cb03a23902326cec91dee3afa307c7650ee20564a0c45fb9ada359a2e7d50b020e4cc22dfc2ff1fbd1626243850c894b129470c45638e122e842ed8b7889bf4f0c9e08b32894b385c2ab85591c250b7e26f8f58856b1db43b08722854f11cc7b442a58e6e4bd208cc7290e4e1cac56640238d42046200fc01f13920a9400f870d0ce61e8c08080051a0a342401185571712129459142a5938e007e5ca89b9056a007c152873d0d5a144c2c442a5803e0ad428987b30e7a1ab433c86710f1605d4580840105ce0b7c0d8898d246a0a949a682a726861c2216fc2e7030e51d4222852727860b7a198c12914cd0b7e7a58e631ae63d3416f8f448253177452b401f856a144c3d9873d0d5a19e433b86710e661e2ca3a85ab0b5e262c22287150a96007c0d8898d12d6158c91a8079025250643848bc514ce0cc416a8e9a803f1c840c3812700fe28ac7b6815f04224b8c6aa81f30c664d5c114822b17de3aac1f18be1003d165e39991e68ac70a9464780250ac516269e881ab246a515c54184010b0f0be41c991db0ea657e22b1c07d0102049c4b542b58f6a2e544dc8527056a2e543c7852f0ac6299c350826b07a6585c7a68adf08021cdc17c839323b60e44aac875328320df43288fe08ac7158c29745838d7215d63509242894b12945bd42b58a4e2e54297856314ce15d40b4943f056915d61e995cd1715158e2b181692a2606b40d5924d28ae0ea22b1c3d30bba295cae68b7a8a5f2e7c2ee8bc68a4f2c9c2ee8b328a4b20ec3e08c1481671b9405944d9848e2daa059c6e901de26da011c023198202cc26c8b26816714945cb86fb16fe141c3948661160e55641c887b50cae02ca292c5b90b9e2dea26cc5cf165112963ca8aca85571b9415544a1800a1f7c4218c9c87630c4413f8a3c874315d467c4323800a12fc25c8bf085e703a42c142dd965e0f545e242ab8dd21a32152c0ef188508ce36285148447001423c846d1a5508861e987cf10925872011d12b178d00863a880210e3a5afc01140a1938a27cc21789988047008c01080a1015b171c4e340a18046008400087b30f5e000c080409f976e10bc5aa402380421c743a896bf00461654010937b0cf619cc000809f138e1de43be87b101421bd497588f919025692050c00500761a0c2f5867327160bcc3799687274a141c69b8ced1866322cb68814f089627c490e409f80421a0c15781a500461654010937b0b961ec4ac795a4804700842f585ed0002008c5c38bc3177a2edc05087290d3243dc08040238042008c34182ae80470004119402180461ecc01180010042027c3d78bc4813f171c7cb968e8047) (ReplayFast.packedGroup 6 0x48d467085cc813f027c5c340138346001c62a848f0042004c07a82f70de6135c9aa8191255259f42cc82e902b61322009c5ed0bde001c62a80212cda123c0078005007619ec3418779044606440d282b3015e024c3d892d909624aa4b3e859900262b1409f815b06f6314408a8edf010e1f6405580ac815f001c341871d2b8e00845ca409f800a17ac04f40ad97be13645fb40a18292053c614406d8ef2001a009c7130e321664b3e815b0b81003e3be8007800a10a42f586730be217bc0038a3b001e004c03680af0c6e02b439e8ef9014225ecb7740af8e3e01fc12d833729c902b6009818b001d01b60098189001d004e00781690e1a001c51d80050e3e17ac0098fdf26fe440c4aa8ad71596272c2178c1b15762b0c8c08a3f15ba0714ae64013801e001c0c88a3b000a10a433980130c6e43d4248807b1999004e00284290bd630dc77c82c5014230744e3850706462d1c3d785d70201003e0038a3b00da1fbc9d580050852003c339806d000e43d451d863700f61244343819f000e28ec007806d0c6e43d412a87ef20c61c4c33d871d0d0a004c3e987af2b620b0442b857f172901b60038a3b0406001c9d5800f000a10a477c9063000e02b403683c911f101b6007800508523be40d490630bd617b403640ad801e00142148ef9000e067c60a87d3246a0de420681b5180d02a660880a91281003e056800f000e4eaa007c1a3001e001c9d580ad800e080c51d400f800e28ec3d0800f0c6e43d43f78013800e28ec38f8a290fa60f2c3da91fb2b61003e38687130f42001421486830e3a1c7c339956713c1001e0039397015a06240078012815b003c05681ad000e02b400284290652003c341867309d6418c8019381181a141c3d78b94815b003c003819f000e4e5c009c77b000a17ac6828d09192e34342ab93cc801f001c00781a303424e5c3bd8a730585003e0038005085217ac339800f0312004c77c873d0142271cb774013800e062c007c007000a10a434185eb0ce617b400784e70026418c0d6832900db400c606850706461ecc2ad4013800e068c6268393236e3122007c007272e001421486850e3e17ac339877b001e3be4831819f077e1cf42838c71194a34dc2fa8ba902d62caa007c1a1000f00146128013042a02bc3bd806d1912308460d8c8b191a11dc00387db0a3e18845ee8c7717fe4e5412080cf001d001e0028c8908ee4e046208007022e3212036c0af042a004c612806d03621dec6238013042a02bc612806d0fb64e040038be10ef6091a036c77b000a10a43418673031a13ac03687b30f5e2fbc05681012dd60014225803b07c20f9c3ee85211b6e147c7a98d152722159cab24521a7022e521f3c00513a634dc5fb8d35187a220425f85570bf901b60c68a25089601b400284290d0619cc275877b0796001401d85ed0be20e6c1c9933f213643749c08c05000e2f8482d8885000a17ac05089d3138e2fc42838d32815f02bc3b98012815f1dec0578215031e001421485eb188e2d0a057c2150026063c3bd80af0f421ecc62396eb0587331400285eb17d2325c5928d0c815f004c389870d0586004c10a81910ef6311c0c78cc508960f9c05786830be217bc2e5897b046601bc034853287cf063c662844b07ce02be25880ae87cf17c42f785cb17de25ea057c0051a0a30b45f48c971a1a157405742c38de621ea159c44b18f203645ee42158026309460a82b3113606a410a86730eee1ecc3d7870d2506001421487130cf61a1443b87d32b6244bc16196a1022a147c15f835f08010b0e389867b0e3a1a1438c870d0c4e48d41ca8c3f0581085607790630896001401d84290bda141c2908d4d2d4204540ac851f0aaa0854161800710ae159c9ca9549182e31ba161c005007629045f08cbb0aae3ffa159c2c3034e1e8416181a7182a004c61283e714e61c748c5877b08960014389867b0d0a17b42f882b30f621f4c4bc8c2707960c341c9933f2b624e441608857183e06e45f08d210aba31ba613d1d52b611f4e613800485671ed415987d30b993056622800487cf1c4c386871d0e3e559c2e542c3834a310a009c005085230dc0098ef905860b1460e832316760ce62ab856118710b1600285eb0142271c339818d06721cf407c8507186234ca161c01320c600142148ef90e2619ec34286730e1a226c0d485070f5e1ecc3bb923510ee0b0c162851f06be0b041f342c38cf61a1460a82c32b35004e62b8c59031e004a62cc19118af31546214c47800a10a433985f1188d315600284290d061c7433996870f42571c2e54c2f8896321c0708c7880db30bc0364c5381de02d25f0cbe1000931368018c4998fe31940d98c4c802730dc0028d051a022fa40098c2c988f09648e14c31a17a30ea4e9c0051a6a30c469b4247814e00142148d0d185a325c62684a5048e274a622cc8918424e3462c4c43800a3414616938d18c9309e66b9695184d30fe1ae8d4e9823012c0228c10986f001423a84771a590f9e1f381009863155c85a4c17836a305a036c3c3139601b4035839c985f1c4c38f89cb075e446a1f3c3ff07ce3052612d3b9277530760028d331a5e30ec0098bf498370014214937c982b001468a8c2f271a319a607c25b066d30366458c71036631525f8c0050076314423b80a720b6221485a8bf12ac9301602480471889)))) (q (q (ReplayFast.packedGroup 6 0x1d1c10b90ba8fa71d74a00446f919607d423747a9a2ee0b548264775879e3e6a3b9c24f250d161e3a987370cae161a111d1791429040611181008ec746dc98e8fde8eb3257cb3f80308e7b53448ac466f8bca19ba391ca1d11e91c7e6be94908e3b0f0c48a471387861c4a38cc16b0e520bc43ce801d11be19b48ec47138e6e0bec25089730a7a27f2386ca3514b915a62b489e88577431c15d85f48e0303a486c4005800a29d234ec0050d391bee00289f28cd7001433546f5800a505a33ac0050ce9183e002860e8d1b001462e4685800a1bea341c0052cc519ee0029674856b001415a42ab800a0aaa152c005054919ce00293308b9f00142e74597800a165a059c00501650a8e00282a28caf0014a0c4637800a1d8a310c00518bd180e0028c9a8bfb001468e45f5800a2d722f8c00517f517be0028b168bdb00144db4073800a01ca2ecc0050bb1132e00284ca8bd70014b3942f3800a0bca2e0c00524cd163e00289448afb00144f6455b800a2df22aac0051375148600287008a3f0014b2c44ff800a3faa273c00520a91396002920e88a7001422944d9800a49e2266c00529ed13260028fca898b00148c944a1800a244a04ac0050129112e00284fe8227001408942b1800a0ac2214c0050c050cb6002832c86c300141b0431f800a0c7a20ec0050af90fd600292d287cf001495343c5800a24321dfc00523cd0ec600284cc86f700147ee4379800a3e2219cc0051fe50c8e002868c862b001439142eb800a1e343d48dfa85d321cc1a342db805200bc256895a846308c4ab342c79b6a070c0df8d98858b4a1459642c38952553a159ca7f12624e644b48ecb133d01de03b8ef2848f25d40dc81bf1c590406080896f037e38ba111c1c512dd026604c81d1038a07646cf4099813206e40e18da2842b121c840420397b6407a0cfc6bf1495047e1308918822f01343ba41158e4208c200cc715003104060dc8656819f03d443e40af898a1072056c72d0b1d029e39b84e4813f1d6476b407780721362036c6cf062900662a583f48027076c6ae400f82ae4ba2003c0f5091e25fa002c0050cca001a002c00f000e4bac002400f800e0014079800f14764a5431b400f800e1da4002c005001e0402002c00f000e004c0b29077000e066c0cb871f0bd617c43be8fdf041e0012009c00f0202004c51d8203001e1c7c0098007032e3f7c0cd8a3b26fe001638f8fdf12ce00142148cc5185a325c5f48ca90762337a009c00f000e058c00989c720ee1dec00284291df219cc39e867b0dea141c5e5809e8027001c0b19077000e066c007877b188e0b0a007c00f0042313c003400f800e1c4c386800f00261da43c04013800e003c0798005085219cc2488c1321ea06740cc8686801f001c0ca800f0e261c34009878104ba001c078819d015a00142148ef9271617ac0cc89c70a0e34cc69b8d2f17ea30ecb6884bb0aba2cf2009c203001f001c0ca867300321c4c3868781144a001c33d86f5033a003c00284291df217ac2f6807703060f24036832300262cf459f8abf148e225c5a0406d8ce619ec37a87130e1a1e04036800480ef006400387130e1a1e04339867b0dea28940ce800f000a10a477c8183138e141c036cd3319b234bc5e58c7118762fd49f080d912f2246c2ae8d308033001c0ca80190ef61c7cafa833a80331dec319800726fe06740ca800508523be400385eb001e00641918013167a2afc52390e900ee438c0c18af3163647f453e4019800a10a477c8cd919da32946978bf5176630ea009c3390009003e0cc80078e3e004c036800f015e004c036800f000e1de400c960b278a0144027871f0bd64e2c19d9103128625643fa8d0c8033004c33980a7000e033c03680050852045424780f505ee1bcc34381872d42006462441158026029c080c6730e7a271c00284291df25bba053c00f00da004c38f80af019e001c801806d001e492408f8c0524821de486e8beb0026068463f818b014e0bdc25880051a1a2fa463284790699029e036800f2492047c6029241000e1de486e8beb014e004c63f8005007610a49d287cd0fb200146808be9078a3192067c00f00da001c3bc80132716440c38f833b000a17ac64b8d0d0bea2b5a057d38b066d02a61639644814339141fe406d800e004c3be93aa802700142148013015e033c05785ed0bde001c010966d00da02a49c58013033e1df43bc82f70446040401080a11f564aa40564101831200146458d2f19da30cc5fa8c71029e12ec1a640af80da004c0038021000a10a43418673015e28c499986f325520baa057c0130bda17bc00380212cda01b4054938b000a00ec3be87791f564aa4b3e80ad138e141c6458ca515fa34dc22584d90daa00043da40ad8f660baa036c007004201b424792e1015a001c036848f00260084b3e859902b604043d980af13090406003802100da123c009859902b659f47d580af27e5033e0cf8ecc815f00142148ecd031a5a8408a40ad8026001c3be89fe814306245c8406d80da004c003877d01425b644ff86730cf61bd400284291df2067c19185eb0bda2f4c5aa40a180da001c3be96d9002627fc3398c2f000a10a477c85ed0bde0084b3685eb0be24aa405683230fba470c5a180a105b615844ca84a0815b001c01080130efa27fc00284291df2063483185070f5e) (ReplayFast.packedGroup 6 0x25c2230c04d12d90e260268964864301344b14233809a2582116c04d118d0216026895a80df01347f34031809a00c2035c04d010901a635384c929260c8a029c04d207e478c23082b904521de42bf85471a1d014626a8322809f1ab4310404d80d61b6c9748051009a013c498405180a2014c11985b50db601a403787770f661ab429d4053846601440bb8d4c80a3261c332832107aa08cc2da81690db601a4029805100de08b41c4907311ee231435688ff0a7241044868a1f0c42245a47fc7b30459231611686db0f662fba332c2330b6a1b6c1168cc725061ba45f7422d86420f540b48a07122257341164389a2a2231447f4233809a013c33280b104660e2419042338db601a403785c50b4e14cc1198bee864328343d880690db601bc1908538922716f405c490d8d9646ea47cd0af117e2e8a36dc04d00a614344d886db0baa278cb6085db13ad1af635e857491b31bbc171489b895216ac0c296308f2f150c3c7875114291c160d6962503611be673a81bf1b050f465278a92879f0f3c97c429f859e1a4c3c486b704de0f4414f87970df21bf410382ad016e20fc44e88b32afe1254815429f84de1adc3c488e711be206c44e8537053e55fc38280b70a2e536243ec0b710f9225e39b898306290c86026805306425af45f7487d8a2e448243dc461238121de3a691e301261e020d1c1a3066d21c639894ec908302044204685894e116caea96aa8c431acc34b82d504d642bc50188bf1401161e25d8a1886e70dcc3109456872307440e58e6282131cdc8ad89a707860e443c8858707260f0c8f587910d0a04248ed875307221cdc180915b136a19e413c86570c1a0df420f8aad049d215e124824d0db921060d581af107303ac0f04579a32e48343ab83f486a70d4c2bc91a48feb1b441fc965a862f1acc1ea831720611fbe34f8a1a8fcb042c8cb468d8c0a20e4346465f820604e4a0d865e8fb71d3418a479d80423eaa3b3c32b26791d2e0b09457236e040c8018fef0ae60a9226bc4d724691bfe0ac941e88cf121c58a862508cd1aae01092a88cbf15cc18f451d89222f3a08ec4bd0a3a1f9408e455f8836157a2a8c2611295143e0a98550859b099c166850e8b3b04643ce43ed87ba59821f2c2a505f22f321aad6bd14550d4e1fa901086a304944a5429d93de5a72144ca150e6a1844aa0832d053909b61fa813c840f0f4450782ac817308b45c587af14a22e2405c8b87040e0b8c5448783045a2e2c1368b23108227141a883cd07ee2bfcb2e8acb05f60f0c14488bd221e16d45c189b92d6a2dfc5c2859d06a50d461038a8907ba081c54486b7059608b45c5826d164626fc4e18f170786000456583771e4e0a44a228ad30f5211fc0a8838b197d02e611680b88513081c54482cb04ce09b4591884107860f743ed422d84da2c8c2ee85d70bbe2dec5bf95c316c9081e1368b23045a2e2419d8b8b04e62364103422d86762e2c144826d164621041bb835115fe08b487b8b8486a30cec5c5828902562b2a19dc65f05122b2c1bb94db15fe0f641c288410f2e23ac426840f0f621d9c5c3428984da2c8c1448b8b2ae6081a144c26d22a62c8a136c6ab15fe09b45c5833b170e5214478883b06a109b61448b7b04da176c5b2426d84da05ac5bf81690f5e2e243558aff108212a42d785b50f36237c29b8351a1ca2942136c7af17121aac57f828916f604b43a5833b170e024c3a683e505ea0fb4565873710820e941aa916f107e20f41098727113a20b45c1835104da2fcc1c18b850f021ac43fa42898d562bfc1f282f506762e1c3f783a520e623ac3d78b89159216d437f8b651f2e0a245bf46ff86762e1c41f889d0d6a1bfc3fac633206229423f7c3ed159605a40b5862d16fd1bfe3558aff06762e1c41f9073113a23ac8878b8314a21f1cb3281f524da2cea355c3ed15961bfc3558b8a862f22dc18b46ab8bba175c355476785aa294237fd4db15120cec5c382cf0d6e0fb456583c505f22104ac086dd0c660e4caac8093000215c42b991db16c21b7eac3824e867702e4a1b88410dfe2a2419d82068d572dec2be8b7e87db21041f68b892512237c17885370dbd0fb63d783d30d560bc45c583ed11e220ec36fc07514a11aae5bf816b10820f4c2eb9151171641cc47592890cbf1ebc5c4465d8ea214821f6d0410bbe2e145b2875b0bba2dea19dc8410676237c3cd85b50bbe17745b28f9716f50cee1f68f7b10e241042ef85dd15fe19745c241a383460cea144c65f0bae2e2c3d88b8714a209ac144465f90821e5a144c8410e4e2e0c2ea8b652a1a204c44e906720e623ac3cd85b5215a1aac24f8a5105aa232c14481f5014a49ac2748633139109b65448aff2d6a09b232ecf7116f611845b2455396461504594446f8e4e5a721f9c69705aa204c44e846e869f191c86b933d0ecd0d3616a8a4885af557c02982d6862f1acc34b826b14060b5446288cb081e1b7c209824508fa053c1a641e58bba2d12095c3f30e8a1e0c39582ef070a1fbc3fa9177221e1e5c3cc865d0cbe407c55088f311ee04ac412882d119e213491e8317069e3e9412181e503fe154c92a94588feb0fcc3a288e511d620b442691ef037e3e923f7c3850e5642a4207865d262a21223b1c13d021a1d8a3eec83b0f8227dc15647db91d621344738813050a2a3c207421784de)) (q (ReplayFast.packedGroup 6 0x17a42f281c9195a0874405886500b2179c2b3857719f6187422a8cff09de13ec604924d0e02069a0a9c3410bd217940e48cad043a202c4328bd10bce054c2b38577029633ec685861d08aa124c67f84ef09f60bcc6044153868217a42f281c9195a087440387e300920164615803702b62f442f387ed18c603f43dc8087011e022c6048be701ca030c0cd949b1a0e054c01683050ac233dc24594e319ce224425b41c986de33c40e48c7d086e1fb46318d39039a302221bc1c918fa0dbc678836319ba0164615803700aa179c2f285670aee33ec025843719ee11b4228885d10ea1ef221bc48b04a2101e2038cc284a3094411941f78aee33ec0258055029611cc8e641c986de33c41b1840919b9054e02a9260829b4984631414b8bce17942b3857719f611cc2284145847a0904661801b1a1501860ad85e70bc610d421b8d1f08d611e42588cff1a16017e07986590c3d01665e8874a80af102467840558bd2179402f805518fa05240a7814318563374625805706820d8c8018cad24ae072202bc05518fa050c62581491856053c66e81511a0604fc5e8865e80ab054c02a87e5189605040bf8c2a80ab054c02a8cdd0296051461591b718950156631805918560504625814d1a0603f402b805500be04fc2f485e703ee2f9c0758061115620143db808f18121bd438c8cac80c31dfc685806100be0d9e2f285e30c8107de631805918560534681877f1a1603f402b805500c2017c2f485e70bca178c04587b9115a190202cc15300b2015c02a8bd10bd2179c0cb81931a0e2f9c04591b71896051c07f8d030f6e1f5446681f719ed07262f485e30aa1054e02c805f0bd217941a081c91a0605340a381531856312c66e817f02060d8c1b38c63195a087440387d709791546186832b0f2912f65e881970326341c5f3808b0156233425884bd19ee33fc436831e83930d0402b805500be17a42f385e50aa2312c0a08c2b039232b410e880702fe22620e4c5511896051466e814118560d74678817f0392318a44ccc6301fe1ee4045886b83262f9a414c17f18c51e561008c948aa30d0402b805500be17a42f385e50aa230243ca80f90216040c6318c2b011e052c3dc8cdd100e0d8c10e8cac8f2b0d04030805f027e2f442f485e70bca4c849378fef0ace15cc67d82a508a2218c404821d0f291546030805f027e2f442f385e501ca1544990926f1fde159c2b98cfb054a114443188090e321e56656836319ba400c0a58c2a8aa3018402f813f0bd2179c2f2802d004a04cc6058103018a0a3c61584ef029633741b18367195a086c4058865089e33ec24285510f291c662f485e50436087414783410186009480846f581ca094c1b192cf12a20cfc906933f150e4c1a353c6a7039e072c6ca46a79b460754717469bacf23d1234cc6f507f918d639487a8813b02742d9429385264b9c48345978ab20a022a9c54b0061116e2cb87b30be6116c2cb86350d3602e456f8bc716661a642a9469b893e1a9c2738f808c6b166cad245978f6a165c5ad845a8b2f165c5994619a3fa05a400e459795be299c5e2859587a651c22c3c4070509005e00b93b48b0b0bc4888445b96b217cc2c2826915be299c22d8b328b0b2d6405c8a670b6e10bc34d849915be1cbc2f9858503f6253449388b91142228c0b480a510d6205441484c128da48f42c38aa723fa2c622c3c3c7258a083c4c78b110a12165a2a9c5b90e31116e13582f1085e2534408889f1132101cadd4227a8fe089c86082c0889311d42c3433b8bae2ea2029c0530f5e2cc2029c4b10f622cbc19d8053163e2b3c35a8ad31489014e25889a5164e0cec3ab87b1165e1b443d683cd29b61e0c02980b92bb2239c47288df1152222c2248543165254d43d48a4488932bbc59687490f622cbc35885e5135216543bc876f0b1e13fc176844908b6233c30c85530c6a236c59588ff03d652424d4c7570f622cbc358878d2af61124a1986190c6618d41448b2a86771ca419d49a78a86579402649a58ace1ec459780930e9a1b44a6d965b15de0f3405c95d90e52239441691f515761cdc52292f307061e0431990432dba2cac4e08b2c933f16dc05c499b8cda2bc24cbc6311729265611681a693270d74509498b81722eec4938b58930f0f4c20849858672044c0d349838ebe0a924c0c1e516bd25fe34087ab1fe125f61e1897b82ee256a36dc3c70db525e61e1952e91f31acc47c481d8e561a7c40e4977856a121c3b686250af6450a4bac6810cf203a41bc497382b624f2301c15b0c05225e19c9574809b013444b4109809a0422389c04d0e251d6602687588463013411842db809a0b6a2dfc04d0b7d001e026800692e30134609496f809a582200fc04d003d0456026811492db01346554967809a3bba41ac04d10691c1e02687068f2701343c9493d809a24f200dc04d00351136026844c92cb01345354659809a19624b1c04d15cd2586026963e8aab01342aa495f809a3f924adc04d1365256602689ae8c1b01343064955809a26aa4a2c04d13511cee026873a928701344d34941809a2692053c04d014d24de026899a923701344cb4919809a264a00cc04d0031245e026898a85ff013417f4911809a2602486c04d12f923fe026897a918f01344bb48c5809a24da32ac04d0ca91dde026905c8db701344b94665809a) (q (ReplayFast.packedGroup 6 0x1f94079823918c648348cb91b70ace009407c810d185600dc0228cdd0e0e255c6858cad08fe012402d8c0901a6023c803405b8bd218044818cfa808b30ac01282390bca178c0228d0b04b6147464a8cad062249ec147829701863022022cc2b004a159c631848917a2179c2f2847f022e22ac456885d0fc61fec228843102aa33ec6838c9508a6133c304403380b20114244803319ba016c63e81571312231c11c82571a1632540398d03022e22b43fd8155015f46dc615407382ae01645e880af085204e202dc0450066337402c805b1dda30ac0398d0312e6327c11c825718c6040c64a4073808a016402d8eed1856033c683855900e612c42698be7063604c2039c0450066337402c805b1dda30ac0678d070ab203d4379853509de052c44a81171a1601cc073414b80b23bb461587e9086204c61738c6280e730ac66e85e90bc601cc92d8c9481cf01542f385e50b2621fc42e844f038633ec2af8c0880b701140198cdd015e016c68140cf899e033a057c15b12e6231c11c82571a16039c64a403384ba00ca02dc56700b6037c23f80af1a15037e02a8590815f01145e8847119f6106c28084d1038602bc2ad8c0880e71814611405b808a221c44a8117089a342a02bc47f05d2045a022c05b19ba01cc02280570ace33fc681847b00b246dc6818c7d00b201540988591110e225484d811700fe342c20486ef19e24e6406f413198fa318c0d381b7036a33c460480ed8122218202bc07318fa015c60480ed021606d463140ed80b204f202bc0ed17ce01cc63e805b19ba0244430805681db01647768073027a02947d7404580e631f402d8cdd19fe056c24580451a163ab406fc1c3181101160ad80df00b201542f485e7049a11f40988c9504ae01ac5ec80ed18122f9c0228035257602240fb87b701f204e2098c24d00b200e40fb8c9f1dda318c615810386660552039c05b19ba01640398d030916006c11982511a16105c12b8c95234a039e01c85e50bc6052c0fb892310c501ce078815700b6337467f80550bd2179423d80731a7e01ac656823904be095c0248d0b192a045c01c88ab1162225403288050a9e035410d8be718120a3c90b407388f6055c02c85e70bca12342408d0b19f6045ca2388aa80b701645e8825d00e5016602d8cad02a605641af8cf1026233dc02c8239048208f46858cc30eee03c40738c7d0382302202cc103185600dc0988cf702a6056402d8cad00920164681834100aa17a42f385e5043a202c402880910ca072412c820b198600cc67f847b25761f2c5f380cd01aa332c6048cfb249a13bc2274033891203d4019420b82a6072412c83410bd2179402d8cad043a20140818c2b006e04c467b835f19e2012402c8d0300aa504c67f84891312102c63e41c9868217a42f2805b195a087440387fb026233dc0a9815900b2340c2f18c950cfa072423d847f19fe342c46382611986288c13f8be683930d042f485e500b632b410e85e302a6040c40588b1101230ac01b813119ee056402480550f960334383814d8c82342a081c15300b632b41a085e90bca178c0819003256a0c3464a823b24b104c60a9805b195a05346158103026208ec95a8c94829b0164681847702a60d7c678805b195a0d0402a85e90bca15740688859108a20243f5821d043e08f4147829b1986302407391610299054e02d8cad00b2340c1a085e90bca337411f821d100e214c0a98c2b039233dc100c47701a1072666e805b195a08fc1a085e90bca087440387fb02a630ac0aa8c9523be0164681880b1162045c5eb8d0a82ab17a42f183110401054e02c8d0319ba0d042f485e500b632b411f821d101622c408b8d0b17a204c467b90030267284c3a9868c82630d042f485e500b632b410e880710a6201402480591a0601542f385e3007611dc3de84350aae341c0cb81a118fa035c5f341178bca178c126847f0c81016e1b18cdd06da0164681834100aa17942f1805b1a16093423f8641116220dc1c7830d200630ac18888ef192903462f385e30aba10d202dc36f19e20d8c66e840701a204cc09888c719fe016c2bd854519f6054c06a80db1812045c5f3405b80b2340c0688131118e33fc23d856700b609541b78cf106c633741ba836d17a217a42f385e50bc6260c18a900327c630ac64a831104021fe442e845119f610244a580f118f9034602d836319ba0dd41b6834100aa2f442f485e301a20c5415293e320063254615831104021fec418838e81a30dd41b68bd10e1e03440a98cfb090e209a068c37517a2034467f80df0be231f2068c2550922262463e80d701a22f9c60482a92765054e02c8d0308e2012c02d836319ba01542f485e302a633dc5fe8a13192a400c01c8c2b0f920c446a2415380b2340c238804b068201542f385e300764f4c0328833108a10d42ae838f11aa30aa02dc36319ba091464a8bd10492330c5fe8cf700b60dd41b6897719f6079c12a88ef0416055432985e70bc6231c756806b19fe302407684f517ce12ec600405980b2054c0e48cad06c633748ef8245267a32520e4c153047e090466e877f1a15054e1828153068217a42f281c9195a087440288070092016461580370bce4fdc63180fd0f72022c5f393f718fa30ac01b815b00aa526c01681ab280e33dc21b8cff01be11d43de4437891e1662182c1530682) (ReplayFast.packedGroup 6 0x34464a80db007633dc0198c4b17a217a42f28cdd01be015c68592650c0a00bc20f841b064a08344848cfb062a04cc23880610c46218c65688092d65015e04b805500ad037e037803b19ee00cc62580470bd2179c01680f9020a49946318d0b011658d408b40db815200ec67b823901aa3374126823f1a162ff465640d582be4ad408294490359034601d8cf7015212240688243048a330c66e80f512dd034604b805501a2342c23f805719ba0d1c037803b19ee02a424480331896011c02a905b144203344b78cc281a301bc054803b19ee00cc62580470bd2179c2f280d119ba019463e80f302ba05fc3668c63195a03fc0459515114d0346054897100bd01be01d8cf7015200dc615803517ce034407784d30bca27d4244893b088e01bc4e040d181de12240b0893b00d502a60198c4b0152033e0df8c7c817b13bc22a8cfa815302a4057c0d118c502a60548d0302fe30ac01b8cff0066312c02380550bca178c0c08be701b61df43bc80af19b902a60198c4b00ca31f405480fb01fe20a461540a980ca31f405e8cff08f600cc62580470bd2179c04b80d118c6033c60480df10fe1edc04480a8819f33fc0328c7d012e034463180cf185601540c0834317ce13bc06a81851a0d035606d847b0ab20472068c0330396312a067c0bd08f6015402d887f0b2102f601b803510d630aa054c18117cd025e019856b189501862f385e50ada114201dc03b1a06178c2f3806108ee10d42ab8d07040230ac0cb805f80ca31f201dc0610bce178c01d8c2b00be33fc247806518fa05940798097086610d425885610c3e166468387b3030a02a204bc05f19fe123c0328c7d02ca03cc0358239007630ac23c846d012e342c67d880712e235c43fd8cdd02aa3252057cd0b049a528a02fc5e70bc6018423a843309762f9c01d8c2b1a3e1584683805f033631f202fc5e70bc6018423a843309762f9c01d8c2b1a3e158468380331896063c02cc1b318c500ee030803b0bce178c02f8d0b08f210cc02c8c7d015e337406780331896011c02a85e50bc6001c661824b01ba44e2057c05918fa179c2f1806100be342c23c84330962103466180bd05ee33fa02cc5e30bce018402f8d0b08f210cc0c98be7097e016202fc16100c2179c2f18493015e10cc25880d119fe231c661877f19ba103402f8c7c81a7062c63140d18bc6179c03080af017a10ca067ccff017b12ec25c8be70342341a057c1610bd2178c031847508da33fc67d88c71986019463e809701e6201c6b887fb192a07fc13f886a80cb00cc0df8c4a80c300ec0198c4b10b22144404806118fa0194235806308ee11d423c846d1a0633fc6858cfb015e30ac04780e903763022057c0331896011c2f485e701f61edc0dd80870c023022047c033189617a42f2816112ca2f3c66e96b3195901960308c7d108a00ec0198c4b008e01540d981bb037a318c6048cf10a46330c06e8065049208f4125824319ba32b46858c9503ce0d7415c916a80c3214401d8061011e340c2ae805b1855023e42c8809012e2114428803b0066312c02380550bd2179c04780cd01e203940758065198630245f381450492090c0448cad19ba32543db876701f630aa047c08f19fe059442c8809012e214442e803b0066312c057830f19f502be42288590066312c02380550bca178c242833f0472019406a80e11812330c75689231a15023e0b288591012025c428885d112a00cc62585e50bc603cc247806b17f208e42b386410832342c67d8971179e023a04bc0331896179423b847508f211b46818cff1a1633ec0b280f30a3a25c4047cd7100e732b466e88a71929018642287eb0066312c030828118550186428803b00b700cc62580470bd2179c0c9817f17ce318c04580ff0f6d01660cb8d0680670164057805900b61f9463180fd006633dc02a85e5241a159c030885f083233ec2bb8d030aba4a94100406180b2016c3f28c6301fa00cc67b803b0bd2179c42982011a0615dc0308cfb0ac2012c68387b90116066c5f3405b98fa016402d8d0327b606e4631405b80b246dc615803319ee015423b855d01a2214c42288810fd6162c04b8567026101162149010806701648db804519fe00cc66185e50bc601cc9069197021a016c43987ff011e342c125847d0db218fa047c025005600b46158bd1017a33744b3824902aa488464a405b80b201cc8cb810d004a00ac016920d00b6318c8db8c2b17a21f9c0478d0b017a33744b3922127ca325205ec5470cd5023e442805900e648342b391b7185600dc0198cc3008a33fc0708055049611f40fb85911a0501ce0198cc317a231f4205840d19e233742ec81f880b701648db8c2b006e00cc661804519fe038402a87e522be4f6c1738c7d19ba340c2b3824908f6037c44388851002225405e905b02aa045c67d8049192a342c65681e72879011602c80451a06016c63e87e5091240448db802d217e10fc26781ae80b70114681805903b64f6c80891b7005a42fc0d34045891200cc661807318fa0114047815900b5023e02c91b700d6426c07781a680b7103466e4045847201fc03d807318fa12240198cc300b217a42f3909b026a04ec8db8c63004a03e408685671856011401b8cdd0e0e255c6858cad08fe012402d8a111812023c3db4073891200cc661805900aa17a42f381571312))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c0fb826708560f7c16a88f511e223dc409881b10762134a36950f054202dc18b8b2d06022dcc1d0955915b1034e3d2875301ae07fc5d186330e6607dc0bd91e3042e034c10042178f4a1ccc13383df05aa1acc810870301a62c7c106d24b040e070c516417b851e1b543a981ff174618cc06b81f705c6099c1ef82d502f6080481087030e862d9c4e786cb1fc246bc8ed832f107e0e8c55c42018d6640740fb83df05aa1a5c47a88f111ee204c40d82cd10762134a3682a10d960c5c52a8cc7156d05ee0ff8ba30c660a3c36a87a501ae0b8c16a8709139e557c1128fe1051a08ac8ed832f1732256c0bd84a9122107fe3d2873301ae07dc21583df0d2e1acc46188c1117e216c4078f7b102e42bca36902111761bdc3a1821303fe080410586310fa618cc2fc81f523b62e64a5c8ab884171d0c39f8b2d0602175c5d5852117350806399870916e61e9458f80d389ca034a0ffc3df117e205c45d82131ef640843a186f70d664c4406b88c1101e51b485788c310b607dc34b820103fe2bea100c3df117e3dec810873f0d664c4406b88c1101e51b4857842b051e1e941018b2d156a101446241ff939e40fc319877b155e2bb42fc82fb13b107de13383df0bc61a5c359878503ee55fc46088bf1f0a205c27c950e83ef099c1ef85e30d2e1acc3c284f109ee3e1440c907081af07e4046c1f705aa1a5c35981ff07aa09ac50188f9215e22dc92592fd0826103c45f808d01ae053c80e8733006a4604055899d186907fe59594b9067507de0fb81f98f4a31ca0fbc3c714be2cac45b85d716a22ea435685c30c4107261c283ce83831aa40e0943315590706324862f267a40620ddc3530376526a0dec5730d3106ee0af815c809f22dc02781e4836b07ec7c59505050506ceb1496190452117a0d7c3d50ff9068617c81a2833700ac0128113010900fe279803e832725a48a78cda82bf1c84181811112a905763af852082b71ad480e415780a629e20aac75728ea03520a9c29512d5026e82980e50192030c367809b2b6905363268f3708163c3a0a5cd7b03b207146d541459ca23a120a0c573130504e61ae8c9281e306240784135837e351a038c68300e20212099cf8b25da0a2a098c4af006101ae041807b145201ac4b28c0e825b0504096412f880a3fc2092c39b024a2452096c047006e0d1208fc6d511b904761118446822f37bc747855d1d15040e7fe850d0ad2033c4a48b6881ff058c4ef40f5978a4c5c00140f18316007a004c56108f20022075c127035d039e2f1872b05e21e2429f87d10b09037e2a4842681b71d14ae540d58f1e269a069c9972b4903463428f92819f28cc1e840bd8ebe0f92057c3ef042d02b6246927c81531e342bc409780f6047a047c68912e902262db80ac810f1d3c2fb4073a3ba28e2037c9a116e101969ab865a80c718dc10840619d7e38fc1a48ea680bf1f941de8309232d01761c88e9303ae38b202dc1350276151c086858e80b3107c42140578a0a17d44ba844a80ab06a419481ac8077515c8db8983200500ce085880280371b54515401784b6181492f9264800f019463e800717ce060405740078036340c0038c2b0076341c2ac80a900ca31f407980970066312c07d806f008e01542f485e70bca165c00b87e1010e022442e8c090c0202f4062403b815200ec67b848900ca31f426780f30a6613bc00d8d03012e00cc6258007185603ec03780470bd2179c2f2819b17ce016c67d845510be1ee4045818518c5006e00d8057181200ec67b80a909122f44179401b8152015c60480e900b233ec00d8be70066312c0038c2b01f601bc01d8cf70912011c2f485e70bca13bc2b7845510be218c3dc8809011606fc63181d718fa57546788165051e0ae403596471959015e02c8cfb00362f9c0198c4b000e30ac07d806f015200ec67b80470bd2179c2f280890f7e1ee4404885f00ba13bc22a8057089e01940968d0b00c631f410e816501e61b34656405d815200cc625806f000e30ac07d801b17ce011c2f385e901121eec3ec806518fa1b8c45240598066312c02c80a900b600cc62581cb0e02318a02dc033189602a4281805983aa302202bc5e70bca11cc227401b807633dc05490bf0052493a003c03b19ee02a4244805702c2001c5f384d301de4ffc0354007807633dc02b8161015212240198c4b00aa178c00d80591986001c07a88c7127a34fc12b806119ba342c6568c95100e202423983490ff61fcc67d93d928b60c342b3812701f204ba02cc01b00ba00ec67b806f0066312c02c8d0b08e633eca1984b100be1f5402d80ce80bf02a405588890116302421c8c6280b3016402b8161007633dc05484890bd2178c02f806b011e096c4038c950ff62be202fc05f0151006e02c805700de00ec67b80a9091200cc625804700aa006c4028061198603643e5889500e6342c047805f81e6017a039c05906cd018602b8161007633dc05484890066312c2f2800701ea24f469f825700e5006e02c805700de00cc625804700aa17942f188ab0f7a035c06c8c7d1986006c0a64059807633dc02b8161015208e449e8cc30492092c1218cdd1a16325430284fc80af00cc6258d0300b22f9c02b8d07032e31f40d980d280b300cc6258193030e016463e40578b6a02a401d8cf7014a034464a805704b2035202bc5b5014a) (ReplayFast.packedGroup 6 0x272098c4250a9604c20d9c81b0426434a0c4c6e70dd613620bdc0070a5d04ce7c1878081e3001c96d40a79de63c5c13f8d72811b001c3da404386be056428f40098baa2932003c7af000e002452d85d714ce001e05c80070f5e1ecc2e48cc716b6010c2eb8189178a2ccc34b826b2a3203c441f40438d5a00245d68bb10c422ca2003c7b30086001c0048b4716522eb445b87af1761010e3d780070f66010c0bd8009026602345a28b4d15ea1d441a6869728de0f6c3a294851582174c47a89370e76029c4478633113a05cc2028b4903664c3c5a5408d82f6001c02187b3026600243518b97175a2c1c3a882d528de0f6c3a2948515aa174c47a89370e76029c4478633113a05cc202808d03664c3c5d5413380122ec2021c00702f600243d78bb100122d1c3c287b306960b8c004870d078e0c043a98733172e2eb454a86db0d660f7c1338043014e1dac099818f1756359c2f287232081001e3d781f90f6607043a987330bae0c040f2817b17422f141e3834b0db62a7c0b482670d6e001c1b841f983ca1ebc3e185d7166507de05b84de83830794351899f093215043c3817b0e6607dc3d781f90ea207fc39885d703122c4435487b303820bbc5e28bc10bca1ac490287490cde468c43381f523ca09f20ffc5d715bd07e65d08b0315a251bc3d98b9c83ef07940bd87af0bae0f243d986a309321e1c5e28ba1162207dc599826b21ca001c41f88b30dae1ad43588bbb16f221ec5e041f78ea21ecc5e2899f126e05a42d0888d10d2029c5dd898b0dae10bc13e40a78d52029a0f2c7af0bae2d620c4c0091762116c5dd417b8f5e05ea078ca6705aa204c44e88cb2cbe18cc32480f10db905ee2b380091729015e02b82ba829b19340a68409081a3c5a0a7c157163904ce3a781c080131ecc004412f8bbe293206bc84f1f7500263d7800901ae1ccca5c85630cba150c2e3878b122e51d4013802b0aaa3fd42d5934b080207c433b867f291e1e8c8a782e32b62060c0a540d78012171c94186770b56150c3d7856281a7168c4b140b787a625741ec805315d101c61f083d91621013e25480708013171c004404195be177456840098f5e0024a5c8f970a4d00267cb80090f5e0cc2004c7af0f6652e47cb8009016e013c56f86c107920104200876316222e8426f930c816f00247cb83d3297202dc5728ba50d820f240208b0d08021d8c98640b79f2e5aea020c3c9160100262e387af0f663e5ca5c8041061a00245b78bbd165e1e2417883d301a609ac1d1883d20e623dc8208ba510e22e4a004c5c70f5e1ecc7cb8041262e0f4c05b80d3061a234410881db07a60bc43d9873309de09ac1d1883f107a14dc8678813104a211c5db898708261cbc0fd8b352d5e3e2c1458383070a0e2c1c682d3063218cc23c84c3161a002425994231b8102de2e387af0f663e5c02084a905e20f4c05b89810d5a035c13583a3107e433c4098133176d035e1e985c70f5e1ecc7cb804101a729b452c892114a502de1e985c70f5e1ecc7cb94b900820c343c584b101ae04bc36984cd016e1e7c91a801f0c065a5c2008227041e298c1e982f104d60e8c41f90cf1026034c5db412f87a60bc42018a09074620fc8678813176e298c4108f8b051612fc76840b7899a1e7c05b40d787a60bc418682651c960e8c41f90cf10262edc53180d390423e2c14581fb097e3a8205bc5c70f5e3e5c1868705003d01063d785c71f2e02dc06980d705e20c34533807504d6165441f8bbb0a2601041f980f18d622f0206bc5c7009e0f5452b89210171034e05b85c71f2e52e43d780d3009e04a2069c6d505c62a9420183d31e2e299c97c945d04d60e0c41f85371026211c465841303ea076c5a794570312403a05bc0b729721ebc59940b78b8e3e5ca5c80898bba2c9a033c83b0f820ab437e87988087010c033808903f2035c21587a10f3e2d4c31096d28113035c0218067016e1d0c3a2870303ee099c21583df03f21e843cf80d3107e0e8c04440d3816e1cfc0fb826707be1a5c359878510262274aef82cd1416407424a86cb014a145caf140b787be1acc80f819f11ea0124409828703ee0f7c16a86970d66407c2e98a6911c623d431e863b029e204c44e8a0b14324072033c0d7085607dc45b83df0f0a1acc16a85e30086019c47a90210e864c440fc8089878e2cb45778b1f0c622c9a033c26710262874505404381ae07dc133842b0bc61a5c35986d503f21ccc0ff8ba3203a18cc05b8043011222dc03391e315622cb4a37948515b223d417d89e70cba2eaa033c8b70d2e1acc57d806728de521456388f505f6279c32e8b6c8113035c0ff80b700862e8c319873303ee02248f19181166d022639980d7085646045a9404380860f7c06988f7109a0222069c6b3262226648104089974618cc14787a503ee0f7c16a86b3102a1f14839946d11760a841098317139e52bc58f8ac70d0204ba021c7a50e6610ac1ef85e305aa1a5c359820317b623d447988f111ee067c7c38869102621e441d884d00920804a36831703ea2cb456c82fb00860cdc1c1877d082a076c8c094b901e207945d58089017102de06b81ff0d661ccc133842b0f0a034c0bd88f5016e204caef946d040207d48ed8ad884031ccc21e918103c905ee13383df05aa1acc8108703041a082a05bc6b3203a145c5d186330e66)) (q (ReplayFast.packedGroup 6 0x1240238e1b0372389a059caa3037204d204cc0d92165020e18195c72bca245c2d3894480bb01740418f5b0ab23872041c55d0aae388202ec2df1ebd008e4ef941d03e5001604194750ee21d943c7889700ba0014011877d0ef602e425287f10aca1204a6d9531000e1df41c1860f0ad22a445cf8ad12a4a2e72041c05d0f1e1d943b8808329b602641b085c104624fbc0c2914f0751026602e808329b60e5c3b887650046150c2d280990f1e41dc37685f12b620da204cc5a50a86017404187710eca1e3c44b81a71b66183c49840838ee21d943c780830a86169437d80d7048d020e3b8876512f61df43bd805d0046213c3c786731f76579403185c50c4e1594427878f0106044c2d3915f269627e41d48ffd0ec20312041c1c10086091a031c78f0a9236ea002c00700461ed43b2878f0ee20014089897b00c61694339940906c21704a6d93ef02ea061406583a880c71d943c78771000a044c95a87710efa0014011878f0eca1deca3a8917142e07ac33985210b52183c12c8083036202e425283a9281a018a041d4e704b203fc3b4966b1f761bb4a6d838100fa365c3d584630206018c2b48a33094a00fc5b1405d800e008c3da4005800a16bc3bd85ad0a964ad433b9039264a31d44209178800b001c12c80230f1e1d943b8877d0ef61ed48ba88ed267a19cc29080270056539c2d192b50c1e01743d580050132020c91a8c5326850266476802708d215a404c83fb109e03fcabc409985c6032c0678368812b00fc5404083834e1da43769342804b49341d4402380461bac37380250f621dc43be9239010607043d886e70dd648e43c78189012a0d6c4ac8099095a156a04cd239075102563c787710efa19cc0ae85a5003d020e91c878f06ae0d840ae801f0b461694191890d0ce9008e012839700461ec43c787710efa1dec3319465010602541ae835706c2100c0ae86c70cf60b0491a86ed01be007a04ac7710f6251943b280950dda070204ac78f0132420cacd8bd50be20d6c32e40838efa1ec401280230ef6198ca3283970f1e05d40418fbb10721bb40bf818500fa0b2404a854322f2162430584a50e1209a204ac3950f621dc43bd867306c20d648ba9059007a566c22387f681071d943c7877102261ec43be8083003e4c642a1892908be3e5c7fd85cf0123129405c40838ee21ec43bd866328ca1e3c2d285c10ce60d841ac90592b3601de76481bf1cc500de23e847f054d0096012817712b6009642780230f621e3c3b287710efa1dec04180770672044c1fa80251f762612012c84f0f1e009437386eb099217b2012c54b004a00ac2b2884f0daa1f7c00a85b101220ffc1f18f491e9e3d2c7318e1108f6038412586b9008e00dc90e85f326c243e42e28446812319ec05a40778106213c03b867b0122009c05a8a6f012201dc36380830aca1ec43c7877d012a4564375822d0166056419184cd0b4e16a400f962122490256363802313d64b4415f932504a62fb404a40b38aca213c4b78994812b1ec43c787650ee21df4339852103e6094ca0e916902c6007c2d281a68123020c03b867b0d8e15943d8878f0eca1dec1858673023a1524098860b00620c8c9b086eb0802420c04884df0fed01de041856500461ec436a878f0eca1dc43be877b07fe0f8c7a48f4f1e9611ec39e8f1701c2092c04a830b0ce614842a486fb1cc6011c0a380b3099227ac22088ed00ee3d12059c6d50d8a1b0c54390811e0e3d1c30b89f50c8502567a78f490aca213c0178027012a1b1436180c7234211946ec8f0702a63d1c27a8a84812b13244f580b508824c943fb4083909e008c3bd866304ba02545f28082812b008c3bd866322b205642b2822d0f621e3c3b28771022602541ff8be2812b1a2c33c82a317c5020e12e884f0f1e0c2c3398549006209d417040238efa008c3d88769003e1dc43b280eb0f1e1bec37486e501060c8c04a84df0802398c05986730b4a0702059c40109be07c418580ef0222135c74981c71bb1025601187b10ed21dc43b280eb0f1e1bec37486e501060c8c273827904ee10140bc80310a9219cc1dc8be2804703ac374878f0dca020c19180230f621d943b8877d0cba4c640f88107012a180408683b925ba02ca086c4df061610046ec8111021a2f22083c76903e2213c08380ef0a660ee47c9410783e2150c8c780ef8616041c08881a681d7008c37987b10f1e1d943b8877d0ef60e5419080ef01d214ac075865d2632150c272835906ae443415e8ffb2b36182c6b287f681d7008c19080f301d203bc1cb87b10f1e1dc43be801f01be17041d440df8a961694b29408380461ec43c787710efa12a425184ad095e14cc079884f12b219cc0ae85a3003d008e244860b264a1e3c29680b30f621df43b2807d0102120c98c81e50046078400f4023890612243d887650efa1dc498c808101060e740f280eb01be1e3c0cd86e90dca0c8c379877b0c1614a42da812703f216cc4ad81a703a2076c011959b0fed008e1c183cd06be15a40ff80232b2216720ffc00722522e9a0fcc78f02ea16944ac867281d71e3c04084ad095e2564339854b0b52168c07541e5800e0204041839d0f1e1dc41e5879302ee0c041df890d06ba0aac0f9813083a314a43d8827504e200c42a585cc838307040e281d11ced070676481b91d25027645780cb0a86) (q (ReplayFast.packedGroup 6 0x8163a683fd27dd080e16a81c8840305dc470408584e209d404241ff8baa0472063c0c70baa2ca454a829d023907e638795c683cb498c26782db008504be39a812f014104a609480b8825f1944046412983be069453381df034a07948ee85b502523e5c0978a6683cb07940ef81a514cd079646f8f7b03be0f842ef90410bba295c526875b14c1077e0ef8a670bae296a0efc0f10f6200260f2800903fe02d45218a6307b213bc0f286931592239c47288df11d62274416888b109a02e4485890f0402077c0ee953503f228dcad895852afe552c20741f9a8aa454c0fc8a5684030f641f6928d146e454c51f41ff94c607943498b13148907e68fa8a3e83ef12a415741e5834a296a0e8c5431f263e540b485b522d90736b5881852bdd06960d281cd02ee28dc4be8a3f03a2293436795131f2658c4995895b127e290c0ce8005070a1be20e8c17703a2176c7fa8a5683a325f451f872b0b6a171452489db0f62298a0e6c1a5146e29140e687b10d9e0a7c53141cd834a291452687b1146e09bcad88a632a721f7440c41a5834a150c3ab94db2b7a1fd49938a43079a291452482f50d3e06dc4b18a3f0e5608840dc916e836f57140b480b122dd069652b81a51492536c52181b7147e246c5228a7b017106de25191f5105620ec3e0928b14c625042f581692a0229120d2d4db0fea290c1ec8a57148a592405c406b80d634620cbce910396396a09cc1970b7d04d6013820882031afc06a89dd11be1bdc3cc406f9f22239c47288df1026209429b806f28b903668db81a881ab09bc1f586bf0f4d02d6a6d80b48197531c6f840c59e523a440e681b71ba634e475d40b587ee0b8c3a6930527de47a40c18173019656c40a5402f805e453c1e040b3913a204c16a866d0cce126c24e948b203a555481840b18e5202e2051d4db14f10286002878080ef0f4c578406f84d61a842c3892c80db04d407f405596b2244c07f4037ad6e2dd2017c27322fd007e5db8a63125e049a002c00500aa007c1e1895a803f1dc43b2800507261e3c02a82ff0a421bec00f802f006e06941234037800a1dc43b283930f1e015417f85210df6007c2e280d3005e0e643be877b020202cc4988a7f080217f409c803524461ec400c80b512d217cc06c824b048e0ca419387392922184465082b3006e487202ac01f0b8a00143b280d30b6a00bc1cc839b07261e3c3b8877d0ef605a40c885a502ee147c339832d24620bb402a87b10752522421695b1051e1b440a7965b079a17f41d2868f003241cca4888eb0ad21e6c075405d898636ba02ac78f000a0e6c1c987710a3e00bc20084df00ed007e017800507261d943b8877d0ef601543d8806d28ea25e406a801f064e00f4050818d0802137c037844500b9028648b80270b5e40e40d493e7299e1f7a036c78f06520ce418f8543003d01563be8005011a1dc43b2802f0ef625e43c7839b0726147c4fc839928ea245c01392c7009a01549f786cf07fa09c4266806d064e0cac10280a10032132c048406d84e24fbc254878f29be07cc03682b92286120c16140a1864e589a02ac39b0732245c96380270142028c06586d12cb6015401380cb04e2031403e802b0b521c040eb88b50d9252a400c40a3858e02c41d4832919de156405c40a1a49a24c40c683a8810b1e3c2a9804c805f1d94002802f12c6128c4b084a90cfe0e6c0ed877b070641dc3b487df011a596c1e680b90822212c424889d0f82071c09380df00465994070402f8f1e00141cd83930ee21d943be877b010a00bc013802b009a0284051883903c21da403e81d7087e07940e882050c2107964bc81f683a300bc1cd81e100fa009c01588390ed2075c21f907703a201740ca87f683a30cac0e841d789da246451341d18a12017602e80b881470214050800507360e64963839312f210041fe827120ee1bb42d78e4503ce2492050c7710eca00141cd802f0f1e009c026802b0726147c2d2819720ee1bb4a1f819d258a20d465a81e903a21a9c0508400810b00141cd8393122e20e4376819d030a17144ad81d707fa021413a80a283af07443c7800507360e4c3b8851f0d4d07460028393079a46c40fb41c78e5227320e0c78323710626a788a3e800f001c1bf4179800e576a0b1c0071991056600385ba82a7001c2834147800e44aa09ac007225104c60038bb8824f001c5e1411d800e2eba088c007140904360038b0e820f001c56e4103800e2efa07fc007178d03be0038b3081d7001c5cf40e1800e2d5a06fc00716ed035e0038a9c812f001c48f4073800e0f2a021c0070b95008e0038a648033001c357400581ae00143c787650ee21df43bd838301be0f341d783ab075a010c16d86730a42225c98580230e7224c453f9235003202cc2da85a3006a038427780eb2796489c36a910d055602d40bd968300e6025c8a1921311d611ac4b48d11109a092c20890c91b1503ae00387650ee21dec3d883f70d9e189c2b283232cde1abc04b871e81c31e3c06b800501be0eac1d787710086008c49887650a42158c8ea83f7109e0322011c0d7261600143b887650f1e037c1d583af075a1dec0b1819d122e16bc011867706ba07cc9928fa1023a01f40f040198b5e544c25780cb018a006442740df8f26035e00383cb0009033e79481d71cb5031e0038a81163e2ddc14e8b74816b) (ReplayFast.packedGroup 6 0x38a472c8d4b01fa10c42cf808b02d902460ea81cb1b421bb407280c3028a009c11781cb1d060d245594057851e014672980f503aa072c03c8dcb22c23a1a01fc00102ca03d2018c02f006225a41d7842c806300bc05a828f0e9a1e4400191b700624ecc30981a9034e0eac000803f012202e201fc09b0c26079401f9531210a010c03c84b5019100fe7c1841c806302d48db802f0f5601643a68791000600c41d58001075e0eb402b8051007e02e420e8f830123045c0dc80cb1d7101468db80910af6120c1f381a9014a14c42638050814b001cb18832309aa010a048d08506aa237202bc28f000609b409d813d0eda020403f8079005a00ac1178ffd007e0d5429c403f8a1a00fa018c0b5236e00bc3d580590e9a1e4401892c512b6069c0d580a500860ec427084dd07664cd4107805708c209b202bc7250ee238f40c48106806302d48db802f0f560164147879100060edc0b982e727b6426c6db808100fe00c4332857b25c6015c3248235060e17fc30283230122001c46e803f807e2b1c06f89d515f5015e3198db7079a0a3c00192c90426015c7bb8e3d147d00c605a909b00fe00bc6db93db05ce05bc0bb8173076a46dc02c828f0e9a1e441758a152af63e0c04880430062015c11a8e3d12be017a018c07f167238f418380310c36017e56a85d5158d00be02f814b00be0a3c05a802f09c6453c3a693ee805f026ca14802f01921c4403c805a813704ec09e80791815017e147805f265e026a02fc0b500be05dc47081cd04c606748d4405f816a029c131920d232e017ca148309033206741e0907b018a4adc0a940a780b202d40b9816f03061f940c28181267200c407b80cf014e1084a6e81531ba6396c0e98f28814f4ce41479337046e03040a9843b01e2083c05383f103a60a6c72640cf816a060c0c2818102de05cc99c803101ee1f9402c828f0e9a03cc0678c19083610ec99b820f0532030407883dd014d033e07980cf0ce21eb2067c687019e120c4f2815281ef4ce414787210712108c20f83bb046e19e406084eb02a501663a683c312fe1eb41e1897f12fa1d3425080b5051e1e4439b80d90a3e03ec02c81e110724ba403e80e51b1e073c714817302de06140bf8e5b01ee1c7202cc0fb0f221cdc06c851f061a336c4b481931c764ecc8b095d5076e13bc6df8d111a9601f402c8e5b0086001c0c584b106461c746f284db0ef61df4659886f15c503ee3c8873701b2147c0ea81cb037e040466d896903264ecc8b095d5076e01f402c8ebb0086001c0c583230e3a37c426d877d01f63acc85e8eb880b316d40a9805909d9040606c81e110724ba403e80e51b4250bc0b9816f030a1c746e980f78ef6075c0a940f59ca610b40ea9420813b453c04e40e7a3fa042206ec78f033503661e181248157057c08a40698e3601a2033c7411039000e0018b86806f1afc2ba8128803f486c0944003803e2cbc0938003153600dc1f4806723ba212446f85372a0e06e482f8a628007049c001801f165e00dc8ee88df0a6e02aca6d8b0d0eea54045ce8169037218b41108ada8157007c597803729fa2eb2001c01f165e00dc0938bc505ba28bc08091dd161a2a6c46f8f7b20822ef42c69285176e18cca3e904302d22d54a1f8002803f02ac05a8b0d0e9a049c00f8b552bb223ac42688df11161ca406c8bad0ba254d45ce961d0e262b6a06cc74d23aa2a6c4be8adb016a2c34825812681570e7c07a401f873e03d401b812701ee2eb48ee88eb109a239c409801f016a2c3405583f91536298cad886a1233a099c1428383070a07d456d82fb034502ae3a685d527de2dd200fc1270e5200dc8ee88e5104a02ac06c8b0d07b23d341e18adb05de0e1491e8f3d003e07d43bd926c81b302d404640ab873e02ac1fb80f481570f340938729006e02341fc800915360b8cad8904f29e23c84a6081db014a0ebc06c4037824e16e42de8bad16aa4c2c09385bd16aa16e45d685b5165e00dcaf08b9c806f049c01b8a7b161900de01b83cd024e16e45d685bd16aa023405a8b2f287e05a4ae68a62806f049c2dc8bad0b7a2d542da8201165e298c90d88df0a6e00dc5e285dd173a59ec4de4037824e16e45d685b52bde41f401b409983f6039a04bc2e30efa0532041c0831d9207646d74083838a57b202bc36f25dd012e0b0833e808f0dcc8db4035a68a27047fd403389aa015a00bc2e7127e58c2008c7210105002e0e2814d00161df47a5400b829a002c7648f17002235cc01a80dd02a21dec7a7824b08fe003416a80a7243a17cc99240118092011c78386ff1cc50036094802280173c5c764814d0022398c0198143008e0374006804b001500366b980a71de6090c0064011829a012c00b80a7006604a40084017829a3b240258737063a005c019800a8097092c3bd8f4e80671dec3be8f4f08fe3d2a005c32b1c2205246b980dd001a0b2c005401799ea012c0248f471e0e10741b181e7267e18a437d40119d920374186814d012e0b2c053832b1c2204b4731800b00923c1c01981a680170374186832b1c2204b473181491ae600d439b8d21142228843e688050fce1f6408d80f90016004405584b10efa3d2c34d801728663d3c7a392c31e0e3f841b181e7267e32e4303903c812f35cc06e809703ba003601a830d01321f2c601800d100238440fe832b1de5)))) (q (q (ReplayFast.packedGroup 6 0x18cc01994db005603cc4604033aab20f1410a857d0c661cdc3a6878d29b600cc45794570cae2b8408f80a503ea04a4ac58293012900ce46c958b032500a639b8011007e1d343c681db00520e4c1e282f92ab218cc019857d0a9217c47f6837d0076079c50b88ff033a04e201dc64f032a264a019c00729b600ac46088c90f82213456483ed02c500ae349885514f2058c5898a94805300fc0ed80111486001c57780b907a618d2008c03f000e03bc014803f002e043400881310d22536c06f86b501ae01a416781e310321f1441d88c927d6041ca4080f08023037c00380110bb603aa008c7350e9a1e342a194db0f2e08c40558011229e06140418699075100a600b81ff01bd009e57d85d5160d005e01f80ed0d9e009cb2d8633002e004c00386cf079a0fec015802901ae041c08286b7059e560417886950dc2081c43e80e080531a4c14f8028805729e455d829101dd00a65388a9502d61cac8b8402781da004c003874d0f1a4fbca6d80290fa600ac949958b004e0d7c787803300761dbc0de403ba5c63c7c01d8e050afe11640638f190aba02e2019c0150d9e04dc99080811d5e23f4189817c8057005c003807280531d349f78017000e0dbc03994db004f4a4cac58050802f1e3439b8393002e556443b8093004202f48ed94db049d005e1e283930026001c367874d0f1a005ca1486310a8a0fec3bc802906de427c1278581004e36f40f689930c9e0dec0ca80428053005ca1483fb078a151c2a2863105f200a433b849f095625b4306825b0192030c0324029878a005c1c9874d05f20df42bd88d728520fec2a286330026001c367878d0a2a142c03f8517092200cc05488fb0caa562c05c86e1118220ec3e081c7023a03bca8c8022802f0be41e2839300261cdc367874d0f1a536c00b837d0cae0fd4087807923f215348a48514802f536c3a693ef078a1b3c1b78467002e1534a4980290a2a3264285401784aa0be41c9802b0246027c32786491fc1004e3a693ef000a536c25486cf01ba03c403d900306de0dac3e9801b0ace150c7c9967126920abc48e815d0f2e5794073943312561dbc22c8933002e2184aea8ceb0bf635540098bd30db2263200bc6cf09de14440478a8b002e029c20b80cd0bf601f4167840d29e618e402e407d9e46143c78f401b800a12a4367809325c658c499391f100f2006c738407b8e9a12a403e809300f607e4050407da9b61e342a194b701a257943b7855480f71d3400294db09521b3c04992e32a8258c444d95e506fa05c407383a901860b5c03e807b13f503c62be80932ab1037636784a902120374078851081bb1e34003874d27de536c3bc876d022a12a406e8112822b150c34c94b6822736cca6d958b25261db43a6805102171e34a2b85f1026e530c0d3410989521d343b680dd0ef20014a6d86cf0f1a004415780f10a16144424391430c92021c09b807922c20de4a1f8008820b041c06b965101dd03c631994db000e145cac586e1113a22fc41f884b11ce205c05c80f101ae241407740f1a4360692076c0b9007e043407680070e9a4fbc1e68aef01e22bdc00284a90252576446f853711ce204c13589ad2bfa232ca2e816905da07d455981a30b5d03c60d280b92a3a5732076c03f021a001c5778b07152e02e205dc68b2c9607b2047c08f1d7d009601281b0811f070c6ea407f8d021a2c8bf808f0a1501ae38a872100fe01aa034c0d70176037a023c09300021e3402381551fea3e5cb128171036249341d4876f0375011e0498001000e1e340349429008e0ea4000878d000e024c0349429008e1d5c07696670ede044a076c1ad160a03b44b482d501e1040639b814106a501a6003878d00d2011c1d4924d036206b40829666808f011c0d5810b2bb901a604987570f5a1b4403440fd96662c44a9e8a6681d3001c02c40438086054c5824033892203a4019801681f7096c4e840f983ea00f45dd40f785720dbc30940f5a6260432079c7c101721ca4b4e40e7abae1452072c5432bf64c6206cc1771236039a063c41b280a04ca003c6d5000d025e36a80c680d31b5404b400380d2000a067c34f0005019636a806481971b540bc40c98daa5b7a01ec03d000503164698002818323a400140b5898a000a054c6d525b1029e36a92ae814b1b548ff409da016000a04dd06f0005024686b8002811b4434001408b8c8e000a02cc6d50119015e3258002807f1ec400140318d8e000a017c6c5000500b6361800280331a9400140178daa14ea004c6d50031001e00387f505c5001e0048007016a00b40bb87f52b62256c0188f93002e544c0ce802e8063000c2988b8f1d1a072c0e78e57013a3742016c7f50012010c016402f92d20644028402d800e002405a80032b62056406b8a77146e0f64790800f078629c2004c7f5000e035c1718007016a00b400195b1001229dc1ec800f14e21cdc1e180d900b60142016d30b0fea001c0b1400f8e56551a003c64500060b3c1478791016a00bc3d5803111a200fc90691b7232e02a44c887e51a72003c2b3802d005603e42a384290eda1cd403e822f2af6110c55e94e708ca236c2889121000e054c6718f351c164f7201fc28f005e00c44688059016a0e7c001803f00ae0ebc0ca8199033a065c04581d5039602446d08def0dda03940618145026a0c44740408b9bca) (q (ReplayFast.packedGroup 6 0xe0c44e8005001259940298205163d001690d88e7113a076c16a8693000e12c40028b29016606e400e40058e9a171400280472a3e1b82006c01107b202c43d4400180b2003c006801105ea0f641a0878d0e6e0b54978826b21aa1f1c41f853703b607740fa80390172433c409889d108e1d34afe948b081e0e0c1c380130f0200040238045066a062c123401382221a5c31986dd0dc2546c358844902061924098872d2a05003e02c800f0026004417a83d9025257f405c401380b2003c08380110406008a007c05901d203bc0088abb07b2003c094400981c2004c0048b58802700fc0588007163a0044a9e8128801300242ef8b370bba175c5a295c3168d002658e83d50bba2d1458e80e100122d4c82088f10f9e004c5614009801218c4ae44013801215f419e400995ee2c7407080b128cd0016004959500124c9c0048517007e024c00285c5287e152438a870f0026028400d8181030e009417383410021006e25184e9015a13b2002c5c5287e1524251818d09d213b4056800525c5004e251966f2ce2004ca1f85c5031a5372009c4a32cde448400993b30b8a5372009c0050d9e596c3a6803f0126128cb379121017e0ae415b80130e6e0284993872100d60d447ef401389461e3c993943f0e42152497188ff0d3a07ca004c03f000e1e3c28b80270d9e12a4b3793430026207c3ad845d012600a4b1895e50a4600144e0801b12b200242fe40298a2e009c01f86cf268602e400980290a961c84387875b0126207c3aa8007095259bc3c7800501422704312802b00e648d4004804f0bfa042c1be402b8e1e1d5401f875b0126028400289c12a261c840d180092d3607a45b54029807e1d6c04984a92cde117440f800702ea169447f8005138200a40048b6b0d0602eca2b827a805300fc0038073007e1b3c9a187550eb6169404984a92cde50cc00280290e1e0284312881f0a461c842529457030e021c216802b081a06fc72e402b8de2018457b4029830605fc252401380261c3c0144013804e145c36793432c62004c385871127de148c015801b8952571c44d9631007e1e3c28b82b519d606fc00d81671cd5006e01f82e729b6006a015c517004e3e5436793432c62063c44d870b27de148c6888711095259bca19818b1a86571c27787a50f1e166c2b3876f246236dc07b8933056a2b3462d85e11126220c3e68a8300923c22009c027007e145c36793432c6205c425495e5005659bc3c7803300261d640f581f105620024a488779007e009c7ca80070a2e1b3c9a19631031e00cc38b93ef0a4612a4ae395e52be6129c4ac8567113634441e682ed2cde50cc0c58d4309de1e942cd923100b6184c09f828f151a053c2f081b7112604440118107021a1f3416881c88027009c01580330e2e145c01f8007095259bc04980a12886004c5c040338f1e1f6a015c74d007e001c01385170d9e4d0c39b80291f2a58c40c584a92b8e57941e2966f28661e3c9f7804d0c36115c0498005014217f419a85ff01f500a60138517007e12a4b3787150a86152404994430141009e01f80cb000e29540138e2b07a600440078cd4804f02e401385b50e9a00fc0658693000e295406983d300220bd43ba81b70055009e01f800714aa00a4019854302aa16b40b48026806700fc0038a5501961ca4015853f0cc20042015d5bf168900a601f80071db5009e71582f10172032c3989340802f12c40a980b90b7a01540bd85df1f2e037a00ac14701fd004600b8015004e00540148011007e005c0ef802b00be55c4945402b800e028c003828f15761cac04b40158052004401f8017002a069434982d500560f4c29288491182253c4a98ac70826103c0ad951b0d6a146c0ee8857200100ae0038aba802b005401f80070052004434980172516239c46f889d0a6e00ac3198129260200ccabf901d14f21ac41624033a516237c29b930105aa239c40990cf000e1d3428b8a552b2a171404981b501421cd4595402b800e00cc094807305aa00ac7919285252500ce94588df0a6e239c44e90cf0e56001c34980330c9204a416a931f23c2546c3348077164100ce0d2802ba516239c44e872b0d260b54b6e951b16e5005601f80290022005c3a68015012600ac0198b090e6a02843198649128e290c98f872b156500ce003846f11ce433c40980330a2e2bdc2e28a4305aa00d40da8aa8806b16545594033800e237c29b803311ce227480e8a42806719a435a8aeb00ee2aaa015c093000e1a4c3a684b1005602dc01a8b0908de239c44e957f02ae00cc05c403580561cd405086330c92251c6fa8ab2802b00fc00380290022005c3a6878d0a86001499380b7002a54c401a8af7005602e439485bd1272055c0198b090e6a270414480632d1900ceaec88df0a6e239c4348693205a00cc4cd8aaa806710bc2de84c08057146457d4015800e150c99383650e9a1e34010876f06a61de403185ef09fe334c40f94e707fa37b40f78ff7057205c400a82e505aa2e341a64029807e005c3c68029012604043be8779006600ac013403380420f1417c8b6123b604842b886de8057004401f8029012602e43948737000e15f40aa862d0bde2bbc2da816905da0f4c8b640298e6e004401f80170e9a00a40158033014218cc57d80b90d6a1ca498f8a428067005c01f80110052009c015c0072ab2) (ReplayFast.packedGroup 5 0x6c59685df16e6570c2ee8b9a8037003401b8bc0802f00543a78001005a005c0458025012218ac39b80c12922171450b4017801a0054002800b0036005c5dd872700421d7407e4021801a0054002800b002e006c599812917765abc56f873708060f7400080c5011a015c05093451fc243e4010879d0d5650443be804b05f9006e006801700024c2c4be812900122b7c13382cb0e9e00945dd88110171005e1ee80010d7e00dc09485df0bba005c4be801b004a04648bb88e70366023200dc97d0e7e006a012c735019d005e58f875b164d002e006800715322a7c00a85dd0bbe2a443ad8a80800f00340028015000e2a7c1f0904111e21f040058a79261604a400489131179002e0068007000a2a7c2c18a36800f001c35d85e5000a00541ee800b002e25f496f81290012099c16580272356125c49a8818802f0054002800707ba002c00b92dd0012009405c4027801a2de40338ac6804b003434f85e50e52576482288df166657fc5bc4017801a100c00a800507ba002c8a7801f0a864c9c00480171226038c83c4017801a002400b8f4c803f06440c2808280170034ae193491f2e07dc7c984031d92020c0c792cd0015001e1ee800d000a0054000801f261604a400480b90d425764007872911ce4114867881315be253407c8006803f003435d85e50c2a0014201801f17422ccc0578747162202e429f89f115be1dcca08401f8e82407c00ec8f10f82007c05c401b82520ddcad04005801a03fc06b83df002a0014077801b0206410447b884d11ea206c40987410f1e008c13382cb033e0f5c109810d01b20c043a98107081e44b41c1813106fa04bc3cb86028037003407f83df0d7e000404682130046099c165819f21a61d143a18819021a03ac40780d90602041c3cb912d0261001600680d704de03fc1ef86bf002a0004011800501aa492c165880d081e0e0c00d85c50012001c0fa803d026251b40d081068037003407f80d70d7e001400a801b0e060bc41d3810702d215f4006951300d9006e006801501fe035c1cf86bf000a02ac3a98023059609bc1ef82ad080653a200ac001002300340088b948027486c05c40118172004400680150e52175c52d86a121ee2eac04d82d88023003405c875101fe2ec454b8b330f2204a42ea8b79005e026c5e080110e6e0bec49b846102d202d43f780088023003407f80b90b72452c473881311ca1a843c8854115be116c0e08bbb1622006401e8735128607d41918a3d092a186454f400f81b22402006c001007d001e3518a3c800b03d4011400180020164003800f0e6e03bc00883d90682001c094800d01721ca490d92f311ce))) (q (ReplayFast.packedGroup 4 0xc56f80050002001c008936316662e8404e8bc10e8e02e404c81288007003400580070ea60004008878f000a00c4152853d0a96152405c80850e52000c00480552bb2239443c800f17765584821400f8f1e00644b08322801700741f08001000a001c04e85dd2b55001e006800700160034009800f000e005456f8ba10e5647d44158823002e04a200ac00d0026003c003812b0081004e006800702f5003e006800702f6003405c800100220014ab980070e52003c0098b332a222e82009c00100220014ab994670111003e006800700172c442ee8b02800f002c0078001002204a400387370cba0bb403a907311d6004a003c00b0002004400781290036001cb42801480370034005800f02522c4456f90e50e5620f44128016801f00340058001002204a4350800f2b86026c5998b2d016243da007c00d001604a40078b3315de2c7c05880da801f0034005812900020044007801516222b7c3958017104a268a00bc00d070a0bbc000821901f248f200ac0150bbe2bea00ac00b025204ac563837701b5002e0068001002203fc00580ef2b86177c06f400b801a0e7c20080ff0ea201c400080110bbe037cb388f931f2e24740fb800901ca007ca1985031f4d001e0008a2f0b061af457d809b16150016006800b000e001400a80171782) (q (ReplayFast.packedGroup 3 0xc0008007002200142be817a800b00340018107000a0004003801126c603bc07f809d020606bc011400380020014003809d0022000c2be936300121c9c00583e1105e2cb456c82f103a2177c5b9400b801a00240028001000e0044001857d26c62b7c59980b9025207ec98085370b09002600680050002001c00880030afa4d8c094800915be2ccc5dd803d03ea01ba004c1290d42001400080070022000c2be9363013a0f84004865d05da02e41bb95fd21ee2cb2004c1290d4200040028007013a1c9439a90f71769000e006800700020044002800b00064d8c56f8b3300122eec01e81f500de04a2004c00d0016) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35550 : (runProg 6 (evenMask 217) (s35550,get4 s35550 0) p35550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h15 h30 h32 h47 h48 h64 h78 h86 h96 h106 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35550 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z888,(R (R Z4660 u48 48) u112 112),Z888,Z888⟩,⟨(R (R Z1602 u79 79) u96 96),Z6046,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2600,Z7087,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z172 68),Z3726,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1095,(R (R Z5261 u48 48) u112 112),Z1095,Z1095⟩,⟨(R u68 Z1848 68),Z6314,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z7308,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4130 u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),(R Z5472 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2009,(R Z6546 u30 30),Z2009,Z2009⟩,⟨(R u57 Z2921 57),Z7574,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4386,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1393,(R Z5762 u106 106),Z1393,Z1393⟩,⟨(R Z2237 u111 111),Z6884,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u124 Z3102 124)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3563,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z944,Z4702,Z944,Z944⟩,⟨(R u65 Z1698 65),Z6110,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z7141,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z219 65),Z3782,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1154,Z5298,Z1154,Z1154⟩,⟨(R u117 Z1903 117),Z6378,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z7407,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4186 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1319,Z5536,Z1319,Z1319⟩,⟨(R Z2055 u48 48),Z6614,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2944 121),(R Z7648 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4506,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1464,(R (R Z5801 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2320,Z6920,Z2320,Z2320⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3595,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z5087 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1761,Z6174,Z1761,Z1761⟩,⟨(R Z2690 u60 60),Z7193,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z323,Z3827,Z323,Z323⟩,⟨Z1178,Z5355,Z1178,Z1178⟩,⟨Z1945,Z6450,Z1945,Z1945⟩,⟨(R u53 Z2822 53),Z7438,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4252,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1341,(R Z5668 u106 106),Z1341,Z1341⟩,⟨(R u57 Z2089 57),(R Z6738 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3010 57),Z7719,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1499,(R (R Z5846 u48 48) u112 112),Z1499,Z1499⟩,⟨(R (R Z2372 u14 14) u48 48),Z6955,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3647,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5173 u48 48) u86 86) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1808,Z6250,Z1808,Z1808⟩,⟨(R u53 Z2723 53),Z7246,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3874,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5407,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z1970,Z6498,Z1970,Z1970⟩,⟨(R Z2884 u64 64),Z7477,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4314,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1374,Z5707,Z1374,Z1374⟩,⟨Z2154,(R Z6796 u30 30),Z2154,Z2154⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7797,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z4622 u48 48) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5978,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R u47 Z2422 47) u48 48),Z7037,(R (R u47 Z2422 47) u48 48),(R (R u47 Z2422 47) u48 48)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z911 u86 86),(R (R Z4669 u48 48) u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u32 Z1612 32),(R Z6061 u30 30),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2606,Z7112,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z176 1),Z3732,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5270 u48 48) u106 106) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u68 Z1857 68),Z6330,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),Z7334,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4158 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5488 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2022,(R Z6554 u30 30),Z2022,Z2022⟩,⟨(R u57 Z2929 57),(R Z7592 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4398,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1400 32),(R (R (R Z5772 u48 48) u106 106) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2242,Z6901,Z2242,Z2242⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,Z4718,Z956,Z956⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨Z2659,Z7176,Z2659,Z2659⟩⟩,⟨⟨(R Z249 u14 14),Z3789,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,Z5313,Z1161,Z1161⟩,⟨(R u117 Z1911 117),Z6402,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2784 117),Z7417,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z4198,Z493,Z493⟩,⟨Z1326,(R (R Z5559 u48 48) u112 112),Z1326,Z1326⟩,⟨Z2062,Z6638,Z2062,Z2062⟩,⟨(R u57 Z2952 57),Z7656,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4520,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1472 u30 30),(R (R Z5817 u48 48) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2339,Z6930,Z2339,Z2339⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3615,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨(R u124 Z2694 124),Z7200,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z332 u79 79),Z3832,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1182,Z5368,Z1182,Z1182⟩,⟨Z1954,(R Z6456 u30 30),Z1954,Z1954⟩,⟨(R u117 Z2843 117),(R Z7444 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4272,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1349,Z5681,Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),(R Z7735 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4570 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u78 Z1545 78),Z5856,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2394 78),Z6967,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3675,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1030 53),(R Z5182 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1817,Z6262,Z1817,Z1817⟩,⟨(R u53 Z2729 53),(R Z7252 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3878,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),Z5419,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1974,Z6510,Z1974,Z1974⟩,⟨(R u128 Z2899 128),Z7504,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z599,Z4334,Z599,Z599⟩,⟨Z1378,Z5721,Z1378,Z1378⟩,⟨(R u47 Z2194 47),Z6821,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u124 Z3087 124),Z7818,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4634,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1567 15),(R Z5990 u30 30),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7044,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u86 86),Z4676,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6074,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2610,(R Z7128 u30 30),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z202 65),Z3745,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1130,(R (R Z5278 u48 48) u112 112),Z1130,Z1130⟩,⟨(R u68 Z1863 68),Z6354,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),Z7339,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4164 u48 48) u86 86) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,(R (R Z5493 u48 48) u112 112),Z1302,Z1302⟩,⟨(R Z2027 u111 111),Z6577,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2934 121),Z7634,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4420,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1423,(R Z5782 u106 106),Z1423,Z1423⟩,⟨(R (R Z2267 u48 48) u60 60),Z6906,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R Z5057 u86 86),Z966,Z966⟩,⟨Z1734,Z6138,Z1734,Z1734⟩,⟨Z2665,Z7180,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z263 78),Z3799,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1165,Z5319,Z1165,Z1165⟩,⟨Z1924,Z6414,Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z7425,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z529,Z4218,Z529,Z529⟩,⟨Z1331,(R (R Z5570 u48 48) u112 112),Z1331,Z1331⟩,⟨(R Z2077 u112 112),Z6666,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2956 57),Z7667,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4528 u48 48) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1479,(R (R Z5822 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2346,Z6937,Z2346,Z2346⟩,(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3632,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R (R Z5150 u48 48) u86 86) u106 106) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1789,Z6206,Z1789,Z1789⟩,⟨(R u124 Z2703 124),Z7227,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1195,(R (R Z5383 u48 48) u112 112),Z1195,Z1195⟩,⟨Z1962,Z6469,Z1962,Z1962⟩,⟨(R u117 Z2847 117),Z7457,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4286 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R (R Z5687 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2140,Z6780,Z2140,Z2140⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7743 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4588 u106 106),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u32 Z1555 32),(R Z5914 u30 30),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6976,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),(R (R Z5201 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),Z6278,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z7279,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3882,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z5429,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z1979 47),(R Z6533 u30 30),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨Z2904,Z7518,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z632 78),Z4346,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1385,(R (R Z5732 u48 48) u112 112),Z1385,Z1385⟩,⟨Z2217,Z6833,Z2217,Z2217⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u65 Z854 65),(R (R Z4651 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1571,Z6006,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7070,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,Z4691,Z938,Z938⟩,⟨(R u1 Z1663 1),Z6086,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z7133 u30 30),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),Z3775,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R (R Z5293 u48 48) u112 112),Z1137,Z1137⟩,⟨(R u53 Z1879 53),Z6366,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z7393,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z450,(R Z4174 u86 86),Z450,Z450⟩,⟨(R Z1313 u30 30),Z5508,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2033,Z6594,Z2033,Z2033⟩,⟨(R u121 Z2939 121),(R Z7644 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4488 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u124 Z1435 124),Z5795,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6912,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3589,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z5069 u86 86),Z970,Z970⟩,⟨Z1738,Z6150,Z1738,Z1738⟩,⟨Z2672,Z7189,Z2672,Z2672⟩⟩,⟨⟨(R u15 Z290 15),Z3805,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1172,Z5331,Z1172,Z1172⟩,⟨Z1935,Z6426,Z1935,Z1935⟩,⟨(R u53 Z2817 53),Z7429,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z543,Z4234,Z543,Z543⟩,⟨Z1337,(R Z5663 u106 106),Z1337,Z1337⟩,⟨(R Z2081 u112 112),Z6716,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2977 121),(R Z7691 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4550,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1490,(R (R Z5841 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2354,Z6944,Z2354,Z2354⟩,Z3319⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3639,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z5161 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1796,Z6234,Z1796,Z1796⟩,⟨(R u124 Z2710 124),Z7233,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1200 32),(R (R Z5398 u48 48) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1966,Z6478,Z1966,Z1966⟩,⟨Z2878,Z7464,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z580 68),Z4292,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1369,(R (R Z5692 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2149,Z6785,Z2149,Z2149⟩,⟨(R u121 Z3038 121),Z7771,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4602,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5962,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u47 Z2418 47),(R Z6992 u30 30),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3710,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R (R Z5228 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),Z6302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z7298,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3907,Z387,Z387⟩,⟨(R u121 Z1265 121),Z5448,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u47 Z1992 47),(R Z6538 u30 30),(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u57 Z2916 57),(R Z7529 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z644,Z4368,Z644,Z644⟩,⟨Z1389,(R (R Z5737 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2225,Z6852,Z2225,Z2225⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z879,(R (R Z4655 u48 48) u112 112),Z879,Z879⟩,⟨Z1594,Z6030,Z1594,Z1594⟩,⟨Z2582,Z7078,Z2582,Z2582⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z890,(R (R Z4666 u48 48) u112 112),Z890,Z890⟩,⟨(R (R Z1603 u79 79) u96 96),Z6050,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2601,Z7107,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z173 68),Z3727,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1097 u30 30),Z5262,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u68 Z1851 68),Z6318,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z7320,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4134 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5474 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2010,(R Z6549 u30 30),Z2010,Z2010⟩,⟨(R u57 Z2922 57),Z7576,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4390,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1394,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1394,Z1394⟩,⟨(R Z2238 u111 111),Z6885,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z4706,Z950,Z950⟩,⟨(R u65 Z1700 65),Z6114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,Z7148,Z2648,Z2648⟩⟩,⟨⟨Z225,Z3783,Z225,Z225⟩,⟨Z1157,Z5302,Z1157,Z1157⟩,⟨(R u117 Z1905 117),Z6382,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z7411,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4188 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1320,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1320,Z1320⟩,⟨(R Z2056 u48 48),Z6622,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2945 121),(R Z7650 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4510,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1469 u30 30),Z5802,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2326,Z6923,Z2326,Z2326⟩,Z3209⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5095 u48 48) u86 86) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1762 u106 106),Z6178,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2691 u60 60),Z7196,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z328 u79 79),Z3828,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1179,(R (R Z5356 u48 48) u112 112),Z1179,Z1179⟩,⟨Z1949,(R Z6453 u30 30),Z1949,Z1949⟩,⟨(R u117 Z2833 117),Z7439,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4256,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1344,(R Z5671 u106 106),Z1344,Z1344⟩,⟨(R u121 Z2121 121),Z6740,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),Z7728,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u78 Z1532 78),(R (R Z5848 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2382,(R Z6961 u30 30),Z2382,Z2382⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3649,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1018,(R (R (R Z5174 u48 48) u86 86) u112 112),Z1018,Z1018⟩,⟨Z1813,(R Z6253 u30 30),Z1813,Z1813⟩,⟨(R u53 Z2725 53),(R Z7248 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5411,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z1971,Z6502,Z1971,Z1971⟩,⟨(R Z2885 u64 64),Z7484,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4322,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1375,(R Z5708 u106 106),Z1375,Z1375⟩,⟨Z2157,Z6800,Z2157,Z2157⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7803,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z811,(R (R Z4624 u48 48) u112 112),Z811,Z811⟩,⟨Z1564,Z5982,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7038,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u86 86),(R (R Z4670 u48 48) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u32 Z1614 32),(R Z6062 u30 30),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2607,Z7114,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z180 1),Z3733,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1101 u30 30),(R Z5271 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u68 Z1859 68),Z6334,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z7335,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4161 u48 48) u86 86) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,(R (R Z5489 u48 48) u112 112),Z1282,Z1282⟩,⟨(R Z2024 u111 111),(R Z6561 u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2930 121),(R Z7595 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4402,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1405 32),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2264 u48 48),Z6902,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z4730,Z958,Z958⟩,⟨Z1720,(R Z6129 u30 30),Z1720,Z1720⟩,⟨Z2660,Z7177,Z2660,Z2660⟩⟩,⟨⟨(R Z250 u14 14),Z3793,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1162,Z5316,Z1162,Z1162⟩,⟨(R u117 Z1913 117),Z6406,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),Z7421,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z505 15),Z4206,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1328,(R (R Z5566 u48 48) u112 112),Z1328,Z1328⟩,⟨Z2066,Z6646,Z2066,Z2066⟩,⟨(R u57 Z2953 57),Z7660,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4522,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1474,(R (R Z5818 u48 48) u112 112),Z1474,Z1474⟩,⟨(R Z2342 u111 111),Z6934,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3617,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R Z5133 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,(R Z6193 u30 30),Z1782,Z1782⟩,⟨(R u124 Z2697 124),Z7209,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z333 u79 79),Z3833,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u32 Z1184 32),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1957,Z6458,Z1957,Z1957⟩,⟨(R u117 Z2844 117),(R Z7447 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4274 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1351,Z5682,Z1351,Z1351⟩,⟨(R u121 Z2128 121),Z6752,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),(R Z7736 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4574 u106 106),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5859,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6972 u30 30),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3677,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R Z5186 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,Z6266,Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z7255 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5420,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z1975,Z6514,Z1975,Z1975⟩,⟨(R u128 Z2900 128),Z7506,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4338,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1379,Z5724,Z1379,Z1379⟩,⟨(R u47 Z2196 47),Z6823,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 Z3088 124),Z7835,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4642,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,Z5994,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7048,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z4678,Z917,Z917⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6077,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2611,(R Z7129 u30 30),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z206 65),Z3753,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1132,Z5281,Z1132,Z1132⟩,⟨(R u68 Z1864 68),Z6358,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z7353 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4166 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1308,Z5494,Z1308,Z1308⟩,⟨(R Z2028 u111 111),Z6578,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2936 121),Z7639,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4474 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u124 Z1424 124),(R Z5785 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6907 u30 30),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3158⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z967,(R Z5064 u86 86),Z967,Z967⟩,⟨Z1735,Z6142,Z1735,Z1735⟩,⟨Z2666,Z7182,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z269 78),Z3800,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1166,(R (R Z5320 u48 48) u112 112),Z1166,Z1166⟩,⟨Z1928,Z6418,Z1928,Z1928⟩,⟨(R u53 Z2808 53),Z7426,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z535,Z4222,Z535,Z535⟩,⟨Z1334,(R (R Z5571 u48 48) u112 112),Z1334,Z1334⟩,⟨(R Z2078 u112 112),Z6674,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7671,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u15 Z706 15),Z4538,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1484,Z5834,Z1484,Z1484⟩,⟨(R Z2347 u111 111),Z6940,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5153 u86 86) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1790,Z6210,Z1790,Z1790⟩,⟨(R u124 Z2706 124),(R Z7228 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1196 32),Z5384,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1963,Z6470,Z1963,Z1963⟩,⟨(R u117 Z2848 117),Z7459,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4287 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1366,(R (R Z5688 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2143,Z6781,Z2143,Z2143⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7744 u30 30),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u15 Z722 15),Z4590,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5915 u30 30),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u47 Z2415 47),Z6978,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),Z5207,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),Z6286,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z7295,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3883,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1245 57),(R Z5444 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z1982 47),(R Z6534 u30 30),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u128 Z2905 128),(R Z7522 u30 30),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4350,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1386,(R (R Z5733 u48 48) u112 112),Z1386,Z1386⟩,⟨Z2219,(R Z6839 u30 30),Z2219,Z2219⟩,(R u124 Z3092 124)⟩,⟨⟨Z859,(R (R Z4652 u48 48) u112 112),Z859,Z859⟩,⟨(R u15 Z1572 15),Z6010,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2560,Z7071,Z2560,Z2560⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z4692,Z940,Z940⟩,⟨(R u65 Z1689 65),Z6094,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z7135 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3776,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R (R Z5294 u48 48) u112 112),Z1146,Z1146⟩,⟨(R u53 Z1885 53),Z6370,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z7399,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4175 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1314 u30 30),(R Z5522 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2040,Z6602,Z2040,Z2040⟩,⟨(R u121 Z2940 121),(R Z7645 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4490,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u124 Z1436 124),(R (R Z5797 u48 48) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2295,Z6913,Z2295,Z2295⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3591,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z5072 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1744,Z6154,Z1744,Z1744⟩,⟨Z2678,Z7190,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z301 15),Z3806,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1175,(R (R Z5333 u48 48) u112 112),Z1175,Z1175⟩,⟨Z1937,Z6430,Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z7430,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4238,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1338,(R (R (R Z5665 u48 48) u106 106) u112 112),Z1338,Z1338⟩,⟨(R Z2082 u112 112),(R Z6721 u30 30),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2979 121),(R Z7695 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4554 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1495,(R (R Z5842 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2356,Z6947,Z2356,Z2356⟩,Z3321⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1802,Z6238,Z1802,Z1802⟩,⟨Z2715,Z7234,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z347 4),Z3866,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1202 32),(R (R Z5399 u48 48) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1967,Z6486,Z1967,Z1967⟩,⟨(R Z2880 u64 64),Z7466,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4298,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1370,Z5697,Z1370,Z1370⟩,⟨Z2150,Z6787,Z2150,Z2150⟩,⟨(R u121 Z3039 121),Z7772,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z758,Z4606,Z758,Z758⟩,⟨(R u32 Z1560 32),Z5966,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6995 u30 30),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3712,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1070 u86 86),Z5234,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u4 Z1836 4),Z6306,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z7301,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4122 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5457 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z1995 47),(R Z6541 u30 30),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2917 57),Z7562,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z645,Z4374,Z645,Z645⟩,⟨Z1390,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1390,Z1390⟩,⟨Z2230,Z6857,Z2230,Z2230⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z882,(R (R Z4657 u48 48) u112 112),Z882,Z882⟩,⟨Z1597,Z6034,Z1597,Z1597⟩,⟨Z2585,Z7080,Z2585,Z2585⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z899,(R (R Z4667 u48 48) u112 112),Z899,Z899⟩,⟨(R (R Z1604 u79 79) u96 96),Z6054,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2602,(R Z7108 u30 30),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z3729,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1098 u30 30),Z5263,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u68 Z1853 68),Z6322,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z7332,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4142 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2013,(R Z6550 u30 30),Z2013,Z2013⟩,⟨(R u57 Z2927 57),Z7586,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4394 u48 48) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1395 32),(R (R (R Z5769 u48 48) u106 106) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2240 u111 111),Z6886,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,Z4708,Z952,Z952⟩,⟨(R u65 Z1703 65),Z6118,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z7173,Z2649,Z2649⟩⟩,⟨⟨Z228,Z3786,Z228,Z228⟩,⟨Z1158,Z5309,Z1158,Z1158⟩,⟨(R u117 Z1907 117),Z6386,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z7412,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4190,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1322,(R Z5550 u106 106),Z1322,Z1322⟩,⟨Z2059,Z6630,Z2059,Z2059⟩,⟨Z2946,Z7652,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z698 78),(R Z4514 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1470 u30 30),Z5813,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2328,Z6924,Z2328,Z2328⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1763 u106 106),Z6182,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2692 u60 60),Z7197,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z329 u79 79),Z3829,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1180,Z5362,Z1180,Z1180⟩,⟨Z1951,(R Z6454 u30 30),Z1951,Z1951⟩,⟨(R u117 Z2835 117),Z7440,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4258,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1346,(R (R Z5673 u48 48) u112 112),Z1346,Z1346⟩,⟨(R u121 Z2123 121),Z6742,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R Z7733 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1533,(R (R Z5849 u48 48) u112 112),Z1533,Z1533⟩,⟨(R u78 Z2383 78),Z6964,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3339⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,(R (R (R Z5176 u48 48) u86 86) u112 112),Z1023,Z1023⟩,⟨Z1814,(R Z6254 u30 30),Z1814,Z1814⟩,⟨(R u53 Z2726 53),(R Z7250 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1231 u86 86),Z5414,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z1972,Z6506,Z1972,Z1972⟩,⟨(R u128 Z2893 128),(R Z7502 u30 30),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4326,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1376,(R (R (R Z5710 u48 48) u106 106) u112 112),Z1376,Z1376⟩,⟨Z2161,Z6812,Z2161,Z2161⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7806,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4626,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1565 15),Z5986,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7041,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3527,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z914,(R (R Z4672 u48 48) u112 112),Z914,Z914⟩,⟨(R u32 Z1623 32),Z6066,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2608,Z7123,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z182 1),Z3738,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1102 u30 30),(R Z5275 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u68 Z1860 68),Z6342,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z7337,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4162 u48 48) u86 86) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5490 u48 48) u112 112),Z1288,Z1288⟩,⟨(R Z2025 u111 111),(R Z6562 u30 30),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2932 121),Z7601,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4406,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1406 32),(R Z5777 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2265 u48 48) u60 60),Z6904,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z4731,Z961,Z961⟩,⟨Z1724,(R Z6130 u30 30),Z1724,Z1724⟩,⟨Z2661,(R Z7178 u30 30),Z2661,Z2661⟩⟩,⟨⟨Z251,Z3794,Z251,Z251⟩,⟨Z1163,(R Z5317 u106 106),Z1163,Z1163⟩,⟨(R u117 Z1914 117),(R Z6409 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),Z7423,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4210,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1329,(R (R Z5567 u48 48) u112 112),Z1329,Z1329⟩,⟨Z2068,Z6654,Z2068,Z2068⟩,⟨(R u57 Z2954 57),Z7663,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4524,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1475,(R (R Z5819 u48 48) u112 112),Z1475,Z1475⟩,⟨(R Z2344 u111 111),Z6935,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3619,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5141 u48 48) u86 86) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,(R Z6194 u30 30),Z1787,Z1787⟩,⟨Z2699,Z7215,Z2699,Z2699⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨Z1186,(R Z5376 u106 106),Z1186,Z1186⟩,⟨Z1959,Z6462,Z1959,Z1959⟩,⟨(R u117 Z2845 117),(R Z7451 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4282,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,Z5683,Z1358,Z1358⟩,⟨(R Z2131 u106 106),Z6764,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7737 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4586 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1553,Z5862,Z1553,Z1553⟩,⟨(R u47 Z2412 47),Z6973,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1033 53),(R Z5189 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1822 4),Z6270,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z7263,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,Z5422,Z1235,Z1235⟩,⟨Z1976,Z6518,Z1976,Z1976⟩,⟨(R u128 Z2902 128),Z7508,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4342 u48 48) u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1381,(R (R Z5725 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2198,(R Z6829 u30 30),Z2198,Z2198⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u65 Z849 65),Z4646,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1569 15),Z5998,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7053,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3534,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z4686,Z926,Z926⟩,⟨(R (R u32 Z1631 32) u64 64),Z6078,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2613,(R Z7131 u30 30),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3756,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R (R Z5285 u48 48) u112 112),Z1134,Z1134⟩,⟨Z1871,(R Z6361 u30 30),Z1871,Z1871⟩,⟨(R u53 Z2756 53),(R Z7356 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z436,(R Z4170 u86 86),Z436,Z436⟩,⟨(R Z1310 u30 30),Z5498,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2029 u111 111),Z6582,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2937 121),Z7641,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4475 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u124 Z1429 124),(R Z5788 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2276 124),Z6908,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3586,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z968,(R Z5065 u86 86),Z968,Z968⟩,⟨Z1736,Z6145,Z1736,Z1736⟩,⟨Z2667,Z7184,Z2667,Z2667⟩⟩,⟨⟨(R Z277 u86 86),Z3801,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1167,Z5322,Z1167,Z1167⟩,⟨Z1931,Z6422,Z1931,Z1931⟩,⟨(R u53 Z2809 53),Z7427,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4226 u48 48) u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1335,Z5583,Z1335,Z1335⟩,⟨Z2079,Z6682,Z2079,Z2079⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7678,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u15 Z707 15),Z4540,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1485,(R (R Z5838 u48 48) u112 112),Z1485,Z1485⟩,⟨Z2348,Z6941,Z2348,Z2348⟩,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3635,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),(R (R Z5156 u86 86) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1791,Z6218,Z1791,Z1791⟩,⟨(R u124 Z2707 124),Z7229,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),(R (R Z5390 u48 48) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1964,Z6471,Z1964,Z1964⟩,⟨Z2859,Z7461,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4288 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1367,(R (R Z5689 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2145,Z6782,Z2145,Z2145⟩,⟨(R u121 Z3036 121),(R Z7749 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z4594 u48 48) u112 112),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u32 Z1557 32),Z5954,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z6982 u30 30),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),Z5208,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),Z6294,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z7296,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3884,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),Z5446,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1984,(R Z6536 u30 30),Z1984,Z1984⟩,⟨Z2908,(R Z7523 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z634 78),Z4354,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1387,(R (R Z5734 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2223,Z6848,Z2223,Z2223⟩,(R u124 Z3093 124)⟩,⟨⟨Z864,(R (R Z4653 u48 48) u112 112),Z864,Z864⟩,⟨Z1590,Z6014,Z1590,Z1590⟩,⟨Z2576,Z7076,Z2576,Z2576⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z4694,Z941,Z941⟩,⟨(R u65 Z1692 65),Z6102,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z7137,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),Z3778,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R (R Z5296 u48 48) u112 112),Z1151,Z1151⟩,⟨(R u53 Z1891 53),Z6374,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2760 53),Z7403,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4182 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1316,(R (R Z5525 u48 48) u112 112),Z1316,Z1316⟩,⟨(R Z2052 u48 48),Z6606,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2942 121),(R Z7646 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4491,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1441 u96 96),(R (R Z5798 u48 48) u112 112),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u47 Z2297 47),Z6915,(R u47 Z2297 47),(R u47 Z2297 47)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3593,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R Z5076 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1750,Z6162,Z1750,Z1750⟩,⟨Z2679,Z7191,Z2679,Z2679⟩⟩,⟨⟨Z304,Z3823,Z304,Z304⟩,⟨Z1176,Z5339,Z1176,Z1176⟩,⟨Z1939,Z6434,Z1939,Z1939⟩,⟨(R u53 Z2820 53),Z7432,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4246,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1339,(R Z5666 u106 106),Z1339,Z1339⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨(R u121 Z2981 121),Z7701,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4558 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1496,(R (R Z5843 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2365,(R Z6949 u30 30),Z2365,Z2365⟩,Z3323⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z5168 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1803,Z6242,Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R Z7238 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1205,(R (R Z5401 u48 48) u112 112),Z1205,Z1205⟩,⟨Z1968,(R Z6493 u30 30),Z1968,Z1968⟩,⟨(R Z2881 u64 64),Z7472,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4306,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1372,Z5701,Z1372,Z1372⟩,⟨Z2151,Z6789,Z2151,Z2151⟩,⟨(R u121 Z3040 121),Z7783,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4614,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5970,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z7005,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3713,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1082,(R Z5248 u106 106),Z1082,Z1082⟩,⟨(R u4 Z1837 4),(R Z6309 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),Z7303,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4126 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5459,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2000,(R Z6542 u30 30),Z2000,Z2000⟩,⟨(R u57 Z2918 57),Z7567,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4378,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1391,(R Z5755 u106 106),Z1391,Z1391⟩,⟨Z2235,Z6859,Z2235,Z2235⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z885,(R (R Z4658 u48 48) u112 112),Z885,Z885⟩,⟨(R (R Z1600 u79 79) u96 96),Z6038,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2598,Z7083,Z2598,Z2598⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3500,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z905,(R (R Z4668 u48 48) u112 112),Z905,Z905⟩,⟨(R u32 Z1611 32),Z6058,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2605,Z7109,Z2605,Z2605⟩⟩,⟨⟨Z175,Z3730,Z175,Z175⟩,⟨Z1099,Z5264,Z1099,Z1099⟩,⟨(R u68 Z1854 68),Z6326,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),(R Z7333 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4150 u86 86) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5481 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2016,(R Z6553 u30 30),Z2016,Z2016⟩,⟨(R u57 Z2928 57),(R Z7588 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4396 u48 48) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1399 32),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2241 u111 111),Z6889,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,Z4714,Z954,Z954⟩,⟨Z1706,Z6122,Z1706,Z1706⟩,⟨Z2658,Z7175,Z2658,Z2658⟩⟩,⟨⟨Z244,Z3787,Z244,Z244⟩,⟨Z1160,Z5312,Z1160,Z1160⟩,⟨(R u117 Z1909 117),Z6394,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2782 117),(R Z7413 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4194,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,(R (R Z5552 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2060,Z6634,Z2060,Z2060⟩,⟨(R u57 Z2951 57),Z7655,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4518,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1471 u30 30),Z5816,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2330,Z6928,Z2330,Z2330⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3614,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5128 u86 86) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1764 u106 106),Z6186,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2693,Z7198,Z2693,Z2693⟩⟩,⟨⟨Z330,Z3830,Z330,Z330⟩,⟨Z1181,(R (R Z5366 u48 48) u112 112),Z1181,Z1181⟩,⟨Z1952,(R Z6455 u30 30),Z1952,Z1952⟩,⟨(R u117 Z2836 117),Z7442,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4266,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1347,(R (R Z5680 u48 48) u112 112),Z1347,Z1347⟩,⟨(R u121 Z2125 121),Z6748,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z7734 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4566 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u78 Z1536 78),(R (R Z5852 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2384 78),Z6965,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3674,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5177 u48 48) u86 86) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1815,Z6258,Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z7251 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5417,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z1973,Z6509,Z1973,Z1973⟩,⟨(R u128 Z2894 128),Z7503,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4330 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1377,(R (R Z5718 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2189,(R Z6819 u30 30),Z2189,Z2189⟩,⟨(R u124 Z3086 124),Z7810,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4630,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R Z5989 u30 30),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7042,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3528,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u86 86),Z4674,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6070,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2609,Z7124,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z186 1),Z3739,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,(R Z5276 u106 106),Z1129,Z1129⟩,⟨(R u68 Z1862 68),Z6350,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z7338,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4163 u48 48) u86 86) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R (R Z5492 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2026,Z6570,Z2026,Z2026⟩,⟨(R u121 Z2933 121),(R Z7633 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4414,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1418 u60 60),(R Z5778 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2266 u60 60),Z6905,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z4732,Z964,Z964⟩,⟨Z1729,Z6134,Z1729,Z1729⟩,⟨Z2663,Z7179,Z2663,Z2663⟩⟩,⟨⟨(R Z254 u14 14),Z3797,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1164,Z5318,Z1164,Z1164⟩,⟨(R u117 Z1917 117),(R Z6410 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2805 u86 86),(R Z7424 u30 30),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z517,(R Z4214 u106 106),Z517,Z517⟩,⟨Z1330,(R (R Z5568 u48 48) u112 112),Z1330,Z1330⟩,⟨Z2072,Z6658,Z2072,Z2072⟩,⟨(R u57 Z2955 57),Z7665,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4526 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1476,(R (R Z5821 u48 48) u112 112),Z1476,Z1476⟩,⟨(R Z2345 u111 111),(R Z6936 u30 30),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5148 u86 86) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1788,Z6202,Z1788,Z1788⟩,⟨(R u124 Z2701 124),Z7220,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),(R Z5381 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1961,Z6466,Z1961,Z1961⟩,⟨(R u117 Z2846 117),Z7455,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4285 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,Z5686,Z1363,Z1363⟩,⟨Z2138,Z6779,Z2138,Z2138⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7739 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4587 u106 106),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u32 Z1554 32),Z5868,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u47 Z2413 47),Z6975,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R Z5192 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),Z6274,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z7266,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3881,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1239 57),(R (R Z5424 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,Z6526,Z1977,Z1977⟩,⟨(R u128 Z2903 128),Z7514,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4344 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1384,Z5731,Z1384,Z1384⟩,⟨(R u47 Z2207 47),Z6831,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u65 Z851 65),(R (R Z4650 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1570 15),Z6002,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7056,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z4690,Z935,Z935⟩,⟨Z1659,Z6082,Z1659,Z1659⟩,⟨Z2623,(R Z7132 u30 30),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3763,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,Z5288,Z1135,Z1135⟩,⟨(R u53 Z1874 53),(R Z6362 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z7384,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z440,(R Z4172 u86 86),Z440,Z440⟩,⟨(R Z1311 u30 30),Z5502,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2030,Z6586,Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R Z7643 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4486 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u124 Z1430 124),(R (R Z5789 u48 48) u112 112),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2278 124),Z6911,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3587,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,(R (R (R Z5066 u48 48) u86 86) u112 112),Z969,Z969⟩,⟨Z1737,Z6146,Z1737,Z1737⟩,⟨Z2670,Z7186,Z2670,Z2670⟩⟩,⟨⟨Z281,Z3803,Z281,Z281⟩,⟨Z1169,Z5329,Z1169,Z1169⟩,⟨Z1933,Z6425,Z1933,Z1933⟩,⟨(R u53 Z2810 53),Z7428,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4230,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1336,(R (R Z5656 u48 48) u112 112),Z1336,Z1336⟩,⟨(R Z2080 u112 112),Z6694,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7688 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u15 Z708 15),Z4546,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1487,(R (R Z5839 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2353,Z6942,Z2353,Z2353⟩,Z3317⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3637,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1792,Z6226,Z1792,Z1792⟩,⟨(R u124 Z2709 124),Z7232,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1198,(R (R Z5397 u48 48) u112 112),Z1198,Z1198⟩,⟨Z1965,Z6474,Z1965,Z1965⟩,⟨Z2865,Z7462,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z577 68),Z4290,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1368,(R (R Z5691 u48 48) u112 112),Z1368,Z1368⟩,⟨Z2147,(R Z6783 u30 30),Z2147,Z2147⟩,⟨(R u121 Z3037 121),(R Z7759 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z4596 u48 48) u112 112),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u32 Z1558 32),Z5958,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6990,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3707,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R (R Z5215 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),Z6298,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z7297 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z384,Z3886,Z384,Z384⟩,⟨(R u57 Z1250 57),(R (R Z5447 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u47 Z1986 47),(R Z6537 u30 30),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2914 57),(R Z7525 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4362,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1388,(R (R Z5736 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2224,Z6850,Z2224,Z2224⟩,(R u124 Z3094 124)⟩,⟨⟨Z869,(R (R Z4654 u48 48) u112 112),Z869,Z869⟩,⟨Z1592,Z6022,Z1592,Z1592⟩,⟨Z2581,Z7077,Z2581,Z2581⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z4696,Z943,Z943⟩,⟨(R u65 Z1694 65),Z6106,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z7140,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z218 65),Z3780,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,(R (R Z5297 u48 48) u112 112),Z1153,Z1153⟩,⟨(R u117 Z1900 117),Z6377,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z7405,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,(R Z4183 u86 86),Z464,Z464⟩,⟨Z1317,(R (R Z5535 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2053,Z6610,Z2053,Z2053⟩,⟨(R u121 Z2943 121),(R Z7647 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4498,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1447,(R (R Z5800 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u47 Z2299 47),Z6917,(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3594,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R (R Z5081 u48 48) u86 86) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),Z6170,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2689,(R Z7192 u30 30),Z2689,Z2689⟩⟩,⟨⟨Z317,Z3826,Z317,Z317⟩,⟨Z1177,(R Z5353 u106 106),Z1177,Z1177⟩,⟨Z1942,Z6442,Z1942,Z1942⟩,⟨(R u53 Z2821 53),(R Z7434 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,Z4250,Z546,Z546⟩,⟨Z1340,(R Z5667 u106 106),Z1340,Z1340⟩,⟨(R u57 Z2086 57),Z6733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2999,Z7703,Z2999,Z2999⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1498,(R (R Z5845 u48 48) u112 112),Z1498,Z1498⟩,⟨(R (R Z2370 u14 14) u48 48),Z6953,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3325⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3644,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5172 u48 48) u86 86) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1805,Z6246,Z1805,Z1805⟩,⟨(R u53 Z2722 53),Z7242,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3873,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1218,(R (R Z5402 u48 48) u112 112),Z1218,Z1218⟩,⟨Z1969,(R Z6494 u30 30),Z1969,Z1969⟩,⟨(R Z2883 u64 64),Z7475,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4310,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1373,Z5704,Z1373,Z1373⟩,⟨Z2152,Z6794,Z2152,Z2152⟩,⟨(R u121 Z3041 121),Z7787,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4618,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1562 32),Z5974,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z7010,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3725,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1088,(R (R Z5251 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u4 Z1838 4),(R Z6310 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z7305,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4128 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z5466 u48 48) u106 106) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2007,(R Z6545 u30 30),Z2007,Z2007⟩,⟨(R u57 Z2920 57),(R Z7568 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4382 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1392,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1392,Z1392⟩,⟨(R Z2236 u111 111),Z6861,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u124 Z3098 124)⟩,⟨⟨Z887,(R (R Z4659 u48 48) u112 112),Z887,Z887⟩,⟨(R Z1601 u96 96),Z6042,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2599,Z7084,Z2599,Z2599⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35550 ok35550)
