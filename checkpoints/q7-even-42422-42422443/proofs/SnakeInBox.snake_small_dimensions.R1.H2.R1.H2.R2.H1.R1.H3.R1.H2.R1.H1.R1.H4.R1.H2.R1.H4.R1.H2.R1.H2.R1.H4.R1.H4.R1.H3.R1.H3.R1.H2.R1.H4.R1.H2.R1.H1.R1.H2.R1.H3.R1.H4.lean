import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s17413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 124804502355988) (lf 90117) (lf 90117)) (node (lf 33538124849165) (lf 122059750096976) (lf 33538124849165) (lf 33538124849165)) (lf 136904298930329) (lf 3211569)) (node (node (lf 13624270987) (lf 16845668388) (lf 13624270987) (lf 13624270987)) (lf 12416622761) (lf 1876069) (lf 3441023)) (node (node (lf 3825410071) (lf 2056412) (lf 3825410071) (lf 3825410071)) (lf 14027399365) (lf 1958059) (lf 119858310889516)) (node (node (lf 1319065) (lf 8191075029336124031002) (lf 1319065) (lf 1319065)) (lf 16174948557) (lf 9224480056518695862450) (lf 126459138850916))) (node (node (node (lf 1335443) (lf 1022435872735952918) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 9224362949183415074970) (lf 3391829)) (node (node (lf 11745239183) (lf 1022439173015715888) (lf 11745239183) (lf 11745239183)) (lf 1441952) (lf 131407277777063) (lf 14630821978)) (node (node (lf 14563942553) (lf 14765096972) (lf 14563942553) (lf 14563942553)) (lf 14698504387) (lf 892973) (lf 13691633740)) (node (node (lf 125905692598437) (lf 999920074293493792) (lf 125905692598437) (lf 125905692598437)) (lf 14430134467) (lf 1693419988264484920) (lf 9150611993433217990732))) (node (node (node (lf 1171591) (lf 1022439171539320858) (lf 1171591) (lf 1171591)) (lf 11879686289) (lf 15101321435) (lf 3490145)) (node (node (lf 11879456909) (lf 15235514428) (lf 11879456909) (lf 11879456909)) (lf 1026930679425286276) (lf 132506789404901) (lf 125356808904804)) (node (node (lf 10805747853) (lf 9529950222) (lf 10805747853) (lf 10805747853)) (lf 8707854109071898132676) (lf 1974385) (lf 136351522422836)) (node (node (lf 3288670247) (lf 14765309990) (lf 3288670247) (lf 3288670247)) (lf 122610110882003) (lf 3113068) (lf 1022408384273760268))) (node (node (node (lf 1253521) (lf 1130525562998865952) (lf 1253521) (lf 1253521)) (lf 33538930286613) (lf 123710025179297) (lf 3252619)) (node (node (lf 14161240211) (lf 16845946950) (lf 14161240211) (lf 14161240211)) (lf 8486466154191170060422) (lf 8855486620552901755048) (lf 1080981567373705302)) (node (node (lf 270351) (lf 693636810013884438) (lf 270351) (lf 270351)) (lf 1071978771065159878) (lf 1666396739890462770) (lf 16107651184)) (node (node (lf 12416589993) (lf 13153894460) (lf 12416589993) (lf 12416589993)) (lf 9076798002144061571222) (lf 3293453) (lf 1022407284896333838)))) (node (node (node (node (lf 548875) (lf 124809334915092) (lf 548875) (lf 548875)) (node (lf 130304007577765) (lf 14899970142) (lf 130304007577765) (lf 130304007577765)) (lf 1117012018962432152) (lf 3350935)) (node (node (lf 9887797105876965343236) (lf 1022425978204897318) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 16711622825) (lf 13134568224772871192612) (lf 102266125197356)) (node (node (lf 5972893717) (lf 15571116136) (lf 5972893717) (lf 5972893717)) (lf 15638077641) (lf 2056363) (lf 131952938975276)) (node (node (lf 1843361) (lf 107762474844186) (lf 1843361) (lf 1843361)) (lf 16175079633) (lf 2023543) (lf 136354877866086))) (node (node (node (lf 106501) (lf 1044959918186889238) (lf 106501) (lf 106501)) (lf 1071953480082833550) (lf 14832853197) (lf 3408215)) (node (node (lf 1140973581) (lf 124806918275128) (lf 1140973581) (lf 1140973581)) (lf 4765294659) (lf 9076870068535266394278) (lf 15436144742)) (node (node (lf 14698111123) (lf 5682272792713718054926) (lf 14698111123) (lf 14698111123)) (lf 44535388872717) (lf 15906676941) (lf 15302246500)) (node (node (lf 8412526040113556504708) (lf 6789194542823244169252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 981902380672499858) (lf 136905641238745) (lf 8265123247394833252438))) (node (node (node (lf 204817) (lf 1022407286104293408) (lf 204817) (lf 204817)) (lf 16174686353) (lf 1843297) (lf 3457381)) (node (node (lf 14027202705) (lf 2056252) (lf 14027202705) (lf 14027202705)) (lf 12027664485213765386246) (lf 132506789404841) (lf 131953878687856)) (node (node (lf 87971266199692) (lf 118756785979406) (lf 87971266199692) (lf 87971266199692)) (lf 8707854107422429315212) (lf 13577312605488510992432) (lf 8486529193584326639668)) (node (node (lf 3825541157) (lf 101166881374256) (lf 3825541157) (lf 3825541157)) (lf 135804653084887) (lf 3416479) (lf 1130511268005314572))) (node (node (node (lf 1646745) (lf 1022408385884373028) (lf 1646745) (lf 1646745)) (lf 101716973625493) (lf 123709622460577) (lf 3449251)) (node (node (lf 10268876947) (lf 1044959922079203408) (lf 10268876947) (lf 10268876947)) (lf 5973286983) (lf 909421) (lf 1035953267547095140)) (node (node (lf 221207) (lf 990879889018322966) (lf 221207) (lf 221207)) (lf 1071978771065127054) (lf 2007251) (lf 119861129461846)) (node (node (lf 11611234467) (lf 1802300) (lf 11611234467) (lf 11611234467)) (lf 1777753) (lf 3195157) (lf 1022431474152505358)))) (node (node (node (node (lf 1204357) (lf 1022401787874983958) (lf 1204357) (lf 1204357)) (lf 8707655931444491223180) (lf 1558297154224209946) (lf 3260743)) (node (node (lf 11610988683) (lf 1044959919260631078) (lf 11610988683) (lf 11610988683)) (lf 137451504287898) (lf 9003074085041039229124) (lf 119858445107207)) (node (node (lf 10268893333) (lf 82472767504396) (lf 10268893333) (lf 10268893333)) (lf 6107537483) (lf 7584194661) (lf 1008908582655885356)) (node (node (lf 11208532131) (lf 122056126218266) (lf 11208532131) (lf 11208532131)) (lf 132506252353741) (lf 974935) (lf 1008923976758198358))) (node (node (node (lf 1155205) (lf 1130491477735243802) (lf 1155205) (lf 1155205)) (lf 1369155862660448272) (lf 6510338139) (lf 3227993)) (node (node (lf 5435957261) (lf 124809335210040) (lf 5435957261) (lf 5435957261)) (lf 8338874188302428700867) (lf 62129454243941) (lf 16107233392)) (node (node (lf 120409073868939) (lf 8191048001141289992206) (lf 120409073868939) (lf 120409073868939)) (lf 121510062301381) (lf 925807) (lf 123157785985120)) (node (node (lf 127005338443943) (lf 8560118002699601379364) (lf 127005338443943) (lf 127005338443943)) (lf 186922882859028) (lf 1121531563521933528) (lf 8855464099248444571744))) (node (node (node (lf 79791760605869320014184452) (lf 124805307662368) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12148170915) (lf 53332287299617) (lf 3457387)) (node (node (lf 10134659219) (lf 15235317828) (lf 10134659219) (lf 10134659219)) (lf 13490512067) (lf 132506789388489) (lf 1026932871938015239)) (node (node (lf 120957017686156) (lf 84672327663636) (lf 120957017686156) (lf 120957017686156)) (lf 14966988999) (lf 132506789224625) (lf 9150620987438333214772)) (node (node (lf 7046897705) (lf 114361021104176) (lf 7046897705) (lf 7046897705)) (lf 135804250415255) (lf 3211529) (lf 124809334849548))) (node (node (node (lf 1006739467) (lf 1022424878559035428) (lf 1006739467) (lf 1006739467)) (lf 1098979476296319140) (lf 1013431976446263456) (lf 3391869)) (node (node (lf 10256777027746147745798) (lf 1022439175700070488) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 7047028805) (lf 1958125) (lf 1117018059967332359)) (node (node (lf 188431) (lf 990900779739562006) (lf 188431) (lf 188431)) (lf 62128917192777) (lf 2023635) (lf 136353804124246)) (node (node (lf 12550791339) (lf 114362363281476) (lf 12550791339) (lf 12550791339)) (lf 8120967257) (lf 3211553) (lf 15234875406)))) (node (node (node (node (lf 1335431) (lf 1022413882503069718) (lf 1335431) (lf 1335431)) (lf 97318524510351) (lf 122610245066907) (lf 3244369)) (node (node (lf 13758734477) (lf 1022424879364341808) (lf 13758734477) (lf 13758734477)) (lf 12416589985) (lf 9003074083391570215076) (lf 1116991671687872519)) (node (node (lf 10805780629) (lf 96766418878476) (lf 10805780629) (lf 10805780629)) (lf 13758980235) (lf 893029) (lf 8265060173910305767468)) (node (node (lf 8338730055520019054755) (lf 10737909792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 712787) (lf 16577781975) (lf 1117012566838542426))) (node (node (node (lf 122887) (lf 1022425977399590938) (lf 122887) (lf 122887)) (lf 11879702697) (lf 6376087639) (lf 3318163)) (node (node (lf 9731956877) (lf 16845832248) (lf 9731956877) (lf 9731956877)) (lf 125907840311491) (lf 66527500755017) (lf 117660227526742)) (node (node (lf 14832378011) (lf 87970459942926) (lf 14832378011) (lf 14832378011)) (lf 130306155323533) (lf 16175194287) (lf 12483723316)) (node (node (lf 1035920284480454790) (lf 8560081975002093977638) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 48934106488855) (lf 1121531562716496056) (lf 1022399588180606988))) (node (node (node (lf 1384583) (lf 1022435873407041568) (lf 1384583) (lf 1384583)) (lf 1482805) (lf 123710025212121) (lf 3457393)) (node (node (lf 10403111059) (lf 124809335324742) (lf 10403111059) (lf 10403111059)) (lf 14430036163) (lf 136905372803273) (lf 1026938369496236039)) (node (node (lf 6375612443) (lf 114359142055956) (lf 6375612443) (lf 6375612443)) (lf 16040730767) (lf 1085498367919390896) (lf 14631256154)) (node (node (lf 15637749927) (lf 12348522552) (lf 15637749927) (lf 15637749927)) (lf 135804653068439) (lf 3326217) (lf 16845471756))) (node (node (node (lf 11476770955) (lf 124809335046180) (lf 11476770955) (lf 11476770955)) (lf 1515577) (lf 1876195) (lf 3506557)) (node (node (lf 117657878806662) (lf 124809469722718) (lf 117657878806662) (lf 117657878806662)) (lf 13490512069) (lf 1941675) (lf 102266259734572)) (node (node (lf 1318945) (lf 122055857782806) (lf 1318945) (lf 1318945)) (lf 12396716473473078722576) (lf 2056371) (lf 136354072559706)) (node (node (lf 26941055131661) (lf 14765572166) (lf 26941055131661) (lf 26941055131661)) (lf 123709622509721) (lf 3195173) (lf 1022407285298987028))))) (node (node (node (node (node (lf 548869) (lf 1130511268542185492) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 127557308317776) (lf 97318390292645) (lf 97318390292645)) (lf 1117015867454570696) (lf 3309873)) (node (node (lf 7453250302387237781643) (lf 1022413883576811558) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416622745) (lf 57731139018789) (lf 3473791)) (node (node (lf 5972893719) (lf 1044959923018727518) (lf 5972893719) (lf 5972893719)) (lf 14564270277) (lf 1859787) (lf 123156845821996)) (node (node (lf 15100813465) (lf 87971265249306) (lf 15100813465) (lf 15100813465)) (lf 14027432081) (lf 16712114405) (lf 131956697071716))) (node (node (node (lf 1597587) (lf 124809334931478) (lf 1597587) (lf 1597587)) (lf 792729753094504590) (lf 9224371956382669815962) (lf 3424597)) (node (node (lf 11745222795) (lf 1044959919931719728) (lf 11745222795) (lf 11745222795)) (lf 12349472928) (lf 128108608413863) (lf 15033475168)) (node (node (lf 14564139161) (lf 122055186694156) (lf 14564139161) (lf 14564139161)) (lf 14698504331) (lf 16175177957) (lf 14362722390)) (node (node (lf 6641602578041397330052) (lf 14765260832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14430134419) (lf 1693419988264353848) (lf 8855473095452583051340))) (node (node (node (lf 1237127) (lf 1130525562596212762) (lf 1237127) (lf 1237127)) (lf 16174686381) (lf 15101321431) (lf 3375461)) (node (node (lf 14026940557) (lf 124809468690492) (lf 14026940557) (lf 14026940557)) (lf 1026932878448541828) (lf 136904835916005) (lf 125356808921188)) (node (node (lf 14832378005) (lf 107761669537806) (lf 14832378005) (lf 14832378005)) (lf 8117504253868195217548) (lf 62129856913457) (lf 981886985428484148)) (node (node (lf 3825541159) (lf 122056931524646) (lf 3825541159) (lf 3825541159)) (lf 119311441748167) (lf 25502253116) (lf 1022413881831981068))) (node (node (node (lf 1384593) (lf 1044959918857977888) (lf 1384593) (lf 1384593)) (lf 31339638464533) (lf 123709890961617) (lf 3375481)) (node (node (lf 7748434236364146507923) (lf 1022435876628267088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1646665) (lf 9150634525732254580904) (lf 1080983766262743130)) (node (node (lf 6375612431) (lf 990876590483390486) (lf 6375612431) (lf 6375612431)) (lf 999913480043151502) (lf 2023669) (lf 16644522104)) (node (node (lf 15637815465) (lf 13288128572) (lf 15637815465) (lf 15637815465)) (lf 9076770979996205891734) (lf 3326221) (lf 1022408384407977998)))) (node (node (node (node (lf 286739) (lf 1044959918052671508) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 15571058792) (lf 130304007577741) (lf 130304007577741)) (lf 1117015867454455960) (lf 3162439)) (node (node (lf 81000834017446539126980612) (lf 1022431475763118118) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16711622809) (lf 134705812644037) (lf 102266124468231)) (node (node (lf 3825475609) (lf 16846225512) (lf 3825475609) (lf 3825475609)) (lf 15638143177) (lf 1663147) (lf 136350985551916)) (node (node (lf 15100813465) (lf 114359544709146) (lf 15100813465) (lf 15100813465)) (lf 15101206673) (lf 991351) (lf 136355548954736))) (node (node (node (lf 172037) (lf 15234940950) (lf 172037) (lf 172037)) (lf 1071952929991475342) (lf 15101305037) (lf 3424599)) (node (node (lf 2214731791) (lf 1022425979412856888) (lf 2214731791) (lf 2214731791)) (lf 13356277955) (lf 9076843046387410583718) (lf 16107044869)) (node (node (lf 12550627467) (lf 5903633721598635327502) (lf 12550627467) (lf 12550627467)) (lf 114912724082829) (lf 15906676909) (lf 15436464230)) (node (node (lf 8412526040113757855876) (lf 8560081973902582349860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5973254165) (lf 136905641238713) (lf 8486529212276024311894))) (node (node (node (lf 335889) (lf 1022408385615937568) (lf 335889) (lf 335889)) (lf 8855234388183685070992) (lf 53332690018385) (lf 3408231)) (node (node (lf 7674638256168252850316) (lf 1022431477776384068) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12027736542807803314182) (lf 136904835915977) (lf 963882479369502796)) (node (node (lf 120957017735316) (lf 14765113358) (lf 120957017735316) (lf 120957017735316)) (lf 8707854109071898083468) (lf 13577312605488510795824) (lf 8855464075059188760628)) (node (node (lf 7046766629) (lf 11811651632) (lf 7046766629) (lf 7046766629)) (lf 122610110881943) (lf 3514795) (lf 1022425976460066828))) (node (node (node (lf 1646761) (lf 1022413883442593828) (lf 1646761) (lf 1646761)) (lf 134702591025301) (lf 1013431976714764496) (lf 3187075)) (node (node (lf 12147925139) (lf 15235416144) (lf 12147925139) (lf 12147925139)) (lf 7047028807) (lf 893003) (lf 1035953267681312868)) (node (node (lf 6375563287) (lf 87970996813846) (lf 6375563287) (lf 6375563287)) (lf 1071978770662473870) (lf 2007219) (lf 125358687682646)) (node (node (lf 12550774955) (lf 14898937916) (lf 12550774955) (lf 12550774955)) (lf 6510288983) (lf 3277077) (lf 1022435872199081998)))) (node (node (node (node (lf 1335429) (lf 1022405086409916438) (lf 1335429) (lf 1335429)) (lf 1062946280693907596) (lf 1558295504352788506) (lf 3293511)) (node (node (lf 13758472331) (lf 15235072038) (lf 13758472331) (lf 13758472331)) (lf 137451504222362) (lf 9003074085041039229092) (lf 12080685108)) (node (node (lf 10805780631) (lf 87970325725196) (lf 10805780631) (lf 10805780631)) (lf 1679563) (lf 925805) (lf 1026922981165400108)) (node (node (lf 12013838499) (lf 127553684439066) (lf 12013838499) (lf 12013838499)) (lf 132506252353737) (lf 7986798679) (lf 1117010367815286870))) (node (node (node (lf 1220741) (lf 1022408385213284378) (lf 1220741) (lf 1220741)) (lf 11216124826914660876304) (lf 6510338135) (lf 3277145)) (node (node (lf 3288604689) (lf 1022439173552586808) (lf 3288604689) (lf 3288604689)) (lf 1613893) (lf 66527500755045) (lf 16644087928)) (node (node (lf 981886983751221386) (lf 84671925010446) (lf 981886983751221386) (lf 981886983751221386)) (lf 130306155323589) (lf 909415) (lf 125356809240676)) (node (node (lf 127005338427555) (lf 11006345252) (lf 127005338427555) (lf 127005338427555)) (lf 1761367) (lf 1121531563521933496) (lf 8855473106447699329120))) (node (node (node (lf 1106053) (lf 1022424878290599968) (lf 1106053) (lf 1106053)) (lf 12148170899) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 10403094675) (lf 16845930564) (lf 10403094675) (lf 10403094675)) (lf 14430052551) (lf 132506789388457) (lf 1035940073407561804)) (node (node (lf 2214813719) (lf 87970862596116) (lf 2214813719) (lf 2214813719)) (lf 14027382927) (lf 1085498367919587536) (lf 9150666023434607001652)) (node (node (lf 11342766245) (lf 118759067680816) (lf 11342766245) (lf 11342766245)) (lf 122609976631447) (lf 3227913) (lf 1022439170599796748))) (node (node (node (lf 1812045835) (lf 1130511269615927332) (lf 1812045835) (lf 1812045835)) (lf 1098979476296319124) (lf 1013430876934635680) (lf 3416479)) (node (node (lf 83573018345606) (lf 1044959922616074328) (lf 83573018345606) (lf 83573018345606)) (lf 5973352521) (lf 1941731) (lf 1117018060974129252)) (node (node (lf 6375530511) (lf 114359276273686) (lf 6375530511) (lf 6375530511)) (lf 62128917192721) (lf 2023603) (lf 123159932829786)) (node (node (lf 12550758563) (lf 14765555780) (lf 12550758563) (lf 12550758563)) (lf 103972048137830297584074776) (lf 3244321) (lf 16845488142)))) (node (node (node (node (lf 1204363) (lf 1022418280549646358) (lf 1204363) (lf 1204363)) (lf 97318524477583) (lf 9224371956933029675210) (lf 3260753)) (node (node (lf 7527046280383705464964) (lf 1022431476434206768) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12349472928) (lf 1892455) (lf 1523845)) (node (node (lf 12416393365) (lf 9395732492) (lf 12416393365) (lf 12416393365)) (lf 1663171) (lf 7315693645) (lf 12081020980)) (node (node (lf 55528894341157) (lf 107762877497376) (lf 55528894341157) (lf 55528894341157)) (lf 745555) (lf 2039929) (lf 8486466156383682871372))) (node (node (node (lf 188423) (lf 1022431474957811738) (lf 188423) (lf 188423)) (lf 11879702673) (lf 778331) (lf 3375457)) (node (node (lf 10805715087) (lf 124807723647036) (lf 10805715087) (lf 10805715087)) (lf 125907840344261) (lf 66528037642341) (lf 119859250782298)) (node (node (lf 10403094669) (lf 90169483231246) (lf 10403094669) (lf 10403094669)) (lf 130306960629957) (lf 1958119) (lf 119858847760436)) (node (node (lf 1035923583082487942) (lf 8560118003799113007142) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 52232641372183) (lf 1121530463204868280) (lf 1022401787203895308))) (node (node (node (lf 1646727) (lf 124809335013408) (lf 1646727) (lf 1646727)) (lf 33538661834789) (lf 123710025212113) (lf 3482023)) (node (node (lf 12013723795) (lf 1022439174492110918) (lf 12013723795) (lf 12013723795)) (lf 15503777987) (lf 136905372803241) (lf 1026938371845161046)) (node (node (lf 2214780943) (lf 118757188632596) (lf 2214780943) (lf 2214780943)) (lf 14966939791) (lf 1085498367650955440) (lf 15033909344)) (node (node (lf 11879653541) (lf 114361557975096) (lf 11879653541) (lf 11879653541)) (lf 135804116066455) (lf 3195149) (lf 1022399588314824718))) (node (node (node (lf 13624254603) (lf 1022439172210409508) (lf 13624254603) (lf 13624254603)) (lf 1405154423310975000) (lf 1892579) (lf 3359103)) (node (node (lf 1253401) (lf 127558584336488) (lf 1253401) (lf 1253401)) (lf 14027399367) (lf 1958115) (lf 12483657772)) (node (node (lf 6509830169) (lf 127553416003606) (lf 6509830169) (lf 6509830169)) (lf 101553901350691461164236816) (lf 1859795) (lf 125359358771296)) (node (node (lf 33538393350181) (lf 122059079008326) (lf 33538393350181) (lf 33538393350181)) (lf 136903762043081) (lf 3309861) (lf 1022408384810631188))))) (node (node (node (node (node (lf 90119) (lf 1022431474555158548) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 14765719640) (lf 97318390292621) (lf 97318390292621)) (lf 1008925627905540248) (lf 3277113)) (node (node (lf 1155085) (lf 1022418281623388198) (lf 1155085) (lf 1155085)) (lf 16711622837) (lf 13134568226422340206660) (lf 3506559)) (node (node (lf 2214797333) (lf 15235530846) (lf 2214797333) (lf 2214797333)) (lf 15638012101) (lf 1859755) (lf 125355869110316)) (node (node (lf 1319057) (lf 96767358402586) (lf 1319057) (lf 1319057)) (lf 15101206729) (lf 16712114357) (lf 136354743648356))) (node (node (node (lf 1597603) (lf 999881587292880918) (lf 1597603) (lf 1597603)) (lf 1071953480082866342) (lf 123709890977997) (lf 3473749)) (node (node (lf 783705509597364358) (lf 15235153968) (lf 783705509597364358) (lf 783705509597364358)) (lf 12349472928) (lf 135805189808295) (lf 15301910628)) (node (node (lf 1269787) (lf 127552744914956) (lf 1269787) (lf 1269787)) (lf 1679437) (lf 16175177933) (lf 14631157850)) (node (node (lf 8412490009117514285188) (lf 122056528871456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14698569923) (lf 136905775456441) (lf 9150621000632472748108))) (node (node (node (lf 1368199) (lf 1044959918455324698) (lf 1368199) (lf 1368199)) (lf 132503030833297) (lf 14967070935) (lf 3391845)) (node (node (lf 11879587985) (lf 127558583386172) (lf 11879587985) (lf 11879587985)) (lf 1026932878649892996) (lf 136905372803303) (lf 126456320532582)) (node (node (lf 14832377997) (lf 108861181181966) (lf 14832377997) (lf 14832377997)) (lf 8707800064226900869260) (lf 62129454063665) (lf 1008908583192756276)) (node (node (lf 7046766631) (lf 127554489745446) (lf 7046766631) (lf 7046766631)) (lf 119311441748119) (lf 25502253116) (lf 1022418279878557708))) (node (node (node (lf 1646737) (lf 15235022880) (lf 1646737) (lf 1646737)) (lf 33538661720085) (lf 123709890961569) (lf 3408249)) (node (node (lf 1220629) (lf 124809335406672) (lf 1220629) (lf 1220629)) (lf 4899528773) (lf 9150666052579047833768) (lf 1026943867054456839)) (node (node (lf 778273) (lf 84672461881366) (lf 778273) (lf 778273)) (lf 1071971074081079438) (lf 2056437) (lf 125358016593996)) (node (node (lf 15637881001) (lf 13959299132) (lf 15637881001) (lf 15637881001)) (lf 9076798002144061472918) (lf 3162383) (lf 1022413881966198798)))) (node (node (node (node (lf 548899) (lf 15234924564) (lf 548899) (lf 548899)) (node (lf 792728653582860428) (lf 127558247841886) (lf 792728653582860428) (lf 792728653582860428)) (lf 1558297154224275530) (lf 3211591)) (node (node (lf 9887797121270128132100) (lf 1022435873809694758) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1116994424494424216) (lf 128108474179749) (lf 981879285692973100)) (node (node (lf 5972959257) (lf 78074720927756) (lf 5972959257) (lf 5972959257)) (lf 8560262142083443769540) (lf 9224444023323630321834) (lf 918836590108311596)) (node (node (lf 15100813457) (lf 118757591285786) (lf 15100813457) (lf 15100813457)) (lf 16174948497) (lf 8121147479) (lf 981896881435787340))) (node (node (node (lf 303109) (lf 16845553686) (lf 303109) (lf 303109)) (lf 1450033) (lf 123160135155916) (lf 3178841)) (node (node (lf 2214731789) (lf 1022431476971077688) (lf 2214731789) (lf 2214731789)) (lf 13624713411) (lf 9076870067985174806694) (lf 16107217008)) (node (node (lf 14698111115) (lf 82472901722126) (lf 14698111115) (lf 14698111115)) (lf 121509793849541) (lf 15906480301) (lf 16107552880)) (node (node (lf 1324080283297005574) (lf 96768029491236) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 186922882973764) (lf 136905641107641) (lf 9150621006130030886998))) (node (node (node (lf 598033) (lf 1022413883174158368) (lf 598033) (lf 598033)) (lf 1466419) (lf 53332690018337) (lf 3457383)) (node (node (lf 1543675923) (lf 124809335308356) (lf 1543675923) (lf 1543675923)) (lf 98531217821732469624815622) (lf 136904835915945) (lf 963882479503720524)) (node (node (lf 120957017735308) (lf 122055320911886) (lf 120957017735308) (lf 120957017735308)) (lf 14966989003) (lf 132507191877809) (lf 9150611980239078457396)) (node (node (lf 3825606697) (lf 107763951239216) (lf 3825606697) (lf 3825606697)) (lf 135804250415303) (lf 3383707) (lf 1022431474018287628))) (node (node (node (lf 7379454317793767374980) (lf 1022418281489170468) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 134702322458773) (lf 1013431976714764448) (lf 3219847)) (node (node (lf 12147957909) (lf 16846028880) (lf 12147957909) (lf 12147957909)) (lf 5436416069) (lf 909387) (lf 1080989262411497479)) (node (node (lf 221199) (lf 96767089967126) (lf 221199) (lf 221199)) (lf 1712209) (lf 2056439) (lf 126458199326806)) (node (node (lf 11611234443) (lf 15570108476) (lf 11611234443) (lf 11611234443)) (lf 8120901719) (lf 3162391) (lf 124809334865934)))) (node (node (node (node (lf 1138823) (lf 1022407285433204758) (lf 1138823) (lf 1138823)) (lf 1062944631225090188) (lf 122610379350219) (lf 3342663)) (node (node (lf 13758505101) (lf 16845684774) (lf 13758505101) (lf 13758505101)) (lf 1126002723126591642) (lf 8707908163813707907236) (lf 102266662068276)) (node (node (lf 12416393367) (lf 7674584201973245181964) (lf 12416393367) (lf 12416393367)) (lf 13758980291) (lf 7584194637) (lf 1080966176693944364)) (node (node (lf 11476983971) (lf 96767761055776) (lf 11476983971) (lf 11476983971)) (lf 132506252353681) (lf 16712130791) (lf 1008926175781453914))) (node (node (node (lf 1351813) (lf 1022413882771505178) (lf 1351813) (lf 1351813)) (lf 11879702701) (lf 6510338135) (lf 3359067)) (node (node (lf 5436088337) (lf 1044959920468590648) (lf 5436088337) (lf 5436088337)) (lf 6778626117) (lf 66528037642343) (lf 112162669371468)) (node (node (lf 10805797013) (lf 990879888481452046) (lf 10805797013) (lf 10805797013)) (lf 114912724033677) (lf 16175194343) (lf 131953879007344)) (node (node (lf 783718705347707014) (lf 14765293604) (lf 783718705347707014) (lf 783718705347707014)) (lf 52232775721031) (lf 1121531563521802424) (lf 1022395190134030348))) (node (node (node (lf 1187975) (lf 1022425977802244128) (lf 1187975) (lf 1187975)) (lf 12550824099) (lf 1585320401457315872) (lf 3375473)) (node (node (lf 12013707411) (lf 1022431477910601798) (lf 12013707411) (lf 12013707411)) (lf 15503794375) (lf 136904835899593) (lf 1080976069681348684)) (node (node (lf 2214813711) (lf 96766955749396) (lf 2214813711) (lf 2214813711)) (lf 16040845521) (lf 1085498367919587504) (lf 13691732044)) (node (node (lf 11879653543) (lf 14765391920) (lf 11879653543) (lf 11879653543)) (lf 118211661586583) (lf 3260681) (lf 1044959917515800588))) (node (node (node (lf 9597722763) (lf 1022431475628900388) (lf 9597722763) (lf 9597722763)) (lf 1098977826827436180) (lf 827491) (lf 3441021)) (node (node (lf 963853893275631750) (lf 15235481688) (lf 963853893275631750) (lf 963853893275631750)) (lf 7047094345) (lf 2056429) (lf 1080990363466727526)) (node (node (lf 778263) (lf 999920073622405142) (lf 778263) (lf 778263)) (lf 12396644407632368042000) (lf 2056419) (lf 125358956118106)) (node (node (lf 12550758539) (lf 122058944790596) (lf 12550758539) (lf 12550758539)) (lf 123709622509769) (lf 3277089) (lf 1022399588717477908)))) (node (node (node (node (lf 1335435) (lf 1022425977131155478) (lf 1335435) (lf 1335435)) (lf 131403519221927) (lf 9224371956933029675162) (lf 3342673)) (node (node (lf 1171471) (lf 1022435874480783408) (lf 1171471) (lf 1171471)) (lf 1507504) (lf 57731273252903) (lf 13691297868)) (node (node (lf 14563877013) (lf 114358605185036) (lf 14563877013) (lf 14563877013)) (lf 1794251) (lf 7315693613) (lf 102266662404148)) (node (node (lf 88253503491431971867082756) (lf 114359947362336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6107619411) (lf 66527500640313) (lf 8486529206778466173004))) (node (node (node (lf 319495) (lf 1022435873004388378) (lf 319495) (lf 319495)) (lf 16174686383) (lf 778327) (lf 3408225)) (node (node (lf 11879456911) (lf 124808529051708) (lf 11879456911) (lf 11879456911)) (lf 918844288368394372) (lf 108807751456828358694338600) (lf 123157785649248)) (node (node (lf 14832328853) (lf 91268994875406) (lf 14832328853) (lf 14832328853)) (lf 121509793800333) (lf 16040911023) (lf 123157382692916)) (node (node (lf 1384489) (lf 11140562982) (lf 1384489) (lf 1384489)) (lf 103367511432038939215151174) (lf 2056411) (lf 1022405085738827788))) (node (node (node (lf 1253509) (lf 999887084851019808) (lf 1253509) (lf 1253509)) (lf 33538661834773) (lf 123710025212065) (lf 3391859)) (node (node (lf 14161207443) (lf 1044959921408114758) (lf 14161207443) (lf 14161207443)) (lf 127008023044291) (lf 9150666052579048063176) (lf 1035945570965700694)) (node (node (lf 270359) (lf 14765162516) (lf 270359) (lf 270359)) (lf 14966907023) (lf 1085497268139327664) (lf 15302344804)) (node (node (lf 12416524453) (lf 14765457464) (lf 12416524453) (lf 12416524453)) (lf 9076798002144061571270) (lf 3244301) (lf 1022401787338113038))) (node (node (node (lf 10403045515) (lf 1044959919126413348) (lf 10403045515) (lf 10403045515)) (lf 1405189058262794264) (lf 1859779) (lf 3383707)) (node (node (lf 1677910037) (lf 1802339) (lf 1677910037) (lf 1677910037)) (lf 14564270279) (lf 2056431) (lf 112161729380396)) (node (node (lf 6509830161) (lf 720660606801412122) (lf 6509830161) (lf 6509830161)) (lf 14027432137) (lf 1859763) (lf 131956428636256)) (node (node (lf 26941055082509) (lf 118761215164496) (lf 26941055082509) (lf 26941055082509)) (lf 136903762043033) (lf 3162407) (lf 1022413882368851988))))) (node (node (node (node (node (lf 155659) (lf 1022435872601735188) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 122060286967896) (lf 97318390243469) (lf 97318390243469)) (lf 1117015867454570648) (lf 3309881)) (node (node (lf 9887652990688889487364) (lf 124805710315558) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 136901614280873) (lf 13134568226422340206628) (lf 810742499852582956)) (node (node (lf 3825410069) (lf 16846143582) (lf 3825410069) (lf 3825410069)) (lf 14564335817) (lf 2056395) (lf 126455380754476)) (node (node (lf 15100813457) (lf 10335256602) (lf 15100813457) (lf 15100813457)) (lf 16174948553) (lf 16443547829) (lf 131956831289446))) (node (node (node (lf 7158066364012550996100) (lf 1022439171270885398) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1071953480082866318) (lf 15101305051) (lf 3359063)) (node (node (lf 1187857) (lf 16845766704) (lf 1187857) (lf 1187857)) (lf 1597507) (lf 9076870068535266394310) (lf 15436128358)) (node (node (lf 12550627475) (lf 81373390077966) (lf 12550627475) (lf 12550627475)) (lf 42336231399437) (lf 16175177901) (lf 15033811040)) (node (node (lf 8412526037914533249156) (lf 127554087092256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14698569875) (lf 136905775325369) (lf 9150666036628746534988))) (node (node (node (lf 1630343) (lf 15234973722) (lf 1630343) (lf 1630343)) (lf 16174686377) (lf 123160269373654) (lf 3424613)) (node (node (lf 14027071633) (lf 1859644) (lf 14027071633) (lf 14027071633)) (lf 1630279) (lf 132506789404873) (lf 126456320548966)) (node (node (lf 14832279693) (lf 114358739402766) (lf 14832279693) (lf 14832279693)) (lf 8707854109071898132620) (lf 13577312605488510992464) (lf 1026922981702271028)) (node (node (lf 3288670245) (lf 8560118009296671146032) (lf 3288670245) (lf 3288670245)) (lf 122610110881991) (lf 210014640652382) (lf 124803965485068))) (node (node (node (lf 1384601) (lf 16845635616) (lf 1384601) (lf 1384601)) (lf 101716973740181) (lf 123709890896033) (lf 3424633)) (node (node (lf 10182836929063844724740) (lf 1022439175163199568) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 5436416071) (lf 9150666052578913616040) (lf 1026943869403299936)) (node (node (lf 1812127759) (lf 720658407778156566) (lf 1812127759) (lf 1812127759)) (lf 1071978771065159822) (lf 2007267) (lf 131955086458956)) (node (node (lf 11745468587) (lf 14496235580) (lf 11745468587) (lf 11745468587)) (lf 9076798001593970114710) (lf 3178773) (lf 1022425976594284558)))) (node (node (node (node (lf 1138821) (lf 16845537300) (lf 1138821) (lf 1138821)) (lf 1062946280693907620) (lf 1558297154224275482) (lf 3227975)) (node (node (lf 9887797121270329483268) (lf 124809335062566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 137451504287914) (lf 134705543946405) (lf 1425541)) (node (node (lf 5973155865) (lf 666609714691473420) (lf 5973155865) (lf 5973155865)) (lf 1663051) (lf 1941613) (lf 981886984891613228)) (node (node (lf 2617548835) (lf 14765211674) (lf 2617548835) (lf 2617548835)) (lf 132505178579145) (lf 974951) (lf 981902378993926230))) (node (node (node (lf 565253) (lf 1022405086678351898) (lf 565253) (lf 565253)) (lf 1369121227708629008) (lf 1826911) (lf 3211609)) (node (node (lf 3288473613) (lf 1022435875017654328) (lf 3288473613) (lf 3288473613)) (lf 14161633475) (lf 1908841) (lf 16107044871)) (node (node (lf 14698373275) (lf 5903651735997144842254) (lf 14698373275) (lf 14698373275)) (lf 121509793849485) (lf 1957999) (lf 16644423800)) (node (node (lf 10847144904496058220550) (lf 828752495416639524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 186922882973716) (lf 136904835801273) (lf 8486529217773582450784))) (node (node (node (lf 335897) (lf 1022418281220735008) (lf 335897) (lf 335897)) (lf 12550840499) (lf 53332689952801) (lf 3309929)) (node (node (lf 1812111379) (lf 1044959921273897028) (lf 1812111379) (lf 1812111379)) (lf 12027736550504451858438) (lf 136905372803301) (lf 1008918475777507404)) (node (node (lf 120956615032972) (lf 127552879132686) (lf 120956615032972) (lf 120956615032972)) (lf 14027415695) (lf 132507057660081) (lf 8855473082258443518004)) (node (node (lf 7046832169) (lf 108863462883376) (lf 7046832169) (lf 7046832169)) (lf 119311441649815) (lf 3178761) (lf 1022435872064864268))) (node (node (node (lf 1138699) (lf 124805576097828) (lf 1138699) (lf 1138699)) (lf 828761849185206420) (lf 1013431976714698912) (lf 3375485)) (node (node (lf 810731505810817156) (lf 124809335472216) (lf 810731505810817156) (lf 810731505810817156)) (lf 5973286981) (lf 13355938164704931299370) (lf 1080989263955099748)) (node (node (lf 778267) (lf 10066821142) (lf 778267) (lf 778267)) (lf 62128917192781) (lf 2023651) (lf 131955757547606)) (node (node (lf 11745452195) (lf 990900782826569796) (lf 11745452195) (lf 11745452195)) (lf 66526963769431) (lf 3326231) (lf 1044959917650018318)))) (node (node (node (node (lf 1204359) (lf 1022408384944848918) (lf 1204359) (lf 1204359)) (lf 1062946280693858444) (lf 122610379350171) (lf 3211601)) (node (node (lf 112711552868493) (lf 124806381404208) (lf 112711552868493) (lf 112711552868493)) (lf 4094074925) (lf 9003056068993060733092) (lf 1026919677798285319)) (node (node (lf 14563877015) (lf 90169349013516) (lf 14563877015) (lf 14563877015)) (lf 14698520779) (lf 7584194605) (lf 1116994973712973868)) (node (node (lf 12013854883) (lf 101165807632416) (lf 12013854883) (lf 12013854883)) (lf 8855446076609772716176) (lf 16712130775) (lf 1026940574290968666))) (node (node (node (lf 1613957) (lf 124804905009178) (lf 1613957) (lf 1613957)) (lf 132503030849709) (lf 794719) (lf 3391835)) (node (node (lf 5436219409) (lf 15235219512) (lf 5436219409) (lf 5436219409)) (lf 112713432342723) (lf 62129454243881) (lf 112162669387852)) (node (node (lf 10805797005) (lf 8191075022739054264334) (lf 10805797005) (lf 10805797005)) (lf 121510062301325) (lf 1974511) (lf 1026940573485662298)) (node (node (lf 8486285992611741450374) (lf 6789194543922755797030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 52232775720983) (lf 9187586568371679461560) (lf 1022398488668962828))) (node (node (node (lf 1253511) (lf 1022431475360464928) (lf 1253511) (lf 1253511)) (lf 12550824083) (lf 1585320401457250336) (lf 3408241)) (node (node (lf 14161191059) (lf 1022435875957178438) (lf 14161191059) (lf 14161191059)) (lf 127008023060679) (lf 136904835899561) (lf 981902375437156438)) (node (node (lf 270363) (lf 9932603412) (lf 270363) (lf 270363)) (lf 14966988943) (lf 8892402629997261095088) (lf 14362820694)) (node (node (lf 12416524455) (lf 122057602613296) (lf 12416524455) (lf 12416524455)) (lf 122609976533143) (lf 3293449) (lf 15234859020))) (node (node (node (lf 10403029131) (lf 1022435873675477028) (lf 10403029131) (lf 10403029131)) (lf 1098979476296204436) (lf 843875) (lf 3473789)) (node (node (lf 117657945956486) (lf 16846094424) (lf 117657945956486) (lf 117657945956486)) (lf 7047159881) (lf 1941707) (lf 11678351404)) (node (node (lf 778255) (lf 14765178902) (lf 778255) (lf 778255)) (lf 12396716465226405969936) (lf 2056403) (lf 131956025983066)) (node (node (lf 1417261) (lf 114362497499206) (lf 1417261) (lf 1417261)) (lf 136904298930391) (lf 3178789) (lf 1022405086275698708)))) (node (node (node (node (lf 1597579) (lf 1022431474689376278) (lf 1597579) (lf 1597579)) (lf 131403519221903) (lf 9224371956933029609626) (lf 3375445)) (node (node (lf 1215980696489771014) (lf 124809335144496) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 1507488) (lf 108203214782563847118798918) (lf 14362386518)) (node (node (lf 12416458905) (lf 118756651761676) (lf 12416458905) (lf 12416458905)) (lf 1663115) (lf 893005) (lf 1523886)) (node (node (lf 99517413531813) (lf 118757993938976) (lf 99517413531813) (lf 99517413531813)) (lf 14698602707) (lf 1693419988264484952) (lf 8855464088253328293964))) (node (node (node (lf 581639) (lf 124809334964250) (lf 581639) (lf 581639)) (lf 11879686313) (lf 123710025195735) (lf 3473761)) (node (node (lf 14026940559) (lf 124809065988156) (lf 14026940559) (lf 14026940559)) (lf 8412634141899923931268) (lf 108807751488355205353373736) (lf 123157785665632)) (node (node (lf 14832328845) (lf 101164599672846) (lf 14832328845) (lf 14832328845)) (lf 130306960629901) (lf 1958063) (lf 131953475846196)) (node (node (lf 2751782949) (lf 114360350015526) (lf 2751782949) (lf 2751782949)) (lf 103367511432038939215151126) (lf 2056379) (lf 1022407284762116108))) (node (node (node (lf 1384581) (lf 1022439171941974048) (lf 1384581) (lf 1384581)) (lf 33538930286629) (lf 123710025179345) (lf 3424627)) (node (node (lf 12013756563) (lf 15235334214) (lf 12013756563) (lf 12013756563)) (lf 15503909063) (lf 9150666052579048063144) (lf 1035945571099918422)) (node (node (lf 6375612439) (lf 122055723565076) (lf 6375612439) (lf 6375612439)) (lf 16040845455) (lf 974931) (lf 15436562534)) (node (node (lf 15637749925) (lf 122058139484216) (lf 15637749925) (lf 15637749925)) (lf 8191327264458147414166) (lf 3260685) (lf 1022405085873045518))) (node (node (node (lf 11476787339) (lf 15235055652) (lf 11476787339) (lf 11476787339)) (lf 11511308765289616048152) (lf 1859747) (lf 3408255)) (node (node (lf 2214797335) (lf 1859804) (lf 2214797335) (lf 2214797335)) (lf 15638012103) (lf 1958091) (lf 117659287601196)) (node (node (lf 1297089471455625232) (lf 990879889286758426) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 15101206733) (lf 1728691) (lf 136354475212896)) (node (node (lf 33538393350157) (lf 14765654096) (lf 33538393350157) (lf 33538393350157)) (lf 136904298930377) (lf 3309863) (lf 1022418280415428628))))))
set_option maxRecDepth 524288 in
private def p17413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190e2008470851f0ff41ef427d92fe25a40b3893480bf14dc1c08558800b00cc01a865d000a017c029868f0aca1314147803704fa1f24360805f0aca1314029823d0a72156414784af071211d429086950d8a1af40cd8437090e2a1c50986428f93001402f80530d1e1594262828f0cda1a22147c23d0a7207c41128a19051d19c654586708e8f15a41e285b48d8f14dc1c483688d8714dc1c485588d6b0e7421c840e8d0f0f0c2c0466d806200d411b81e70421197614280d68c93120c4844647837e224230bc051155e023a2edc5370712154a2e9c59707ee16c22b2c539047a155213ec4790b06133c2484005800a00c401a86c70d8614242b2855104220e042df86b5095e09f22bac65b0c9115960028031006e1b1c25786c30a0e13f42ac8345048616fc35a827d8a3200cc0188035006e11d42bc8565056a12143e4880310e6191c33486750b8a080413282750d0d06ae299849e833319842e98050800b15942b687470d8e136c27e8aab0ab21b0c440865d098a12042bc85750a1215042cd88ed10ce02d42ed85af049201b41fe8117023a203c015861711c20b9c1398243047a06ac13e8005033117e602885f9033918c632386690ce9185e407802b016a0b8401282ab11a60bb411e827d905a00ec45c810b036e22540e1827c8bb723b42b2856d0cba219c05a859b0b6a23dc179810d08a20de430c86170cc219b431885db07e60ecc55882e10556234c01782b50756203c4808a59028e02f43ec87f300e20222558c50709fa23841dc882d022a01b405e8364949b0454036465d949e19742da45ed8cd617b2485c40100d9197608f890a8ac319cc32e85608bd319b42f442338bb629341194aaf953e1742556c5f302fd2aae1c485bd070210b44804aa9822e03ca553c40115470e54036465f8cd2197c2b045e58cd61792440c50709fa2202550c617153f19b42ed4a4f8242242e062806c9103010402383648d8f1b0c3a384fd0aaa154c3638035006e242c440848311a51b1e06485650ada16cc0f08aa10aea13f42df806d149e011c25486c71216225424e88e08d871d1c2ba856d09fa159455186c3099e15542a984910b66124c0f080c9006e01b400c81e1050a090c0d146c38d861d1e2b684fd0aca13642a98713860e16c2361ca9f0e2616fc12486c28e272a7c28484fd0b7e156446486c30186084c14287130e8d1b0e36186c1147d2a96063806c953f2a8c2b685650b66136c26c84fd0b7e1b0c3608a9f00da156406382a4954715e42b685bf0aca2a8426788c9051616d445c811d04e6203c1308746954315b42b285b1024616ca389c2970e252a7e36186c1153117e62fc85d0953b18c43308618848b091403640bf817e01b254dc12300d92a66124824700d9299618e8a64952f2a14210850d074e0e940f681e9004d2a5612b8255063118ae334862a95270324036464d8cb61932548c3eb140d2a3e16f84a6951b1644546467b8cde19f433d8a8d887a171a545c6730c792a260978a66950f163c29985c6950b140c2bd842094e70e6c2074a0f860a01b226fc5bf09be0a54507825504ae29ca13bc27700a1137e2df850b03e607d426f46078c72181a541c4a309c52a06292855294ff14c42e346518a721562277c65109dd29c62df857f04aa095c53884228b9317243384a6f8a3e29a2533c5bf03e20a4a514c1f10a1913ae1888a16882313ac31a84108c8314b404c82128c6b299c31a46378cfa18d2208c411081e13b453745cd8b7e04c41918a290b7e07d4098829489d719ec33f85cd0b9219bc31b84ea8b97172c32044eb882213ac2e0440781b203e2201c3eb077d0f962018069080d0f7e1f2857107bd29f618f831b004d29ee23d853b05be16642564a7983b2074c2494a7788f611fc0db4a758ce618da539c32314e30c84013431986320c540134a398b8e28e431b4a6f8abe171a536c47d08fe009a535c5490ce219cc32b465594261952534c67b14cf173433785c094a711e42958a5294c3298433d4a65873e106a531c63514c319f433745d5836a14f40dc44a181a203ba13ec27d00a2181413bc6530ba9087602284a1043a06da137c03503a606440d340d784de15ac13b40d581ae03542c04a5f849e0a3a52ec5730afe0f7252dc3c10792160252cc033023601b2525c4a305fe292a52bc191034929560ea81d3041d294e2df81eb0a192946189850c949701145254a4f808a075c0364a4d8cda1802525c1b9004a0b82524c04705fe01b2523c9a70a8a2672522c14104e917e633685f89487074c02281910371001602281d50375000600480050002014416485cf0c1719ac3054a418c6a173433785c4947f0a24145806c947b0c240364a3b80c21012517ca2f08a528e62e4867e945315fc2114a218b7e288228ec4750a3a28a251bc3eb08a528d623c8490862f16f418b8420943716f450d4a33850a09ca518c3030b6128be509863a945b16f41cf8445063a106a515c5bd073e111418e84228b87148414b85c29453066c2444a278b7e0a3a512c6350c6e17342e4866f0cfe288e2e084e90b8d28860f58292943f19fc2e486370cf617343378a1d8b8213ac50b4a1b863a0e7c2114a1984aa06e250bc39b0819285615582f90b060b02509c67d0cf5284629085c0941f10842bf829489bf10841d283a7004d137626e806b09bd) (ReplayFast.packedGroup 6 0xe1432f806b0f0e1a0c3b7846b0f160fb450382fd061627ec1b08a0d0a7e12740dd89c288d72a143558081070a197c1ff846a8d5f0eac4af446b884e11aa355c77708761ddc3c38a1f150d1a0e542865f0d051a160c484708cd30fac1cc83bd0b82172431442bb94262a1a12dc529057628d204bc07d0149020612d8097010210f421d8a770edd199e2e4866481031e1c333809704b60204334876f14ca047c08a8123134a25e4503847102b60ee44a6835313f5199e04b825b0cce1e1c543867f0b92287c3bb86b514111a0e3c38669950e19fc2e48a1f151d199e339809704b602042cb83f708761ddc1cf8a1b07c2192e06c8477822a03ca07dca3f0c860e2c238409781021df421b80fb0efa10dc0408787150e19fc2e4809684b711dc12d4643831a28fa26bc1e509c1096e21780810f0e1df4543867f0b92025c07dc787150e1a04311858f04f21e2c1f885a2812f29e43b382850e7e17042e1850f0e121ac4356828b147e08fc04b821303d61d82040c25b01f60204339806709ae0fe43c584e502ca062c4d3899f0b3a265a040c64b04b6019c040878b09ca28343338121022e164e4d2849f82ba25e2118c5d70bfe08c2040c78704b603ec32586690ede164c20085b9140e12bc2998a870d06193424f83b912f2044c321837f010119a603386688cfb146c32d466989ae0fe43c584e50cce2832325c47701f517b621584728b7707c451343ef8f160fbc1f28a0681f703ec3b7877d086e1e1c54386850b961a043158593077f0fac1cc83bf02ba115225cca750b92287207dc77d086e096c07d80670f0e1aac35783b309ae1e2c27285bb13be283433381d10972048408e8117134a257c4bc817d019a03c42f685ce8b771df421b8787150e19fc2e48a75088a19a226bc59700ce0ff42dc867d0b69096e3c386b10d5a1cb4542865f04b61dbc21e8a65150e14fc2dd8777063a0e6455482c706c2135c1c5806c8b772a1c33f8a75073a2aa416384eb0c95096e3968a850cbe096c2dd843b14ef1ddc21389168b771e1c4838905150e16ec53b4a8f8eee245c35ac425152d16ee29f8a6f0ece0c4c2948a8f0a19096e32f8a8504b616ea32fca8508ef1104217872d0eee2a9c3b78787150e19fc53a86810b1e11dc32f45bb8eee0fdc2dd80f301b2286a325c7670c8b0dfc189836084b72a143c384770b2e0fdc2dc87470b6a163c1cd84af058e16142c181ab0e7e1e0c32585190c8a172412d85608cbf0e7432f824d0d6a04943b08a8f05292aa62c9868315521a02555c23b047201b2554c64d0c5606ac1de84af07d216e2553c4431509096e243825b0b892a5e53c8766951f07c43b04a8b8ede1df420283eb08522812542c72d0a7e1df421b8787150e19fc2e48a6f0b821d9c28c852106261d843c18a530e1129e628f85c094970c745254a778f161e1c3c184dd09662832532c76f0f1610241f68a0689af0dfc3b3831d09ae0b143c182b513e9135e2c184d70b6616e42b884630835297e1ce8a5786221032525c427083528c649c815d125909060f184e0847f090411f806c94330e7c211858107ce037c49a4a15804603ca4bfc0d901e525a61f8859e8e8f0f7c1ee83a301e510fe21f839f083519f62c184e08ce710f43b7466b8c560ef2334ca1d0eed0d8e27f83628ccf277c2ce8a068cc30aac170465b856a11d230bc0290c2d19662de8a9680ff010403f465387262a9a248c4790921193e2898a68890b15c43a341ab88ee06aa23ac4750909039e01580e6893f11dc24f419d805a0672045c02901150236014808c810f00a4043408980520222047c029011d03c601d80f0813f00e404f41af807a06ba0d6c03d03590b2e01f82ca859b00fc16642c9807e0b22167c03f059d188633986208c8b19cc32246278cfa189a2efc6530bbd186e329861a8c23194c308460f8cc2183a277c65b09dd18e632d86588c4719a4333461d8cd2188a304c6090c39185630486148c0718e432745ff8c72180a2fec6390bfd17ee31c85fa8bb319ac2fe40518bb201422ebc5d700a117462e880508b9f173c028448788ea121a244c47509111a5623e8694926b010c554405f8a4a017a48bc5bd14c908760ea821c8bab01142ea490b88f229e2250c0330941101e021840691ef16fc52f48e183a6295a469c1d9149506d602281b4836f01140db41b9808a06e2170c04705c106ee02281ba834b00d40d248b9808a286220fc5bd083d10762de841c884716f4211441b8b7a106a210c5bd08410ac623e82b0895b11ec25640f5808603d207cc04301f103de02180f6814b0104052409b8062026a077c03301dd03ce02180f2892711e4249449788f2125a255c47b095512a623d84a8894f11ec25341a3806a068a0d3c035034d06a601a81a8857f00dc15f42bd806e0af2161c03705850b0601b82c0858b00dc16242918b7e0a42149c5bf05250a562df8294892b11e424a449988f21262336c5270cd922562de8a849103011453b4873806e2852433c1ff03f6245a040ca6f0ecd01fe052807f01021432416c3a10746009a407c99913ca11444f340838a0a140c0418a6c900705440a5807701351f262b3856f0b611b162cb853708f6131454746c1808e0f7a248c583146212422ddc59707c215a42da45b98b72158c2dd46bd8cba11ca34ac2fd06060ac232ec3ff1215)) (q (ReplayFast.packedGroup 6 0x21cc2d68583124e250c49f826f1276098c2418696894b00f449e803f128a1fcc3f886d9022e0f3c17e80f500460d2c25282e08db300f449e803f128a1fcc3f886d907aa0f6c2c0834b032e2b340dc806701e52b3601f82df12891b6601e893d007e251436c84a50fe21fcc1a580f88db3252401e893d007e25143308943159a290c469893b092e253c24186d907da1bc2566c8d3159a04542dc4acd81ea234c01085b91597075c0dc4ac9894612942d844a182221282563c191034507ce12a81f3144d2b162968214826304c42e64ac3818203241a244df825e10a426f4ac18176025a55fc55b053216e255eca3f00da136c2dc4abb8486155255cc6630b45157654c855b8aba13c42ad4ab78a4a0e442a94ab58b82199c2cf4ab385be1aac55683e7095a24d40ec802103692ac608a80f6955f19dc31c8546955b0b7c2cc83dc955306645564aa793ea1abc5034601815e08bc0438a9f0c012a862cc84a6952f0c141624549895e08b42a44a8f832206d2545c25301d609ca32ac6550b8d2a1626d800500d929de07a834b81ba036c2c04343869613dc1a14a75867e0cbc2864a71893a06ba535c11503ae0a32528c2c1057a14a452841ad8bb206b2532c4f90a160d1a272c5af09ca148c27145ef88c615621b4c6150bdd0d8e1b18368946f11445034a3381920e5a512c337072d28362a28a0c89cb16bc27248258a26209250fc2eb0331287619583390a19286e08880d101e51dbe05c876e943312341604a0f81be16020c9c193034d27ee23184048bf7039c00380868bc317ec2f049c386620af24cbc0dd01f1245e155866109860b0204fc071013d21760ed81a6904b29ac2e0477d806e283a3bbc48d05891dbe03a809a88eb18c423a476785e623a23b0c8d7111a1274479473f8bae180c25f466185f219820cec18f0339081e10381a48e5b044c07b46b5839609da28dc3eb08a9122628d84888bbf177c2f5408b81620dec550808a8d63036407a46ab8a76166416f84a68cf30c2c273466b83ce084a244c2b5091119a61bf86658626126e29d849a8cbf161c51a465b80ea009a321c235054118a62c282850b6918965128a728c4314840cd84868c3f093c14845cd83ea0a4a2e5c1f111ed158604c852d093f079c11a8212892303e420380db0521109603580670815100e1cc8402881f142c109440d822e03da1f7c061072d0efe1278272877b044c07943ad8bd217421cec5cd14e20a421bbc06108150b4e53c8a6309d50b2e0928a6683d7162c20640fb8a321702072c1eb11ed02060408377059603942b1856901f610ec21e87770ede14ec18e891705be0f74231836081f70b2c1bb80fb0eee109c50440fb81ca0eb42e540e581020ddc07d80e50f160b4c3bb808106ee162c48382cb0a760e743b783ed0732281c504831d0d6a118c33a849106c10b4e07285ca83770e6c20640e58102165416582d306ee1ac435680e481f710ec21e87770ede16f41ce40e581f6020429d86ad0d620ddc1658595077e1ddc23d81bb0ede0fa420080f707de103c3b3851f073216442ca861f0f060ef416380e5104a057442e440f86fe109423743ef8b2a0b4c0c686430cba13342d943bd8b2a15820ddc5bd073e0fdc2c083e1037616d207dc0fb0b6903961de86290c42172407242cb86ee02043be82cb07de1ddc21b831d081e1e2c2c586730f1614ec3be83f1140e114c1f2836d09370b7c1b0440f859615a41bb80810efa0fbc3bb8437063a108c207876f080e127c30c440f8a7615a42b182df094e16a41ee43ef886e0eb43c5843709350b2e04083770efa10dc483840f073a1dbc16583ee873b16641ce42cb86ee1df421b840f010214ec4838595073a0b2a30cc59107d6183e3398454881f1ddc3be8437081e172e24d878a881f1df421b83bf810216541cd840d081e16443c1876f09860b7c255439d863a11ec1cf82df14320f721bbc42f073a0dda1d6c5830cbd0dde3be8377085e0efc3c5849b0eee11141d6876e877f10bc2c187830a32170433a86790c56172c2078777088a1dbc2c883be86ef10bc1bb839d8882110c3bb839d0edd13b62968099068d0e761ce8591081b12e4512840d0cfe13b224dc58b144a196c5394491858e19aa1bbc77d010214ec33284450ede0ddc1d6c3e507d616442178673140a115420b815713190dde21782cb8b2a1dbc2c8877d0ce60b2c28f8a790cd219dc16385750c4a129a165c77d0ede0fac22a8a37016a165424d87670852281424887830a3219a41d682e705520ddc165860f0c3112462ca84c30a5216cc2488123151519ce31e863b0b92284c51146658efa020429d842f0eee0e6c22382df0b32129c25786730f16162c1f8859f0cca198c53a868394261034276c4ed0b8d19ce040853b0eee111c2cc82df094e10bc261865f8f06103e1cd85190b8219bc31b840f0cb704943b08a670e59189e32f859e8c4b12bc261865b0f05187e15a851b075b0e641d686250c3e15d431384750cbf0ef425782c7094d158626184aa81cb03942b044ab894e12ac278853d1216197c0da45c5895e0fa42cf43af8a7a129a12ec1930345093609784de81cb09341d785c501ca0974519873e8cbf064424942d387fe132c2d841bb81b611da040c0810cbe2a1435581bb0ce601a450d82d307ea11ae4bf83de83772a14355831d0102) (ReplayFast.packedGroup 6 0x10e40dd4b619282058c4cc4b5f8a7228a25aec9e713c20eac4ab4b5b8b162d6621d81ba96af0c0c2054b55825e187a5a9c38106260d125a8c30105892d3e59e8348969b140c2c04a65884e29925a5c1b307492d2629f83668b2b16542534b47808a011c2564b45819e039a532c31d0882107a06bc0eb01ad190604c8a650c812d0e29f836089cf01a403384e69683034c0774b3f86060af259ec4f70a160852243c48702652cee01a803104192ce609980d302a12cde18282bc966b008c09944138182026a188c39b0622104a599c4f1165713fc1a04b078b2a12a2249c1510182200a17ccb0700a10aae249849705f20aac29482bc960b047407742dd808e0b740134a5d80d610221d4c53f04490abe15783a88a93297449a83e6890f007c1d4441d8486106e2938558874b14f411285490951044655880f7022209ca191c519090d0c86190812d083a107c1d38323004d0c861d2832108352a8e2968348950b0e4c551460789b22a12046c1bf0119099e08d8266800700fc001452b85ee2caa252c52b094908a60f08228820f041c3034ad9837e2b62538c1c514e1139618584e4922f0c1448b4aed82222bb256ec1e51609128e0ec84a2951f13cc56e409f8152027a103c1db040d06ae2c781aa8bc302e42f041d383a62a3a136c03904d91a6617c869896630c0c41348e1806a238258ec25316392cbe185840a9537078454d4b2d860e102232fc53f012d068e0d1865f03491dde182877696570744594c10f03312c9e05e8096964b1404285836a96472a7c0384b218b2e0f9a51ec1e314792c7e0638396963b09440134b1b8a6e0c4c292850c963304ac0938a6c962f067458ac0bd00fd12161ef8597090a0f72114c1dd0419088e114850104451ac608986b101ea0e9c20d46b182262ba43588420855b0af457c82ad06c12c4e54f8af4961f0cd415e4a0f81c2283a038c071161d2c461f3859708152c3e0548088961b0aa45794b0b85fa01b2584c03f1551178e2f18b078c120dd257bc32501110da60398af6842f1194090840a841b083427c821681e303c41b482cc960b048c2d7828c960706e42ea84a68947128c0dc4b0185520b2257fc30505812bf60d1848b034d2bee09185af06161022552c01700220c045524af985560be415e4af781620ca40444af580e60222579c2e705912bc60f2806c95df17c40bf4aed81a203d250fc03f143d17ee008801700d9003e007801500d90afe54f85fa84d70ab415f426781de099c135858080f714ec254407980f201ec2864ac787960d6250cc305143118160e98ac686b3045c358434f869e0d6428645e18a7e181210fc5230bb5067610c821f0a19023604685e10339181e067826301cd17f608b83cb01e909ee2eb860704f506be2fe81ae95d70b0401180ee804b00940d34ae987a6037407a4a3b81b224d2308c0651475000e308827700060b2251ec0c91479270e18089c295cf0ee44144ae591e611344814ae380fa29b2570c83d08a220ea56ec50515b922a622888ae8ff31fe443688a904ca1ffa56fc0ab0fd12b7610a885d04252b6e2a2885695a31fdc0848858811f0ca4058808e919f098408380e68f4f0c1c20547a388f61e8c15a87a70f4b12c43d247a3897612cc15a87a28e9b11e423d87498e921d3425a874a9197232c46782ed11d1191e568864710f92b66132819c95af0434082880694ab29540dc4ad58172181603a80a484ff09dc2ce860504fd2b4e039808690bb11e423f885c8ea7047420547518ea61d423fccad31002097c3fc4ad384c2098c4374ad18396071443448cb85ea0bc446545f9831e17e2567c0ad016a1f322fdc5e90bf52b3619e82c2950713ec281836094d709a43d84a2591d211444794949807a00e43f14945928a228c0e08890928b073c0e28882878f0bf41e349439286216442f844b10ad250e4a188e3089a239a4a1c451089e23c249fc80708a220123d9c12305fa102a3a9c4b10ea51ec623c847f0de11ebe3d887af09761eca3d8c4b3096a1ec2429c48310a524f62b7857b07c60d441f0493b921223d42ce88b6924f216c46dc8e508a223ba469c8d1075623d2413c47908fa0b021e3c47b08fa0f1c17047f391ea23ac22888648f2b0cc418082be8db300cc36c47918602030c19a83968f1f030c51247138ade159c18487128de307740d346e591b623c41dc88268db3034c03b8a6c8d2f11e423d806900ce1382096c12d0252009a295c43908621e42252c78f08661e52136c03b04da24b2247c4f109f2089a137c26f158e122e2958a3485af0bf4204426d894a00fc4a28697079e252416b826d124e1b644a1887305561a642c3848b091e253a36cc26d124e00fc4a28697079e0eac4a4426d85ae00fc4a28697079e2524252803d127a1284136826b0b0a161c49d893f0d32250c36c894f03b22a0a36cc59d09061bc234cc2ab05810b5e01f89450d2e0f3c4a483d7129a129401e893d05ae0bfc17d82f91486253c4a389431276112c24183ab124e252c25081430b0e11c437246978d2e01a407b46978d2e252401f8945007a24f4469894f01f2129401180d1124e1fcc247858705821b62247c4a5007a24f4535893f0b3a1a641d58263128624ec24782c08fe700fc4a288730db30eac4a14697807e251401e893d11a6253c252811705fa03d420480d10b0a))) (q (q (ReplayFast.packedGroup 6 0x2ede40981670fbd00ce019847f08fa01f40698026972f11ec23f8b7583b206e25aac8171052127440e48e991d223525a7cb4f10a91d9e3b382f705ea238a3b3c76711e51e5623c847d0f2923a6474849d11152d3e425849d10c52d265a48908969b11ec23f8aca9693224c24e88de90ef120c43b4b1192122344241887e913b214c43146c98d92227244ac5050afa2252585c30b15b52b8e0f2845295b7078c2714abb88f211fc35b487190ea1efc1948870957321340fd885094bf13ec279855891771f1c45d8329117918d623c847d104e0b0c215863491a7234c406481190221f740ad882e945f075444041b788f611fc123823d036d23362b785670b6922662a882a4848b11e423f803503b609140d242e188f611f41e782e0912b2c6414a485390a621223fec57d0ace09ca35dc47f08fa1aea131c26310ed1b263fe83ab11311afe43f88a503fa1f5a270c1d91101018e23c847b00ca018c27046bb825a225235cc54511491ade0ed81a48c7b218c56d884c8c7721e424188cc8c6b140c23c84f308fa0c041a382c28a5f16d41858240895b036457144538612138a05fc307017d0fc63b9877e8793268c4ff844f14110aee4d18a0508a227fa156c031006a26d45ba89d484fb0c1415640538b1610c41d883f11571005e26c84db00d9005600b86bf00820054023836308d2118c0218019929625dc0ad89a2802f112400a8057008e010c02d80170d7600641cf8b10803311244b140178862005c35b8015008e01041f4836306260db41b584530a760aec31d4017802a011c020836307d20db42188635172d00561f4842f04fa1afc36486bb0c7a1adc2af852f07d209f435f86c90d7618f435b842f008a005c00a8053003229bc53c866f0c6e297c35c83c9095a2a1c3af463d885e011c0208313145e0d941b68453097218f2517c53b0ebe163c5d146c984fa015c02d8aba85770aec3af452f8a5e14dc2e38a2f0d912aee222840492c7016c02b840488c3015c02d840884fb118422c8017002a01040218441026609f40ae815712c50d3629b84f7069a154a4b4c043008e0f9a2a4c5730a911cce0ce807e8e57011c585469183c2092a2e6c0a5012e1732341c31316910bee17d82e0884716f45a6842289c711ec23c84e2891329e431884888cfb0794146467383be0692255c96f02b62502254c077004d0aae26084ab055612a22fcc03d0bf118762968b4e8a330d4415844758a3211d407d45c58b8a19f22c2c527157510fe28583408733109c21f427b8b0a09ec1cc8569086e292c3b9439984f610ec1cc45c58c6229e22c3c53706c10fc631b868287630fc43b9427b8b0e09ec5db8a8684f7161c13d867501f509ee2c38bb704f50e663ac85cb0e4909ee31185850b1609ec3b985630b8e14bc2e2839907621d5c2e587228b8b1d7c2e5872a8763110c2e2427b8e6616141f8858b0b0e09642b580fb174619cc33a861d0c462d542dd83b112d2168c348827a976f19fc2e480fa8e671ccc2c2858b150e171c274852f0b0a158c5db86750b812ede3af8623073225a42578b9e8e6f04fc1a047338cfe172407d85868bdb0e442f6440382ba100a21cc591087116162c287630b961cba28dc6710a35161e39985850b0e1e1213dc1d107e2114c17a827a8e672edc2c585870e662d545ac87368b8b15a42e24bb78b96161c3ae4ab38a762aca5dac3890ab50ec6015802f076111565ac877484f71154229810b016a09ea333c66714f12d7e2928b5e949711045254bb387960f925d8c0bb014928be1b78a2e8c1f0fc42c5860e951b14c45464baf86c22eb617e82e08a3710d428d4a578b2e16da31ac5c914f1157e28f855f0c6a295a5d5c67108ad2ea60ff8920974f110c5764af186122bc24a6c94d02b625e25d2c4330b2229fa5d1c43103752e862238360973f1aac3ab45f9837e17e25cec0f701e6165c1a5499b93a625541d589cc92a7266c4cf83ab12a52a0612b82948bff0e0429b8a8086470c8c31880fa845f17fc1174b6f88f22dba5b2c57d16c92d7e2df8b5e96a714945a94b8d846a2e325cdc12314bb297414642ab83a60aaa3a5c4b509661d2a5ccc15f12ed0dde0328376972f18f42294b8b8b322e2a5cac53706c92e4e1b785150a95151e2988546972307fc3004b8f86aa1432595c31306912ade1c4847089cb14941c8830b06062cac55b449b871211c415286c30ab613dc24d81e509c92e360f3820e970b0e445c2446f884e11ba5c5c2df07cd11be220846e84130824091846c9713166429e84a8970f06241504b858a4a1942104c46d165a11ba101c203041214325c1c18905492e060698b048cd3110c33442b9905a0c6415c80268a1314241134a65825e29925bfc42714592a8629e8aa096fb036c07c44ad85ba12b23b9c58b16fa2d643b94b7d8eb604bc533872696f7144c2e04b7983c22962531c06104950c4653c8a6306212dde16c82b096eb07f44904b4b83de2d2a5b9c25705212dc62c58a7e96df11ec26e89088ca308f432847a988761ea25b6c24305412dae516813914552da62148a2c946b140410946278a4628d215cc2dd05720ac22e2c6ab0b8a2ab22c6c43b03d50e662c683ed073218ac311862696cf04cc0a44b658ace11e447082709473279c4f6859d13b11ea651c84ea887b10f43d44b6392ba28141d589f28873) (ReplayFast.packedGroup 6 0xce2b7857b0066110c1f040338fae001c01980e7035a086c0c7881308ce208a10dc85908ce23ba0d6c0010566140c279834908ce21920c7c0af0152001c000847908f6063c3ef884d10aa013c0ea83b9169e1e6c15a87aa831f119c47f40e780661f5c058800709f6140c42b88e508ba0d82019c7d7015202c400082fb103e1fa4471835d11ce05ac41d803307562012003c0ad0156039c56787b5000e1ee41ab815f0fa5001e05680e7000e2b3c02787d501561ed40ea87c106a61f2c24e818f008212b40d6418f800211e423d8035031e1ba20d6c0e7015a02ac3da8acf0f760d5c0ac87d2831f120c3df40e7800e02d405380e715be010403a81d5117a222c0c781ad02ae20ea0d6c47f08f2081c43a80010566140c27986d9100a2b640fb87370135063e05a80e708fe001c23c820710ea2b7c0ea888b031e012c0d685f681cf02ac3f880e7027e0d5c10d882302be23e2073c007009e0d5c073824102b22112120c00706ae0d4c073815903aa14142be847b106620e424e82950ebd039e0ab8840809f0c24120400781662f3c25980b51136001c0af83571141001e40c821b06ae20d40ac88a08003234459888d1103a001c000804f11e607145a6888c809f23443d7847908fa2b34027409d88f211fc4a282070c8d013e00080e7038a0edc00388d10f5e1e5404e8617111611440274617969a001a027c04f009606f423c847f169a1fec3e086470f62069412c81f70c2d039e1db8001009e012c0de800711a21ebc3ca809d08f211fc512880b11b61ec40d2825903ee039c3ea8617857e2bba1dbc001000e29ac46d400191ea23443d78795013a05e43f9800080e32c4c2e8400191a211e423e8bcd0f5e23443ca8767000e2bfc131809d021a09e44688795006e11e423e88270586016c19e8acf076e17440288a9f0c120dd446a87cd15ea20ec044807100021fa41dc84ad103d0ede015802d00522f0c3db4263969a2222073c8d10f5e11e423e8acc800f23443d7847908fa039c0038263159a1f52131c8d10f5e039c003856f0ace16dc04e879508f211f4161833d0f9e1f343e2859d08a210ac3bf40e78a0a11e4279847b08fe06f407381d103960714436888514aa0692073c1bd08f611fc45a81c303722242003c0e7013a2bdc46887af0f2a1d9c003809d015a00a446884790d322c2446e400791a21ebc3ca800701ce0274056802915ee1d9c3728b091155001e073809d015a00a42b785670b6e2bdc46887af08f211f40038263100e0b0c34c832511ae287c2ee87ea84c716743bf88d108f211f421582c2800f039c04e80850ade159c2db8af711a21ebc3ca87670dca001c2ce86350efd001e00388d681cf027457b88d10f5e1e543b38479144a22a449f83b7115e001c34c88d6800f074404e80ad0052234401f8a1f0bba00a42e885e908f211fc23e8827058601ac19280890c2e001c0fb80e7034a098a1dbc09d11a21ebc3ca8a25015a00a42b785670b6e2bdc01b857b08f61144456859d03a20edc57f88d5143e17741f58bc7104e1fa402d806b095a1d3c1f188e90f592bfe37288d0876f027446887af0f2a02b457083b70dca23521dbc073005211e423e8a1f0bba0eda454c09d015a00a457b88d10f5e1e5423c847d05861a64192813d15c201cc04485dd1152287c46b845111a922a657f81d111512f460e781c7039a21f453588b4907b07943be47eb811201c403987eb006620f25e1c7bf14d61f1257fc1d1039622b453588748dd711e423d84bb096a1baa3d7c8d108f211f457f88d117861eba5e7c0b3015a1f0a5e5c10d01fe2082444c03f007a22223d7c7af0139236e5a686468f5f236c0bc84fb09e611cc3e4877f0aa61ebc4844af7821a2b9e08588ae910306f4440864695bf02d456f4751908a054c414474f88f611fc0dc474d91e62b9c46e452b88f61d343a884b109761d3a1dbcaf70585027604e886511a22cc4468881d11a22f2c3f8852b076d1d4623d87510e9914ae23c847d06ba23fc09c8143028a14ac5e6c325058514ae3b388df11d623d448487d7108e203401f802901622bd408485dd033214ac0e788b7053222921dbc18909e613ec2a987c912120edc5384bcb978623425e4c4fb08f213cc23d84dd15b61562229c4fb09e6114c14c8554813b23445e188d1013a13ec28186e506c92f1e23c847d05862394192833d00e21f325e2c4fb0a060d92120c47908f60902594c2e916512f0e180882684831544120481d88f211f457f46b992121ae447546e588f21a621dbc8eb120a112c47a43678dca0d9c1da83b710390d9e46b83bb1041086e02180d904350bf628184fb06cd0b8617e82e08bc7178c0384bc18ade15ec5dfc043008e0f8a538c7af0efd196e020865a8ea70c1c3a947af88f211ec3d74033808200ca17dc47b08fa0bea254c3b107e5086e23f847d006212a20eac1d504362202043c073015e021a006ca71093a0034166445383ca16bc2294bb785fe0d825cbc03d038a17422b2c57d0ace09cc42e44e185c62b6c46544b3815602cc3f241b789f613cc0db84b309c21552259c4b309e6159432881d908a512ce2b78567169a2e5c2d944b1896612c43c547db976e054c0aa87da977b13ec2828041008a08aa5ddc56f0ace16cc2da811d002d14be2b7847908f6159c29785b2977311ec23f81d50371)) (q (ReplayFast.packedGroup 6 0x9fa36ac0c3072d0b362f482cc8da70f5c07c43b987721b7a0edc28103b51b2e2de84468d9313cc28183448d8b1b1436481cf038226ea364c6c5136e07144e346c5838607440e689b887a70f4c4cb43af8cb60c2c1d740538736014a349c16d02ae05a449545f993fe248419489f28a930ac432940138026219c2a445d986020e5a246c285053d0c66020876f00ea0c64158802685530304348426b8d260e4c1ca85f9074a091c151421d8afa0aa205fc041017d080e00d80a4801b1764305800c8323064410e8045060a12344708203063209aa35ec12108091aee0338a628d6b14fc5d041b9832e06e2359c58f0b221db2356c45113151aa622889588d4f02f4036443d886e10f2352c3130a760d92351c38b070a01b221ec43b08791a8651b8a008d3f080434ec4830e091a6e4c2898b0a8a264a34cc44f089a27f2326c06b00ce10120c6c48305e21cfa0c5c18d0316193400b83ff08d21572326c18d0316193400b8393157d1a4e1ca8393074a22642dc468f839a2aa21f7c06907dd033606688ce873b04bc1ce404b839e012a346c13f1459076e14e81db04e1089e0f8822680f301e404d44ed86120e5a267c099167a13b218ac3150561087e267821e8d1316bc1524005800a2eea05fc005017d19b60028b188cd3001444a465d800a1aea00bc005002d196e002872a8abb00142ae42b9800a0ae21cec00507390b7600282dc892700142494321800a0c8232cc0051509194e0028b1c8ca3001454d424d800a093226fc00509bd04b6002812c8c9b001455e4635800a20b2318c0051555188e002880281070014041423f800a08fa30cc0050d79185e002865c8bf3001432945f7800a19622e1c0051531168e0028a7c8633001418c459f800a29b22cec0051491009e002802680db0014036457983fe07ec48a4549923607f44d94535800a0c1c5494521946205c40b0896a80a7112402942ab8a6a0aaa24dc4430935147601f8b2889d715fc2a4402d805a17e2260c4330c31033e06788ce89670b9458044ad87422dda1dfc27b077d128e13d8a8a84eb09ec13a427384f609ca088c27b022112564138a50891f1664559448984f629121f6c7a30001078e002830b03c6293a156c32905590fae0238043073e2c821f3cb7b14c22e921f0c3cb08190f7e08a80f301ee0f641a543b786be2c52043c1ff010d0e960028a3e85eb00145784071805201c2166c2ed005e02d408585d0858f00a405485ce811b080404642ad815a2bd2154c0050af22a54514427184f609c2120c02d0d69086e13d825304e906be1d883f107d61e4a0d6c11312fd06ae0f88224833700140368a9b03c616ca0c7c005019228f454d85b2814f00140218a4c80bb142c1a24013935a246410089ca8023162c2d140058d1e004c2c785910022001434f86a30cd21a9a009c05d16b21a82008c01100260b4c34e40378a3e290427540318c9e29fa009c43b00230174350400580ba1124053801108621b8c0cd8005085900460538031006e004c053844900ba0044216819b08722e8c169818f0b1e1b5436286d28337029c02e86e30cda08f4156868c800b0014008418f80ba1b5c16986ca814f2dec3378637086e1a6c02e8a67024a29cc350405d95121a6a01ac2b5006900162928004806b170c318851c80231a6c00880a70d6600c401b85cb0d26170c0cd8677091215d434e86210976004e5a986ac80231a9401a80370022125c2b585bb0d3500460c786750c461acc2c584af0b3e0fb40c786750c461acc2c584af0b3e0fa43378a130cee18e400880a70a420174009869b0d4e1a7c0f884c10b321ab42988b71074a10bc2518746831f28440534011814e148453480a70a42170435980110d4a00d401b84af096a125429186ac802319d431186770c9a1acc543842f00ba162c008859f03560fa416383b50d3e03cc1ef40a7831e029c359858b14ce04bc5ac868c831f029c34440f186de2aba073c48f0ca1029e11a8b3a8097151417a82308017001c005804b10260514411404b8016012c003814110c9012e0058007009604dc09f885a8097002c003857b0afa038c02580a70af615f4071800b028a039c0b3883e81cf051402587ec809323bc0248808814f1f6c417404d90b201243fb404b806211fc23e865a80930eac000403385661b22005c00700020acc3eb80af0066002c426889f02861b22005c0e70fae02a4003800b03aa0a643ef400b81ce029c0278033127a0bec0038049009a012c000818f053221644258b4f10aa0aa41dc82cd01e2184c00581ae831f039c00382991025039e053804f006624f417d87d7015215bc23d85670b6e2ee407388211052206c5aa859d0f11039e5dc856f009e159c2db893d05f611ec49d87890ee21d841dc836706ae1f9a053c0e70fad00ce3eb80b111d6063c3eb80af01521f941a980a702420c1c01981ac831f029c01987d70152063c1a987f0831f063c0278bb904361fbc3f3849d0fc5063e0278307031e086e0908307035b15bc2bd835707ce10120c7c00108f211ec3f786a90f021a9c2418a4f03b61f82053c7d7015e02a400387df109a0d5c1a98007009e07545a7886310aa01044098307014e0004159856f0af611e423d885f07ce0eec3d586dd10a62a6c0ed8565023a02fa019c7d7000e00cc073846908c6216a073c0b111d5) (ReplayFast.packedGroup 6 0x222c0df8874838f071c0e0886881eb0f9407a46bf96221afc38246e989f613cc374855480b3016c02c84e28dd32b8c2ac46278492140427c85c309a2154c1808626874f0e9c0b08157126512ee062824a834f12ec106840f14a6069a343c6870dd2259a32ec65d13191b26034806b05191a1e0ae815712c10b9617282ef11ad07be0f7875a88972dbc3fc852a879b112c4e941cb83a2072c4d740e38746095c071425f879a1a1a016c25f00591ace183821687e70bcc1ba8a9d07e513561fe83fb00d9014e38b80530e1d13362ce83e287e70bcc1f940318b1600c212dc58309aa096a10ec53d0439132e29e859485ab14ec16a84cb0b2906c60d884cd160d1ab608a8a768a7314ec583441b8ae616d211bc539046e106a0c6c10503191a6627d82fb06d513fe27b84ff0aa50d361a68b94875b00ac1d680ce890f000415986c881c30384243465f805600a44874519905e05b43ef44d38a32134a32ec6ad1305146634c851889a71a644cf4233815e073411944d189a6134403645f79322275c491895f13d6177c4ef423383fe08cc04345df819e177c04345c786c2197c1b145a593d22ea44ea455182ae0584498454f847a2c9a2a6c0c90aa213b2293c5ab0b4a160228cc9a5089626721d3c98302da24e2199c54d074d01e6060873f00f103d619980f5087a111c47c43338cba03d607a8333049a10f2199c0f5066626842488736884308f4150441f876a0ba41f943338666111a20cc5b90b6a160c54b4333849a03d607a875a858b0ccc5c742c38e8a0a5c3884025858a0b0c0358024874f153c12187f686430e1c1c68a5881eb03d422387fa81eb03d415d43178d66171a0f7c36f0e4103d607a81ef062e052c0a683a7012a0a7c08d80ef05020df403641ef81ea10842de82a101920a7c0f087fb06aa0df452c81510f22026450e832103de0aa207ac31d01ea107c1ab814b15da061a190c31d064204b420c851880ef030c03b41298daa054207ac0f506ae1fea07ac42107de04a407a801888430aec1c082bb100a053406185bd063a14dc21083a70a4e01e42a7871d0549149e29b831d0a4e17da402c2bb16da04a414f871d870e0e34311811b14b20a0407746f98e3a0a5c37c4803802e16c20c6c1cb031907a60f480268ff7268c502844d14111fde06180788fe313dc27f85588fdf29c45b743658a6e0e041b2805e8fd713ec2798bc90aa51fa618583070aad1f9617382ed13dd1f0e18187c28dcf000417882e511b91b3e37382b50d9d0fae20b83ea8f2f10a432e4365962e0d923c6c041008e0d8a01ac78d0e1e1e5c01a87428ea31d44431468386260674341479580821e523f1c51308211f863f0816902da24b23f0c93302e2259227ac4f50a0e0d12352c2df0d491f6e2d18b428ec328ac21641738ec221840b7883082c705cc0b1894c8fab28245cc89a28d1b25dc0b8894a8bc70b9c2f143c78d1a28aa17ec3c705f912b61808b0e831f0c6c25640ad860e063a038c0ad00e1178e05885e2809702dc02547cd941205bc4c747c5930a05bc4eb47a59412268c0ac898e8f43252c4d18155131d1d860b2815710851b7e01f87608cab13f4283836a84df09bc36f44f186262ccc1b044b5940228344eb42db896a1e82112c47d08f6140c27d8bae832f13c427c822480f7011c03d82db032d145e29886b30caa152a288c5110a2e1c120b5c7a5130625ac0b589a48f4b1f140a9815912f11e863d287a082c7058c0af892c8f9702b4044417392d626940b989388f8b25940af89908f870c1c1a144ab895626623ddc65304e91ee621583e485ef0bdc4d347b782ba25b2353c00115521a9c17288d48f6b048c20244878832121a3d7c76d02a1056e0ad899c832b06540da47ad8fb620423d5c74f053d1e8e4bd896d0a8a25ca0cdc0c103351a863c9869b02a61b5c350854512f51cce399898302d225aa3cec919124a151448e473382ae05744b2435b86b61cca3cdc9ff13aa15145054397860e0e5a3cac0bd03351a8635089848f27291c4ca4789863a0c4c216407780ee026a02ec4f900b91db620b842c8ecf0d040a386c88ec300ec4b8434189e6140c1a0472b8afa15ec39543bb88f6217c42a8813169e0eec3b6406780d6019a372c06500c21022033c06708111b7e36f86e51352072c4e3474f82460a321e3c3c717891d1e1898aa2842b13cc28282148e7f0814105850c8dc713cc2828212881f13dc20744bb89e228d225ac4bb096a1e72099c52d068d007600e813283272bf40c986e28373075c0dc46df8dca1b7a31ec54108f6137431e401f803e2cd239bc15d12e90bae000820d0f86225c451869f10d5061e175818682670084099443f89f210fa395c0e30b3d1ba60b4897c832f065c01346a7805e02d435346e5839e071c0e6826f1361027e01c809e8dbf09bc36f46e388fe1602137c1bd04de1b1236fc1c903a226aa353c2ed15510b1e0fd8704813f027c16346a1932a054c4b646998d321a820f3c4f903de079c0d1469380821a9a2f2c00f0135027e2f2809e85d71a4c0b0815d12510036175800c830f260c49c816712d5056e4a3815b12e502e602080b900d9060e0c1818700d91b7616e82b08db32cac1cb454980820d6c1ae85488197028406546d7931626740a989728d3b06e4521827483fb07f434e42f792f6056c4a7427f85ee)))) (q (q (q (ReplayFast.packedGroup 6 0x121c232842d16d61af20fec50509e6084c2d7804d025104b609688fe838b000423c89030fa61a7c43d412d800a050c3a24077800221bc24188c480e301c40e881c5110901c645a81c3112100ce00088c50f8e20dc1788070801f000445e87c7055a20da002c0770ade159c00785b3009e0014019809380820bf2002c0770ade159c00785b300660c2c2978093000a23fa049c57d04e609c408e8244800b01dc2b78567001e16cc027852f09e600cc00082b30a0604b45618345000a181c08b8093027e1caa096c07710ba098c2b78567001e16cc027803308f611fc23e82cd07fa04742168bad025a07f2166c0770ade159c00785b300660c2c2e1852e84c701dc2b78567001e16cc019830b0a5e10042e1418d8002258c1d984b311b1003e47f800f006616bc09dca6b028e03fe10a8128801f0a14279803300ee078409180010566140c00780ff15860d0418380bf014e148207fc00f00ee124c007807710ba00cc0f085af0246166c10a80c10cb6098c1668307017e029c432800b01fe28cc2a0818c81ff117c0b1400f80ee0784019812300020acc28185050afa13cc07f8ac305f604ec18383370bf6003c513842916cd04ee019807703c2048c00082b30a0613cc561865b0b5e13ec2a9824b177a04ec3cb84d50d690bee03b80ff10ba026410a4129800211e446389090fae1a7c43f40ff85f600cc03b81e1024603fc18380c908c61ed42f2812881ff0bec03b885d09e600cc2d784fb0aa62d34323822b038e03fc094896308a103fe00380330b5e000415988cb005e11ec23e844907ee2eb413186a7042203fc20687f4845713ec282876f04560aa217dc077006616bc27d8585059a0c1c2318a32859b00cc03b823510ba085456a82fc858f231c406826510fd01de1528285006616bc03b87b1058d054e4328211101901de152850509e601dc0a98337042600cc2d782e482a701dc00082b30afa054c166876704e50b360a98077090e00cc2d782cd01320132166c001056615f43b3827482a70a9403b800105661d9c3d880330b5e1ae452f8077090e11e42158093012a04fc166828909aa054c37742cd92c6103439542c78a0a13cc1078001056611e4460889f11f621e431d82c6846315f423c827105d6128404d85790a8a1d42094c42d08a20fac0a44077806615bc27d84f30ace01dc11885550b6629ac09482cd060e1b540ea412980ee15bc2b382310b6600cc000802f08f611f422483f7175a1b9c1318b4d128a21940038aa901fe2bb4415407789e600cc27d82cd060e08c42aa82fb02520bec019856f0ace08c42d9812309e60b34281850507ee117c0a5815100ee083c34c81dd017d0bee11880330ade159c2d982cd060e13cc27d85550a0a118c36a82fa89af07ec0ff87be88a311fc23e842d025a0522166c2310ade159c2d984f30a0a0b3417dc21305cb01340ea42cd806608c42b785670b660b3414287b0859b13cc282820f0ede0bf2118c68900650636000802f10f220240c688fa844b29ac0ea4211800200bc003810515510806082810b0ffd07f601c800110ca23ac43f880d108e22dc0e482cd020d075628284f30422000415984790d7d054e000864910fd04ee01983f708b20892019c033119900e601c81d51111012657081530942207c2288820806700cc08d86cd0091034e424889d15721c12024c033009215bc23c847b0ace16c438981e509ae0c8402180410f59023614282c2809300cc535811b0d860004159847908f611fc23e804901a62d0412c8acb03fa0d04493813b0d9e009c03788e510f21f44460888f065202320fec033027a01220e3c215000211e439f404980020acc28184f300920d140198a6b0d861fcc10a81c710ae21243de88510652080438c41c7809200cc53582150a0a15f414a87f305da1b0c000802f000e0a145a682c3110e1f9c437803d037e2aa2024c033028e23fa019c0490066219204dc00108f21f1c43781fd118900ce23c856f0ace16c423d80330e26135c2a0804f000e026c09f87df000200bc28284f308fe084c33988a505162d3444981c712fe00f449e82fb05ca08c204dc14b0066052404d804f0f91026e19b80c30a0a0a143d884f3041e1dbc04d801b08ee1eb207bc007109a02bc3de403380921b0c01980f712861db409f848681ef0a1400082b30a0611e4279813f068a1cdc54786cf0cda0b0a019c6c30a0a15f40198285052a1fcc39b8731046a0b0a031c3d701ed013600082b309e611fc0ee81a280671b6c52f82ed0ade159c2d887f303ca1a5c0318629169a16743d882630066013236dc00710ae02dc42646cd850a2d0215ac00108f21b3415a86da8d8715bc2b385b5100a15bc23c84f308f6159c2d88713009e1b0c26b42e585ca0002402c56f0ace16d43a28805027a11ca402c8050e8a11241428a6b05da11ec23f84a100161c74565803b06d220040ae8815037e205a1b4c001005e17445548a9f10ae20bc1b487bc900b1d140a38472900321240df884a8fef21fc0df88928fcf214408688be8e6f000445f83ab100101363ef8001005e2aa402640338002071c019471d97961c72177c73715ce216201cc03f00721f9a176c00105da0bbc47147df95ae2b423a2c0010566234a39fc84910a21ef434f88628e6f043c086884e8e3b21640818812807700f401d88168e23) (ReplayFast.packedGroup 6 0xf7444485d115da00ec0cc8a9f0be602241dd817f089a1f3a019c50509e6084c002847900e20bac0e2809b09ae1c1401983f0807b15f42b3857b001e15bc003813d0846002c243842c807700040178903116609fc478403380022b9422688768037051c003c033000e006c01e8299009100ce28284f30036084c01e805509f613cc2aa80cc80370514003c033001e006c01d8049007600040178865101a24243eb8007020a0bc407f885d157609640fb82bf172e2d3444940498aca03fa01dc00509f6140c0278bb715b500e64828865089a23d2019c57d0ace15ec007856f027e108c0058033066e10b2019c00b001e006c01c803309f613cc2a94039806611e423f8207019900ce0028b0b009e250c1f8401b801e002c27d84f3003600cc2aa80cd00aa1b8c0618337072e1d12019c00508f211ec03b84dc803713ec2798559000a1fbc48288eb089e2192007c04d0066003c0a181450532159410a804f0251003e0268033001e006c0a3813d009e03fc42e84a30115006e007804d0aca1ff4019804f0016024402785650ff21ff41a886e70072001427d813f066e03e41ab852b0b0a104c00d803b0859003e0268033009e04ec0268033010e002c0078149082e111c325893c801f13ec027847908fe081c09f8337019a16143b7800e8067013400284fb0afa13cc01981430532159413987f90092154c2958908809315943fc857d04e6001423c847b09ba08f438d4033809a002c00082b301a602740498147027a1d9c019885d157603b4251823f085a020c0028001056611141ae83e5061900ce00082b30016013433480d301261d9c09e8147013a0014019876107c900ce10a81c70afa09c402488c5039600ca024c0490585024e04e85650ffa024a07cc8c510c622d443e880b108a001c10081c90759034e026800b013a04ec47584fb09e6154c334847908fe03341038abb090e190c0f78734819b24240028001056615f423c847b162209d41638748813b001458587f307e1024e00284fb09e6047a048ca8f0251021e06483070ca101360268143010e0a92045c3570105021e0268147002a089203bcae3113101c628284f3041e0004159847901a501363a2800509f613cc02680710fd2085a038c50509e60514109800508f211ec26e81d500ab15f423c847f019a06a2026c2a5007a1d14005800500aa01343718091027e2ecc395405589e61414107812909e613ec2aa80550d720c1c3c74055800a1e2c2be827508f211ec3c382c70e96242201ec00b000a1d14185842509c500ee3d683c701f10056002847b08f2137437484fb09e622642ac400f8a32055c0b087dc8017002c007803b08ce051c14f804f002900ee0058467000a003c01d86e9054900ee233800508f211ec26e8147044a0a92007c00b08c61d12005c00f090e13ec0058005000211e4279847b00762c2c2a9890911d61f5c1f6832900a900ee00784fb00161194002850508f213cc23d85ef09ba084c17282a4801f051c00584f309f600142be847908fe003c1038b0b04ea154c225800b09f613cc007847908fe081c2be8275000a2c2c2a988c70182000415984e108ca11240f081230cb600e4215803b0c862d34115403b90fe13ec2798553000a22044068265042214ac431400f801613cc27d845908ca11240028001056611e423d847f0bde137446582a5085604fc007876f159602744a48152801f024439582e11505002e0c4842b05da1124002800108f211ec0498745027a003c00580150076215c3de81c7105e218c1948abb00e60b6c0fb808a8077002c003803a802b29ac07f400b800a2b6c17f803908f611e427d84dd083a2aec0db854105da112450d800b0e3a0da4400800700020acc1b4801502fe21c42f881bf153e1f0441982ad111500ee17782ed089211c45d38bb900e200ec1b44033838e0004159847911761f9c03b86d10065003e3a28669027a024c2158449000a11e4096818d001e1ef4428882f0c7a2134119884e801f0bbc28284f304261b6c176817f0be22a7c007816716ca1b141b4803d0f82220c043883282cf0bbc27984fb0aae141410986db05da0004159847908fe159c25081a904de059c1b482310d150636096847914d60bac5e884f309f6155c36d84490d72286c0b3c2ed000a11e438e875106d20fb4376412d800a13ec23c84f308f6156426e411f8aa6112a049c42b028e024a066c04d04e5024e22482a1019a0a7c224876f08f211fc10387df05da2d344a48001005e21943fb8092819b11e423f820701820bb400284fb08f6024420e82350b3e13744408a2f0fbe080c4a48865000200bc049c0071551015616d879e802b0054400817f0bea186c1bd8710802b00040178051155218241bd8856800b00540028055026a047c021804102cd015608f80010566024c279801500aa016c096800508d207f436c80470086063430684531182208c40485e9019a22c20fec005002a047c020804303f9024e0968093023d005609685050afa001409c8295002a047a0fec13702cf20fc41181670fd9078e1b382b4823f00140f1856f0ace07f409080ad023e0a720fec8cd023f00140f180c7023e0c1c1d2411f800a047c0f180c705ea1f220e2c1c51185078e47f8005025a15bc2b381fd03c616cc14c800483fb00140a281fd0ade159c2d9830b028a)) (q (ReplayFast.packedGroup 6 0x170a013c041004d01b6020806c80870e94020c041008614843f080a182721a32048c13b0cf901fe0a68b8102a101865b089ea805f166429d8a7b0d562d1c0ec830b005e0fe405086a300da1b1c1b080bd0fe100be0178b8b022e1aac597853b0d5629ec0ec802f1716045c2d48061017e1954048406186c2141c06a402f8d560c2c53d81d90b3214ec5a38061165e01b426283c5005e0e0c05f8b1f02c501861e283a30aee29ec2cc853b168e0184091812102020d841b184f70b4606cc03f4101851e1aac44c85770ad21aac53d853b09ce0fbc189852906d601dc1108100805f15a4017836281431aac1858a7b03b2166429d8b4707ee19141fc86790d4601b41b0836304fa13dc050848f03a615a424c419984f6194c038419581321d1a06ec21d0b7502ce08580b30d1d00b608781fb0059024604883d10819036e1298272819f06544ca80cf01b625b40b4898481b706540ce8994819f044c4bf80cf1392272c08988a701e6036c14881a301ee1f12067ca1b01ba274406783070602266a067c985019e179c30580dd13a2031c0898043033201b40d589cd036219341d983cf0966273a0d8c1ab1436266a0d5c11301ba27444ea8331142a0af20d4c5970b6a21cc24240cf9436255406789ca81bb0a744e581ad0226066445380f30e5a036c06e8291034601c407b83d10eb60f344eb41a3822603cc0108a1b12aa09ec0d189ad04ca1ce20d1c27b03ba1bc42c1828c833306240cc419d827227520ccc995032b1edc0ca817908ee0a920cac0d902ae26120b3c6a912b5049e4918913089a247a080c53b14f601dc485819481fb10d454840b988b2005a05bc3f70b2e02e42e98569177e16e405b855b07260e541d240e3824e038a05bc0fd07ee02e42dc81e10b2e174c2b48bbf0516005c32c80b681fb0fdc05c85b905322ed405cc44309b202e426d818307ee2ada05cc3f70886059a05bc5b9053211ca047cb75159616da017c3c507860e841d1839f078215dc1fd859707fa1e541fb83b306c2142c1898495085a27fc4ea89f913e625dc36f87e5016e12cc017860d0c2a2a7c04781bd00a203f4080895d13ba0a1c582408f87fa0fec05c85a5011e2482048c09112690646216849282ff005c23641778e860a5c387416780861b02073c2990a41032e0f681e880cf0fd41fc85c280af005c22c840d0072032c372806700ae172c3d540cb802e118c22c8039084e1ee403386e5081a05ac0b18057027a04fc00e801f00fa0a7c59f812315f60a3416b87bb0b8e13dc24f81a2812f156c57d82a480af025c0b5404982be12d201cc427007200f41fb845900ae10340b5812500922dec3378a13151a1da202bc0810073005c20083ff08c6170c344855c806f148c2688552806b0e24221868480670e8c0d98038802f005c019842b007a10842df803507361cbc39082a1053e07ac1888249085e0494238839302522de40a44035884e1c92019c03d002e109c3ac87630736059c0f54017807a109c2158017006612345b6821f006900ce01e8ab7007a00cc215845b046e08f42ad84d901ce0a8c3b780cb074900ce00b803d006e00cc238403788562db4246842f0e421be401b4017807a0a8414f82490516005c2ed84f9144e15ac2b985b0807b02040bb84270eb205dc213803d16f6144c02b847106da064201ecb7b0cde284c5468769007a1c920bbc42b02ee05fc3aa418d824a01220bbc42b02ee0e6c0cc818d08761c8453381250fc506660268b5b0f15064629886770c72152c11682a0831b16343c54177885605fc0bb872082ff10ec0058080807b165c53385bb0542049c2b5857f007a08e411d84770b620a2c266417794ce16ec1508127025615ac2b9857f007a095411c823b004e16c4145883d0b3a0c6c1584167885e2ada04bc09702c5058629f81aa8003000412f415380021ab203cc00100f104ee0008526825b0004162412980020cca08fc00106c90446000868281ff00041ad40f98002064207bc00107bd03b600083b681d700045af40d580022e72069c00116350336000819c813b0004507409b80020d3a049c00104cd0246000834a8117000453a407f800201fa041c00101a901ee0008a5a80ef000428640718002160202dc5130a8d016614082830cb1015e217808116f619bc5098b710ef1015627c85010aa5013e18e8b42809b10ec005404988761f8a023c58b0b410116022816f02ca05dc49740458aa226040b68936807b15ac20d403b869a0d8a01cc78d0fb500ce0c5826a80372df4088400580d2001200ac4630ea5003e29e81b0801729bc2af8a7e800f15cc03d400580d60eba000c8ff0002001c002805700b6102c0008bc1000a01640238045008611ec47a882b16920ee446f40078002011c02180050ade15ec215800712d211840f14007885600140008059008e010c02d847908b2116c3f58bc1000e0ad43a686eb07da1bca003cbc1000a0164023804308f211ec37086ef0dea12c43a64001801e001c0a180010016001400d8753009e0014019801503c20c82019c00500721fba00dc007028e00f200ac93b00721dfa000c0070286006c003800f00160014000802f056615bc2bd85050afa11e4279847f08fa159c07b813d0426108c01e8753002a00cc53581a30352238417781bd04b203ac216802701060c9403783530dce) (ReplayFast.packedGroup 6 0x1b2010c115004102ce0e781c1138902c633a8681144502ae0f981a6815306d42ea82268143119401c403b823a02fc18582470396092432d803a8127062c04483950726010a044c01708e50196189812c80c70d7c031400580ca0012014c0290539018e05e80fe80ab15fc2a440518052092402184d900a2015427f828b00c207cc51382930ad615cc2bf80df03c61a54095802680c308f438f405184920e1c021403d8f5e0522014c29f0047014401180c5005208d451085cd014100a6028803d00060a640148060807b0a6401e8119077d01860c4873d086e1c6c11e8a671512020409287e30e7500a614b86f714ce04d409c802880a30624062829902f208b4028827b0e3e08e411e80810eb614c421b82030c1e1d5c4128763095e07bc52b405180061c7c11a804a807b09ec14c81f30b96039447b824f03b609c425d81fd0d6d008e14c8023007a000c012804b8df60a5c39c403d804a08d438f402992ba09844ee4025835a0a4412b83bc8047286c06d83bc8013026410684cf0c3a0c0409d4003800625bc004815d133100264f4800312de04e40b48986800700240128999004627ac001844f089a27944f489e7022e084a001c003007a279a001c02500460fa40bf8025133204341f48009004627ac3b983f115da2d744f4802913c60ba41da841f0c5a18cc305861b059e0b2415389c300062792014c66110e6245c5648538801300944cc802313d62324014803d13ce113400489e307b60f54025877316ba12843bf80d104f6024c2da404b8012278c1ea83db004627ac0128999007a279c226802907662324025832500a2279419a8331029a054406c83f1012606a2028c10d016a1dcc1f9404b80122be44f14009804a266401e89e7021a008c4f5844d00520ecc17484a90c5a18bc3058a9f09660b244f082a70012012c4f28301057a266419283350f96246a025c3b3007a279c174802513320434014802313d61134254862d0c160b3c16482a709662784319861b000702d4001837906ea12dc1928b3713d900f60128999004627ac51d8159130d00a61d980251332008c224802913ca11c405a83cf13c600fc1738a1b12ae00ac082804b05f2014419286150079012e0128999004600a423883f5022e27ac0de8b6102b21a4c4c380cf0c9607344ec403d961a2bcc4f082a7167d00a60128023005211b41c4803c8053118c50d8a3b0296009601181ad13d605bc4c3402387c2009401180a912350096012891b0047008c0a289e8804b012c4f3802513c60f5c0858aed005227644f3810f16ba02c41ae806115f225042e8832516450096055898700e600a402589d913ce043c011803f05d2018c28e82770bae17742f5860315a602240fb83251436255c5ae8107168a27a44d9825908ba1ddc0128605076227b424089bd093a12f2031c04b143601845ae402181ee09ec2b5856315d2075c23b806301220084581404b80962504055816d130d02ae0d680228097008c39680230176044c1e583d713ce278c14c803f019e27a40a1814512ae197c084835713ca2d740e9804b13d9008e0118407133202ac1f0880f130e055410b40ab80462ac406489e306ba03244f180ed13ce042c4cc8023015609b457680b281db03244f18ac7130e26640aa835d128103261f0802315da279c1748999007e008c0558ab10167255c015899913ce04345ae8aa900c327640e480ec8047266405583cb07ae0f644f389e3007e0ba450d89570056008c4ec821d1236018405989cb13d203241028b5c81db03e44d940c991920c945ae833106760cb44f285e312820334076406193ce0ba401f8999021a112440789e900c203241988b5c80c3203c1ab8060819327644ab802b0a9a03244f68a3903a2175c3018b5d16a217642408541097d08760118a1b079626641ec821d101e0d5c4f48941027e05544c3421d93d22d7419e82058832110c1f840238046232407b820514360f2c4f383d713c60ba401f8999021a0ecc05589e916ba0cf4221827b09520fc431985ab0b0627b401282411365008e1028a1b0796203c23b8b5d004612b2102ca1b0c960522085c2f306a22792030c941133227640678155095601844c380d90bfa279c4a081cd1332042c36989e305d2027a0e1c03d08d9026e102820b013503e64ec88c9038607340e889bd139603e44f640b1807e09b41ae89e2815302c4054821c815702d4055821d93ca085e1ab8940842b15041f740f99432008c07c4213860e27ea108c67716f5000e05a8002841f0e442ad402f888600bc556420783ea04ac14940b988ba02e2101c51b16f507b650d814880ef07b418f8076813b2ce40a64083810602740a44201810603ba017c44305be00ba0ccc22d17250106020819881bb010406e40b9808202e20bfc04102fd032e02080ca806f010401b405980820162033c04100cd00f6020803c802f010400b40578082015a01cc0410071021e020808683fb010431340f5808203d20f7c04109a907ae0208b7883d3010419041e38082200a0cdc0410335077602087ba830701040c1418b8082062a0eac0410739074e020883c8397010429a40ad808202b20e3c041057107160208658837f010432841b7808209320d8c04109bd06ae020877c8347010431a419d808218c209dc041047d0406020861881ab010430b40bf8082))) (q (q (ReplayFast.packedGroup 6 0x4f40f580330d91001e04782390046172c01485bb14ce15cc2bf812f0256013403a828b010e001a03ac74f00ea0412003c5bb14ce04ac026812f004600a411d82350086064415b82d1000d023e08382a10b7606140c08161011e01b416a88b8811f05840f985bb0ae615ac0078013011d041e1508161020e075c01441078302172c1468028820b111c06241018a8a033a07fc79b011503e64868171122102b60c4831d0732109c0568441041200a2075cb2702c502b60c4844101f2025c075840101f20e2c52585690ae202b40c4838500860a8a07cc18908dd03d6013808a81df2e1c014802301ca148206cc9a302ba25da049c0d9005d02060498080804f009c04040ed8a821a42075c541038501860308080806f00dc040403d807a020202cc0590101038e3f8808081c3150458f40db8a820e5a06ac5410bb1034e2a082a8818f150435d40c18a8213b205fc5ed010101a603480808177107404040b98a821e4202fc05f010102de29b80808167149404040a987220202053c38d010102961c38080812f0e24040408b8ab60202043cb4116e603ba03ac2d907c5013612a804c808b046c0224071818201d2034c0270935019e05b807080c3009c107405183ca022a01ec027012d00ee0768192806b03741c58385008600a2019c28b03c2008c11d85bb033a040406a856b0ae60c242d8402780760144011803507e200f401383810575009e01a8033007608f41238249070200a429287890bfe018408a811b0e3e16fc0f980d3023e07d416c80e3004d01862ce81d3172a2b545a9403d8076029c2ff4035806a00ce01d8249004600a40198391085611cc27281be806700ec028802307e20f9407a8429088e134c1c78032807700f4028803b07e202cc0308067007610b422281d480cf0184028803b047a092401180bb025e04c40528491030d00f601e8387017d00f6011829f007608f4124806901b610b42de803c8077091c01d808700cd00ee01482470492037405381230cb613fc01d80b90b0d00ee1218023092602a401d40bb885a03d2033c067038900f609480bb007a075438f40bb848e07a2054c243004602a2059c0230486124c15d803b01531dbc05440678052090c011811b020d00d603380348153153c0a640878046021c14f40a7848e09240458028806708f40118033048e092401480a701cd01ee082871680e30fdc22181c2806700cc037cb270541015621b82c280270004014400784aa03e2000c18902420004063830700da010c2124005888e10f425a4001800a008c000810b0ab6020439383e70e45001600083e5050a000c090802302160014111819701760a2403681610606044c5c6804a800b000439685a70b5a0484011810b0ab6075c003818500da00140dc80130101001e0eb81f314ce16ec12b8acb0baa02a403e800680271e8c0ba80ff096a0384365807080030154009800080d704dc56a87e0800309ec38f85bf0c3e23dc127807b00022b045924055830a0154144842480270614009812100aa01ac144840a80ab07bc3a7401382160484011855b0502172c06780eb017601b432d8303154204340598197021e044c5c68275043615fc12884eb06320154009806f0e2a18043ce411383ce0ea2087c3030286050413487c30bf219ac009870c821b0c0c0dc869d148612240a1820d002617e43e1870c81d70a0413d81210046042c11180bd030a196c55081b90d3a01ec075410b83ca061404540938b5e024a083c5ed002e124a018c437006103c60788a78820b0a5c3a040ff8d3605a43d140fb8046033a072c64b150211da055c0e5045202aa07cc57f04ae0c5401340ed80e2122c12e849681d7050c09a87cc81bf030c183804281bb062404440db83d6090c311408b8616048c036404d84ae009a022c5bd040100ce0b9804502d6286c0a4814b15aa178432182a10ede0864045402f805e037c019402f81b61c0c017837f0dfa03743848b7f009a1c02019c0330dfd037e33f85c901d500be37b80dd0e12036c38180df0dfe2dfc380802f0e0e163c075866f142610ec53f40eb81ba2dec38440df81ba1c24327803381ba2a34384402f805e29ec16f84430065037606d870301ba0e24299870709d21bdc11e855b095e131426384c90e16060c2c5808907d22ad206ec6f701b61c0c06e8b850df9037606e86ff0b2219ec53c40dd81b61c0c5bf80b70e021c2c2c580dd0f521bf206ec0db0e062e1437b40db8df6036c3808a890ded036e21886fb01b619bc07d870516b20b4c5bd85c10b12162c2c786fd0e12143c38587070b06037415540db8df610c431b8a73024a299c37b40d98c4202c2068cb89154206cc16e4007800e129a066c52d013205340a78181004606140048641081e0d24180806d033e068457540c9804e068c36e40c58b2605d40b2896a813725644f883ab13f901d603a81e1018a032404d841281930ce41958099019a092a062c3810251003600685ce817b13f428440b1818a1e0c05e80b10ef502f605e878500a2062c15040bd817a162c22a40c581621dec05e87750876002c3b2837f087206ec3b5858f088619943c040bd8eba02c4532877a81631d7405e8775025e28ac3b584330b221304058862b080502f63ae8431017a1d942af87290596189205ec3130eba1ca40758a67031a020205ac2830502) (ReplayFast.packedGroup 6 0x2600380090eb100160008b6900d614c41088b6b0c7206641504001800200940c480670002001401a40098876002c03585130a6200045ac84390b8212e42c4858f0cee19bc00380190cae15d431b875f1696158450b800f173e0c3c25784c300b606941b6875701261a9439c80a3050a035c0e380c901a202c415984af08e9000600380010012193c5b8843b015a1d62004c0070ec50006003800300120054012800d0046051409c8143019e005c1ab8019014600041b7854500d610a42b084470046033c0c28181004a004c014801d1326074c019401d84f205a400e81ff00a5007649289110fb2074c0f283d307b2063c020828c8033001c38f4017800e1c7c004800d02721f840068023002a00a411180bd0041003600b83a7002a00240128029002e0d5c1ae800d06de1ccc035835707c2286c32e8149067a055c4a9400d91da26744fb86d702f605f401f83d307c22ac407b8a1b022a00844fe8167076615ac13d8091051a26fc174802b140606f400640178012005420b8019002e00742164017964e005a00ec009005204fc00a864b082e111c00c835706ba001c00e807d034600b400f813d00061584150806303c214a40d281dd009500b62b684f507c6048c5ab40198052192c2904009800e005400c8031088a0024001802d005200ec1e580d88077009415d8a0507620df41c180b500f500b600c80250302061401180cf007627fc07f837106e62cbc502802d03560d0c0a08b62805b077c0ec81e5136a270401689dc807706140c08019002a0df41a883570f4e01b44fc894b140a06f4174803b02da263a01dc137026a24844ae8109013d002618980990a5a04cc066819506fa0d54480801f00ca01dc16080cb013a00ec55281a1001100c600a8005088e06dc0d78a04803300c4012806b06de00544ff80c3017208541ab80db13e62814021801912fe1e82021c14107562572018c02500d60dbc28a8015085e00c40bc81850046033c02183b313fe23f4490845706a2030406a80af0c7e27e450589f3039e150c19384b309de184c0fc822e808700c401180cf030a0094035836f002a0014223831d0d6227fc4908a0512ee0d5c07080c10206252c1718a0b039e027a018c02500d60dbc00a89ff00620d5c3d04031802a0d5c0268018802b010c504803100860054012842d009201140278331154e050c50d816a809f134c0c081850046050c25a85f703a62a9a024c043002a015c02786b30091015e1bb87890052048c3d987a70b8d013e0f6816a809306040118b2f0969011609c80290c960312018c043004a10a4035836f140208540188a2b027a1e9c5538af908d500c60128005006203f43b84043886e009200ac025086e010c012804500d60dbc50080c301b6281c05c89f5010a26943fd80150d5d011601280430052011426983370ff5011604c8095120e00940288045079212d419f811101a50116091837d0815010e0a28a08800306040c28023028a04e40a180cf123a262c4ac800300e6177c5c889db037a073c000806d14060c1404d403b830203a40a8401582f2051c4918127089e005448e4025800e1d6a00dcbab14f1005e56082a08023029405380b4800b00a40028afb01ea00440918001060e084c202845f0f490046091800100220c1c109840508be0d643ea4011800a2bec07a4005802200141f2800100ad0016003801101420a1414485ad0b4e048c008821300022bec3da8303000a005c21480990a5a017427a8083068a2b14157803a802f00142d685a70022000421685bd02a6005c11a801b082e03aa00dc285008a16f40a4816b0416105403c835f030d005e2d385ad002210b42de81530246084c0008afb002e006c25a40178002048c00882130b4e16b421685bd02a62bec3d1815f0f2500162d685a702460044109800115f6001421685bd02a6005c3c987a30092006e3b686a0802f0044002842d0a2601ac09182890c22196c1098afb045a03b42658003011a0dbc28b842f009d00163da83030246184414285ad0b4e0044109800115f610a412d8511000a13d41008149024a000c252841102ed0016214832f000a048c144865b0d6a03b2008c53100220a2400b812300022bec00d86110f6a01c432d8303060e2ccc1e48595085e193c18b401b850a0004021809500fd004600b812304f20fa459682d708120c0c00d80110cc6284c5b8842f09e1006e00d83e50ee210e4056879880372e6c00b8123165a1024181843f11ed005e091801708120c0c596806b00022bec2fc8025003601d43b78ad5046a1e6a03ac2f702b6039c08040258246297400bc001050a005c06f807e802f01d414280870246000400b8025046a1c9a043c06b08920dbc30880db13fd01d657d879a80870ffc021407187ca1ed43e18099004b001c012406f812e022a035c0070ea900e60598346806726344a883ab131100960468002800f0094003802f804e0a82003c0250072288430f829104ae001c017871b052e1a1c0798477006500e6012800700de00e4026c64b005100e629080258052008c003802500d603ec001820701562ec401781ff01f100ce063829a802f0ffc2d685a7033601fa003c1f1000e03940144007811e001c0118029002e00e40194017804600a402682390b9607c42df874f002e11cc077807102a10136533823b0b96)) (q (ReplayFast.packedGroup 3 0x24005800300022e0c02c808900d200f2005c189000500260008026800b00040018005004e01ba003c001012a00e2002c0030002025c12c80dd15ba00a2001c001004e009405b805f00d6147c0028179030206140018437000e006c1b6808b006e12bc2e28704800f00040bc80bb06da115c33885c08007000400281f7016e0024001800106da00140038179004e017c03580250016015400d400b8002004401440098002009c06781850302022c01b84af000607ec19180b0800b00bc000c009000a000400581b107ce1d5a005c06b000214c428985c107ce19bc50980f1095e000421b8007150e2e7c3af4005800a) (ReplayFast.packedGroup 1 0x290002000c004806f000a00340008003000e01ac13c84af01021d043338046800f002c00180090002018421580a9017e038c0038050801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17413 : (runProg 6 (evenMask 217) (s17413,get4 s17413 0) p17413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h42 h46 h62 h63 h64 h78 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s17413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6130 u94 94),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1093,(R (R Z7841 u64 64) u128 128),Z1093,Z1093⟩,Z2287,Z3546⟩,⟨⟨(R u65 Z214 65),(R (R Z6400 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u96 Z1431 96),Z2560,Z3883⟩,⟨⟨(R u4 Z554 4),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1857 68),(R u117 Z2745 117),(R (R Z5094 u27 27) u91 91)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z7304,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,(R u103 Z2059 103),(R u121 Z2945 121),(R (R Z5494 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6214,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,Z2346,Z3708⟩,⟨⟨(R u103 Z317 103),Z6482,(R u103 Z317 103),(R u103 Z317 103)⟩,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2646,(R (R Z4338 u27 27) u91 91)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u117 Z1914 117),(R u62 (R u53 Z2762 53) 62),(R (R (R Z5210 u23 23) u27 27) u91 91)⟩,⟨⟨Z903,(R Z7483 u46 46),Z903,Z903⟩,(R u121 Z2123 121),(R (R Z3074 u58 58) u64 64),Z5695⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6282,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u96 Z1222 96),(R u103 Z2429 103),Z3762⟩,⟨⟨(R u68 Z372 68),(R (R Z6554 u46 46) u94 94),(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1762 u106 106),Z2693,(R Z4398 u29 29)⟩,⟨⟨(R u78 Z689 78),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u78 Z689 78),(R u78 Z689 78)⟩,Z1971,Z2859,(R (R Z5324 u27 27) u91 91)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2216,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z5978⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6340,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1300,Z2487,Z3854⟩,⟨⟨(R u65 Z431 65),(R (R Z6652 u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1815,Z2715,Z4608⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R Z7178 u94 94),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,(R u103 Z2024 103),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R Z5427 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2238,Z3378,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6154 u46 46),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1115,(R (R (R Z7850 u46 46) u64 64) u128 128),Z1115,Z1115⟩,(R Z2292 u106 106),Z3613⟩,⟨⟨(R Z250 u14 14),Z6422,(R Z250 u14 14),(R Z250 u14 14)⟩,(R u96 Z1438 96),(R Z2585 u58 58),(R Z4134 u29 29)⟩,⟨⟨(R u4 Z561 4),(R (R Z6710 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1863 68),(R u117 Z2750 117),(R (R Z5098 u27 27) u91 91)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z7376 u64 64) u128 128),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,(R u103 Z2064 103),Z2999,(R (R Z5500 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6226,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1180 u95 95),(R u78 Z2383 78),Z3718⟩,⟨⟨(R u4 Z335 4),(R Z6494 u94 94),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u1 Z1663 1),Z2661,(R (R Z4352 u27 27) u91 91)⟩,⟨⟨(R u78 Z632 78),Z6901,(R u78 Z632 78),(R u78 Z632 78)⟩,Z1937,(R u117 Z2785 117),(R (R (R Z5216 u23 23) u27 27) u91 91)⟩,⟨⟨Z915,Z7501,Z915,Z915⟩,(R Z2131 u106 106),Z3092,Z5789⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6294,(R u4 Z152 4),(R u4 Z152 4)⟩,(R u96 Z1228 96),Z2454,Z3780⟩,⟨⟨(R u68 Z379 68),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R Z1787 u39 39),Z2699,(R Z4408 u29 29)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z7030 u64 64) u128 128),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,Z1975,(R Z2881 u64 64),Z5403⟩,⟨⟨(R u4 Z984 4),(R (R Z7642 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2221,Z3331,Z6000⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6350,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1328,Z2498,Z3861⟩,⟨⟨(R u78 Z467 78),Z6666,(R u78 Z467 78),(R u78 Z467 78)⟩,(R u4 Z1827 4),(R u53 Z2721 53),Z4674⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z7198 u46 46),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,(R u103 Z2028 103),(R u121 Z2933 121),(R (R Z5473 u27 27) u91 91)⟩,⟨⟨(R u117 Z1056 117),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2242,Z3413,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6170,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1125,(R (R Z2319 u46 46) u61 61),Z3647⟩,⟨⟨(R u78 Z262 78),Z6442,(R u78 Z262 78),(R u78 Z262 78)⟩,(R (R Z1496 u94 94) u95 95),Z2607,(R Z4223 u23 23)⟩,⟨⟨(R u68 Z574 68),(R (R Z6763 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u53 Z1879 53),(R u53 Z2754 53),(R Z5108 u29 29)⟩,⟨⟨(R u65 Z840 65),(R (R Z7396 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2070,(R u63 (R u57 Z3011 57) 63),(R Z5552 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6236,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R Z1207 u23 23) u32 32),(R u63 Z2404 63),Z3727⟩,⟨⟨(R u4 Z347 4),(R Z6518 u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1706,Z2667,(R (R Z4356 u27 27) u91 91)⟩,⟨⟨Z645,Z6929,Z645,Z645⟩,Z1961,(R u63 (R u53 Z2808 53) 63),(R (R Z5228 u23 23) u29 29)⟩,⟨⟨Z950,Z7520,Z950,Z950⟩,(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z3099 u128 128),Z5839⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6310 u94 94),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u121 Z1270 121),Z2472,Z3806⟩,⟨⟨(R u65 Z415 65),(R (R Z6626 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u103 Z1792 103),Z2704,Z4491⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z7067 u64 64) u128 128),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R u103 Z2008 103),Z2904,Z5409⟩,⟨⟨(R u4 Z990 4),(R (R Z7677 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2225,Z3352,(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6370,(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1336 u94 94),(R Z2505 u128 128),Z3874⟩,⟨⟨(R Z517 u27 27),Z6678,(R Z517 u27 27),(R Z517 u27 27)⟩,(R u4 Z1834 4),(R u117 Z2737 117),Z4683⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R Z7274 u46 46),(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,Z2047,(R u121 Z2937 121),(R (R Z5478 u27 27) u91 91)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7807 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u42 Z2254 42),Z3470,(R (R Z6098 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6186,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,Z2334,Z3691⟩,⟨⟨(R u78 Z274 78),Z6462,(R u78 Z274 78),(R u78 Z274 78)⟩,(R u96 Z1649 96),Z2611,Z4303⟩,⟨⟨(R u68 Z583 68),(R (R Z6828 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u117 Z1907 117),(R u62 (R u53 Z2758 53) 62),Z5131⟩,⟨⟨Z859,(R (R (R Z7452 u64 64) u94 94) u128 128),Z859,Z859⟩,(R u57 (R u42 Z2086 42) 57),(R u121 Z3039 121),(R Z5563 u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6266,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u96 Z1213 96),(R u63 Z2413 63),Z3756⟩,⟨⟨(R u68 Z361 68),(R (R Z6532 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1744,Z2674,(R Z4388 u29 29)⟩,⟨⟨(R u78 Z682 78),(R (R Z6945 u64 64) u128 128),(R u78 Z682 78),(R u78 Z682 78)⟩,Z1966,(R u117 Z2836 117),(R (R (R Z5313 u27 27) u29 29) u91 91)⟩,⟨⟨(R Z967 u91 91),Z7576,(R Z967 u91 91),(R Z967 u91 91)⟩,Z2198,(R Z3103 u128 128),Z5962⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6330,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1288,Z2481,Z3829⟩,⟨⟨(R u65 Z424 65),(R Z6638 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u103 Z1802 103),Z2709,Z4599⟩,⟨⟨(R u15 Z709 15),(R (R Z7162 u64 64) u128 128),(R u15 Z709 15),(R u15 Z709 15)⟩,(R u103 Z2013 103),(R Z2909 u128 128),(R (R (R Z5423 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2234,Z3359,(R (R Z6028 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6386 u46 46),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1394,(R u121 (R u117 Z2538 117) 121),Z3878⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z6690 u46 46),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u68 Z1848 68),(R u117 Z2741 117),(R (R Z5059 u23 23) u29 29)⟩,⟨⟨Z758,(R (R Z7291 u64 64) u128 128),Z758,Z758⟩,(R Z2055 u39 39),(R u121 Z2941 121),(R (R Z5485 u27 27) u91 91)⟩,⟨⟨Z1079,(R (R (R Z7829 u46 46) u64 64) u128 128),Z1079,Z1079⟩,Z2275,Z3489,Z6114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6140,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R (R Z7842 u64 64) u128 128),Z1103,Z1103⟩,(R Z2289 u106 106),Z3550⟩,⟨⟨Z225,Z6402,Z225,Z225⟩,(R u96 Z1432 96),Z2576,Z3884⟩,⟨⟨(R u4 Z555 4),Z6702,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1859 68),(R u117 Z2747 117),(R (R Z5095 u27 27) u91 91)⟩,⟨⟨(R u78 Z797 78),(R (R Z7306 u64 64) u128 128),(R u78 Z797 78),(R u78 Z797 78)⟩,(R u103 Z2060 103),(R u121 Z2974 121),(R (R Z5495 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6218 u46 46),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1176 u95 95),Z2347,Z3710⟩,⟨⟨(R u103 Z323 103),Z6486,(R u103 Z323 103),(R u103 Z323 103)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2649,(R (R Z4342 u27 27) u91 91)⟩,⟨⟨(R u68 Z592 68),(R (R Z6882 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u117 Z1917 117),(R u117 Z2780 117),(R (R (R Z5213 u23 23) u27 27) u91 91)⟩,⟨⟨Z911,(R (R (R Z7485 u46 46) u64 64) u128 128),Z911,Z911⟩,(R u121 Z2125 121),(R (R Z3075 u58 58) u64 64),Z5698⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6284,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u96 Z1223 96),(R u103 Z2432 103),Z3775⟩,⟨⟨(R u68 Z373 68),(R Z6558 u94 94),(R u68 Z373 68),(R u68 Z373 68)⟩,(R Z1763 u106 106),Z2694,(R Z4400 u29 29)⟩,⟨⟨(R u78 Z691 78),(R (R Z7015 u64 64) u128 128),(R u78 Z691 78),(R u78 Z691 78)⟩,Z1972,Z2866,(R Z5332 u29 29)⟩,⟨⟨(R u4 Z978 4),(R (R Z7631 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2217,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z5982⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6342,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1302,Z2491,Z3858⟩,⟨⟨Z436,Z6654,Z436,Z436⟩,Z1818,Z2716,Z4634⟩,⟨⟨(R u15 Z714 15),(R Z7184 u46 46),(R u15 Z714 15),(R u15 Z714 15)⟩,(R u103 Z2025 103),(R u121 Z2930 121),(R (R (R Z5428 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2239,Z3380,Z6050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6162,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R (R (R Z7851 u46 46) u64 64) u128 128),Z1118,Z1118⟩,(R Z2294 u106 106),Z3642⟩,⟨⟨Z251,Z6426,Z251,Z251⟩,(R u96 Z1439 96),Z2600,(R Z4135 u29 29)⟩,⟨⟨(R u4 Z563 4),(R (R Z6712 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1864 68),(R u117 Z2751 117),(R (R Z5099 u27 27) u91 91)⟩,⟨⟨(R u96 Z803 96),(R (R Z7387 u64 64) u128 128),(R u96 Z803 96),(R u96 Z803 96)⟩,(R u103 Z2065 103),(R u63 (R u57 Z3000 57) 63),(R (R Z5503 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z6230 u64 64) u128 128),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R Z1181 u95 95),(R u78 Z2389 78),Z3719⟩,⟨⟨(R u4 Z339 4),Z6506,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u65 Z1689 65),Z2663,(R (R Z4353 u27 27) u91 91)⟩,⟨⟨(R u78 Z633 78),Z6902,(R u78 Z633 78),(R u78 Z633 78)⟩,Z1954,(R u117 Z2786 117),(R (R (R Z5217 u23 23) u27 27) u91 91)⟩,⟨⟨Z916,Z7510,Z916,Z916⟩,(R u42 Z2151 42),Z3093,Z5802⟩⟩,⟨⟨⟨(R u4 Z153 4),Z6298,(R u4 Z153 4),(R u4 Z153 4)⟩,Z1231,Z2459,Z3786⟩,⟨⟨Z384,Z6606,Z384,Z384⟩,(R Z1788 u39 39),Z2700,Z4478⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,Z1976,(R Z2883 u64 64),Z5404⟩,⟨⟨(R u4 Z986 4),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2222,Z3337,Z6002⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6354,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1330,(R Z2501 u128 128),Z3866⟩,⟨⟨(R u78 Z472 78),(R (R Z6670 u64 64) u128 128),(R u78 Z472 78),(R u78 Z472 78)⟩,(R u4 Z1828 4),(R u53 Z2724 53),Z4676⟩,⟨⟨(R u15 Z718 15),(R (R Z7201 u64 64) u128 128),(R u15 Z718 15),(R u15 Z718 15)⟩,(R u103 Z2029 103),(R u121 Z2934 121),(R (R Z5475 u27 27) u91 91)⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u42 Z2243 42),Z3417,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6174,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1126 u94 94),(R (R Z2320 u46 46) u61 61),Z3649⟩,⟨⟨(R u78 Z263 78),(R (R Z6446 u64 64) u128 128),(R u78 Z263 78),(R u78 Z263 78)⟩,(R (R Z1497 u94 94) u95 95),Z2608,(R (R Z4254 u27 27) u91 91)⟩,⟨⟨(R u68 Z577 68),(R (R Z6792 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u117 (R u103 Z1900 103) 117),(R u62 (R u53 Z2755 53) 62),(R Z5109 u29 29)⟩,⟨⟨(R u65 Z845 65),(R (R Z7397 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2073,(R u57 Z3013 57),(R Z5556 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6242,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1208 u32 32),(R u63 Z2407 63),Z3729⟩,⟨⟨(R u4 Z351 4),Z6522,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1712,Z2668,(R (R Z4358 u27 27) u91 91)⟩,⟨⟨(R Z651 u79 79),(R (R Z6931 u64 64) u128 128),(R Z651 u79 79),(R Z651 u79 79)⟩,Z1962,(R u63 (R u53 Z2817 53) 63),(R (R Z5229 u23 23) u29 29)⟩,⟨⟨Z956,(R (R (R Z7530 u64 64) u94 94) u128 128),Z956,Z956⟩,Z2189,(R Z3100 u128 128),Z5843⟩⟩,⟨⟨⟨(R u68 Z159 68),Z6318,(R u68 Z159 68),(R u68 Z159 68)⟩,(R u121 Z1271 121),(R (R Z2475 u46 46) u64 64),Z3823⟩,⟨⟨(R u65 Z418 65),(R (R Z6628 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u103 Z1796 103),Z2705,Z4494⟩,⟨⟨(R u15 Z706 15),(R (R Z7081 u64 64) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,(R u103 Z2010 103),(R Z2906 u128 128),Z5412⟩,⟨⟨(R u68 Z999 68),(R (R Z7681 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2228,Z3353,Z6018⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6372,(R u1 Z180 1),(R u1 Z180 1)⟩,(R Z1337 u94 94),(R Z2506 u128 128),Z3875⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6682,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u4 Z1836 4),(R u117 Z2738 117),Z4684⟩,⟨⟨(R u15 Z723 15),(R (R Z7282 u64 64) u128 128),(R u15 Z723 15),(R u15 Z723 15)⟩,Z2050,(R u121 Z2938 121),(R (R Z5481 u27 27) u91 91)⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2267,Z3471,(R (R Z6100 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6190,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1161,Z2342,Z3692⟩,⟨⟨Z277,Z6470,Z277,Z277⟩,(R u96 (R (R Z1653 u94 94) u95 95) 96),Z2613,(R (R (R Z4314 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u117 (R u103 Z1909 103) 117),(R u53 Z2759 53),(R (R (R Z5193 u23 23) u27 27) u91 91)⟩,⟨⟨Z882,(R (R Z7467 u64 64) u128 128),Z882,Z882⟩,(R u57 (R u42 Z2089 42) 57),Z3052,Z5675⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6270,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u96 Z1216 96),(R u63 (R u15 Z2417 15) 63),Z3758⟩,⟨⟨(R u68 Z365 68),(R Z6538 u94 94),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1750,Z2677,(R Z4392 u29 29)⟩,⟨⟨(R u78 Z683 78),(R (R Z6958 u64 64) u128 128),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1967,(R u117 (R u103 Z2844 103) 117),(R (R Z5319 u27 27) u91 91)⟩,⟨⟨(R Z968 u91 91),Z7586,(R Z968 u91 91),(R Z968 u91 91)⟩,Z2207,(R Z3104 u128 128),Z5966⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z6334 u46 46),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1293,Z2482,Z3830⟩,⟨⟨(R u65 Z427 65),Z6642,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u103 Z1803 103),Z2710,Z4600⟩,⟨⟨(R u15 Z710 15),(R (R Z7166 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,(R u103 Z2018 103),(R Z2910 u128 128),(R (R (R Z5424 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7722 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2235,Z3373,Z6034⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6390,(R u65 Z208 65),(R u65 Z208 65)⟩,(R (R Z1415 u27 27) u32 32),(R u121 (R u117 Z2544 117) 121),Z3880⟩,⟨⟨Z546,(R Z6694 u46 46),Z546,Z546⟩,(R u68 Z1851 68),(R u117 Z2742 117),(R (R (R Z5088 u27 27) u29 29) u91 91)⟩,⟨⟨(R u15 Z765 15),(R (R Z7292 u64 64) u128 128),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2056,(R u121 Z2942 121),(R (R Z5488 u27 27) u91 91)⟩,⟨⟨Z1087,(R (R Z7831 u64 64) u128 128),Z1087,Z1087⟩,Z2276,Z3495,Z6118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6146,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1105,Z1105⟩,(R Z2290 u106 106),Z3585⟩,⟨⟨Z228,Z6406,Z228,Z228⟩,(R u96 Z1433 96),(R Z2581 u58 58),Z3885⟩,⟨⟨(R u4 Z557 4),(R (R Z6706 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1860 68),(R u117 Z2748 117),(R (R Z5096 u27 27) u91 91)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z7342 u64 64) u128 128),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,(R u103 Z2061 103),(R u121 Z2976 121),(R (R Z5496 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6221,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1177 u95 95),Z2376,Z3712⟩,⟨⟨(R Z328 u79 79),(R (R Z6490 u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2659,(R (R Z4346 u27 27) u91 91)⟩,⟨⟨Z599,(R (R Z6883 u64 64) u128 128),Z599,Z599⟩,Z1924,(R u117 Z2782 117),(R (R (R Z5214 u23 23) u27 27) u91 91)⟩,⟨⟨Z913,(R (R Z7487 u64 64) u128 128),Z913,Z913⟩,(R u121 Z2126 121),Z3087,Z5699⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6286,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1224,(R u103 Z2438 103),Z3776⟩,⟨⟨(R u68 Z377 68),(R Z6562 u94 94),(R u68 Z377 68),(R u68 Z377 68)⟩,(R Z1764 u106 106),Z2697,(R Z4402 u29 29)⟩,⟨⟨(R u78 Z693 78),(R (R Z7021 u64 64) u128 128),(R u78 Z693 78),(R u78 Z693 78)⟩,Z1973,Z2878,(R Z5333 u29 29)⟩,⟨⟨(R u4 Z980 4),(R (R Z7632 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2219,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z5986⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z6346 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1305,Z2493,Z3859⟩,⟨⟨Z440,(R Z6658 u46 46),Z440,Z440⟩,(R u4 Z1822 4),Z2717,Z4651⟩,⟨⟨(R u31 (R u15 Z715 15) 31),(R (R Z7187 u64 64) u128 128),(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,(R u103 Z2026 103),(R u121 Z2931 121),(R (R Z5448 u27 27) u91 91)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2240,Z3382,Z6054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6166 u64 64) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1123 u94 94),(R (R Z7852 u64 64) u128 128),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2316 u46 46) u61 61),Z3644⟩,⟨⟨(R Z253 u14 14),Z6430,(R Z253 u14 14),(R Z253 u14 14)⟩,(R Z1444 u91 91),Z2602,Z4158⟩,⟨⟨(R u4 Z564 4),(R (R Z6730 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1865,(R u117 Z2752 117),(R Z5103 u29 29)⟩,⟨⟨(R u96 Z804 96),(R (R Z7391 u64 64) u128 128),(R u96 Z804 96),(R u96 Z804 96)⟩,(R u103 Z2066 103),(R u57 Z3002 57),(R Z5524 u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z6232 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1182,(R (R Z2395 u106 106) u126 126),Z3725⟩,⟨⟨(R u4 Z345 4),Z6510,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u65 Z1692 65),Z2665,(R (R Z4354 u27 27) u91 91)⟩,⟨⟨(R u78 Z634 78),(R (R Z6916 u64 64) u128 128),(R u78 Z634 78),(R u78 Z634 78)⟩,Z1955,(R u117 Z2789 117),(R (R (R Z5218 u23 23) u27 27) u91 91)⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R (R Z7511 u64 64) u128 128),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),Z3094,Z5808⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6302,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1235,Z2461,Z3789⟩,⟨⟨(R u1 Z389 1),(R Z6614 u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1789,Z2701,Z4480⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z7035 u64 64) u128 128),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R u103 Z2005 103),Z2895,Z5405⟩,⟨⟨(R u4 Z987 4),(R (R Z7666 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2223,Z3341,Z6006⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6358,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1334,(R Z2503 u128 128),Z3868⟩,⟨⟨(R u78 Z478 78),(R (R Z6672 u64 64) u128 128),(R u78 Z478 78),(R u78 Z478 78)⟩,(R u4 Z1831 4),(R u53 Z2728 53),Z4679⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R (R Z7237 u64 64) u128 128),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,Z2030,(R u121 Z2935 121),(R (R Z5476 u27 27) u91 91)⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u42 Z2245 42),Z3422,(R Z6086 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6178,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1127 u94 94),Z2323,Z3651⟩,⟨⟨(R u78 Z269 78),(R (R Z6448 u64 64) u128 128),(R u78 Z269 78),(R u78 Z269 78)⟩,(R Z1498 u94 94),Z2609,(R Z4258 u29 29)⟩,⟨⟨(R u68 Z580 68),Z6800,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u117 Z1903 117),(R u53 Z2756 53),(R Z5111 u29 29)⟩,⟨⟨(R u65 Z849 65),(R (R Z7433 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2076,(R u121 Z3027 121),(R Z5559 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6246,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u96 Z1210 96),(R u15 Z2408 15),Z3733⟩,⟨⟨(R u4 Z352 4),Z6526,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u42 Z1729 42),Z2671,(R Z4374 u29 29)⟩,⟨⟨(R u78 Z679 78),(R Z6942 u46 46),(R u78 Z679 78),(R u78 Z679 78)⟩,Z1963,(R u117 Z2833 117),(R (R Z5231 u23 23) u29 29)⟩,⟨⟨(R Z964 u91 91),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2194,(R Z3101 u128 128),Z5954⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6322,(R u68 Z160 68),(R u68 Z160 68)⟩,(R u121 Z1279 121),(R (R Z2477 u46 46) u64 64),Z3826⟩,⟨⟨(R u65 Z421 65),Z6630,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u103 Z1797 103),Z2706,Z4498⟩,⟨⟨(R u15 Z707 15),(R (R Z7117 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,(R u103 Z2011 103),(R Z2907 u128 128),(R (R (R Z5419 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2230,Z3355,Z6022⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6378,(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1339 u94 94),(R u57 (R u53 Z2512 53) 57),Z3876⟩,⟨⟨(R Z543 u91 91),(R (R Z6686 u64 64) u128 128),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u4 Z1837 4),(R u117 Z2739 117),Z4696⟩,⟨⟨(R u31 (R u15 Z724 15) 31),(R Z7287 u46 46),(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,(R Z2052 u39 39),(R u121 Z2939 121),(R (R Z5482 u27 27) u91 91)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7816 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2273,Z3472,Z6102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6206,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1162,Z2344,Z3696⟩,⟨⟨Z281,Z6474,Z281,Z281⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2623,(R (R Z4322 u27 27) u91 91)⟩,⟨⟨(R u68 Z587 68),(R (R Z6873 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u117 (R u103 Z1911 103) 117),(R u53 Z2760 53),(R (R Z5194 u23 23) u29 29)⟩,⟨⟨Z885,(R (R Z7478 u64 64) u128 128),Z885,Z885⟩,(R u57 Z2095 57),Z3072,Z5693⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6274,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u96 Z1217 96),(R u63 (R u15 Z2420 15) 63),Z3759⟩,⟨⟨(R u68 Z366 68),(R Z6546 u94 94),(R u68 Z366 68),(R u68 Z366 68)⟩,(R Z1760 u106 106),Z2690,(R Z4394 u29 29)⟩,⟨⟨(R u78 Z685 78),(R (R Z6970 u64 64) u128 128),(R u78 Z685 78),(R u78 Z685 78)⟩,Z1968,(R u117 Z2845 117),(R (R Z5320 u27 27) u91 91)⟩,⟨⟨Z970,(R (R (R Z7596 u64 64) u94 94) u128 128),Z970,Z970⟩,Z2210,(R u121 (R u117 Z3148 117) 121),Z5970⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6337,(R u68 Z165 68),(R u68 Z165 68)⟩,Z1294,Z2484,Z3835⟩,⟨⟨(R u65 Z428 65),Z6646,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1805,Z2713,Z4602⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,(R u103 Z2021 103),(R Z2911 u128 128),(R (R (R Z5425 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2236,Z3375,Z6038⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6394,(R u65 Z212 65),(R u65 Z212 65)⟩,(R (R Z1419 u27 27) u32 32),(R u121 (R u117 Z2550 117) 121),Z3881⟩,⟨⟨(R u4 Z548 4),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1853 68),(R u117 Z2743 117),(R (R Z5090 u27 27) u91 91)⟩,⟨⟨(R u15 Z767 15),(R Z7297 u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u103 Z2057 103),(R u121 Z2943 121),(R (R Z5490 u27 27) u91 91)⟩,⟨⟨Z1088,(R (R Z7836 u64 64) u128 128),Z1088,Z1088⟩,Z2278,Z3498,Z6122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6150,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R (R Z7847 u64 64) u128 128),Z1114,Z1114⟩,(R Z2291 u106 106),Z3586⟩,⟨⟨(R Z249 u14 14),(R Z6410 u94 94),(R Z249 u14 14),(R Z249 u14 14)⟩,Z1435,(R Z2582 u58 58),Z4126⟩,⟨⟨(R u4 Z560 4),(R (R Z6708 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1862 68),(R u117 Z2749 117),(R (R Z5097 u27 27) u91 91)⟩,⟨⟨(R u78 Z799 78),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u78 Z799 78),(R u78 Z799 78)⟩,(R u103 Z2062 103),(R u121 Z2981 121),(R (R Z5499 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6222,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1179 u95 95),(R u78 Z2378 78),Z3716⟩,⟨⟨Z334,(R (R Z6492 u64 64) u128 128),Z334,Z334⟩,Z1659,Z2660,(R (R Z4350 u27 27) u91 91)⟩,⟨⟨(R u78 Z631 78),(R (R Z6900 u64 64) u128 128),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1931,(R u117 Z2783 117),(R (R (R Z5215 u23 23) u27 27) u91 91)⟩,⟨⟨Z914,(R (R Z7488 u64 64) u128 128),Z914,Z914⟩,(R u121 Z2128 121),Z3088,Z5702⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z6290 u64 64) u128 128),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u96 Z1226 96),(R (R Z2450 u79 79) u127 127),Z3778⟩,⟨⟨(R u68 Z378 68),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1765,Z2698,(R Z4404 u29 29)⟩,⟨⟨(R u78 Z696 78),(R (R Z7026 u64 64) u128 128),(R u78 Z696 78),(R u78 Z696 78)⟩,Z1974,(R Z2880 u64 64),(R Z5334 u29 29)⟩,⟨⟨(R u4 Z982 4),Z7641,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2220,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5990 u94 94)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6348 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1317,Z2495,Z3860⟩,⟨⟨(R Z461 u14 14),Z6662,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u4 Z1825 4),Z2718,Z4652⟩,⟨⟨(R u15 Z716 15),(R Z7192 u94 94),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u103 Z2027 103),(R u121 Z2932 121),(R (R Z5450 u27 27) u91 91)⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2241,Z3412,Z6074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6168 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1124 u94 94),(R (R Z2318 u46 46) u61 61),Z3645⟩,⟨⟨(R Z254 u14 14),(R Z6434 u46 46),(R Z254 u14 14),(R Z254 u14 14)⟩,(R (R Z1495 u94 94) u95 95),Z2606,(R (R (R Z4194 u23 23) u27 27) u91 91)⟩,⟨⟨(R u4 Z566 4),(R Z6738 u94 94),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1871,Z2753,(R Z5107 u29 29)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2068,(R u63 (R u57 Z3010 57) 63),(R Z5551 u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6234,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1203 u23 23) u32 32),Z2401,Z3726⟩,⟨⟨(R u4 Z346 4),Z6514,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u65 Z1703 65),Z2666,(R (R Z4355 u27 27) u91 91)⟩,⟨⟨(R u78 Z635 78),Z6917,(R u78 Z635 78),(R u78 Z635 78)⟩,Z1959,Z2806,(R (R (R Z5219 u23 23) u27 27) u91 91)⟩,⟨⟨(R Z941 u27 27),(R Z7512 u94 94),(R Z941 u27 27),(R Z941 u27 27)⟩,(R (R (R u42 Z2159 42) u46 46) u58 58),Z3098,Z5838⟩⟩,⟨⟨⟨(R u4 Z155 4),Z6306,(R u4 Z155 4),(R u4 Z155 4)⟩,(R u121 Z1268 121),Z2463,Z3799⟩,⟨⟨(R u1 Z392 1),Z6622,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1790 u39 39),Z2703,Z4488⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z7036 u64 64) u128 128),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R u103 Z2007 103),Z2901,Z5408⟩,⟨⟨(R u4 Z989 4),(R (R Z7672 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2224,Z3351,Z6010⟩⟩,⟨⟨⟨Z175,(R Z6362 u94 94),Z175,Z175⟩,(R Z1335 u94 94),(R Z2504 u128 128),Z3873⟩,⟨⟨(R Z490 u106 106),(R Z6674 u46 46),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u4 Z1833 4),(R (R u53 Z2736 53) u61 61),Z4680⟩,⟨⟨(R u31 (R u15 Z721 15) 31),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,Z2044,(R u121 Z2936 121),(R (R Z5477 u27 27) u91 91)⟩,⟨⟨(R u117 Z1062 117),(R Z7799 u46 46),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2248,Z3430,Z6094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6182,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1128 u94 94),Z2325,Z3690⟩,⟨⟨Z270,(R Z6454 u94 94),Z270,Z270⟩,(R u62 Z1518 62),Z2610,Z4291⟩,⟨⟨(R u68 Z581 68),(R (R Z6805 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u117 Z1905 117),(R u53 Z2757 53),(R Z5112 u29 29)⟩,⟨⟨(R u65 Z851 65),(R (R Z7443 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2082,(R u121 Z3028 121),(R Z5560 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6254 u94 94),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1212,(R u63 (R u15 Z2411 15) 63),Z3735⟩,⟨⟨(R u4 Z353 4),(R (R Z6530 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1739,Z2673,(R Z4376 u29 29)⟩,⟨⟨(R u78 Z680 78),Z6943,(R u78 Z680 78),(R u78 Z680 78)⟩,Z1965,(R u117 (R u103 Z2835 103) 117),(R Z5286 u23 23)⟩,⟨⟨Z966,Z7567,Z966,Z966⟩,Z2196,Z3102,Z5958⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6326,(R u68 Z161 68),(R u68 Z161 68)⟩,(R u121 Z1280 121),(R (R Z2478 u46 46) u64 64),Z3827⟩,⟨⟨(R u65 Z422 65),Z6634,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1799,Z2707,Z4590⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,(R u103 Z2012 103),Z2908,(R (R (R Z5422 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7686 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2233,Z3357,(R (R Z6026 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6382,(R u65 Z206 65),(R u65 Z206 65)⟩,(R Z1340 u94 94),(R u57 (R u53 Z2518 53) 57),Z3877⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z6688 u64 64) u128 128),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u4 Z1838 4),(R u117 Z2740 117),(R (R (R Z5058 u23 23) u27 27) u91 91)⟩,⟨⟨(R u31 (R u15 Z725 15) 31),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,(R Z2053 u39 39),(R u121 Z2940 121),(R (R Z5484 u27 27) u91 91)⟩,⟨⟨Z1076,(R (R Z7822 u64 64) u128 128),Z1076,Z1076⟩,Z2274,Z3488,Z6110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6210,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1165,Z2345,Z3707⟩,⟨⟨(R (R Z304 u23 23) u39 39),(R Z6478 u46 46),(R (R Z304 u23 23) u39 39),(R (R Z304 u23 23) u39 39)⟩,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2634,(R (R Z4334 u27 27) u91 91)⟩,⟨⟨(R u68 Z589 68),(R (R Z6877 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u117 (R u103 Z1913 103) 117),(R u62 (R u53 Z2761 53) 62),(R (R (R (R Z5208 u23 23) u27 27) u29 29) u91 91)⟩,⟨⟨Z901,(R (R Z7482 u64 64) u128 128),Z901,Z901⟩,(R u121 Z2121 121),(R (R Z3073 u58 58) u64 64),Z5694⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6278 u46 46),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u96 Z1219 96),Z2428,Z3761⟩,⟨⟨(R u68 Z367 68),(R Z6550 u94 94),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1761,Z2692,(R Z4396 u29 29)⟩,⟨⟨(R u78 Z687 78),(R (R Z6991 u64 64) u128 128),(R u78 Z687 78),(R u78 Z687 78)⟩,Z1970,(R u117 (R u103 Z2848 103) 117),(R (R Z5323 u27 27) u91 91)⟩,⟨⟨(R u4 Z973 4),(R (R Z7622 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2212,(R u121 (R u117 Z3149 117) 121),Z5974⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6338,(R u68 Z166 68),(R u68 Z166 68)⟩,Z1299,Z2485,Z3837⟩,⟨⟨(R u65 Z430 65),(R (R Z6650 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u103 Z1808 103),Z2714,Z4604⟩,⟨⟨(R u15 Z712 15),(R (R Z7171 u64 64) u128 128),(R u15 Z712 15),(R u15 Z712 15)⟩,(R u103 Z2023 103),(R u57 Z2921 57),(R (R (R Z5426 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7731 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2237,Z3376,Z6042⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z6398 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R Z1420 u32 32),(R u121 (R u117 Z2551 117) 121),Z3882⟩,⟨⟨(R u4 Z551 4),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1854 68),(R u117 Z2744 117),(R (R Z5093 u27 27) u91 91)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z7303 u46 46),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u103 Z2058 103),(R u121 Z2944 121),(R (R Z5491 u27 27) u91 91)⟩,⟨⟨Z1090,(R (R (R Z7839 u46 46) u64 64) u128 128),Z1090,Z1090⟩,Z2285,Z3505,Z6126⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17413 ok17413)
