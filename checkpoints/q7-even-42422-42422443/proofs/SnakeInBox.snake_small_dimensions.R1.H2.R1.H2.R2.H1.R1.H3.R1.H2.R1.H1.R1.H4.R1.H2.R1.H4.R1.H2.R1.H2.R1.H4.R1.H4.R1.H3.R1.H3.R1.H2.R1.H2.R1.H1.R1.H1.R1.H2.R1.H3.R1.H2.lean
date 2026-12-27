import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s22165 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1035922481355735084) (lf 90119) (lf 90119)) (node (lf 95119232770189) (lf 1144026463994478638) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945547) (lf 7674566191972782178324) (lf 122609573945547) (lf 122609573945547)) (lf 9445818464107210014896)) (node (node (lf 11476770955) (lf 1135020364855738446) (lf 11476770955) (lf 11476770955)) (node (lf 34638307581975) (lf 1035940071327039564) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 8560081971703559094304) (lf 135804653068439) (lf 135804653068439)) (lf 2056411)) (node (node (lf 10256777027746147745798) (lf 139649520484396) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 9372081028500401651824) (lf 1564735) (lf 1564735)) (node (lf 6376071201) (lf 7010591507102250238000) (lf 6376071201) (lf 6376071201)) (lf 3326231)) (node (node (lf 55528357404707) (lf 126458467762266) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466154191170060422) (lf 140749837393976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 1153035866567475262) (lf 811051) (lf 811051)) (lf 3391859))) (node (node (node (lf 1597579) (lf 126452897726510) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 1035947767908483118) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965261) (lf 7231970434992514236436) (lf 7583965261) (lf 7583965261)) (lf 2023635)) (node (node (lf 13758734477) (lf 117656670634070) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651925158) (lf 8043744299713359953998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 7969849211738563002400) (lf 8120901657) (lf 8120901657)) (lf 115457101795695841518534718)) (node (node (lf 5972959257) (lf 12214501430) (lf 5972959257) (lf 5972959257)) (node (lf 17047216310) (lf 1022424877485293588) (lf 17047216310) (lf 17047216310)) (node (lf 107598678076773038304280644) (lf 1153029268558086192) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309873)) (node (node (lf 127005875298467) (lf 17046683768) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 140750776721478) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 1153049061915164752) (lf 7584194637) (lf 7584194637)) (lf 3441021))) (node (node (node (lf 319495) (lf 1135007170716205110) (lf 319495) (lf 319495)) (node (lf 91882494582086001678942224) (lf 8486466144289054965814) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 6789149499130388987926) (lf 6107603027) (lf 6107603027)) (lf 958565)) (node (node (lf 5436088337) (lf 1080990361923141637) (lf 5436088337) (lf 5436088337)) (node (lf 101717040758936) (lf 125352379449428) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956382669815962) (lf 6789194542823244169252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249059056)) (node (node (lf 14698111123) (lf 131953878499386) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 1022439171941974048) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 7674701319752812838968) (lf 135805324288199) (lf 135805324288199)) (lf 3375425)) (node (node (lf 7046897705) (lf 981879282807242796) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 1153030365653811212) (lf 14698537163) (lf 14698537163)) (lf 1957999) (lf 12214919222))) (node (node (node (lf 1384581) (lf 112159246417996) (lf 1384581) (lf 1384581)) (node (lf 12282388627) (lf 9371864826031473524794) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587159) (lf 1153018271965249562) (lf 48934106587159) (lf 48934106587159)) (lf 17114783927)) (node (node (lf 5570256915) (lf 139646903238776) (lf 5570256915) (lf 5570256915)) (node (lf 1548349) (lf 8486529214475047567450) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 1153049058962374692) (lf 8523604055) (lf 8523604055)) (lf 3260685)) (node (node (lf 87971266199692) (lf 13825409102) (lf 87971266199692) (lf 87971266199692)) (node (lf 1026932878649892996) (lf 140752723427366) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751488355205487591464) (lf 7969849227131725791292) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424613)) (node (node (lf 11611234467) (lf 9298239971626505338924) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 7010591488410552565774) (lf 114912724033677) (lf 114912724033677)) (lf 17114718415) (lf 16107233392)))) (node (node (node (node (lf 286739) (lf 94567060668460) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 113257751363630) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945487) (lf 7674584206371291693076) (lf 122609573945487) (lf 122609573945487)) (lf 9445818463007429755056)) (node (node (lf 13624270987) (lf 119855827861588) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091763) (lf 1144026463994544204) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571222) (lf 7674674284960909033504) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224719037)) (node (node (lf 819738705199775878) (lf 13825065006) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228309039) (lf 1022431474018287628) (lf 4228309039) (lf 4228309039)) (node (lf 663585) (lf 8560118009296671146032) (lf 663585) (lf 663585)) (lf 3277083)) (node (node (lf 125905692565667) (lf 139652607492186) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 1044959920737026108) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 1153035866970128452) (lf 1941707) (lf 1941707)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 138547391594542) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 1144034160575987758) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858317001) (lf 1153024868632461332) (lf 114912858317001) (lf 114912858317001)) (lf 1859795)) (node (node (lf 79174434898054) (lf 1035947767908483077) (lf 79174434898054) (lf 79174434898054)) (node (lf 9076653868811560468630) (lf 981902372551442516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374549144) (lf 8560172043696106668064) (lf 119311374549144) (lf 119311374549144)) (lf 141304358887615)) (node (node (lf 12416393367) (lf 126456051843126) (lf 12416393367) (lf 12416393367)) (node (lf 4228325425) (lf 1022424877619511318) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644005) (lf 1153035865627951152) (lf 134705812644005) (lf 134705812644005)) (lf 3473717)) (node (node (lf 1035927981128999046) (lf 981879282806931500) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012101) (lf 1044959922616074328) (lf 15638012101) (lf 15638012101)) (lf 7315693613) (lf 3383707))) (node (node (node (lf 1368199) (lf 927843786880041018) (lf 1368199) (lf 1368199)) (node (lf 131953275011240) (lf 8855464076158700388406) (lf 131953275011240) (lf 131953275011240)) (node (lf 14430134419) (lf 1153018271696814102) (lf 14430134419) (lf 14430134419)) (lf 8523817079)) (node (node (lf 11879456911) (lf 126452763656294) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665754) (lf 126451891093588) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107603021) (lf 7674638258362913259556) (lf 6107603021) (lf 6107603021)) (lf 3416479)) (node (node (lf 981886983751221386) (lf 113263388508236) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 1022418281489170468) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 7969876246530466807864) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522881)) (node (node (lf 15637749927) (lf 1135001672419541036) (lf 15637749927) (lf 15637749927)) (node (lf 8043708269824413548682) (lf 1153003977508569102) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584210991) (lf 13691314252))) (node (node (node (lf 1646737) (lf 1035940073541779532) (lf 1646737) (lf 1646737)) (node (lf 4094107669) (lf 1144016568389894202) (lf 4094107669) (lf 4094107669)) (node (lf 47834326425623) (lf 6936714450018637217824) (lf 47834326425623) (lf 47834326425623)) (lf 66527500640313)) (node (node (lf 14161191059) (lf 11543101484) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 9298194960918998990938) (lf 4094124077) (lf 4094124077)) (node (lf 140202699612375) (lf 7305739406784581795878) (lf 140202699612375) (lf 140202699612375)) (lf 3244303)) (node (node (lf 103364831641740) (lf 14630469716) (lf 103364831641740) (lf 103364831641740)) (node (lf 56630687948871) (lf 140752723509296) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461640) (lf 1153030368875036732) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457383)) (node (node (lf 12550758539) (lf 963870381587218478) (lf 12550758539) (lf 12550758539)) (node (lf 936861435992506508) (lf 1153030365788028942) (lf 936861435992506508) (lf 936861435992506508)) (lf 13577312605488510992432) (lf 16912523388)))) (node (node (node (node (lf 1335429) (lf 1144008872412823596) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 138546787287086) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 6936768486617095995412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 974899)) (node (node (lf 1155085) (lf 131950321729620) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 981896877006602316) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1153022670414479392) (lf 1777753) (lf 1777753)) (lf 1153060609606975676)) (node (node (lf 1677910037) (lf 15435874350) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 1022421578547707918) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 8191201142220318539824) (lf 843875) (lf 843875)) (lf 3211559)) (node (node (lf 1026915284114751620) (lf 138553766936676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 1022425980218163268) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 1153040265150922822) (lf 1958059) (lf 1958059)) (lf 3449251))) (node (node (node (lf 565253) (lf 837769595174993974) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169894) (lf 1144046255204073518) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579089) (lf 8191291198819703324692) (lf 132505178579089) (lf 132505178579089)) (lf 2007157)) (node (node (lf 1140973581) (lf 1035953265466703877) (lf 1140973581) (lf 1140973581)) (node (lf 8120639543) (lf 1026940568519524436) (lf 8120639543) (lf 8120639543)) (node (lf 6376087579) (lf 8560226086891635212320) (lf 6376087579) (lf 6376087579)) (lf 9445881521099734106302)) (node (node (lf 14563877013) (lf 139650191573046) (lf 14563877013) (lf 14563877013)) (node (lf 4094107681) (lf 1022407286104293408) (lf 4094107681) (lf 4094107681)) (node (lf 9003074085041039229092) (lf 1153049059767681072) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424567)) (node (node (lf 3288670247) (lf 9297978762848117375020) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443769540) (lf 1152999579327774732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175177933) (lf 3539327))) (node (node (node (lf 598033) (lf 1026922978548154426) (lf 598033) (lf 598033)) (node (lf 1080961228892078224) (lf 9372026953419035902006) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5704933445) (lf 8191210135125922136086) (lf 5704933445) (lf 5704933445)) (lf 8523800679)) (node (node (lf 14026940557) (lf 1144040757645852677) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559979) (lf 1144046255204073556) (lf 105016045559979) (lf 105016045559979)) (node (lf 1024085) (lf 7674692301558441803812) (lf 1024085) (lf 1024085)) (lf 3211529)) (node (node (lf 10403094669) (lf 125358016593996) (lf 10403094669) (lf 10403094669)) (node (lf 97926090784102505085681668) (lf 1022435873675477028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 8191291218610912624696) (lf 62129454243941) (lf 62129454243941)) (lf 3260743)) (node (node (lf 12416589993) (lf 8412697176895033917484) (lf 12416589993) (lf 12416589993)) (node (lf 5436448837) (lf 7969714093854136991758) (lf 5436448837) (lf 5436448837)) (lf 8523735119) (lf 688135))) (node (node (node (lf 7379454317793767374980) (lf 1144026464464650316) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11363716799950966112292) (lf 9298140900131284402234) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 119311441748119) (lf 1153012774809681952) (lf 119311441748119) (lf 119311441748119)) (lf 13872496543862660726840)) (node (node (lf 12013756563) (lf 11543412780) (lf 12013756563) (lf 12013756563)) (node (lf 1024061) (lf 9372081016405773746266) (lf 1024061) (lf 1024061)) (node (lf 122610177982670) (lf 8191210143922015158310) (lf 122610177982670) (lf 122610177982670)) (lf 3277077)) (node (node (lf 10805772432) (lf 983124) (lf 10805772432) (lf 10805772432)) (node (lf 118211393167559) (lf 846777893270290488) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110232232) (lf 8191327249606954909756) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457387)) (node (node (lf 26941055082509) (lf 918836583665713198) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 1153040261392826382) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303419363505) (lf 94566925844524)))) (node (node (node (node (lf 1335431) (lf 8926167086) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 1035945568885194798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092016033906830) (lf 7231952420594004721684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007267)) (node (node (lf 9887797121270329483268) (lf 9060679764) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 100617327796375) (lf 9372026965513663807564) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 8191201133424225517600) (lf 8120901719) (lf 8120901719)) (lf 14093884496544902529118)) (node (node (lf 2214797333) (lf 17046683694) (lf 2214797333) (lf 2214797333)) (node (lf 12819316918) (lf 1022405086275698708) (lf 12819316918) (lf 12819316918)) (node (lf 1859747) (lf 7969849220534656024624) (lf 1859747) (lf 1859747)) (lf 3440941)) (node (node (lf 88858040197222780681601030) (lf 138553901154406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 1044959921273897028) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 8560262142076933308496) (lf 1663147) (lf 1663147)) (lf 3219847))) (node (node (node (lf 1613957) (lf 963870384875814966) (lf 1613957) (lf 1613957)) (node (lf 62125695688749) (lf 9371783759039157452854) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823360086160) (lf 6493974572352735019030) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 991349)) (node (node (lf 2214731789) (lf 125353252028516) (lf 2214731789) (lf 2214731789)) (node (lf 101717040758936) (lf 1135026961187029076) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126021967331868874) (lf 1153040262600785952) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 141304359002353)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (node (lf 1441185969646010400) (lf 1022424878290599968) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731273252903) (lf 8191201146618365050936) (lf 57731273252903) (lf 57731273252903)) (lf 3440955)) (node (node (lf 3825541157) (lf 9297996777246626889772) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 1153022669072302092) (lf 13758980291) (lf 13758980291)) (lf 15906676909) (lf 126452897726469))) (node (node (node (lf 1384583) (lf 1135009369605242938) (lf 1384583) (lf 1384583)) (node (lf 417811) (lf 918836584202731578) (lf 417811) (lf 417811)) (node (lf 48933972254741) (lf 1153040261929697302) (lf 48933972254741) (lf 48933972254741)) (lf 7986798647)) (node (node (lf 1204243) (lf 1135039056419192944) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 9298140915524447191126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 1153030367264423972) (lf 6376087639) (lf 6376087639)) (lf 3326217)) (node (node (lf 12684894357) (lf 139651667968076) (lf 12684894357) (lf 12684894357)) (node (lf 918844288368394372) (lf 828753599156125734) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 1153040264211398712) (lf 66528037642341) (lf 66528037642341)) (lf 3473751)) (node (node (lf 3154485291) (lf 9371927868729675431980) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 7010555459613533536270) (lf 59928820162573) (lf 59928820162573)) (lf 17114734831) (lf 14630838362))) (node (node (node (lf 1812062219) (lf 981897977524863054) (lf 1812062219) (lf 1812062219)) (node (lf 1499191) (lf 1144016568390189114) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 7231916398394055458848) (lf 119311441649815) (lf 119311441649815)) (lf 1007707)) (node (node (lf 10182981044251920580612) (lf 126455380754476) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139100906021037) (lf 9372081021903331885156) (lf 139100906021037) (lf 139100906021037)) (node (lf 778329) (lf 1153035864956862502) (lf 778329) (lf 778329)) (lf 3211543)) (node (node (lf 11476967587) (lf 14362280022) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 972878682836893752) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007725) (lf 1153029269497610302) (lf 1007725) (lf 1007725)) (lf 3441009)) (node (node (lf 90673421238057828838834188) (lf 927853678659469358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 6051252713483388846100) (lf 44535523106831) (lf 44535523106831)) (lf 141303419314353) (lf 94566926155820))))) (node (node (node (node (node (lf 548871) (lf 1080958477495304236) (lf 548871) (lf 548871)) (node (lf 103915460059277) (lf 963883575726948398) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 8560009907512451268628) (lf 114912858300559) (lf 114912858300559)) (lf 8892402629997261095088)) (node (node (lf 13624254603) (lf 1144027564110495822) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855654) (lf 1080976068271833164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1153018272367902752) (lf 135804116066455) (lf 135804116066455)) (lf 2056379)) (node (node (lf 84023517546404981246148614) (lf 12214255662) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 1144052852273938552) (lf 4228341815) (lf 4228341815)) (node (lf 6376005665) (lf 7674674293757002055728) (lf 6376005665) (lf 6376005665)) (lf 3162395)) (node (node (lf 6778363941) (lf 131956025983066) (lf 6778363941) (lf 6778363941)) (node (lf 8486466157489772093574) (lf 1022421581634715708) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 8191327250706466537534) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424627))) (node (node (node (lf 1335443) (lf 131950321729582) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 1080983764853276718) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965257) (lf 7674692292762348781588) (lf 7583965257) (lf 7583965257)) (lf 2023603)) (node (node (lf 7527046280383705464964) (lf 117655797940231) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 9371909873022863589454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564376776) (lf 8191210140623480274976) (lf 14564376776) (lf 14564376776)) (lf 141304358953183)) (node (node (lf 5973155865) (lf 117659958689846) (lf 5973155865) (lf 5973155865)) (node (lf 4228358201) (lf 1022435872601735188) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280612) (lf 1153030368069730352) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375413)) (node (node (lf 819747502366670982) (lf 139654889193596) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15638012103) (lf 140752723689542) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 1153043564893814872) (lf 7584194605) (lf 7584194605)) (lf 3473789))) (node (node (node (lf 581639) (lf 1144014369836744758) (lf 581639) (lf 581639)) (node (lf 132503030833321) (lf 963870383869182006) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 7674593214670058078230) (lf 6107619411) (lf 6107619411)) (lf 958549)) (node (node (lf 5436219409) (lf 1080990363332509798) (lf 5436219409) (lf 5436219409)) (node (lf 12416516248) (lf 1135032458745249876) (lf 12416516248) (lf 12416516248)) (node (lf 745557) (lf 6936768495413189017636) (lf 745557) (lf 745557)) (lf 17249042672)) (node (node (lf 12550627467) (lf 12483231802) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 1044959918857977888) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 7969849224932702535736) (lf 128108608413863) (lf 128108608413863)) (lf 3408193)) (node (node (lf 11342766245) (lf 1026915279752036396) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 1153035863212032012) (lf 13893197963) (lf 13893197963)) (lf 7584211047) (lf 12483338298))) (node (node (node (lf 1646725) (lf 963882479369502796) (lf 1646725) (lf 1646725)) (node (lf 12550824099) (lf 981886979388637242) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1153024869035114522) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975)) (node (node (lf 10134659219) (lf 139647037456504) (lf 10134659219) (lf 10134659219)) (node (lf 499771) (lf 1026940569861783642) (lf 499771) (lf 499771)) (node (lf 8523604047) (lf 6789194543922755797030) (lf 8523604047) (lf 8523604047)) (lf 3326221)) (node (node (lf 103364831690900) (lf 138552290541646) (lf 103364831690900) (lf 103364831690900)) (node (lf 1630279) (lf 1022421580829409328) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 1153025970828460092) (lf 132506789404901) (lf 132506789404901)) (lf 3457381)) (node (node (lf 12550774955) (lf 9372026947921477763116) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 1153022669206519822) (lf 130306155323533) (lf 130306155323533)) (lf 1974385) (lf 1089656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135001673023848492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 1135020364117164078) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439695047) (lf 1153011674492731412) (lf 122609439695047) (lf 122609439695047)) (lf 974965)) (node (node (lf 11476885643) (lf 125353386082388) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 8412697194487219961932) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 7969822190140798730272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224653501)) (node (node (lf 963853893275631750) (lf 688174) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341879) (lf 1022435872064864268) (lf 8523341879) (lf 8523341879)) (node (lf 5973352481) (lf 1153022671488221232) (lf 5973352481) (lf 5973352481)) (lf 3227941)) (node (node (lf 774711505958748292) (lf 126459138850916) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416071) (lf 140752723607612) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 1153040265016705092) (lf 1941675) (lf 1941675)) (lf 3375481))) (node (node (node (lf 106501) (lf 138547525812270) (lf 106501) (lf 106501)) (node (lf 34637904994319) (lf 1144039658134208558) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595533) (lf 1153025968144105492) (lf 132505178595533) (lf 132505178595533)) (lf 1859763)) (node (node (lf 927820697673220230) (lf 1035947770123173978) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1515577) (lf 1026938369496236116) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 1153030366995988512) (lf 119311374549144) (lf 119311374549144)) (lf 141304358756543)) (node (node (lf 14563877015) (lf 131953610063926) (lf 14563877015) (lf 14563877015)) (node (lf 4228325409) (lf 1044959918186889238) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 8191327243009885143088) (lf 128108474179749) (lf 128108474179749)) (lf 3522869)) (node (node (lf 1035927981061849222) (lf 1135001672419229740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335817) (lf 140752723837016) (lf 14564335817) (lf 14564335817)) (lf 8389500973) (lf 3408255))) (node (node (node (lf 1630343) (lf 102263507550266) (lf 1630343) (lf 1630343)) (node (lf 1080961228892078224) (lf 9371972910223507357750) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 7674674279463350894614) (lf 14698569923) (lf 14698569923)) (lf 8121147495)) (node (node (lf 14026940559) (lf 126452897874022) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550600218) (lf 1135033558256894036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389353557) (lf 1153018272636338212) (lf 8389353557) (lf 8389353557)) (lf 3547567)) (node (node (lf 10805797013) (lf 13690896460) (lf 10805797013) (lf 10805797013)) (node (lf 8338874188302428700867) (lf 1022420480512458788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 1153029269094957112) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3547567)) (node (node (lf 11879653541) (lf 1144008871808499756) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1153006176531857422) (lf 1679437) (lf 1679437)) (lf 8523735143) (lf 13825515598))) (node (node (node (lf 1384601) (lf 1080976069815566412) (lf 1384601) (lf 1384601)) (node (lf 3825508373) (lf 8412697184591615311930) (lf 3825508373) (lf 3825508373)) (node (lf 52232641372183) (lf 1153011675298037792) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466164312)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (node (lf 8389107771) (lf 9372026973210245202010) (lf 8389107771) (lf 8389107771)) (node (lf 140202699612367) (lf 7674674288259443916838) (lf 140202699612367) (lf 140202699612367)) (lf 3260687)) (node (node (lf 1318945) (lf 15301640276) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 140754334122032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461608) (lf 7969930291925018607676) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309929)) (node (node (lf 837764100167843978) (lf 981884780365135918) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707800064226900869260) (lf 7969930266636251168782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13577312605488510795824) (lf 16912539772)))) (node (node (node (node (lf 1597573) (lf 102263507337262) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 139646433132590) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781587041621250719886) (lf 7674638249566820237332) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 811059)) (node (node (lf 9887652990688889487364) (lf 131950455947348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802102669463) (lf 9298140910026889052236) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 7010609512704666730528) (lf 5973401685) (lf 5973401685)) (lf 1153060609606910140)) (node (node (lf 2214797335) (lf 16107044910) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705583) (lf 1022424877082640398) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 8560136023695180660784) (lf 1876195) (lf 1876195)) (lf 3227943)) (node (node (lf 1026915284316102788) (lf 139653278580836) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5973286981) (lf 1022431477776384068) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 1153043563685855302) (lf 1859787) (lf 1859787)) (lf 3473785))) (node (node (node (lf 1155205) (lf 837769595309211702) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169870) (lf 139646433427502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080978823360118984) (lf 1153035863748902932) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8389599349)) (node (node (lf 2214731791) (lf 1035953267681312868) (lf 2214731791) (lf 2214731791)) (node (lf 466985) (lf 1035947767908483156) (lf 466985) (lf 466985)) (node (lf 6107586587) (lf 1153035864554209312) (lf 6107586587) (lf 6107586587)) (lf 9445881521099733975230)) (node (node (lf 12416458905) (lf 112162668904506) (lf 12416458905) (lf 12416458905)) (node (lf 4094042145) (lf 1022408385615937568) (lf 4094042145) (lf 4094042145)) (node (lf 9003056068993060733092) (lf 7010609525898806263864) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473719)) (node (node (lf 3825541159) (lf 9371765739143089799212) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1153009474932572172) (lf 1663051) (lf 1663051)) (lf 16175177901) (lf 100064618266629))) (node (node (node (lf 79791760605869320014184452) (lf 1080966174076698682) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 1135007169977974838) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 1153025968278323222) (lf 5704933397) (lf 5704933397)) (lf 8523800663)) (node (node (lf 11879587985) (lf 1144040758115811430) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559963) (lf 138546787582036) (lf 105016045559963) (lf 105016045559963)) (node (lf 1024077) (lf 8191201135623248773156) (lf 1024077) (lf 1024077)) (lf 3227913)) (node (node (lf 12684845205) (lf 131955086458956) (lf 12684845205) (lf 12684845205)) (node (lf 97926681115943860034904068) (lf 1044959919126413348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 1153035866164822072) (lf 66527500755045) (lf 66527500755045)) (lf 3342663)) (node (node (lf 15637815465) (lf 8855419034664868462636) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162629) (lf 1153009475066789902) (lf 59928820162629) (lf 59928820162629)) (lf 8523735087) (lf 1106004))) (node (node (node (lf 1138699) (lf 1144026464598868044) (lf 1138699) (lf 1138699)) (node (lf 11363716799950966112276) (lf 9371927876426256826426) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 122610110881991) (lf 6789194540624220913696) (lf 122610110881991) (lf 122610110881991)) (lf 13872496542763149099064)) (node (node (lf 14161240211) (lf 117659287601196) (lf 14161240211) (lf 14161240211)) (node (lf 8389107757) (lf 9371981942711529554020) (lf 8389107757) (lf 8389107757)) (node (lf 139652943790294) (lf 1153025969352065062) (lf 139652943790294) (lf 139652943790294)) (lf 3293461)) (node (node (lf 1335331) (lf 16912449620) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 1022421581366280248) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992018976014504) (lf 1153040264479834172) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3285391)) (node (node (lf 33538393350157) (lf 102260219002926) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1153043559927758862) (lf 1695823) (lf 1695823)) (lf 132507191877809) (lf 94567060062252)))) (node (node (node (node (lf 1597575) (lf 9060384814) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 1080981565829988398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 7674674278363839266836) (lf 1712209) (lf 1712209)) (lf 2007251)) (node (node (lf 11610988683) (lf 138547525812308) (lf 11610988683) (lf 11610988683)) (node (lf 105015642742935) (lf 1144026463994839116) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 8560136014899087638560) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902529086)) (node (node (lf 3825410069) (lf 102266795671606) (lf 3825410069) (lf 3825410069)) (node (lf 139650796044470) (lf 1022407285298987028) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 8191210149419573297200) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 88859811084653856798556166) (lf 16107110512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 140752723673156) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 1153040265822011472) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375485))) (node (node (node (lf 1105927) (lf 1026920779659116598) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 9371864823832450269238) (lf 7583703087) (lf 7583703087)) (node (lf 1080978823225868432) (lf 7674566193072293806102) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8389566565)) (node (node (lf 3288473613) (lf 1135032459483644004) (lf 3288473613) (lf 3288473613)) (node (lf 12416630952) (lf 1144034160575987796) (lf 12416630952) (lf 12416630952)) (node (lf 1126021967331868826) (lf 1153043561135718432) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304291885296)) (node (node (lf 1270046982567772170) (lf 119859250413626) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1441185969645944864) (lf 1022425977802244128) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 108203214782563847118798918) (lf 8560136028093227171896) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723)) (node (node (lf 7046766629) (lf 9371783753541599313964) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 1153024868095590412) (lf 14698520779) (lf 14698520779)) (lf 16980484301) (lf 11543830572))) (node (node (node (lf 1646727) (lf 1135009369739460666) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 7896125300132025040954) (lf 3959873587) (lf 3959873587)) (node (lf 5704818709) (lf 1153049058022850582) (lf 5704818709) (lf 5704818709)) (lf 7986667575)) (node (node (lf 1543675923) (lf 1135039056553410672) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 9371927891819419615318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087631) (lf 8191291207615796346916) (lf 6376087631) (lf 6376087631)) (lf 3178765)) (node (node (lf 12684894349) (lf 13825114190) (lf 12684894349) (lf 12684894349)) (node (lf 8412634141899923931268) (lf 1022421580158320678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 1153043562746331192) (lf 62129454227529) (lf 62129454227529)) (lf 3318163)) (node (node (lf 3959791659) (lf 9371972904725949218860) (lf 3959791659) (lf 3959791659)) (node (lf 5167947789) (lf 7674638246268285353998) (lf 5167947789) (lf 5167947789)) (lf 16175194319) (lf 15301910628))) (node (node (node (lf 2885804043) (lf 1035941173053407310) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 9372080998813587701818) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 7674638256163890004000) (lf 122609976631447) (lf 122609976631447)) (lf 1007675)) (node (node (lf 83572884127876) (lf 131952938975276) (lf 83572884127876) (lf 83572884127876)) (node (lf 16980091067) (lf 9372026979807314968678) (lf 16980091067) (lf 16980091067)) (node (lf 778321) (lf 1153040263003439142) (lf 778321) (lf 778321)) (lf 3227927)) (node (node (lf 12013838499) (lf 138552827412566) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 1044959920468590648) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 8191246185913173721150) (lf 892971) (lf 892971)) (lf 3457393)) (node (node (lf 97318390292645) (lf 112155823800366) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 6493974571253223391252) (lf 52232238784527) (lf 52232238784527)) (lf 132506789224625) (lf 94567060373548))))) (node (node (node (node (node (lf 286731) (lf 1080958477629521964) (lf 286731) (lf 286731)) (node (lf 103915728511141) (lf 981897974504865838) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945543) (lf 6493992585651732906004) (lf 122609573945543) (lf 122609573945543)) (lf 9445818464107209818288)) (node (node (lf 10403045515) (lf 117656670355540) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407855638) (lf 112158239785036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 6936804522011184791584) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701)) (node (node (lf 118209782161559) (lf 12482723886) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341807) (lf 124807724097604) (lf 4228341807) (lf 4228341807)) (node (lf 729169) (lf 7969822198936891752496) (lf 729169) (lf 729169)) (lf 3195163)) (node (node (lf 88255274378863047984037892) (lf 14630715482) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 1022424880169648188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 1153040264614051902) (lf 1958125) (lf 1958125)) (lf 3473779))) (node (node (node (lf 1597587) (lf 131950455947310) (lf 1597587) (lf 1597587)) (node (lf 34637904994343) (lf 119854821228590) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583965201) (lf 7969840197942238478356) (lf 7583965201) (lf 7583965201)) (lf 2056419)) (node (node (lf 9961448974183116652550) (lf 117656804851798) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076626847213796245654) (lf 9371927887421373104206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311374549144) (lf 1153025968949411872) (lf 119311374549144) (lf 119311374549144)) (lf 141304358953151)) (node (node (lf 10268893333) (lf 119858981978166) (lf 10268893333) (lf 10268893333)) (node (lf 4228358193) (lf 1044959918052671508) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076771388835266596) (lf 7969930285327948841008) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391797)) (node (node (lf 1035920284480454790) (lf 927836086473179180) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 1022435876628267088) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 1153049062452035672) (lf 8389501029) (lf 8389501029)) (lf 3539325))) (node (node (node (lf 1171591) (lf 1144014369970962486) (lf 1171591) (lf 1171591)) (node (lf 132503030833297) (lf 8412697182392592056374) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 1153012774138593302) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 9731956877) (lf 1080990363466727526) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 1144039658134208596) (lf 1531963) (lf 1531963)) (node (lf 745549) (lf 7010555471708161441828) (lf 745549) (lf 745549)) (lf 3195139)) (node (node (lf 14698111115) (lf 138550948364346) (lf 14698111115) (lf 14698111115)) (node (lf 13624713411) (lf 140752723378208) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 8191210153817619808312) (lf 135805189808295) (lf 135805189808295)) (lf 3440961)) (node (node (lf 11879653543) (lf 1035922479140995116) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 1153043559793541132) (lf 14698504387) (lf 14698504387)) (lf 8523751535) (lf 12483354682))) (node (node (node (lf 1253521) (lf 963882479503720524) (lf 1253521) (lf 1253521)) (node (lf 12550824083) (lf 102262635135034) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1153035864151556122) (lf 52232775720983) (lf 52232775720983)) (lf 16577781943)) (node (node (lf 10403094675) (lf 1144052852743716988) (lf 10403094675) (lf 10403094675)) (node (lf 4094124077) (lf 9298185953719744233562) (lf 4094124077) (lf 4094124077)) (node (lf 69825364418639) (lf 1153018272770555942) (lf 69825364418639) (lf 69825364418639)) (lf 3162383)) (node (node (lf 103364831690892) (lf 139651802185806) (lf 103364831690892) (lf 103364831690892)) (node (lf 56630151028807) (lf 1022424879364341808) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608659625) (lf 7969876248729490063420) (lf 128108608659625) (lf 128108608659625)) (lf 3359079)) (node (node (lf 11611234443) (lf 1144008871808794668) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1153024868229808142) (lf 130305886822541) (lf 130305886822541)) (lf 62129454063665) (lf 1106040)))) (node (node (node (node (lf 1138821) (lf 1135001673158066220) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 119852807913518) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439662223) (lf 6789149498030877360148) (lf 122609439662223) (lf 122609439662223)) (lf 958515)) (node (node (lf 13624369291) (lf 126450682986501) (lf 13624369291) (lf 13624369291)) (node (lf 105015777091751) (lf 8486484170782192386124) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 8191183119025716002848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153060609606975724)) (node (node (lf 7896026202252887867526) (lf 14362001454) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341871) (lf 1044959917515800588) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 7674692308155511570480) (lf 1859683) (lf 1859683)) (lf 3309861)) (node (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 140754334220348) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 1153035867104346182) (lf 1958115) (lf 1958115)) (lf 3408249))) (node (node (node (lf 172037) (lf 139646903238702) (lf 172037) (lf 172037)) (node (lf 25841409253391) (lf 1144040757645852718) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595529) (lf 1153029266679037972) (lf 132505178595529) (lf 132505178595529)) (lf 1728691)) (node (node (lf 113259362508934) (lf 1135026961925505114) (lf 113259362508934) (lf 113259362508934)) (node (lf 466999) (lf 1080981565829988436) (lf 466999) (lf 466999)) (node (lf 14564262040) (lf 7969930276531855818784) (lf 14564262040) (lf 14564262040)) (lf 140204310257855)) (node (node (lf 10805780629) (lf 12214796342) (lf 10805780629) (lf 10805780629)) (node (lf 4228259873) (lf 1022424877887946778) (lf 4228259873) (lf 4228259873)) (node (lf 134705543946405) (lf 1153040263674527792) (lf 134705543946405) (lf 134705543946405)) (lf 3359031)) (node (node (lf 1384489) (lf 1144008871808188460) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 140752723886174) (lf 15638077641) (lf 15638077641)) (lf 16175177957) (lf 3441023))) (node (node (node (lf 204817) (lf 102263641767994) (lf 204817) (lf 204817)) (node (lf 131953275011216) (lf 9371981917422762115126) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698569875) (lf 1153024868766679062) (lf 14698569875) (lf 14698569875)) (lf 8121147479)) (node (node (lf 10805715085) (lf 1135033558256893957) (lf 10805715085) (lf 10805715085)) (node (lf 94905178115550791936065562) (lf 1144040757645852756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389353549) (lf 7674674287159932289060) (lf 8389353549) (lf 8389353549)) (lf 3383707)) (node (node (lf 10805797005) (lf 117661435084876) (lf 10805797005) (lf 10805797005)) (node (lf 1613893) (lf 1022424878559035428) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1153030368606601272) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973)) (node (node (lf 12416524453) (lf 8855401020266358947884) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 6493974567954688507918) (lf 44535388921925) (lf 44535388921925)) (lf 7449927759) (lf 13825531982))) (node (node (node (lf 1646745) (lf 112159246712908) (lf 1646745) (lf 1646745)) (node (lf 4093943829) (lf 8855419042361449857082) (lf 4093943829) (lf 4093943829)) (node (lf 103367511432038939215151174) (lf 7674593220167616217120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543863466164280)) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 1135026961187274842) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579599) (lf 1153024869840420902) (lf 140202699579599) (lf 140202699579599)) (lf 3178773)) (node (node (lf 270361) (lf 15435874388) (lf 270361) (lf 270361)) (node (lf 98531217785703672605851654) (lf 846777891659677752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 8191291220809935880252) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359083)) (node (node (lf 1417261) (lf 1035927976698888238) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 1153035863346249742) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 132507192074449) (lf 17046741118)))) (node (node (node (node (lf 1138823) (lf 112159246352430) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 981902372551442478) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297806) (lf 1153018271562596372) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 111830139851395718072385586)) (node (node (lf 9887797105876965343236) (lf 8926462036) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642841255) (lf 9371927886321861476428) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 7674692299359418548256) (lf 66526426882133) (lf 66526426882133)) (lf 1139548161054703804)) (node (node (lf 3825410071) (lf 983086) (lf 3825410071) (lf 3825410071)) (node (lf 69823216672815) (lf 140752723230734) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 1153024870511509552) (lf 1892579) (lf 1892579)) (lf 3309863)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1022435875822960708) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 1153049061244076102) (lf 1859755) (lf 1859755)) (lf 3539321))) (node (node (node (lf 1220741) (lf 927841587856785462) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 1144052852273938478) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 8191327227616722354196) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121131109)) (node (node (lf 3288473615) (lf 1080989263820882020) (lf 3288473615) (lf 3288473615)) (node (lf 991289) (lf 1080983764853276756) (lf 991289) (lf 991289)) (node (lf 122610245066907) (lf 8191327234213792120864) (lf 122610245066907) (lf 122610245066907)) (lf 9445881521099197104318)) (node (node (lf 14563942553) (lf 113262180548666) (lf 14563942553) (lf 14563942553)) (node (lf 3825606689) (lf 1022420480244023328) (lf 3825606689) (lf 3825606689)) (node (lf 9003074083391570215076) (lf 7674692312553558081592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035)) (node (node (lf 7046766631) (lf 8043618180232095678508) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 7010555458514021908492) (lf 6107553867) (lf 6107553867)) (lf 16980484325) (lf 8926167047))) (node (node (node (lf 1187975) (lf 102263507845178) (lf 1187975) (lf 1187975)) (node (lf 450611) (lf 1144014369366933558) (lf 450611) (lf 450611)) (node (lf 5973385285) (lf 1153030366324899862) (lf 5973385285) (lf 5973385285)) (lf 8523800631)) (node (node (lf 14027071633) (lf 1144040757645852679) (lf 14027071633) (lf 14027071633)) (node (lf 105015911211163) (lf 139646433427540) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389304397) (lf 1153024869706203172) (lf 8389304397) (lf 8389304397)) (lf 3260681)) (node (node (lf 12684845197) (lf 13691191372) (lf 12684845197) (lf 12684845197)) (node (lf 125907840311491) (lf 140752723410980) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 8191327247407931654200) (lf 66528037642343) (lf 66528037642343)) (lf 3211601)) (node (node (lf 15637881001) (lf 981879284820557868) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1153011674090078222) (lf 44535388872717) (lf 44535388872717)) (lf 7449731119) (lf 14362402902))) (node (node (node (lf 1006739467) (lf 113258758045774) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950563344404) (lf 9371972912422530613306) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 135804653084887) (lf 6936768493214165762080) (lf 135804653084887) (lf 135804653084887)) (lf 1024123)) (node (node (lf 7748434236364146507923) (lf 119858310889516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 9372026978707803340900) (lf 8389107757) (lf 8389107757)) (node (lf 139652943790286) (lf 1153030367398641702) (lf 139652943790286) (lf 139652943790286)) (lf 3326229)) (node (node (lf 2617548835) (lf 17046683732) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1022424879901212728) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 1153043563014766652) (lf 909421) (lf 909421)) (lf 3375473)) (node (node (lf 90673421238059478307651620) (lf 981886979388424238) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523139599) (lf 1153049057485979662) (lf 44535523139599) (lf 44535523139599)) (lf 132507057856721) (lf 819749699241558060)))) (node (node (node (node (lf 1204363) (lf 125353251864622) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 117655797940270) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465229) (lf 7969822183543728963604) (lf 5436465229) (lf 5436465229)) (lf 2007219)) (node (node (lf 13758472331) (lf 139647037456468) (lf 13758472331) (lf 13758472331)) (node (lf 135801968320663) (lf 981897974504915022) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 1153024869437767712) (lf 8120901717) (lf 8120901717)) (lf 14093884496544902398014)) (node (node (lf 5972893717) (lf 112162400469046) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044470) (lf 1022418280415428628) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 1153025970023153712) (lf 57731139018789) (lf 57731139018789)) (lf 3522861)) (node (node (lf 88859811120682653817520134) (lf 138554572243056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 1022435875957178438) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 8560289163674697580624) (lf 7584194661) (lf 7584194661)) (lf 3391869))) (node (node (node (lf 122887) (lf 100064484589622) (lf 122887) (lf 122887)) (node (lf 7583703085) (lf 100063611879478) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 8560009908611962896406) (lf 1728595) (lf 1728595)) (lf 8389566549)) (node (node (lf 5435957261) (lf 1144039658604183652) (lf 5435957261) (lf 5435957261)) (node (lf 12416630936) (lf 1035953265466703956) (lf 12416630936) (lf 12416630936)) (node (lf 1126021967331803290) (lf 1153049058693939232) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17249059068)) (node (node (lf 1270064574753816586) (lf 125356808634426) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1441184869865881632) (lf 1022431475360464928) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108203214782563847118798886) (lf 1153024871048380472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)) (node (node (lf 3825606697) (lf 9371864818334892130348) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 1153025967607234572) (lf 13758980235) (lf 13758980235)) (lf 16980484269) (lf 1089582))) (node (node (node (lf 1187973) (lf 1144016568860000314) (lf 1187973) (lf 1187973)) (node (lf 12550856883) (lf 918836586618650682) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 6789194537325686030362) (lf 1761367) (lf 1761367)) (lf 17114783975)) (node (node (lf 1812111379) (lf 138547391594616) (lf 1812111379) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 1035945570093285462) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604059) (lf 1153035864822644772) (lf 8523604059) (lf 8523604059)) (lf 3195149)) (node (node (lf 12684796045) (lf 117661569302606) (lf 12684796045) (lf 12684796045)) (node (lf 1026930679425286276) (lf 1022424878693253158) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 1153049060304551992) (lf 66527500738633) (lf 66527500738633)) (lf 3375461)) (node (node (lf 3959808043) (lf 1035922480349102124) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 7969786151448175050766) (lf 114912724082829) (lf 114912724082829)) (lf 17114718439) (lf 15301927012))) (node (node (node (lf 9597722763) (lf 113258624122958) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930775) (lf 981896874993287244) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 7969786161343779700768) (lf 118211661586583) (lf 118211661586583)) (lf 2072827)) (node (node (lf 1237015) (lf 11543707692) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 1144040757646000230) (lf 16980091053) (lf 16980091053)) (node (lf 778273) (lf 1153043561538371622) (lf 778273) (lf 778273)) (lf 3277079)) (node (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 140749837197368) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 1153030369009254462) (lf 909411) (lf 909411)) (lf 3482023)) (node (node (lf 103915728511147) (lf 981896874993221678) (lf 103915728511147) (lf 103915728511147)) (node (lf 43435743043599) (lf 6789122476433113088020) (lf 43435743043599) (lf 43435743043599)) (lf 141303419117745) (lf 1026915281966759980))))) (node (node (node (node (node (lf 548875) (lf 94566926450732) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 1035941170838618158) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 7231862348601457147924) (lf 114912858267791) (lf 114912858267791)) (lf 9445818464106941382832)) (node (node (lf 11476787339) (lf 117656804573268) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730988573316399126) (lf 1135019264605585484) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 7010591498306157215776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050675347516)) (node (node (lf 118209782145171) (lf 13690830894) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341883) (lf 1022424876948422668) (lf 8523341883) (lf 8523341883)) (node (lf 729121) (lf 8191183127821809025072) (lf 729121) (lf 729121)) (lf 3244315)) (node (node (lf 95119098552483) (lf 138553095848026) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646665) (lf 1022435875286089788) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 1153030369411907652) (lf 1941731) (lf 1941731)) (lf 3539315))) (node (node (node (lf 1597603) (lf 8926461998) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 1135026961187029038) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901283135817486237712) (lf 8191201126827155750932) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2056403)) (node (node (lf 9961593089371192508422) (lf 1135024762902249558) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9076653869361651826838) (lf 1144027563506466894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564376728) (lf 7674728328156437577760) (lf 14564376728) (lf 14564376728)) (lf 141304358887647)) (node (node (lf 10805780631) (lf 125356540198966) (lf 10805780631) (lf 10805780631)) (node (lf 4228358177) (lf 140752723279892) (lf 4228358177) (lf 4228358177)) (node (lf 134705812644037) (lf 8191291214212866113584) (lf 134705812644037) (lf 134705812644037)) (lf 3424565)) (node (node (lf 8486322021408760414342) (lf 963864884029014060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270277) (lf 1044959922079203408) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 1153049062854688862) (lf 7315693645) (lf 7315693645)) (lf 3359103))) (node (node (node (lf 1237127) (lf 918836587625283642) (lf 1237127) (lf 1237127)) (node (lf 97318323159184) (lf 981884782378696758) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134467) (lf 7969786155846221561878) (lf 14430134467) (lf 14430134467)) (lf 2023543)) (node (node (lf 10805715087) (lf 126451891093509) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665770) (lf 1080990361923141716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1024091) (lf 7231916400593078714404) (lf 1024091) (lf 1024091)) (lf 3260675)) (node (node (lf 14698373275) (lf 139650460008506) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 1022413883442593828) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 1153025970560024632) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473729)) (node (node (lf 12416524455) (lf 94566053740588) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 1153002877996924942) (lf 14698504331) (lf 14698504331)) (lf 7584211023) (lf 13691297868))) (node (node (node (lf 1384593) (lf 1026932874287022156) (lf 1384593) (lf 1384593)) (node (lf 4094107685) (lf 1135009369000935482) (lf 4094107685) (lf 4094107685)) (node (lf 48934106488855) (lf 6789140497428692369440) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871)) (node (node (lf 12013707411) (lf 1144052852877934716) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 9371972930014716657754) (lf 8389107771) (lf 8389107771)) (node (lf 122610245099727) (lf 7010591501604692099110) (lf 122610245099727) (lf 122610245099727)) (lf 3211535)) (node (node (lf 103364428988556) (lf 14362001492) (lf 103364428988556) (lf 103364428988556)) (node (lf 47834057990211) (lf 1044959919931719728) (lf 47834057990211) (lf 47834057990211)) (node (lf 132506789404873) (lf 1153029269363392572) (lf 132506789404873) (lf 132506789404873)) (lf 3424615)) (node (node (lf 12550758563) (lf 9372080991117006307372) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697860) (lf 1153029266276384782) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 13577312605488510992464) (lf 16912449541)))) (node (node (node (node (lf 1204357) (lf 1144008872278605868) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 8053751854) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 6789194534027151147028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974947)) (node (node (lf 7453250302387237781643) (lf 126452897726548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091735) (lf 8855419052257054507084) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 8560118000500578123808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345131196)) (node (node (lf 963870386017198214) (lf 14630469678) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638576148527) (lf 140752723214348) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 7969840213335401267248) (lf 827491) (lf 827491)) (lf 3162407)) (node (node (lf 1026913085091496068) (lf 15301804132) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028807) (lf 1022424880303865918) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 8191327255104513048646) (lf 1958091) (lf 1958091)) (lf 3424633))) (node (node (node (lf 303109) (lf 139647037456430) (lf 303109) (lf 303109)) (node (lf 34637770711055) (lf 1135039055815114798) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579145) (lf 1153030366190682132) (lf 132505178579145) (lf 132505178579145)) (lf 9224480056518695862450)) (node (node (lf 1187857) (lf 1144034161180262490) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 1144031961552699476) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 8191291205416773091360) (lf 1794139) (lf 1794139)) (lf 9445881521099734106334)) (node (node (lf 12416393365) (lf 138550679928886) (lf 12416393365) (lf 12416393365)) (node (lf 4094107697) (lf 1044959918455324698) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229124) (lf 1153043562209460272) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408183)) (node (node (lf 2751782949) (lf 819749695819005996) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 140753059471464) (lf 15638143177) (lf 15638143177)) (lf 16980517101) (lf 3473791))) (node (node (node (lf 335889) (lf 963872583764852794) (lf 335889) (lf 335889)) (node (lf 131953274978448) (lf 9298239977124063477814) (lf 131953274978448) (lf 131953274978448)) (node (lf 48933972369429) (lf 7674701301061115166742) (lf 48933972369429) (lf 48933972369429)) (lf 8121147447)) (node (node (lf 11879456909) (lf 1135033558995271782) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124557991190806554) (lf 131949449314388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 696397) (lf 1153022670682914852) (lf 696397) (lf 696397)) (lf 3178761)) (node (node (lf 12684894363) (lf 119860458373196) (lf 12684894363) (lf 12684894363)) (node (lf 55531042086981) (lf 1022431475628900388) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 7969930289725995352120) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 15637749925) (lf 963864886311043116) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 7674566188674247294990) (lf 44535388921869) (lf 44535388921869)) (lf 7449927727) (lf 1089620))) (node (node (node (lf 1646761) (lf 1135019265344110668) (lf 1646761) (lf 1646761)) (node (lf 11363464596172407341076) (lf 981886981401952314) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 119311441748167) (lf 7969741125347505913888) (lf 119311441748167) (lf 119311441748167)) (lf 13872496543863466033208)) (node (node (lf 14161207443) (lf 113261241024556) (lf 14161207443) (lf 14161207443)) (node (lf 499757) (lf 1144034160576233562) (lf 499757) (lf 499757)) (node (lf 1144036915530088654) (lf 7674701309857208188966) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3195157)) (node (node (lf 270353) (lf 16107044948) (lf 270353) (lf 270353)) (node (lf 98531217821732469624815622) (lf 1022420481854636088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 1153035866433257532) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391851)) (node (node (lf 33538124898341) (lf 100063611633710) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062962225558880396) (lf 8191327224318187470862) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303419363537) (lf 17046757502)))) (node (node (node (node (lf 1204359) (lf 113258757996590) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 1026938369496236078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125265038) (lf 7010591491709087449108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023669)) (node (node (lf 81000834017446539126980612) (lf 8053751815) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642841239) (lf 9371981929517390020684) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401673) (lf 7969840204539308245024) (lf 5973401673) (lf 5973401673)) (lf 2089087)) (node (node (lf 5972893719) (lf 16912449582) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866551) (lf 140754333843470) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 7674701315354766327856) (lf 1859779) (lf 1859779)) (lf 3375405)) (node (node (lf 56628540203047) (lf 15436021862) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 1022439174357893188) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 8191327260602071187536) (lf 2056363) (lf 2056363)) (lf 3187075))) (node (node (node (lf 1351813) (lf 100064618512438) (lf 1351813) (lf 1351813)) (node (lf 3288719405) (lf 8043618185729653817398) (lf 3288719405) (lf 3288719405)) (node (lf 1080978823360118928) (lf 1153040261795479572) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8121131093)) (node (node (lf 5435957263) (lf 1080989263955099748) (lf 5435957263) (lf 5435957263)) (node (lf 8120639513) (lf 119854821228628) (lf 8120639513) (lf 8120639513)) (node (lf 122610245001371) (lf 8560262115688654241824) (lf 122610245001371) (lf 122610245001371)) (lf 9408965512754617893054)) (node (node (lf 14564139161) (lf 12482936890) (lf 14564139161) (lf 14564139161)) (node (lf 1441185969646010416) (lf 1022421579755667488) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892455) (lf 7969840217733447778360) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 3288670245) (lf 837764096744439852) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 1153018271025725452) (lf 13893214411) (lf 13893214411)) (lf 15906676941) (lf 125353386082309))) (node (node (node (lf 1253511) (lf 102263642062906) (lf 1253511) (lf 1253511)) (node (lf 483379) (lf 9372080996614564446262) (lf 483379) (lf 483379)) (node (lf 5973385237) (lf 1153035863883120662) (lf 5973385237) (lf 5973385237)) (lf 7986798679)) (node (node (lf 14027202705) (lf 1144040758250029158) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150620029098) (lf 1144052852273938516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1153025969217847332) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 10805747853) (lf 138552156323916) (lf 10805747853) (lf 10805747853)) (node (lf 125907840344261) (lf 1022418281623388198) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755017) (lf 8560262128882793775160) (lf 66527500755017) (lf 66527500755017)) (lf 3244369)) (node (node (lf 1400875) (lf 9298140892434703007788) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 1153012773601722382) (lf 5436448781) (lf 5436448781)) (lf 16175194343) (lf 14630821978))) (node (node (node (lf 1812045835) (lf 963883579015348302) (lf 1812045835) (lf 1812045835)) (node (lf 11363716799950965997588) (lf 9372026955618059157562) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 122610110881943) (lf 7010555469509138186272) (lf 122610110881943) (lf 122610110881943)) (lf 1040507)) (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 1144039658134372452) (lf 12685107373) (lf 12685107373)) (node (lf 139652943757518) (lf 7969930279830390702118) (lf 139652943757518) (lf 139652943757518)) (lf 3162391)) (node (node (lf 11208532131) (lf 119861129461846) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 972878681226281016) (lf 127007486173379) (lf 127007486173379)) (node (lf 893027) (lf 1153049060572987452) (lf 893027) (lf 893027)) (lf 3408241)) (node (node (lf 90673421238059478307651596) (lf 1144016568389681198) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784583) (lf 6789077440436839301140) (lf 52232238784583) (lf 52232238784583)) (lf 141303419314385) (lf 837764097616855084)))) (node (node (node (node (lf 1335435) (lf 126452763508782) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1026940568519524398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965263) (lf 1153022669609173012) (lf 7583965263) (lf 7583965263)) (lf 2023651)) (node (node (lf 11611021453) (lf 1026938371845161046) (lf 11611021453) (lf 11611021453)) (node (lf 7010591510958326464662) (lf 1080977167783460942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 7674701306558673305632) (lf 8120901705) (lf 8120901705)) (lf 14093884496544365527102)) (node (node (lf 3825475609) (lf 113261912113206) (lf 3825475609) (lf 3825475609)) (node (lf 17047216314) (lf 1022420479438716948) (lf 17047216314) (lf 17047216314)) (node (lf 59930162274341) (lf 8191237171017337569328) (lf 59930162274341) (lf 59930162274341)) (lf 3457327)) (node (node (lf 88859811120685952419553286) (lf 16912449656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 1044959921408114758) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1153043564356943952) (lf 8389533805) (lf 8389533805)) (lf 3416479))) (node (node (node (lf 188423) (lf 100064618807350) (lf 188423) (lf 188423)) (node (lf 7583703057) (lf 1144014369366638646) (lf 7583703057) (lf 7583703057)) (node (lf 5839167571) (lf 1153009475603660822) (lf 5839167571) (lf 5839167571)) (lf 1024117)) (node (node (lf 3288604689) (lf 1144039658738401380) (lf 3288604689) (lf 3288604689)) (node (lf 101717040758936) (lf 1080989262411497556) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126020317460381850) (lf 1153012775078117412) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 141304291885296)) (node (node (lf 12550627475) (lf 126456320278586) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 1022435873407041568) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 7305766438277950718008) (lf 131407277777063) (lf 131407277777063)) (lf 3350935)) (node (node (lf 7046832169) (lf 963864884029325356) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1153029266142167052) (lf 13893198019) (lf 13893198019)) (lf 15906480301) (lf 1105966))) (node (node (node (lf 1253509) (lf 927853682484691020) (lf 1253509) (lf 1253509)) (node (lf 12282388643) (lf 9298077849736501100602) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721043) (lf 7969786158045244817434) (lf 52232775721043) (lf 52232775721043)) (lf 17114783959)) (node (node (lf 1812127763) (lf 138547525812344) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 9372081014206750490710) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376054863) (lf 1153040262869221412) (lf 6376054863) (lf 6376054863)) (lf 3244301)) (node (node (lf 846764701211852940) (lf 119860592590926) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1026932878448541828) (lf 1022435873809694758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 7674701321951836094524) (lf 66527500738601) (lf 66527500738601)) (lf 3391845)) (node (node (lf 3959775243) (lf 9371981911925203976236) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 1153018271159943182) (lf 112713566560397) (lf 112713566560397)) (lf 16040911055) (lf 15436144742))) (node (node (node (lf 10403029131) (lf 113258758340686) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 1026932871938080844) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 8191147090228696973344) (lf 122609976533143) (lf 122609976533143)) (lf 2089211)) (node (node (lf 10256632912558071889926) (lf 138550008840236) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 138551150198956) (lf 9372081023002843512934) (lf 138551150198956) (lf 138551150198956)) (node (lf 6376071249) (lf 6936804530807277813808) (lf 6376071249) (lf 6376071249)) (lf 3293463)) (node (node (lf 1351717) (lf 125358956118106) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 140752723574840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 8191291221909447508030) (lf 909355) (lf 909355)) (lf 3359091)) (node (node (lf 97318390292621) (lf 1135019264605519918) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 6936696429023057936404) (lf 52232104501263) (lf 52232104501263)) (lf 9445818464107210014928) (lf 1035922479140667397))))))
set_option maxRecDepth 524288 in
private def p22165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c16e4dcf8cea373a29ac5130a691a5633e86948d2719f4349468f8cfa1a3a346c67d0d193b1601b8ec49ce31a047384e418092390276fc3351979022605480870112166a517c555056235724f0cd311a5a19a468549ab93c208ec11e89aa93c328bc11b89e09dbb0e0428b83490c5d3b6e31780f5011d3b6622384490051023e2ca8593011e38da76bcc9d1a7a0cd468a4ed582d2058c03f80a29da7172c29e4ed1868e0dfa767c08901553b362d4818303e93b2e6ad833519753b260f182f7029a0872763c13705713b1602c8019031d3b0e0238049055139662ed842b0c091e9e33a8e588b9f14442e78659032e14f239ac6750f4d1b3636687349d8318ec2d286878cea1a1a75fc7290e371df438d4ebd99aa30a41358d3c9d77078c10f4eb983ba39f26e3c1dd1b8d385618b8eaa8f4f1a1c70a87a69cb3396439a4eb78f4a1b2c19b4eb383063aca75ac25704e13a067408eb09d6716a4287864105de095415685230ec709c43b1877d0e511d860ed82e51cf91c663b087910e313ac612a82ad05051e0e3c8843d0f052a9655280529d5f014c55280989d5b017403082469d5717643584ea98bae1522753cde10e813a9617b821e9d3b1df43b1453b8b9614ea369c7890da6014a3abc75700a52b6e09480708def1e5c37b4ab982663a723c0c79f0f02185236ac6d500a51bbe3cc86ee954b1b743684aa381b60402550c4d909b613745514a9395262b6c26f8aa4952713842718aa0950f2a4c26184c5150d2a4e54984cf15713a8e09581088e631e443984ea18f221e0e3c186148e4b1e7c39246e58f2e1b9236ec7990db93a7e09a8e9d81a601c274dc0d500e13a662638ab08dab1b5407c87730de11d5e36987890ead3a5e12280709d2b0744123470b8f121c2a749c8bd117e01c2748c0cb00e136d66da83369d1f04dc0384e8d9ce212fc2cd844d08960794745c1e100513a2606a817100da10e26e0c2f71b813a1e132826307793a1633f865d0bba1ac2246c67b06221232741c0d302e11cf63a5873c9d031ccc3b4c77d0ed1387633d83111c391e9e3d387350d3719dc34d8611058d39fe6f0879a9cfb19ec1818e1c9cf7035c21d8e7980de094273bc2fb0d061a4a73ac6830d1e187416b4e738ca2172c34c4e718b2618a425f4e6f86d214ea736c5510bd139ae2b58e6983a20b0a733c42b082539961d480709c7f1a0c6d782dd1b62098c1328e3e9cc716bc36047038f2e1c0a708ce1100a536be341859903ce07a46d745438a8615ba366c6cd0e2d39862d885fe8ee3171434c45838ee2160a72fc5d90d5d397632f86ae9cb719d4329869c9c7b1a0c316826304ca38f4260479d8d0612ec31682de8d931b243ce4e598d9a1e6c3434e558b7e395272bc1e305ee3956050821c8d3f19dc34f4e538ba21a7a16dc68305b5129e2ec86b489471e743cf8742891b195434e424d894601b42534249849a019c1244487891a18842434e5187860efc0144e4f86f6106420780cb0151393633b86510b961a6a725c5150bbe0dec331854c9c930edc7184e478d721ac2722c1c9038614c23b6c6cd0eda160a721c5830f361ea43b64e418a2a14640d24e3f878e38f61e28028877b0ef41dc80289c770be42de82189c7308f42f447678ece1eb271bc5170a3200a271ac79d0f3e1dda719cdb30ee938c62df8dfa9c5f19dc34d4e2d847a17aa715c5b70b3538a628986450b6a14c2713c5130b7237ea712c0a10435388e70a87a68ecf1e443b34e2183ba08c215ec2bd0b05387e050821e9c3b096c1634e1b874e12b234cc6770d31386620f85ea9c2f077411d82309c2b1ea43cd471f8efa1c7a709c0e301f5068e02481a29c231dcc36a4e0f84c218bc07782a28a7f012429f81a49c1b00dc0e18177031d382e22284ba81cf03a4073862e9c13382463981c1190138260de81bf191d381e01a812f00e137d62a183a31be938160bb818a9c0705dc0c64dff9bfe32a41c88cb09c03102c1a3837c9bff0e641ca8ca69bfb0e741cf83e69bf71a0c0f1859a9beb01246fa4df98092071c03844b7896e166a6fbc3bb0b3537d60d38027070137ce1cf8405087137c665e85e5196537be1d685f70ae137b609981709bd701240e281a89bd319f42da86450d1d379e1d680709bcb1e6c36687350efe0b1c2c086148aef15dc2bd8615058e1e0c3c887389bc701942524de18f521cd221bc67704b619541678dcd0d3510ce2198069086d36b66d684c09b8b143c32085a91b89377e33e85bd05fa1b043494ddd8b7a376e33e82fd0d2914be289852e85b70b6416d861d0b161a526ecc6fb0f121ba26ebc6670c5d375634083bb097d1d2633e85bb07761a5430d84be8d971b2c3a44dd38d02111427383c109713746340844509ce0f042604dcf8c7e16ac17a86869b9319dc6e747378cee3724366879b1b861cdc36487ab1b9f1a7434f860b0aea1a1a6e1c2c90c1a370a6e6c7ab1b971e7c39b4dc98cee1cd43d382c90c221a726e3c257058d37160c185249b870b2c2bd86869b83078c16d4dbf84ba0c826dec49d0cdd1dbe2c187ab057b1e7c3b742bb857a01ac15d4dbb893219346dcc639056a19ba6dbc2370ba60c3419b869b1b6b1d046d9c7a90f4d36c625f862d05b936be25f8dad889611340144dab868e0e126d4c6610d6d15ae032806b04a115a62b4806f0ad5) (ReplayFast.packedGroup 6 0xeac21c80d509fa320a7dac5011d12320a7d9c0d708723ec6037824e87c7167c31f82f10d0d0f762c4859904310a9e1ee83e30b350a7e1538623053d3dfe0628f7e81e303c43174faf81b603e27d6c529031d0a4e295857285170a4c145862e8de31bc407c4fab8a560d727d4c0dd01f13e9e7cf80969f4b101423f837c9f47036c7d0c0f90dda1bdc3be4f9980ea3e627cfc6dd0dcd3e7603284349f370dec21585709f33029c7cc86e68e0f037c09e81010df61c1a7ccc6dd01293e5e03b80931f2b04f438186da9f2701f406280aa8d3736cc6f0869a9f231d0c3a08dcb1b661a6a7c7c62b0c3e0a92307c60f0c263e367178f8b9b9a0b1a7c4c1cb031d3e1e0e6818c9f0b095415682709f07034c6f64e65807239927c0c52b06c126e617782e313713dfe03e80a29efb13442638ab29ef735c46b58503192d3de636b878a9eef18441634f7581be03fa7b9c0b5016631ea7b8c12f05853dbe03c80a6979b030405b8bcc980f00b4018802f180d3db65ce8b5f0a722ea27b5c45701f13da6147812905813d9e31c864315a93d9603282c28ecf194472687670a7508ce0ee82329ec701b41604f618e9e1eb27afc20703193d7606482469eb7187416e4f598bbe06842a64f5784ba0a8a7aac1bb1c210b6612e831705b11bc637086f09ea7095c17182c89ea301941274f4f8c921a727a6c0eb02153d2e0f182f705ad3d2633083170d611e4617387909e8f177c331837b0a8d3d161d785729e87060c32085229e83097c0d24f3f8172026279ec18304e13cee158866e9e7339442cd4f378cc618ba79ac3b71e1f177c7874f33824a042255cc5d515713cc60378f2f80d612b2796c59904393cae12d82c89e5304ac0874f27826a12b4792c06902e13c8e11b83369e4304cc1604f1f80ca10ea775c2f71dd53c7609381089c7f051c71f4f1b87763c2a78cc1471ba93c5e17281db05953c563a787389e27078c16b4f118b7e02841f847578eae109a16dc2fb05b53c3e1bd840e9e1b19742ee86ae9e1716fc05083ec9e1316ac17986869e0f388c343417b82f6062a782c34306f93c0e3438e7f05913c062ee865d0a9a151c0e485729dff07240d14efd86a21cfc0294efb8b6a19143464ef98112104a3c4c7890cd61d463a8878a86af16dc1ab852e9dcb16d47724ef7810a02a277ac6c90f193bce09b84aa9de304dc2564eef83aa15b2776c6350aa619b2775c1e305b93ba60e882b89b8f095c16445a78aa6169c6e34ee7849a368a3c3c1c103661e1a772c6450a5d3b8e04280aa9da712646c84eaf819602b2746c5e11cb939be2dd86929c9f11cc2554e478b761a3270fc1cb0325385631b849d0cd538162438485089204226e3c34f0a41370e24c866a9b6f07741674db183a615c26d6c5e10d5d2ae60ec85828823163c2084aa399f614e46c847a98bbe393a3cfc02b1d5d1e663408e8c8113011404447978d0236b22bcc0371c0915de2bc85768f2319d46e1478f8cee36da3c4c6571cdd1a0e3418db0886f0c4421b47878a223b4a3c2c67f1c291dfe33d8dc68efb00fc551453b8a2214ea3bdc1d115711dce2df8e1e8ecb19fc72342cb8cf60b2a290c50f0a410616017818486a300c41a840978056025a049c02b012502560158094813300ac04c4103807e040a080c03f020103fe01f80fe814b00f405240a7807a029a0cdc04103350676020819c833301040cc435380620d4a0cfc041033d03e601680f886db010c1b6436f80860dba1b5c04306d51a7633b869c8a7b144429e475f8f3e1d7a36bc7a90dad1d463d487648e5b1ea4396400b8ee6002a370c7730dc11bae3b986ea8e9b1dcc3a8474b8f121d32389c7890e251bee3c486fa8e571d2c395471d8e961c722c1c77d0b051dae3be877a8e9f1e443c747278f221c9a39fc73f0e9d1d4e39f87528eb71d6c3b547218eb61c8238ac75b0e291c363ad870c8d8b1e6436247058f321c12387c7970e1d18563c386148db31e1430a46d78efe1852029c6d900a51b4636b80528d9f1b4402946c78d9e014a005c6c700151b16362800a9ca719dc72942c78cf60b1a167c67b059d0b2633d82c8859b19ec16646a18cee1a82291c50f0a45149628785249da3012c7684ecf808a3b3a751c0471d453aae33f8eaa9d5314547544e598b62396272bc5bf1cad37063418dc0894f19fc2534e5f8cfe397a72ec67f1cb914fe0e2853e9dc3070c0d14e458a263912709c0351c2538ee0f18e3a9c171a047054e0180963802701c1c31c0537d60e48df49bdf07546f741a5809206920d3c049034d06ae02481aa8703012c1c0438580960e121bfc04b06fd0df6025837c8707012c1c14dab809636aa359c67f0d651ac633f86b08d6b19fc35a46af8cfe1aba35bc67f0d6d36a633f8da8835301240d4418d806e063225ec681097912ee34084ba85bf1a0c16f44c18d02130225cc681097112fe34084be8d2319f4348434b8a2e0d2a2a6c5150a99042e023810a821b011c086410f808e043a056c045015902a602280a88157011405540a38066028a07dc03501f5042602381088a63144c29845338a2614ca2a5c5150a95152628a85488a8f14542a3418b806e062a0c9c0370325063e01b818e832300dc0c8435b80720d6a1acc03906b10d7e01c835e86bb00e41ae436180720d8216bc68305ad0b6634182d885bb)) (q (ReplayFast.packedGroup 6 0xcda5e2c1db058d2ee6332862e975b075416049ef93de1eba3afc75f0eed2c3e2ac8add8a4628243364a2f8ab21482504c75f0f19281e09a89f981aa05c24f7c76b0bd127b66d9869893c318fc175868693af11146ea49c193ae270426389c893af130c26889d6934b08bc0cc473f81de03b431743f18b0a163c1f543e987e216241f446f587120d0407c86f506a11c8600080948e0304a40e38291057d17b62c5859907d910961d6843b0bea17b42cd44178b5a15ba208c7530e0109062088416847f177435b420d8da21c841204097934a025c106806d00de08fc69782c31d95100e2858da2847f083403780690bc6093a106c9a5012e32ec11f8f0d0bc608346cf850b1b4610942558fc500d60194619420d934a025c65d816f02da08fc78685e30e7e34bc4f480d71b620f2c21c8da71b5a19846f58cfd049e01ac2558da30736100c0da8041175a178c3cf820d17891cfe4d28097197605bc11d823d1d9627e433082ba8dcf0d44371c73f0dc510963738570812f08fc04b823b13c213f421289a51e1a178c50384ab00d604dc09581a90ae2324461f8c71197a09fc4f7855513d9281e27c8cb893c319846d689e093f3178c6d684391f4e10ca212c097134a08fc21289f90a0614041268d9a93c3278448449f9996637c427f83af19711096517839f075a0eac037806d012e08ec4d2823f084a27e433082c1140e0cd47da4a079972118c65549f9875a0eac7868dad140e27e45044aa380de3d8a212cf0d140610946d64a2f812e08ec11f89e189be2432212c06f00da198416089e0812f26942f18097083e28bc04b83f3047e3c342f18383084a10e406b80cb1a460ffc5ef4425812e107c4d284fd1965025e4d2823f0bc6025c1e58421145e10946598d290a02366c2ad84a4884b27a42124a2f80d201bc1278c831a5214041d58d2c93d3035c21d4425990634a4280843b1bc634b204bc9a5047e178c04b84fd08491c2e5518da4884b320c0678425196613fc65c824f00de1b9e03584a4884b2d14106c0cf0cfe09241278fb303fe01bc2f082a70875025e4d2823f1e1a178c04b80af02de10946418bb3196602c45e9824f1f6601bc03581d3038a074420384ab197a31c46488cab13d232e204bc9a50bc628bc10684fd1766025c5e9455b80d63d4204bc075014e1b9c36e8097080707b4124420d934a19fc2f180c90492093c0e8855b17722ecc58783310a062eec5e1820d03fa3ecc20185e10b35156e06485e3049e07440e281cb03a606b412481ed134a026436f855b197a31ac6388c910e161c4c0ba8fba8ab703242f1824f00d601bc11f816d0a0614042ad8fb3094a366a2adc02b01923c342f18dad0cc237ac124824f03da01bc03581ad03a6072c04c84ab19be1b7c67d8da502ea1c2c02081850ab61b4a517c9a5047e320c280824d1a5927f637a80f893d3118c334853915b926964d28a2f13d227f2517c23f049927f64d2823f0bc628bc4fe806900de0ebc7e28c33849e34ba517c9a5145d27a627d89e8945f367c2828da294170e8c1c149f9893215546d249e989f2366a4d2c23f1e1a27e42f08dad0d6a187c33089a4937f27a424e8499137d27a64e38493139d26962f189a5047627a406a8a0b13fa05c40358133024e06a46ac8c5919f609fc4814a0b81aa01b40b849e981aa178c505843b00da01bc1d682c113d1282e06a85e30852282c7de8570941703547de8f2113d3278424c8493141d27864f48a19145e28724d2c0d513c2269421d49e180da01bc1d6839f07560b040d4824f1a62348c69689e119ca34bc29c846315b9269621483b7134a09247188318934b27f44d28d2e8deb1cfc37a49fd826a12aa4fcc5e31d11269627c8d2c8847163c2c283ee847f178c7468e251d123894211823d047e08ec11a8e5d0b1e16442c28e8d134a23a46cf89f909b627f410e8bc3029e05646328c3301ba3e5a4fec15b0142053434984bd144e134c4fe49f99f82087405089f90d26134c5054fc185fa282c78584d313f12696211823d047639742c78e8d083e10844d28f0b13f13ede6f087418e820ce2712c4231cba16442c28e8d1f6e3f0c7128fc103aa13f47e2cd9f0bca369a712c23d047608d46598df1083e10840e789a51c4a27e27e1cfb708463c342f18fc3196632ec6f884ff19720ebc2b84fc39f6e13f42848d9e9f830cd46a985031d953ede211823d047e08ec32f86b31d1a178c21983cb1f7e3edc7e08439019603445e98bb300ea025c36d86e501493f0665d83ad073e0eac65e84851972121c2228f69192219a451284db14113efe037806708713ede21183351d1a178c219823d047e08ec32f86b31f4e10e41cf83ab090e3da47658fb58a0235627d3c0d11f6e3ed403a8fa69f6f032c27e8bf29f6b03441e580a50dce1b7404c8fa789fa2f12211ce8d0bc6108c2198fb3079634bc7da8d2d075610e405780cb01a22f7c5db8075012a1b6c3728fb70149108e2f18fa708463efc65d84fb19653efe069824f1f7b01ac0b84fbb830a1544156819c9f4f34bc27d8d288847108c69785031a51108e0b785e3049207b47d3824f035a07440e284fd08453ee61c786d2884707b40b7816d1b3e356c67e842108460cc4020879f1aea082c5e24fa7819e032427e8d9f178a2fcc20f842100ea3e9c0534fb78476178c7d98fb51a5a) (q (ReplayFast.packedGroup 6 0xf5c7cc5075873e101c1be4f93881a3e4a7d0c4571f4141ce29c819ea0e311dc1264e4f874204d4727506f80ee02f4552905aa0db17d42b95031826a12b2110c3af2061085e10b858b044141ae1d784aca0d311741264dd99bb203fa818c13520612ee601181a3034a09845dc506788723432832c3a906b9418e1d18380a0c306b4161434386860e741ac505f87c210d282ec3a70949416e05e83d50129416603b8094a0af197c276902ca0ab07540385053826a031c0b85051895e13c2827c0750162029a826c3a106f91fb63f787ed00e1412e0ea82c2a0930eac2554fb980863ee2823c00f002e01c2822c00d002a01c2821c3db012941060328069095940fe1d580d5086940f61a2835aa077010c1a08efca07307542b74fa98bbe1522041c1191f51020604080830b3540ce23b9032a06f0eac095847709493eae1d48faa8af3070c2bc46d5805a1b5281ac02d023a0e5c36a503382563d32818c033019a01c2817c3ab087540b62f086b6a0570b8c182877e9d1b18cc343469b860e076c34d4a8789da3a3253ed02b150e13442698a7ca057131c543502981ba409e22d86f4a04b119c080429387520a4a811c5291c194086095847702153d56013802306ba01b407d447b805e045c01f839b1ea903be23d80ef02153a8e0758ea2a03f007c054501d881a3b8a7d1c1111f45406e03280690951406621c8435202f16c41f74de781ae379a80ac0790149404e322818e9657119c5954085810a38da58ec04700923e3a48dc91b128e0c0c498491b860e0c2c48d4b1b96362d245b7826d163940466d9869ca01f2c6408e8b3e9bb716f430c8ddaa01b155455e500b80b6015c256488b8a26145444c888b0aa6223a804c11101b603fa803c8b31c9a22fa802c13720070eac2564ff59fea2e641c88ba6a00317e42b441218242046459140c5818a3ffe03e80a89ffb00dc019821e9ff702e47fcc07701253fde28985191f112c7e09884ac96373fdc58f826716353fde134826b16953fd61cc839517253fce5d3850b17513fc66f185e89d0317947404fcd87423f327f7c137074212b27f6c5fb1ddd3fae2c1873b05993d960338f64959301b403782c295032b042a88ac894ff2a14540855314fd3fa60588e109fcf144c28a81d50ade01b41614b698a2614645b44fe59bc21c8a7f1c40706fd3f8628e8b389fbf044c0804fdd8252187c31485150a2e122c244840506fd3f6e5d5866916fd3f6635586c09faf3f547e5cfcb167d3f56284850717493f4e2898519039e063a7e8c4091f253f3e289851706b93f3628a851708e60e02740c2270419173e32c83090b9e065c7404fcb8a0a2cf203fc03500fd3f265a98b2504d62dea7d2c3a501a20f8421d4e5f96f60cd45b34e13969214745ba4e0f81a210d26fac70f0d8d2da60e6818e962f2d145bf833516d12c560e281a480ff039403f8e3691471ae472f4897875a17ec3dac0d70871150e17e852d8c8a1a52293c145028200a216bc5c50c9238ba160c3a30a8503b601f8bc900862fa4076829d17e103b61318bc700822f5c160829117c603b40218be90a4e11645f3839d05ad149e0208bd704d62f54706852917ea19a444b42d784c62f1c07680430a4e2fa2160c0ed00862fa4160847917e20b5c1318bc70f6a2f9c293c3430a8a149c2968bf48f6b098c5e382d700862fa4160847917e211fc5f9804117ae11643da80470a0213fc5e98bed024e03540388df903862f8c1358bd48a8707242a1454586860d7216bc04317d20b0423c8bf108fe2fcc1cf84ff17d90b060208bd700862fa46fa8bf505ae2fc42a2806d00de0e740868be701c62f1c22c88970cd20b045f1454585ae2fc40218be900822f5c6fa8bf50a8a04340948be30cd2225c24988a28a8b00940718bc70a5b03b40208bd70e022f8c334889708b209ac5f38bd50a5a0d7216bc04317d204ac14c40ed80862fa4076829d825611e414cc3a1095103b616b8bd3024e01045eb804317d22c5c58a829901da151439f810881db01045eb804317d22c5c58a8f1d004a008c07681a708fa01bc1c0429985ae2f4c093804117ae010c5f48b17162a0a6c14e82990522383c23e810a8907176c12742d785ae2fc223ec47d090618ba1a4c1c7034d0b5e0208bd700862fa458b8b150a1614045f68bf3073e10147d2847f0706009401383490a8a18bc14c810d00d6068a131c1251c25079e13181e705ad3bfe2a68eff0a8d3f1e29a81cf0a5d38f62df821e945f18d4517475b819e035c1f546f3818e3bda2b0c5610eb61bca3cbc62d1c7907a62cc81e703d21e5a7e2c3171b513f0e09982c29f830edc2158f0e93db27b43c54fbd877612e27ddc1cd03253ed637587088c133c1c34c46078c1216143034fa7855e35627cbc62d096a36bc16f4ef59dea19aa7b1c4e90d6d3d466f185e69e4331ec64f832919111e262e385110aaa1e22765cef50cdd38f626083c71c793ad622284849d4f0dec33184849c731cf43d88e2e9c631ae43474add8b520ad40c18adc9c4b15442e18cfc9bd738bc2bf82c6889f1c9c3a78ea104e6113c3374de38e9e1de26d8c23d03e9369e15a8eb49b4b097416b4cfd8b4638e267dc5590bd133962b185d70bfd32f62ec8e5c8db3160c36c4cab9ec238ba638c1cf032531ae1d4836098cb095436b4c3f85620c0c3b08c339d4e) (ReplayFast.packedGroup 6 0x253e261894ea26b04d483551338b9217aa898c039006e14d2291c2ef0a453cee3278f3a9de32b247784ff1847617247f841f78b563c2411b81d903ee1e8a791c553152d37961848f2289ab1354480465b825239a226ac2371231132e26a84cb152915de17386750606096c32d85771bca1a1a897c5df0a8d184e2c08613058d12f61e084bca25b00cc01a8160a2570e643695129863e0a8a893c2ad066d4496024804b0a99244e48988fa93a7274c11b8a22922708dc489512382ee0a92890c17703493ad632f8eb48a5f16dc2974da5862e369288fc7611e2a4282795c3031e55352617182b50606352419b511d8a2217342c150d78b9a1db27e3c02706aa3f1a130c2610051369e0ed82e303ea3afc6d34cfda1ae33f2878c63721e1442631b911d04e6115c22d91090ce5447631b87290e563a743ca8a2f08aa19ca88dc2e31b4d44661ae83e8a22f04e425e4c9b865e0cd464d511580da1846035857283ef1c6c0fb45238b46060c2ac8b0f0a4618443b145e78b3a15642f34c3385ca30cc5e250d98a9e4282864c2e3219143062e1855521b13fc62ce85591fe24302889c1dd047630cc16345498bba19742a44d498c9e0b8c12b82b50cf61d143a1844f1b96160473e444f8c6e113a60ccd49183144462c48599043d443e11e8c3ea21b08f419d510b806e00cc10b5109941228ba7c4c50f0cf6096c7c45107832a1522882c3b707d933ee2ce8cfaa20725141828916a20300940a440f181e205226fbc5b11bed43fe094904aa1fb198c75450fb819e028a6a4c45708b6352260ec99d0476245a60ccc1908aa307268fcd2b08aa347a29ec1970a79294e15a82ad14a5317662e84b11a0d43e625d84bd0c5a166416e50a385de0ad467f4d338c4213021f2c999125e065c48b43df87be0f942cd4d018a2219640cb90a2961f16745874c879a6634041998c869f13193c7bc8f8886bf1cb43c54345868a0d7a87bc3a706b943d62e485e8a1e70d141ac50f18c9a125433750e18a9e05fc2984a31946243844f150ef856a0ab452a50ed826203ea844c2ef211143ae0e381a49c4b01bc254475f8b3a1544712875f1e853be62c885950b323be2874c12b021528c611e8237146143968728329065631f2873c55515e54396682832d1915438e69b8327191515962b281cb0a611e763ce85990979438611d89aca1bf15c429850dd9f8e01bc1d4818b0a6136966d285911b511d464978309122d14f632585c30aaa14f43a8866ca1b7168c0fb50d999fa378c85050d79bc619aa846c63721191e5e0f4879705bd3f1e29a8fc7031527be11d89ee9e07038c08542cb9d821e6c6f08db30c76169478182cb0c2215fc71743c78b4a18ec29143c5878a149c25d84bd089a0f1c01443c588960f1425c50d587760284869c5bf07dd43462d981e304313fae33d8feaa19f07542b949ef8b8a167416b855913dd3f961718183178a3f946d350c785c6167486386cd17894336177823703b23b32865cf490b2242da864c2ad060634ca863c18303b636c2862c2e70d0e1e6c6f083070caa39f42bf8f06a15f1e6c2bf90aea187078c6d24e6d847639b2860c6411f1315648504e3d8b7e38f47c4821ca17f16a43208559214228247a14e758b7a078c73a471d8e3a1e92783cf071c5d2f1612b82e9178940362ac900ca1430abc327866ca0770974850476f8cee1dba3c4c3892075195e32b878895bb190456e4f9b87463e6a76ec04b1db9387632a8e1ca16b0b8c85a46e387221b8a34dc2e50d3541ce0da9072977339045dc5077816e41da307c57d0c1d42f612d90bca16716bc8594e9b808e3a6a848c2fd2121409608b90249f3302c47cc4eed8c963bb22a1c5b70a851d2e0e7874a9f5b073c7d65049826a4122149c1cf052528be2ce8a2e9ee716d42a1412f825e03ea672c5ad19c93d663328f589ebf072c7af4bcd816e3dca3c3c0c317991e1632887868efb04443be453b8ca214ea3b2c5d90ec91516330878481db00f4076439d873a1512782c3a71f9d08fe32e823e9dc30e747824e3982ee3b82701c0371c0538761888e391c3942f60ed8311058d42ee2b186c08edf14443b78e4ca1730b8c11d90b4a16f0c5c6d24e87877a3a1c09f82dc9b4f18e46d34e8b8142144c1dd879907de166c0a0814506aa3a2a85ac305186640aa859c2fd0d721a4a858c2fd0d2542be6f082c6a15b0eec25e45758aea15ec7c650ab8cca1532747c1d11d1d42a61ad80210145429e0e5818aa14b0eb42fd81d30ae5428e3c0872f050542867758246a13f0e7c20283828dc702f41ea83530dc602627c0c17503093b8e06584091dc53dae1d48f808e9714ac0c7435181ba04747b5400380621d2c369800306a142761139014a13716142c8821888df11bc1264de783a6379a045c08d0116166a74dc1271d35426632f8eaa987f0b9461f50979dd637ec84ac143027e38da849c0c9011138d671a85ea9bb33dbc06f8dd88a5b16d429650919e9616f430e8694a11f111427484b8a11b195c24a87889b1f077421b4bef97de365c1fc8d8ea117175c2a350898306330a7d7c1111f5d421e23f810a86870d641a18345081d4216035806702e103c607980f0a1070f5c840c075210141ce1179072a10302c404a507f82ea066283cc7070df21b7483c507d875601c283dc3a100e141e62628094a0ef)))) (q (q (ReplayFast.packedGroup 6 0x29144a782c70226077c38340fd8c6e42fa070c2870c6e0614070848d09ae0c443278e2f0afa0c54726825b0986127427082d7056228148a0878b087a1cb414280fd144228541afc6631b1d0b5e070828709860614188864f0f050a1e21b81850622193c0708e2f0ba21704726848d05ae096c15882870c9e13742708ab31552450c331837b1562153431a8195153a0d7c141428789ba2ad20c2c1850c6e038424684d70622193c717857d0afe096c502849d0f1a45046e5843d059e04e425d4185886e0f0422f80e1091a135c188864f1c5e15fc0c286971cc618c4143443781c20c443278e2f0ba2256a143d117086d03863d6874f140a117c0c280e10d2e398a070c7ad0e620c4412d864f05620a0c14287ab1b960a1c3d886cb0e9e1c9c31890a11e760e6c0da811705c63d4c19b83390c2a09cc07080bf0da92ab6171827088bf09e434b82c506360c4434b86bd08bd2aae6a9850919212a7e31b8dbc940b127431b8f3a88bf09e422f49c58bb6104a4e1c4210b4217aa4dfc5db1e710a1e020803f050d1e0e71783150ba2281237fc639214110de188825b0cf60b3c21b91750e7215f43c1460f8e9e183a2b3c4e31ca5117e15d82b11a8d066e1588284830b061486282e10c9e096c7c68a110c9e18cc2b341858c720b84188825b0c9e183c3a787310e4e3e3415790a104e609c43378285050606d40ba8499137e117c3be86ff0e2a1c340cd8eed030926fe170831104b6193c3078731055e0a0c0ca874f214219bc24c872704e205fc2a790c50b5e456c54f82fd138626fc77690fd13892a7e0ed81831c3a2aac2e590fd1579117e170864f0622096c30a843d0c1e1d3c86281db217a387439e85c50b9617443d88ac7153e123479d84d708be12447538aac953b138426e8aa915662a7486c8f46a18b18dc17083110c9e096c24e913b0c1d363e1bd848e89cb174427286a08acf096c18890c4841307ec104859a81cb0394876454b8bae152a1b9c5670cc6175c1b985469223174c6c7490992123d1c4885187926a3d1c49f5185888a3ef2783c5751e0d3cde28a8f36a307005c8c14d3389d60f046998daca2cb175c8b25161a2c23a2a883c5dd0cba441a8c1c05701f50dd61ba834aa30312b42454315862a442279bc4451e6d45fe1dd91710c3612e28bac31104b612e425f84d7027245d434e517d8c2e1d928bdc1db1c3945e60cb87390e620a0a8bbc12b20d545962d691649d6b13a475a45a78c6e169a8bacdcd059d3a8e331837b1d4e3a8c24741a9839206a28b9c5150ad22eba38cc7191d9944be332912ea2e316ec34a516f9e8e06922a2c6b90a893e3618985d303ba3e328b6c4d70d3945ae6f0875ca2d33d8c2c7908ea2cf185c15251658ac618028b1c591043937ae6d98de11bd545862c88e54a1bf154c7a14fef89123fbc24750dd8316437486f515f818e02aa8aec1471dd5427605a909c84c3097c1304c6ba11e163c3c04b799ae635dc3348d3c96ef31ac1b083a50c051b5e5bc8b770dad456e3228530a2b3197c31751578b5e1ae43465155856a19243c75153a1ca350a8a8c039006a30628a4c6b91df51ace35991490d6d1a46348861b0c3a453e0a382dd0b3212fa7c4c1471ba130ce15a8c328947128c7c4514d89d640b28a5cde117893d8e32f8f62a293176436151479de234f2781c1251e05451618691088edf172c3b74e638d22398c34a51438ac63d1a30ac6770c2943162ba90c4a17f10fc85f4e2d8b4638b2808d0110f1542fe85f86138cf6372c30951098ba638ba750c14721591e3e177878e8b030c1c3248677056a095c1718581089e183e39c860e8c2b160430a8ea10e7a183e3d68dea8b03160430750db9ae6359c22c8c28a1af071412350c38a220ed486b474985f6051c3a450bf8f1a43c27d8c3bb211d39de0348fb09b5b13ac6d64e5d8b7639da6d7c1471b5d1e062748e5c8c27184c3c04fc58cc209747e283171d863e5a7f8c5b1085644127c4c2f31bc93cae21583b707d53c5621583b71e153ace2848d249bc70be48614a4585620c0c5228f3a9a9317847e24a458f2a1b2c19c494f9e563c5479d4451929e11445224b0f846e42d2522c4c31305114636185bb0c6e114432285430a5a0b8417d849d148a2c3c2d1823d03b60ad412b8da702fe14c42a786730f261e343ca871b1b961c9436590db059a09cc19e8091027203dc0b58160961f0ad485c84c313512916261893a946f450c79d49d1a0d63d1a228c6c308a228dc4e884c3056a42e450f49d18d8611444e88a37946e130c4bf4a37893a18dc2ac859d056a148c339879309861dac87a89f513d626a2517c13502e1148e15a852293d70bec0f190b688a31b0c4f5849d0986114452289d18ab20b8c12b82b52211114631b910f1e761e34392845113a20b8c6a48f8505fa028411a817f042d114631b8f3b0f263a747c48451145d27ae36185bb0c6e127426189eb0d2a0bec17e8a3714d642fc4da49eb8d122c3c52289eb0ab2167415a86731bc643d2587c97f0562193c2ac8ff11d662c3c4fa89a902fe078c3b94611a0d60ebc30851438f1631963278c64a28319ec12d864f1ef23cea89fc5dd0a8d43d611d90f4a27b0e9c1b04fb7860a0b8c15a8fb7205533f62e185550c9633f2899c23b226544ee3a78f3aa2730ad485c494f899e253a89bc2fb0a59) (q (ReplayFast.packedGroup 6 0x278a7eec8d30aa62382791cf2315353b762a7844f8b0e16342274e9393ca154c4ef4b6186020ce25aac54f0b0e278c2c6844f15f21af45b089e30a9e161c2c685ff16aa0bc45c54b5595322d5428e8b9b17470e947e74b6193c6153c2c3858d0d7a17fc0e885130a2a14645798e93174614e40d28b609d27144c45f88bd01ae074430f862b0c4a145430c839f1d263a3c7ee8edca1cf144c4c948e391ae154c4714b039d6e3b0257fd09505b92be6289851515f22bfc2a98b029fc3145428c8b151f1d39d67f08b309c872d4c0f88b0c9697164c2c38e42964f146428b8b2693c71b044f14af58b0e18640ad869493c7144c28a856913c62ebc28a8af4964f149c7384afb9cbe2d0a57acaf50ab2154457e4af58a2614548738af695d72d545bf826b164d2a662898519040a29de0e5818c93c72a6453b8aeb0d7e144c57a85191bb6278c0c882ef03060bec5a54aeb8a2614545754a998a26145454c8aeb8ad22baa54cca990d7e144c57a85191bb6278c0c8818316920ad44cd443783b6095c19a832b086e3b32575c51315ea14548bc8afa95332bac54c4b0184ae19040ed81831d9a3afc1384aa596722c1c59680b902322a92575c51315ea145457d899b0aa639d46ed8e6a9533144c57a851515f646242b4899b0aa6144c57a85930c5216542c38b6916a6060c4f18ddb04362c040508155097e2a642668aea9ceb1aec73a5189a312144c57a851515f6266c2a985691711462617282e713c6376c580408581d602128bcc99b0aa62eba59bcb7316c60cd459b51778bbe0dec8555175a0820eac21c5173875a3e2a748c3ab1d2145862d58e8c9baf14242838d9a9b2708dc11e882286870ea41a1487190e21e2a5f6c2611bad0ffe5f683ff1b192fce6cf8d9307f22fca8adc4cf1099453e32f8445222542f61e090bca28317841db84189ccf176c0258045076e399a89fc4d1109927de2e889f6a277177432e9124a263015c02d84a88803176c2c484010bfd445e012837c862b192c18a5113808e012c24750e18cce097c31750df822e1c1a799c0e31e6541ee025907aa1b304248c050c58b7a1a52861c1471b813a8e2228ea2a17f04a47a64f5b860e2f12366d02b0d9a433239ac2ed03b60c4c2e9873485f316f417c81e31eb61a5285ec5e10831183630686868c2b10fc3298614a163194435044b58c4212d435750af8bba06848554e43813a0fba3d3c50f0b4a390c76042cd8f4e0b32850c2e31f193e2e28a85130add1cd639a90a10c1a3e2a850ce2f0c161cd2849c59f0d0d423e0e7818ca0ab18fc251500d8bc61b02783c3070aea3c1c85786868f530edc3d44fc7927203f44914acf959e15327c2c4210b4244ca7bbce7f03bd359607e892e984b309422d8d649eb3130c4c34f2b927603f44924e618bb2398216ac2e71e5507a616a81e89b8719346e14eff8bae3bfa6d7c5b11b5d1cb60e2824e86c7153c1b1872c8a77154c29d4ea79e8e3a9c8bb835e9ea306e41e34df585820a920cfcdf5033d2426484890c9e87174c186869e9c47388c34f4f3986be0dec7878f59020e39422bfc69f0d3a15fc7bb44c189d60f040a384c09e6f15444cb42cb860e0b2a75cc5c50d3d379626889708947128c7844acf8746073c2b94ac7818e02a255fcabf159e154c5634a81a01a2a025c0c3c109d612e2078c08b01e12df6069825096e30eb482a4b6d856a18e43364a95893236e251ac4e10ee3194c3b849f78c921a624f3c23b067521c66d9914486e30dc412047958c06181c2d786bc82fb05f40d1472b80ea0292241c0c92126120c05647258c721c9c3a78f8521c21bfa227c6bd0c0109ce227827314421c942a782e10c6e0bec17e89bb10e23e143958795140921c60bf81831c5229d2392c2e10c6e0ac451090a10f2a1b2c17d82fd137637944fb444f89a21af413982e104f20aec5108a7b05ee279c12a82b10c9e2e045be844f0e8a379451a42738c6e09e415d82b1144209cc35e8b811a7a2df424e8a3705e2110453d88e511ce38fc5784273899e09ca229c2ef1a7909ce13c82bb144209cc530887110e60c442618a9484e728141588a2104f216ec34a861d098609cc1778f371d7109ce3c687250f16095431b8b7104e6114c5b64f378e92251a75cca7315a227626d7c3b708560f9a5b6cb6d18c90c466d7831095a30c847a54acd8856176c7304aa5954a3fea557c0db0da9288651080e11ecd2886158830301c2096c07e864f14260b8c8898eb914422b4439c8acd0e621d3c1418f3b214206542a790fd09322aba73ec2e71cf93cae3198f3b0f1a39f66e586c91cfa15ec3434ed18b52437a73ac51322e5387617d914e9bef19e48614dbd8b6e3f1a6c7c6811bed27be18689ee89cb194c2724c2d8d023cda55ec5b11e552ad62d48f428d070be473a431185f6051c16e861d06221a0a3b1c5a91e86060c3b14a9d8b621802504c5a90aa63d0c5048eec948b046436a4a2184b645e475c4a158c2e228a4a7c3ab08691e0e2de90b08e5b197489f45e7a11e374c76845a78b6a44c22bed10b0d02458222fc455185910de36682c6862b154c2d38a091c290c462c48694850b170c2aa828485af01e43834287933215544ce42859ea238520efc1dd058d06162e3841f0bcd03f617184c304b6193c18182b1140a1e2c39682850f1a372c24e863701fa) (ReplayFast.packedGroup 6 0x2d741488b288b2b02f40588b93162601146f34395870e0e541c7818183022e42290c26b16991436289851520022e6a265c15b17090f1e1f38f7e85bf0d6c0f6809283570d2416f8b75066a2d92047c08f03560c2448c408f811e24c20d5c811011e06ac8778b7e8357023c28a81ab149a144c52585210a9e17a4170850d14ae169476087a30ed60f1c11a85f90b8629421e3c5950b0e023c28981ab1496143452b85210a9e17a41708ec10f463a741e3817f0c76086c2c986290142055425f84cb147d18ee04785130356292c2868a570a42153c2f482e11d821e8c74e8ab5136514362908ddb0356023c4d9854f0a2a29342898a4b0a1a29522f4c08f0356210c42285870c321a5452b855f0bd114860478515035629342898a4b0a42154c52a45e994720b9c18d8b828a43023c0d585131496148452b8ddb136617a40c18b528bd3376c28985190321148604781ab0a26292c2d2863b0bd20b8476087a31d3a0f1c290817f0e2a20447e44715869a023c2c9858702ba2c341f783db147517a604781ab108621145c482e70abe28e216fc5150a3207140d341ab83561c5416f82f70bd10b7e04782de8e2b2044289851903221c545a48a2b030626b238ac08f21dd17a62f48811055a2dba2f4c8110a2617a400b80571d8a03ec58d45e98bd2376c17782e3101e157c4dd45e985e22394171855f14f5170e2e185e88357023c0d582df863620441568b728357165431582df03560b7454c88d7032e14542898af30c56204477589df055a060c5a441ab8a2a146404781ab0e2a0c845ad4715811e145438a819711a6425216fc811011e235c16f8321166e2d8c379822716210b7e04785950c560c8416f48d78a2a146404781ab10220ab45ab48d596762ccc29c8b42905f115422d8b22872b0e541cd8b948693145428c83489023023c15d475d9ce229f238ac84511ae065c417455f8b2a18ac57f44418a2614541d68fec824b2ad48b58bc4811f023c2c386190d1a1c54092875d08820ebc835806b1f15110609287150eba278c2fb808f1bb6144c28b9065024a164c2c386190d2a0f9c7ea82fb1fce157c0a78af51ce211045848b93174a0f6c22a8a8888833d9c2828b0b172a0f5c2208a888abf157c59e475d96ce16342c389e30c06023c3ae823710222ea4519849d142520461d584ad026e04d457d475d9bb6203c40889cb164e130c4ec4715824a023c6ed89e30b26161c1ad87150bf217f446a89e51396133c24e875d137923565a9851311aa060c57b48d58a26060c562849d056a2ea47788b7a8ebb2ea478283e68e2b0adc04744418a2a11041a78a9b137a2a5c286c64b15b9110628685130a2a2bcc57b8ae714ea192c33c844104ae3de470a455f8c3e18ac28284fb167e2d041d78f8b00d607242558477054910c60ea9172856f161c30c868c824b023c6ed82b7024a091c2c3808f056e187c315861903a20714150869505f60c7a1adc5130a3229da15bc54f13c616342c38603056e0d6c218851515fa023c6ed8e930b52238c7ee89e30b26161c30c8695164e0bec5778a790c82060c0ed84c51e4610ac1f78aa7069a37dc3ae852488630adc2a98515011e161c6ed8e930c321a5417d893f0d9a28b21adc587011e186415b86950a2a376c74985130a32056c0c88183168e2cc419a850716923bc45a842b78a26023c2c38af71bb6276c30c869505f629d415a8b0f1455049604789e30b1a144c2c3851500d2019c2b781250abe180c21880d51326144c28b806906b614646ed8067031a39d415b83351eca384a2afc0690a2a144c0338519011e376c0c685930b0e033c06b90e71f9e1d6c791855d0a3a0f445a7455d960e0f5c5c9444f856a42d2092c0690a2a144c033856f024a034c06b8b4300d2145428980670ade41047f9412580d2145428980670ade023c6ed89e30b1a161c3018b67086204944de84cf13950496289851900ce03440c68e42811f1af40478125175d023e7f3808e85a7033c1058e94811f113c04786bd162d023e227812513c6023c1698b430bf22d12169c55f06622dec2fc8b7e811f023c17b82d286770ebc7c542d393c64624047c2ff1d5a3f8419d8b1d024a144c28a82d30aba091c7ae8069019e023c071856f1f9115760e982631f910b4e58e861f0c560b4c84a82a100ba435a227c5150a32113c58a855c8abf2e242fc8b8a8abb113c069833b163a049430f858d0b2616543158587054215742af831f048e3ff484b455f81a6053c81d831e8abb1654315806103a60c7c84a82dd02b23f22227c6bd13c6187c2c6862b0b0e181406a844f054a11e60938170889f163428985870a2a181430083ad039215ba19dc9e31fee3f4c22742b7968e14745b241f78a26146401b81cb1d2e06320c0c5150a2e11e41c04125a1ce2d5457c89e304f2187c31585150b4a18ec76e823522f2234446a8afd0aba157c8c682e11d1a1e8c3d2871b0d96049412181c51d2628b415081f703b20c040fa8b03067614740c08669056e02e43688715033a2d747828b5e824b14548bc8afd13c6153c5aa8fdd1dba2be458e8fe1231616342c386bd0bfe2bac7ed80d7024a41f28c6c2b505e22dba8c5c5151fba16342c9862b0a26161c28c8a99039606348c582e7212e24fa8c5c6bd1715462630f862b0486390418f82a0a2f3154c4d04edd9dba))) (q (ReplayFast.packedGroup 6 0x2e6429c87de8303010407bc05900b63e2a020c041164206740488477165206040428b3903e207dc77880f6810b164c2c38619010907c60ce809108ee2ca40c08041164204c42c985870c3207c434a81f283ef161c0ce809108ee2ca430c827903e21a540c08041164204c42c981f394fa400c1f341f1833a11740208b2102b2054c0ae8b39165a2c1c08980b901be01dc83c80fe83573df456584c315d1067612680ad80822c845ca80ad1ce2052c2838b38815b010459085930b0e18640568085167106060208b21006a2c9a042c15702b20fbc04240f796ea09fc0d58b5c819317f44f440998bee15a2048cb9700822c842c3861901321a540ac80908133164c2c3809907de18a40ce4099972e01045908157012313f459c40858d2a29f2020c04101222dd40de81b916ca3fdc5a6404180822c1c0488b750a2614641358269169a2e14108819080830214594803f00822e4c0488b75023600b4582858d0a26161c28c80bd04d609a45a68ff71c1a3f4c0c88b6516ba3e3c5cc8ff50c0607b46ed827f0bca1e7c524820d149e0f3c11482230f4d02160488b750a4201045c980f70192021458980911fee2d9401e8b75023600b428985191c1a3f4c0c88b5d173207b4740408580822e4c07b80c9008e02445ba811b005a144c28c818116ca07c45a68037010a2cb41348e0d1fa606445c28b5d173207b410885e9160e1b7404c41f1812209ac5ba418181222dd47fb852081ef02bc05b80bd16263ffc58340c9870e0e5c1c581811729026603b80bb012501060648b2d01222dd404c811b01ee00b430f86290c56189428985150a32145c30c826b04d22d345c280371fee063c7e98ec5032238341088b6500de2e640f68b5d160e02ec0208ff90dbe1b4c7dc839517223f8c76d40c981222dd40648b3904d2053c5c241c782aa2c6a064c09116ea0cc419a8b8516ca2a6429040998a2614540d681c1037a2e645b285fb075a15b2048c09916720244056c5071729024604880ad165204a480140ad812202b43778faf08ae40145ca409981922d9404c8091015a1b742c986290b0e18640a7814d170a2c1c1f7869503e602ec049807516263b8c0cec4b914f9032604c85130a3203245838f5f02aa0e8a064c09916d22d341368b85019202e40a78b388193024404c80ad0dba0324049807516263b8c5cb8e69026e04cc5ca85011671032604881ed0191026605686dd165a026458381c7033a2d920e3c0bb03e23fe20cec19d1f062ce20cecb2d01322c1c04880ad0dba3fec0f681f116ca03260e880d704a217f45cd4099965a067404880c916d22d340e38099036e06ec5b284411731071e04885150a2e0e1c028843117320e541c7838117221bf41bf86eb07e6101c7b78b12833b01042e1834916b90326265826d033902665b48b4d04da2e1404c82d316c9026659c8119165a00b405f86d30dd202645899015044e08ac5ae8b8f051a0d2204ccb390066024407b86290c56146428b804500fa00a407a81291fa22e5c28090031729024601681c716ba010428680c916ca06c40488b39023202641138b13018a07dc04881c716ba03245b281b1008208940168b0703e22a920fbc0c916ca071c5ae802d008214340d88091167204645c98099044e2c4c77b806900ca142c2568b9481332e4c0fb82250da61ba4106833303da07c45c28b070b26161c1f381551efe2cb480a8b12812303245b280ad0a1a1b742c9858701222c1c0a68af507ce1d72048c09103e2157404c41f18a2614640f681f11f0e2d32064c0ad0a1a1b740648b1304162c1c03a82df1672024c0f6835b0e222d3216fc0c91626082c5838075015a071c5ae850d008208945c986dd005a046416f8b4d210206bc36986e9083a029a105c1d1019e0f1c1058246878f1464289846281932da45a680c90b2a164c2c3820b078d03260568b690c762ce436e8b07019207b42ae8f3e8193032474a463b969a18ec388c595160e02b428686dd029e2cb42ae90588c77056c2cac26d170914365c985130a32030c05e80c116ca2c1c59c815b08c73d7c1d1cb8504da2d320e3c1c71c8108961c38224815b1be4056871506910e0659485150a2e0e1c112843117320e3c5c8838108ba1df2112c5130a2a0892147c0b10e55089681c8ff483ef144c28a85e30bca15a45cc40ad85762d74388861f0b1a144c28c82790c760a3c05686b7173607dc5cc81b5044a06640ba8b4d039a06346ed86bc844b2e3c30f858d0d6e0c3404741f7972e2e3c30f858d17362d742c986290a2614546f7903920022e4c1d183af16ca2e442078485172a089423183f7140502b61478b8f04f21c442898515015a046408e8b39172a393c8108b91003a07dc5cc83af207107de8398ac7162502b61478b8f04f21c4401681f70a1a16545cc80ad02ea06765b48b4c815b26940ce8b130a7202b42068b908b2b07dc1478b8f0252011c13c80410e2207544088b4d02ea26940cc8b13044a02a45b2800d00fa411458383870b2a1b3a408c1d50a26146401b807122e60e1c5c986cf017a030c5838f5f16c914360d881b516ca14345cc41f78252011c289851500d220440d781b1036a2d345b28b9903ee3bba408c0af00d2010428985150d9e0e5481c8b988c7709e437c863a8e2b0a4413c863ba0122ca22f4c041036a1b3a2e1c041007e) (q (ReplayFast.packedGroup 6 0x18c256861f0072003c1198a8700c2017c16187e30a3e0ad431d400f84661984030805f0586003c054868d0c3a042c15240a98b76173a01cc01100c20694119866100be0b0c00784cb18d6042c14f82a506021874129862d22ae1a342c485bd097e113c09c82cf0e721d3c01c82d30151004e006835b05f60b84119805f00c61a2c256861f002607742f38eb483bb08cc030805f058600440d284cb00ba1ae4127866105a600cc007803702160a7c15283010d56094c31684b90976166409c821b05921ce43a7803901532074054882680730b4c01c80a9227222d2054c6350766160c6e184cf110900e645c86cd100d004e02f8063095a0bec0ee861e801b0d6c17d823305a6017c02e800f001a004c03185dd00721ae43448f01052a0df40548171074608cc02e8063099613ac1e0843b08290a5602f8063095a187c119806105a61ae42b985490bba077461682951ec5077611986b90fc6077422885c283bb114440c40398466177417d806100be0b0c16980630f8600e45438781078e15cc3f181dd103a208c2ac82b51ab900e6119835b0cc20b4c0098063007236b41e3837d1e0100e61198f0d09e2173c11982d3006600e403185bb157a0edc780840507d5173e3eb84c50f8d160e6e18862878f08cc2ee82fb00c2017c16183c70f021f8c3de87c30a3f0b4c0eec7db03ba19ec01b80390a1e1f5c3e5902b056a17541da873b1a96333c28f8582878f16bc02e823306b63c342ee86610026018c278837d0996153421a860505fa435a1adc2fb04660b4c008806100c6068c1ad865d0a9215cc18c876486b70bec030805f058608cc169868500c615bc2f485af0d7217643008235078e18ec34f835b10aa20c449f85530b9d1a7e1e390b48c77018c16980610ade2074413881f0aa635722f4c06105f6017c1618063095a187c1e39151103222542e1d139112115b63208f3c889f07740ed87f0846708cc16988bd089e203c2e181830ad9170e119844f101e0b4c45e882d05f61b3442e456d846620b4227880f046e3ab401b82ef1985113e119856d105a023c02e8033006e01842de82fd2216444411a824f0be237ec42e844f11c115b611982d3117a017c01b806111c20b0c15a82d1199e34f40c182fd101d0ece2ac855311850c4e2d785d90c0108ce2e185e9062617a42e1805d00c208cc12783b30ada00dc71d9155100517a62e1805d00c208cc12783b305a615b42c6803713de17a41ad8e3b22aa1ff22f4c56d2272170e030823300c60ecc16985730ada266c45c830d0b8623242f491451d72194c4508f4709c621f22f4c3b305a622e402e80610466093c2b680370f5e1c6c2f488551c76433440345e98ada1eac6e5902a8b87167418685d31cda38cc72643138c9208cc2b680350066214c18982570c4a442417087ab1b9636dc09c81668767163411988d90ada08ec1d985c30b1a237402f806105860ad468545c384660174030824e876708cc34b86ba869300d401b826704d2302a168c035006e333c1368c1e846708cc0f68ead0ada08dc18681d90ba6163433b803705de45542e1865111ba19f416985af117223242d486cd030614542eb834910aa330c66283b305a2166a2e1c56d046645542c691450f5e1c6c86688dd05a622e2119c56d0ba616342e1863b0b5e08cc34f910b1ffa08d40eb81e310aa0d6c2f486490a9e154c18682b5228a24fc3d787ad0e3e1d3c118819521fa213c878884a8d3f15b44038649228a1eb43a78db9093a1fe2119c56d0466201c12b8649214108ce2e1910b046a15b418985c30b1a18ec16985d304ae42d4171902b078e0ad47c6873b0e7a191c32986510e3e1ec445088c90466388434f81951d5245dc2fc90a510fa0fec6b7463b9016237488585b3046a3ff40f1844f10b1170e2c685c3101623742d982e10ada163401980370c9218ec42c81e304360c348a28235056a36d231dc64905c215b4312c2571f19170e17e85c28c3f018402f82c3006a00e442a8381109518261358c148bd315b42c6885506b6192431a82b510e219b22e1c8070ada0c341708649228a1eac6e5877f05f61fda2b6c58d1052170c41185af0ada17a417787f08bd30b847fe81e305c6204a2b6c56d1032017c0308063104e0b0c25682b5093a34da2b6c58d10520bec40c856d104d170e40c85e30b1a20a4169881d00ba00d401b803900c2093c2e187f1030608f4663845b1809170e02e80610bc6093c2c6882905fa442a2d3c4911b71165632984e10c11163626887ce8adb1604409455d90160b4c3fe45219b6a1a7a0fbc03f03ed14361dd9016899716ec019803907760fba231c4e313ed0e561ca83ee8883319c1368c84878f0ad4156883c874705248964395876e10e21c0c2b518310d6e42882d310b102b603a80b1015a1caa1a4c50f0eda1c5c76642df956a0ba438c42d38c8a169a115c049008e18b431082a8845300ac01e8fe88133144c28a809884170e2c70841bb871e3842020c0411e0a082a0cccba903762d42002c005033108960ea8e64841701045d18fd50415088e5d48b2b173d082e105804117463c147e5420d83aa381a105c0411f9e01b479241f782222aba0f9c6ab09e907c613f8838833b049c7a640ad9f3e024a020c0410159060630f86290123011c025848a8083024428a8fcd172201040248b5d0302) (ReplayFast.packedGroup 6 0x8ec4d44395872a10ea409c23d11f9204611a8ed706660cbc648480f9aa60cd4659480b816a2f3a403c571227601c2401c5090a0e36622a8c5590aa227723ffc23d047623a2081c0db02051fce11e823b0fe506ee02181ba8ffb0cbc64a47f981a210ea3fbcc0303ee30f23f8c0311df91fbe09a905c8fd30e4483743d580ee0d041ea47e3991a31fc1978c988fb7081c87d47d7854e028a238c1c122550a5e23882968fa71f4c1eb83d1177d1f4e6c483db17851f3e5ef83f91a450fde5f983fb07ee2fa23e5cbc707f230ba000c3910001183617681db0b56183416345c38932170a167c13301aa0b3a3e3c4c521011cd62d587348a7f072c10282508a5708041dec17903150ea606883a520bd08260bb853f00920ea42958e0304120ef481e441384ae0b8c31f84128f872f3c636822718f51ef66488d590a16354a14fc04700920a7a3dcc049039201c2201c4031b3d01864e5806114d11e9e3d3898909b225f23d3c4e109ba25da3c4c5030a02366a092c55102491a865508a9289cb138c26e895e8787174435084e50786195452047818c922db202fc25700bd1ca6613826b19a5185632182570c291c8e0368f1e8dcf4494465463b89c2137456c458d860e38bc6e68f5283a307440e682168b0716bc2ec86b90bfd15d601580bb1c21139e063901c89030bac240400d888a3744273800d0c75042e82b810a87ab416c1ea86e68a4b037c09e4485828e1e2221bc1c11ea1109623b8f028787172c85841c383864482174c081014509d61d6843a810f19942ef912522ee0dec7a381a103920034313871907863c3c20c83ad0196021c04484250b6e41b2006cf4722ee07240d0837b0cca177c8928781090a0d7c083812b0dea003420c426f8c82060c21b82e90b1a0cb48a5872283f3338466c8539197d039e07390ec805f00bc46887b90f7a22a43d388cd062224fc4468581118d00be13a87a7119a1ef445481f90a5a22c43dc8311127e00bc018802d04ae0b8c13787291d3a371429287ff0b3a42cc46041f98f721ef445487a7119a0c4449f802f006200b417082fd0ffe095c0ed81f911a209d413787291d3a1c6c6e28583116245244604275856a231a0fcc1db04ae00ac017802d1eb60c1c39d87390e361c9c0fc82750c1615d23dec4c31119149601780310c8214923d3c4d1111900360068e908abf00342af479f801a2c9a3ccc00d20f51e5e0068bec8f1300343cb41e9801a07a23c0c00d1e710c4600683108eff00344df4261801a09823bdc00d1f890f1600683c48edb003474d4763801a3a1a3aec00d1d1d1d360068e8a8e93003471f4527801a149a398c00d1bcd1cae0068f968e33003476c4717801a3b5238ac00d1d3d1c46006877a8dff00343cc46f5801a39421dec00d07791b1e0068e36879300346fc4029801a00a2038c00d00e1023604683c88af71bfc2bd878a8d7719fc8ac45a79c46424a105c04304150a2e099828a886f0b9421b419b8c9e066a2cbc5970b4d0ba61748b008d3f1464870463b89ce3a8a141c0cb0505187e17991608bd306bc83f43138d720c4a2f3c0b320290dd622383748bab13ac85e45cf89d2453a2e1c639146d0a1632582848afb16dc2be45a78b163be22c6c2571559148e31c85228b07168c6d8457b8c7231922b9c0310f11004e00683af03a63a7a000c3d500061b7c04a8001000e004a105c0c1041515764dc82e705e623b2240c6c91b96095c4f0857b058d104e3298f06855f011402582af04821fbc24084f30faa012c02283c10826176c3f08a350f5e1eac3df876b1f0a1f241d987eb1b963c6c3a4830d0f762f143e24481855e374c24087d9098a1f2228fc663224912061578dd306d6011402582af082a016c02380570902399c36044cb80aa005417e80a2889f015c025804700b6113a240c68d089f185c30d9180882b16142c48412855f0abc3f7440787661faa1f5c45b01b6044437a43c78c2e186c24542af855e0ece26887d287470c343df42af8fca1f3432484630f5a1d3c3f585a70c72118c3d6874f09c619241ad804b008a011c1d18bef0cde13dc15784450916199c3e043a38096011c24c87d5088a122c31186670f82387407087c486d71f6426387ea86b71f6426187d28693141465742df959a39640e9842b0b62176c1db8ff107ce033c1a680411c92091a14bc2970c5d0b4e23b8f2885173d940b841298252127424989788253259c24c8970821f24cc269894481df04a4077828b0212043c240873e85a3138c26d8988859f00345b842c98dd61d34053800706d50a5601580b10d8d0a0e20380aa84a704c482e42338262386a10ec66709ea12120eec29f1e820a8a064c3ab019102a605c905880c71d3c398864f055e1bfc141854f220d018656286cd1425017e32082e903b60b7c3b183290249017608b8100807316f401bc217043a05e40c74035962a0a92019c00d008e2b6a009c03107aa0e4477e400f97c2089c673400d8b1a1fa4030800d00be0b0c0078035006e3af41a482d0802316bc349400f801a08cc169868500be0174019803700c2018c35c8573049e0b0c10b800f100e15743f88803056a08ec2ac8d08801f0b4c11986b9001a00dc02e8061049e364c00790891171003e006806104661ae402e824f1b26017c16190a2801b004c0088061001a06941ad82fb00be))))) (q (q (q (ReplayFast.packedGroup 6 0xb7e30482f105bd1a7e2fe8d2a85bf0b7c34f8a7d0c1e1afc31d88b902ca02844d582491906141c69642df8d7a183c34f863b09de0b7c53e463b9976141c6d1460f8c76183c56f469f8aaa1a7c53884c314cd1a7e17186088c23325c2828c948c1f1364466460d89f213f465c46098d7a17922aac4c709a2298c26884c7157613442638aa905ce13842aa45e59ae6169e2838c9c8aab0c1c72d87370f5604e46e586c902ca183453e80a1138114ce4d08947126203f44ba452b92aa133c4b844e58cc63bfa237c04107b60f445844447888e2adc2628a84888f130c2678a90886701041a680a10c511086324830704ae183c6dc43ff81a21f5a1f6cc5518b614e462243e78046202c075884e84fb142413e43df875e0eac30143c5808a012c12041a1834200a20efc1df058e076c47443b980b20154123424584860914038436f860e0c344824357951a0d3c57042c98b4a23da149c29307d90a5e2b590411cf212b2003c0070bc6156c73b84ac85270ee488c428786820e241b7421b850e267a0bdc77d05921bf2054c6dd0151049606f8fde81030adc2d340079e4e04940bd8081000e29f46e9843308423bc440741258102001c2f18efb0c2204920bdcf270bc6001c14b8357010241ac098813702f6178c1f4821b052623621abcefb0c210a5e0408125800e04920bdc15513ae2212092c88d1de20ffa040c5e3010245d46e9888481030eac00385e305fa3bec77880811e4e45d42568f4700d604c40c9821311221822040c5691e8a3efc0e48e4a800f001c7789041145e14542f185130ad2084c57d40078bc6001c34084450d82173c8b484e91c160f1446b81470d3e0c62003cf27000e049404040e784c20a8a040c5e30d82415c7788081083e20c2040c95b0986257a003c5e30d82049435586a911ae1b0c34582970cfe0bf4820865f01ce0bec078816105d2020477885e3000e0ebc835861100d6015c6de85710f521fdc0bd871908de42bc18c417b883e19fc35d879702f6231c42a84db10263cac4b4400785fa410407382fb01e205841748357000d0a5e32f867f02560a5a003cef12082111c1f383b71d9e001c2aa88290bca09f21abc3571e5e0f7a092c5e307561b0433f865f095a41048ba806b026204d4391905709da17841db830111ae1b0c17d82fd0d1603c4044859b02c245042958fa506f63e6c2998811098625b449b88f1024a25aa14bc73f052e0422168c2d109ca25922d3c79f14f9000605e8000852b17142d3403d807a0a52165c2e70595040e088810290b3198442c43bf835e3e021bac3bf06e91d362dc874c8ec716643b14885910a25a4263897291b31ffc304cccb0c12342a469c8d31422131c506427d89fa09f44144447a1ee0e74223848e91af1a24361439582aa0e52292c0790a49234e26184d1144d23465e98f991765233631d8af091930c3418389f086570cac6838d45065a3232463cd51186209ac66d484b9096322210dc5bf07d217b4149821a918735b46a88331195d23064c788fd04de250a45ec23b047a269a45cc14709e516762ce85a311ed224676f8d5c87ff142444843f787ee0ffc5f948b5819a28ba061c0b701862f7a2a8c55111ed22c605d80bd1a5122864508cf490bb167c71a90928867178c21984211a5109b6136885c91530ef42cd48a184fe3152408c8f5127625fc092898084db09b4607826718090e664088398912b305422d8d209123203c694488d9be2320a442c4d11eb114be2f186c287bf16dc298852f0a560f7a0fbc23d11e1001e00381f68c57161c2c983e686530ca463a46298b0e164c1f740f58c5618a407a472194ca432451e426d90ba09b41348cc08caf18cc32b41f78e4207dc22d8ca918f21794653487d826e389476347fd876e434a3c3c7fd0f0d20b6422882c841f07fc107859a9087210c69d83331a1119ce2c48f2c8ce316148b1460b8ce2182c339432b86560ca419a8ca28657346c1958c7e90e3076c7f5417982f20642431d047208a052242eccc319fe09ac6084859862e3d5a422c8451a820c9c69a48319e4220c419a832d1a8111062208bf917fa099c5ff485390b2214c611826b19a12166429826904ce302242acc131a0609ac6644853999a306c1368d3490a307341614023803e008a422c32b0662357a416cc9f19120c8c64a400387b6000a405c0212201155628484fd1b3909f619a8d508427084c4c78555131509ee13d8d41189e09fc677427b84fa312c13d8c4284fb09f41408cea8427156479b40238046052207ac0f50d8d08061098201030e1bd42cd41f783ee1c823fec8451a6a0ccc68147f791de257c4b0823d056a31720fbcdff1c121fdc0fb478798f61ff46444721905a3002003c7870186202a001c0030e4200c436986df07b6410c0038efc8e431b7c390484f811600a2416cbfb0bca300a3fbc41b0fee1794416484b98e61794647484586620cd4686484399360cc4689483d828600a20fbcdff03ee30ea220c44104d209ac63440c7818e11e23c4c5030a1634aa201c789080520e62f080f08733320c68a83311a150e3e1cc8da1071e36321ccc39907163652210c421083e2522418cd030656345a416cc7b190230e41cc81f69053142427e8d26904f0c0c18289028f0f2f343c38bda9047141c759481f9056210448888e6903b14246944819847a) (q (ReplayFast.packedGroup 6 0x1a545a5815d03221b1c09080d911de05bc2838b9d033215ca477c8ef0081257e28a8513028a219c3cf81ab12b3154c74c8ac290cf2b4c263879f156d219628a8513028a0d5e1ab84cf098a21943cf8ab10aa62aca1abc0410a2614544ac84c310ca1e7c1ab48658f3e111a0a2c08111d22d0a040c041069a02043158099028902067eb80990101088e289851510da21a42a988668303012c02380f70302219411180490a2a21b44348959092a3db21abc3570aa62a2a4acc5130a2a29fa489c911175d1d7606b83ab0eb9244628985151502144c28a8abe905f20bc02048ef9632409c59d48e98a0e2ea2432c0410a262194443834f113d0486090900e91cb016c02a843a821f093408747f78b5e38c22c5c7f70b1523264648a01060a29822a0c9c50a82418c2c548e38a0e353a3abc3f90ead23863ff8912896f1a0425b48dd8ade180a46cc4f513ae13da46bc92d0932248a468c4091d5d1f6e3ed82a2919b45f48ab48c781aa37ca302cd730a0a35ba20bc607082e18122a0c58b0a822712003c007049923062ec85db09e922e633382a4915337f41bf43bd877a38ac0c9489192b2255449980e1123919be3248cab0cdd22360da81ba90ab13fc6a940e78cce039a0d4c6050c0e175c0d4484f8a0a1424645480f9bf60c6a140cbf7181a0a0460b46d3805a1b4a0eec66703b908567bd884f101d080e10182150b35204e409899a8913185c30d8488810f145404343f186aa0fc2339cddb0ce5213e28084ff192919ce0f185bd0ce219cc2cd40378b7e00da0e7cc71039e16dc4544829855a0ad451e4823855a0ad452147418c920ad412b83071bd61d02408c05900ae0b0c14f480f9ada142c64c436386c6370a401c6391e751d5e1c587568ff318cc77a43c985520a8c56483c88e5f08dc4e643779352288c5128523143d0686332912f1f520ddc0d0472d846e07640fa4461856a0ab452341d38e5a074c2a443478ab61cc20cdc3030335096e319866a833718cc12d82d50aee39f4230872f033502361a3808c80c7095403147e38e4e15b23edd0eb05511f5e6b98c4d08ca35d216fc43f05bd190e76086870b5623da16fc64305bd1ca63948d38854f0a9c3f145ff9a8a314413f8cf0880316242c785fe866b10044e242a7854e34e419a8d108c1f13e430747c3856a0ab4496475f92de23c44b6875f12d51ea64b78971126e23c488789208e6f1cac25f47178e4627e20e6c1cd03151a7e178873688071c5c201869e8e2f100c65c46bf80ee01e45d846bb81aa37b22c8c59111361644267886e8c771874152459189a2134c43044bba2a6439465083351a310cc625d863a85070a0c0109074854f0ccc1988d0683d71aec35f4015802a006405081eb054d09d606b85fb04e9162e2c585910c051a7e65d84ff1965007e22087db040e007c85343298932124c54243238646324c1948c848cdb14947da8f6e841f033c10782e88c6b309422a845718410b3631f82570599184e22d8c368c1b14b401c42278b0a1834284850517a2089c637460f9a56141c63f45859046161463d460d8f86208c2838cf7044e2faa2c2c50518f9157e4018cb10a0a32da05fc55f017e02cc5ee455f98fa02d45e8455592ce3f1c4bc44ef874a0e7c1a542c98b560b2225dc4d109a6252a1ffc64913da19b2192c6350cd90b762198a7c821f043c2af810f0c32161c34a83ff064a16140a282dd00820d342aa84bb0f52183c3158daf0bfa13bc68f83331681161608784330977043c30c85870d2a0c9453e43ff8d7e0512192c79f021d0b765c38507166905165d585071689043e0878145064a1aec2dd85bd0b16161433e82dd07fe0d2216ec8b902c60b7412483ff04ca04bc25d4325821e0c942d7860d0d2512ee3c38505097518363d384f30d3e04a465a44bb8f0e1844284871719150ffe39183ff02ca05a409f80fa87ff0ffc3fc801d09750c963a4814485bf095c1718612828b0c940a284f30d8218320a2c10f064a1aec2dd85bd0b16161433e8e630d82186c39f814505bd1c5e1978c7c8d771b0434941458e4605140a080fb07fe05a225dc06900da03ec38b4325864a12ec4be4325864a13cc3d3810f0b5e1a4c34f8c99196a126424982e314c91a7e0948d7106661a7c1a44325864a25f4192810f1cc618c4296894712ea264c4d0867b04ae10fc287864d1ef22a52192c10f064a12ee49c89790b02259a192c32502520dbc18f8ca0864b138432985af0d26398c318852d025212ec8bf84f708563c543eb8325118112ee09484e10ca614ac192831f0d750c961988327202219ba16fc4bf09760f0427b410f85be1d2408786bf0bca0c942ae47a993920b945334325821e1afc30684f7064a1794173860d0e7e10241f984d109a62964050831f0f522342192c6bf063e440c192473785c62512087c2df0e92043a1a4c7370691043e35e810f0aba17923fbc06d1f39184630887d78a0e14246b5410f85be1d24087460983c200a2087c10f0c111aee28385091ac235ac19685fd1a1d043e35d831f0d7a0c9408782e722050c966c2850719490c8e3eb8325064631ca3ebcc87065e31da3d4c507064e361239fcdd71972141465946bb8d763c5427b46bb8d7a18321a4c6bb069232d231dc957099e25ca306c60d0c751cde27c84fd09f632b235dc5070a12365a354c0d105d1) (ReplayFast.packedGroup 6 0x34b2053c2331a41020e60a80dd01061bb437286f70e06029a089c5071a5a117423b8fa31891029e2838d2d103a13f469788d117be01e405385e7027604f41f98305058a12bc68e831909e209e423b811318910fc6801881c8227044c7ba40c397be0fcc2028f6f018634a20d2c17303490f661348c14875313f469740d187523e942ed80d084470f3c62480df01b6088c63043cf824e031c23c806913f234a41e780cd176e41dc5ef43cf97be0fcc1fd87cf1a5e421c23f9116875b0eb43dc4361a1020a3c8278075079e0f6455c809285d301bc0d6837d067e1fc2111c14b1829080e3789082825f22c403b83d71f2a025208fc4b100ee437a08cc4051dc1038e08f81130232342c6248c1501c604ba068c3e1074a43cc1f083a506c22dac06883e1074a0ba41018de916d603441f083a505d2080c68a85b304461a7a174c2e90b5a42a21aacd5504d230d2132c50b1aa9062628185011a9d034e17b874901a6099416e83f11cae02840c4816906aa3a220c4c2f70e92034c13282dd03c616fc1f887730312395c0508169052601b474143f185ee395c0f18773031202840af80fb1eaa01b41f487b506ab17f43c1888484cb163c7858e5705ee078c3b981cb01ae17cc12740d381a6057e132813f1dd5034e05082f703c638f43b18e270ee6395c0e585bf06aa3bac12e80d30bb2057a1aac0a105ee078c71e87631c4e1dcc72b81cb0b7e04fc0a180d3005217cc1f8415f85ee1d8c05081e31c7a389c3b98e57039616fc568826501a617cc78540d38ec6156c12780fb01a61d6c0af83551079161e50a87f682fb177c72581d31c8a05f22b9c873113a132445740058dca1c3c00280a48aa308f42a8456d92c203f44ad455789a223c228ec99109a225aa28cc99701fa25b228bcbd704fe2f2225ac5e11a6612d45c0436586ca155c3b344a181b6116c07c41f58b56128438e81f48a2b1fe430f451385de433475f856c89673bac6df8dc0876b236485641db8b9a14441da867b0b56076c43884b30db1108617d86c11bd10686897804b03410ca64a684e10a26178c21082fb0d2e1b04194824d1b461a4427945138842144c4a6851505f616bc32986950c36187470e84e10d3a1eb43a78517098636ec54845179b762a1228ac86b06222a3c2618a8288431084289894d05c61854329862513f510864a6865313e229748a287ad0e9e10846dc4513861a241a25bc5c5047a168c18381db0d363e443ba910d0a1217aa250c5ab0d0d07960f28608892b22146ea83308907045c06d8fa088fb16cc111446f926e288449044339032274a218c2e30c29108652c8a5d092a296a1f7c933123a03f44aa43e7928a267c6b289728007000c25b43bd80060ef21eac003101d073e00181ce8407000c101420f8006083a00ac00300290e1e00186a886ff000c1f34201800608021abc00310710826001820885d3000c17440ef800603ba1a3c0030f2d0cee001848281e3000c078433580061dfa16ec0031c91022e001808a859b000c6c742b7800611f2044c0030111088e0018dfa83a7000c2cd41c7800618ba0dbc5ad0e4906ae34e86490ca625e2073c29f01cd066617187408323019c0e9418185d60b32090c335048103de248860e81931cdc3ce40998d021d32047c5fb068d02161718420808317240204081805a1fa203fc16b108501061828e168007000c02d8057095a000c03f8041069a164c2c3861901021a5457a8159029e0fbc4178e71030213144444081800601fc020834d0b220dac314814d1ce1000e03f8041069a164c2c38619000604d404080850d2a2bd40ac814f07de410479884ad01921e648018387164a2e9c5868b9f165e116c1ea408580fe000c09a90030f3e01041a6862b14f9020603f9135000701fc020834d0b26144c2c385190f3e02144178081011e026407b8ddb056e2bd42fe819107de03245d48b5316ce2c342238393094202ec0db800281ef023c0428081105e1e7c03f8041069a164c28985870a2a145c53e81ab079618a46d7814d115203dc4ac886681ef01045d48b25165e2e7c08e9028813301041a6862b01920262047c085105e01fc020834d0b26161c4888099011e2bd41f78716811f1b0c0474099810a02045d48505174d023e0428081105e244a042c79f00fe01041a680848103145428985690f3e01fc0b58041069a164c2c38619105e020434a82b705f62bd48ab82e101320fbc237808f088e1d0452c40818f3e01fc020834d0a26146453e82dd0c5618a4847843102b62c6a03fc041069a144c28a851900fe0164024804b01ee020446a8b43116639d40c68ddb119e134c2198868810301fc02b805900b614640408507024210cc0c584ad01ee012c02480410a2614545a88f6d028b1474459412180fe020411184cf111503d622e9130810301fc07b805700b612b4474407f80820d3403f80810c560eac58f808100820d345a5843300fe18ac1d586290a323cc4256818b026e04ac0e380f481030204064c5130a2a0d5a040c07f049a4104798833b168614245d383ab129e12b46e9813714fa0adc0648e5e80ff01041a685870c320514432862901021344261882f00fe39c4090815d0d290486289851515da06ac2a98ae4810301041a688650c520f2c28a8513028a3f5c04085870a32145c30c8911085e36bc1bf895f1bb6))) (q (ReplayFast.packedGroup 6 0x1b4436f86e90e1a07bc0c6864283df01cc022802b0096363405b804919ea181c288801903da0efc0fc8f5f06c22f020c6c04b0092006402c82c9031a23dc88e81ef03f10abe1fc853919f109ae13587668513154c29d826b87f23682054c3011ca61eac36487ad0e9e1744022802b009609ec3f2830100ae012c024864904d618cc1ff854f0c0e10042a582351dd21484144861f05ce02a477687dc8153200449f915d1e1602a2135c04b009222ec1928eed0a9e152c467426780e6099c46f82b504d209aa133c07319ca099c4658633056a09ae2e880450056015c02583ff04f6153c734860684cf1f941808e530f5a1d3c03980450056015c025805904ce0b0c135827b9aa60fe46a6426b809601242a7866920161c2a133c65116d902a645584cd10d101ce054868500e61af204ec25d1d8501ce133809d009601142ea8072813b099c15780738d5601cc3f287cd0092011c04e82b104f609ac18487be855f02a434286c31cce056e3e484cd0fb102a63f287eb055e056c36083152016015c02a805900b6201c89d801b06b23b940b880a88447088c44e415b8d8216ec18a913b20160c64762805900ae0b0c02a801700b603ec14980a104a21fcc2c2815b04d90c5602b8055002e006c02c805b0d8244ec40388c5095a224c18a85bb06320b0c07d835d07010c56435801b00b6224c1ac83151dca22da157c6b9055d0c6600c80590c8a3dcc86e426b8096011469f83f917c109a631986371135099e022804b04821f341578267009601143ec85cf0faa137c805812917dd099e26d804b008a099c8058bee84cf099c02580470922121c0fa888684cf012c022900b17de124c24c8898844721340708836842322042688874840b015c02a805900b61fb20fac49d092622920ecc0570092011c02c90c50586459a0ddc4f51c9613ca0d4c04b0092175c855401d8bc6015402c823b003905f62e38e1881cb05940728168810f021c1af812b13a1021e7a3906b0892186c7a38e4b0cc6177c8928087001a019409b813502fa103c79a83430b121bd40bb8535222a06a42fc81bb114629f20ddc40f0b121af434a82fb06360cac27d8830835306a453e90d705fa1a3a0bec61b1e8e00340be8fc10bee17d43468a7c82fb189c30d8f47222a1c8c1db85b702f906461248a31000105763978a1a81ef03dc69584fd18f905662b48d050aa2355a097c3b7025d054e0c8824e82a302843fe413b808a012c1e2914111c904be2df81d2824b204c07541138bb20b32081cf1b21aa0e940508fbf0f6a15f401b40f585f61b0a075c2490001038e84289f91d062372048c66701220d1a068c943127e23b449e82b51411030e0b18167019a05c2054c5690426157a053c67d0b5e0cd2051cf770d0d025611b81d903e9020e0758f1c805700ac5f1807380ae0164161402b803201640418bd5031600ac108820717ca0cbc000402b80b200640418bd5031601cc02480470a2e2f5c0d98bc9022a012c5f480ed176200ac8c18bc7020609a437e8be5040a000405d857503760e245fa874b17cd020e0398047179204541358267178e2f940ac815d02a62f4c5d88bcb0d7e049438386f9098a02a2039c0471792012c5f4846701ea2fc200ec24f0001002e17782f111fd00060058c83079e31240008d2d022e088c00e8c15010634bc05184671a46115c0398c61029a139c5db809517be080c69440738016320c1e78c49000234b408b8223003a305422b80f90dda1c0c37280a308ce348c22e80831a5e029c27884af027a1494039915f17bd029e20680c28147007460a800b1906000469683cf09063122041c01d182a0004696800b19060f3c6248465090500760058c83025a007404140958016320c06a83cf189211742338d23073e101408c8e012031007600085051a5900060058c83026a27e4000800b1906007469484fb1a5e0f5c04a847301462f7c3e78f988147002c8298c82812b002c6418001203637b2000cd0b014e34541ec800b1906088c6858001079e312408a813502ae052c5db8c6100ee028c25884c51a5e129422e81010df21b743e3809517be234445840a38016320c0ab8bb70296318403b8223079e312408a81350e0e04f422e870904a61b84690905b010500060058c83079e312408a83ab074e0ebc1d082231a5234846988d2307a207041f58c1502ae052c5db8c6101460002053c00b19060f3c6248d0b022a002c641813502b2056c4fc9053182a2edc111814f1a522f7c1018c610147130c097409d853e1f02041c9f91a5100765db80cd1bd9002e40e85071a5a0eac27e8d2f11a22f7c0418c15003a2edc03a800b18c240cc62480b9013a025436f86fb20d21df204ec01d176e141c69683cb07b60cc46908efb2279020e2838b1f1a5900761d4800b18c2054460a85071a5a05540b5881d0756034444a81131de60e62005c13b010604e42838d2d02d6002c5db816104c6312406f80a700ee410c36d8703098604f2005c0830a0e34b40058efb0f06027489e889521da007482080a2813b39bc0ae889501a22072005c0c517be01e4076813b010604e42838d2d01c622141988495095e275c04e844d089643a48988029189205cc06f82d70cda14941f98709209a348c1b384d10fce002a041c083027702e40598bb7018a2f7a041c5071a5a020c098850707e2) (q (ReplayFast.packedGroup 6 0x7402b801900b2016c6ee878305fa16f47b9861d202612b40f582c303b217f42f7803907ba0f540a684bb0a0e0c8a00ac00f0d2e00bc039801500571b042dd801d00aa006c02d8efb1cde0d741ca4015805e01cc2dd8139001e0c1c7a9873d0f620b1434b80570096012400d804700b2016c73382c3002a3bec3468e6f06ba185c30e844f02aa1434211802b0a9a0a9435083c280e704e400783071ea61cf43d8802f058a1a5c00e805700aa0124023805900b610d447285db0b5e0b0c72680150d1a185c30e844f06521b9c15284cf0445005600783071c9a006402c818b0d2e007400a85f7119620047148fe5200d00be0078139005e1eec007813909a20b9c18385ab1e2e1cf43d28e8d113100be183880d05ca3c5c25b873d11b61ec472688cf0352237c07088408057212443a858110fd003e0078204802b012c02485f70a95003e039800f005619fc00e8055008a016402d843b087204ec1e583f30bc21aac3df824f002a1f843e2823b060a2ed47cc8bd880571ae401585cf06d500ae35c836b00b2015c161801d00aa012c0248045008e016c2ea8435077600ac33082a5053e18b435584b880571ae404e400f80e600bc89d801d00ae012c0248045008e016403d85fd0d720ae407188cf108200ac41588df14a609546718c4119d20c2431c8b591a02003c21e84690d561a9488988a681c701ec00e85fd00aa012c022805b01c6395c21a85d502b5038e01787c10f7e1f0c82a87ba80f7016402a801d00b610ec21c85e105ba092c09d84ed0d5600bc89d805700aa05c402c82b900b612ac07a86c322e218c403d81f5097502a6676827f1a7902763f587e50f821f540cd87c480f7223c3fd88991126430441b4053809601240294073840a007402a804b008a016c0398a870baa01ec21d836b2276015c02a8049008e016402d87831df6391c12884ad0586185c30e82a50fc204a43e1815880f7012c02280730baa17841d9913b0cfe007402b8055002e016402d842b0fd61e0c77d85af00220e1c07d80e305f6218c0b0407387661fac00e805500b610e42ec8435227601643c18efb0ade091c54e40538ac6152a01dc237104900ae41588cf032e210200ec07300561f8400e87be805f198418b809c805701cc01780a900a600ac01d83cb031a3aac253866100f60454275815a822b20d440b830f109101ee755862300b244ec02d85d9082e3d2c1dc403b805602a401d807b11060c3440b407b9cce21cc1868814807702a4017807300ae016c2ec8eab2132188403d885f00760b346ea85ed029a051203dce670f9100ee01780731d56198484c913b00a619d4054885f10f621dc43c887f106a398428884430a9e15ea015c02f00e636040258d7d0716011401580b7009233cc0238c5300a602a42f1803b003201648c18c2b005a044426984270eae1d540d881af0dba000466b90810316081c5de4053815200bc2f1807300ae012c024803b002e006c022804700b600ac3f581151df603ec762835d180e067c6298d8119e635f46158cd71af202dc1c580db022205d40d783410daa014c36787570d8a1d4c1e6834f07a601ec1b6876f117d067e3f58115031b0e8c1024121902220fa054c04b00e600bc022802b02420634117819f015220aa0cfc02f00e60634022802b0096048411784d1103504866c083f91af9045677d805900b644ec2b78582805f01cc017804b008a135c1fb824110fe135c02b804b008e016c43a84ad093a121c62c8d9108d621da017c07300b2016c01781150242067c89d81ef1102160c77d856e83df048405487ea833f239c0548882831b0114015804b009233d41fc8cf8824300bc0908204828b12ac39f4121822a01cc09087cd0b9e44ec02b804b00b612ac3f287d50fbe0da476941218d0a0daa08ac02f00e6012c0228e67138a0f040ad8045009627141e081211cce016402d87eb1df615cc89d856e805f01cc01783011cce011402581210a9e27141e08115028a237c269886c828b3d3c32482690f5a1d3c3358145093a21842668888828b21bc45684c911350456022804b0242176c20a804900b2016c77d856f0a9a185c346402f80e600bc054887f10ea004417d8581109102a60398efb1d8a016c00d835d002e015c07d80450056012c024803b008e02a405b83f90f96315467a8d8719b2044406d8391035e1b5422c84ad1b2102a608a801b00b60d747628d890152337208ac0450056015c025805900b606a42eb851f057e12a413d819f1b3502a60258d8d008a00ac024805900b615bc6d082af028900be039804500560c04024804700b2016c1088e530f5e1eb43d587690e9e099c05487e5005e22ec08a83f918ae33e413f8841035215bc14488ce822b012c0248047114214ec42081a9119d00be32486c91d3a174433b8073008a00ac180804b0092011c02c805b031a00bc2a7856f04b606a42eb851f033e0fe41cb8ba119ea22840d9883b0f66169408a419f809601240238d8d18ae33e423381f0805f174433b80450056012c024838f0a9600bc459850f0b4a10dc08a8d8d19f20ff415e822d10410456022802b0096012401d8047016e0fe41fa8c5519ea228415e8115045a067a0c6c6330ed219dc03980450056012c024803b008e016402d853706ca1e142b783ed022a0a243db826b055e363405b83f508e2) (ReplayFast.packedGroup 6 0x199c79386b905fa077418f815f03c60974152803502ee087c07d8038805709343338f2705fa16f409b81310056078412f8053054a17f40bb8773043e00e600f850910a500ae098813700da3c9c8208f31049a1ae417e8169014200e421a8f4700b6057c015847c80b70c7c0ee4039849a026c02380a10cce410479885bd0cfa180c1078039063e07740738379211500e6038815f0966016c015808c803300dc0cf82fd0b7a06c435c85f900320934798906b0256199c09b805300721832029c1e104be448c10c4039813602841268667008e00e4029861d1bb9016e24784f50b2e029a029c2fd0b7a19f40e382a50c8a3eb41608b7707ba0d2a01cc0e70052057c18f4019833e06c42fc86b9006e014c00c808900b60bf47b980f5210a053401c408989660bf486286170c3a44a202dc66705fa43147b9861d1bea0f1a00cc5f90bee1ae417e828b15923d94039816305162b247b2807301860bf42de8019043243147b98349204606ec81c40198b7a19f4045828b15923d9403980c305fa16640f1880b02920c7c044805b01e6038c32280f10122150435084f3042a04a400c8cb481c70bf481c8665055203d4160848a81870bf42de8ddd0c2e186c3228163069203d481c81410006122c1bc812080a743fc0cf81b10bf217dc35c803705fa16f406180711bba3c6c30b861b0c3a19145bb831f0542383416083dd04320d2c25f81e100a5030e13181b105fa16f433e81af01c6076409380c283b319f42de81b104c606bc07182fd02c5005e00b8c8b191213fc64641af833e17e42fb86b905fa19f425980d321a219cc0a68f6b0c2216141978c19035e25a20d8c19f05fa004201bc1b10d2e067c17e832103b20794050854322e23c5406986170c36246c0f48f1b21aa37548bf842f0bfa0e740a084f7006e01ac86c41e9857613d41688d451052130c23041e583621a5c190909103621a5c19081e5099e22420f2c2bb0d2e0bf4237872083b306c434b83210d060aec48d87c31a8d06c60cf90b30a66034c0d88a9b099e2b520d8c93104e625d20d7c4c5129506a63248f4f1ec22a7a0cfcddf05fa06a48b8861b033e260c007cb81001d06a64b784cf12a5067e261896e832f065c7d98543014216f473b8292832f028417e8e550c1a3efc2f6418d84c609b20c5c12713f10626735828b18f905d63a78dba82c31d0c19c408786f6021a09dc5e30d8225c431c82b502c223c41778523047a25ac32285b502ea04ec49087a921821c9417d896d0e8a33fc8b88565066e0cf414b8e7b16fa0c04871850b108905d609d82ba82c3178c360897112160ad431c85c9047642e449b80d313d6252c49089c30a7a0c243bc806312d9056e4b885e3056a242c11d90b9000224dc2ad8e771cba3a0c73484ad13d21ef20acc6b912e204ec49082bb02b224dc17d801082b318e415a86b905c634f417e88f1223e30fc2a78235062504ee4b88159056a04ec4b7415992e2056449b89eb11e2148c89b896a82b325c40aac2b52172242a09dc6b90a8a04ec85980111df624dc39c88f105c225ac12b87e2828b0bec16c413b8a8a24dc815890a82070bdc02a400f801e040a069c00f01a5029e00780a68243003c0f24115801e1d72087c00f059d03d6007810e811f003c04740c9801e0322071c00f06fd03860078244813b003c1004099801e121203dc00f0449004e007801280e7003c1064071801e0c4202dc00f04c10166007809880af003c1104055801e1d22029c00f0a4d012e00787308093003c3954047801e1c62022c00f0e2900ee0078710805f003c37f402b801e1bd2014c00f0051007600780708037003c0f482cc80330ccc3c48d24802f06241328d50802b1344490400f8032101c00a8057002e006c02d80fb003a20dc007883305f20bec89b87f506ba0bbc2568634801f003c2c0883e803b007400780190d2e00ac162831a8057003c32a8407002a00ac42682f9055a1fec3c7881a8057006402c8057080e0ae400b80fb0036016c156802b226e0d742568c188057007400c800f0d2e0c7200ec015080e0064017805900ae0ae400b80fb0092011c16d803b003a213480582ad1a86115c140401d8076101c00a801900b2015c15c801d05fa432200ec00f01c220240078697003a1d84172917b0e7a17042e587b1091a135c01587a70a3e1f7a01dc407002a0b6c00c800f106e20cc2c08120805f003c180830b060e0b6c419402b80aa016c85684bd0869006600a840700ae00744fc802b06b6003c2e5869700ae012400b804701f6058c0b082e105fa132c85683b51baa135c733862d0c4208ac152830105560064290402b803a1f7c02a804b0092016c85581a90bbe10e200ac015005e00ec022802b22b6211a015c00f0d2e399c0154045805e44dc7628057003a27e417d8147001e1a5c00b805900b60b0c73184ad089e03ec27987a708821ca42838354807700bc00a800f0d2e007402b805500b2016c21c8435058600ec0a382fb1cba27e427a82d10bfa0a9a01dc00f1092215c3248463056a1eb43a78a9f109900be017814706d500be00a913f10b500663f9803b1009005609c800f003a01540258049008a016c18380151ea61cf43d88e4d0fbe006421d8439076e177c2a684190c8e45b200cc697009600640d48053103e13941658413113d005600a800f0d2e)))) (q (q (ReplayFast.packedGroup 6 0x1ae0028c4d022e1bac00480691ade0354096909d19da0eb46bb839b037e08a4009406980d20014626806b18c6037c20d80430012055c1298bbb1ace0fa43e9807720b61b6c381813d0986252a034c41b0c09010e004814b00d235cc021807b89f235d2021c005189a318c06f80690086359c22e800902ae2eec03b8d73000a313402e86f90dba019c821406980f601a4004812d02e101ee8188008808708cc0048013000a010c6ba8d7308ba0024626814b023e318a021c043177635cc22e80090c0a015c0028c4d022e037c02e86f90dba23445f287c705ad01ae0a5800880af052c631404382ae00262f28131193a14240214005800a35d40048c9d00fa04ac0048c9d000a35d42818043a00635ba01ec0b900d62eea004c0051aea002427c8d728027055c5dd4009800a35d427d8a071add001603f80051a7a00f4631800908ee10948108c290236393c6b48043206e35bc0098057116a2eea009cd3d036606f40e081b900c233b468a8d7719aa004c6b3405781021fbc6b34009801201fa01ec07f206600260c58604800b01fc3808ced001200146b14009a10a3da2002c08917ca0024631807900fe01ec0768127045e020c05286e9000a09e41698f33175a35cc6148d77023a0e6c369400581122f940048c6300f208bc03f807b014a1ba4389808301da2e340778127007a2eec0ab8c2901ba015c6bb80050dda0d448398d73053a35a203dc0b51f06345202bcc29019a043c0ea807b00ae35bc31a8d73016e40d2041c07f024e06d48258d76807b08bc056828f03da1ba438985e919aa3eec0e6852902e635dc0da89a4801302245f280ed00fe049c0ce80832066052c0a6847f04f20a446b98c29177635a4676811d08ae0e3483080b1007a1b54387800913490226063807f993a01fc2838d7280ff098c819816280c334f40dc806119a901f62808d7280d702cc5f2807d018235bc05780ab09fa10246ba40619a7a2e340d981bd038233b468a80611aed019e05e80b11ade23445f240138396019c0098fc31a79019e81181cb171a03a45dc4013802635cc091839301b205dc1a681cb1852436c2bc818f040e146c0338d6f00d60f2c13a406b93fa0d4a033cbbb02ee063c28d857903da1b8a030cfab004a082202dd0250822119c1434045838a0112029c183120100e6261851b095e00e40298a690c821694175825714260c14051405380a612bc0118ad713960bd40c18641012a284a029c0d300a500e601c8ad680a7130c4a58053099a2b5a029c4c30a3612bc01cc0230006018201bc2ef11e1008e485802312ea25a426e8003226e3d0c3d7871b0072271c01b8ac080734554478402380460bec001896f0d72151441482bb08a623c201bd0cd141d00ae3198ecb1e11007e4fa84c313e500661788294801f0c1c4a140038006178c00780d30032007c32e85dd0f063dcc8488fd9005638ec7068acf0a91007e00c82fd001e27ac06980030bc616f43c18f7321220be4355802b003d00d63918348805739dc2ad89e91d0612b41a4401f9d92178c2b482bb0f86084c03f8c8e801f0bf400c80030f0643147b9861b0056003c00f8b81006a127415a8037099e156430587930ed606144a44037899e254201ac4cf12a9007e2f18451088d003e17e90c50c36006400185e3001e007a015c0230005006600c8002804704ec0ad401f8006178c17e85bd0142150c0cb910502a210a41ae880b02ca059c09689f88033178c6ef4003833e00dc001801905fa17c400840198bae176417e909b0386006400f8ddd0cce176430d861d11720aa47f7831f00e2230200fc2fd218a03d414586170c75006617e8671013e176400c847901e9006617e8671013e04140b885d72136070c2ed85d9218a1874428866705420c7c03882d109ea0a9a001c037033e0bf42de80190006008c3338107020a007c0c58011218a3dcc85985fd2006098c30d861d006a028404f809b16ee00ac0f08219030e05dc161801d05420e7c216831f00e20872015c02906ea10d4037818f005500d617e81688057085c10c83dd013e026c0f08121003a011c277401f820a041c2de85830c06090c74180e1003e408423f83b104c60bf42de867d1ee605a40508345041d007e0828e830cfa16f419d82fd06e20d24131865b01ca028400f8071063e00ac27d882c80570c7c01588c906de230c20e8964805735fc2848ca2803f0bf41a480e501420b444618509003d008e0018019033e16f401186030056049c741402b8b060bf407a40238006067c17e80230056161c0c580f4805742cc27b40238006067c17e842d004642cc07a4023a10a1db2001c19f05fa004400c8037033e0bf433e86b90072000c037806704861e5421a8023063e19cc121815f013a4342011c06700d6377430b861d0791000e0cf8037003200ac01a8ddd013e00e435c82fd0b7a185c30e808900b60aa415183c900a63dc407a81630912008c0018dd303fe162a011c02322de13d2044c6b905fa01c46f184b308fa053407a8489078e102c0f9405b8d720c7a01ac19f006e1ae401a40539f061aec3ca403585fa16f48628f730c2e187401a82a3054a0c7c7068eba806b0a2c01a40398d720bf4050917101a6185c30e831f05460a2c0e880359ee205a2015c02b095a400c1d38f111de216f401584ad07be3cc412683732006) (q (ReplayFast.packedGroup 6 0x240018028803b000c01b801d11da00a603888f5098623c200ec029003a0c1c0428501006500de01491551216130c2c08031921e01c44824029805200c489b89468063007415a90b512310076001801d09a900a60018901132609bc4a380710062007a00ec32d046a0ad431c802909ba140427084e3010a19bc2e285cb006e007c038801c806f00dc210807112ee26048a182d0806f24e44a0893f230e42ec8b2401d803a24e2014c64906660cb40b782b50c7206a47a787ad0e4e1d3c6dc8b6d093e153c0df80291c5205fc138827704b21f445224029865a0ad40d4800300d600a2019c2b5000619240d4803700d100a615a832d066600a449b81a9128d00a612b81df0e721cf439387b122363d3c0298992803f017c0148a6f14d6007c53982b500ea000c2d786b90bb226d4026818312d2333c24e8ef119bd007e001801f136900a600180290066008c4ea82b50c922a7c3c58db3228a26a2019c029130a4554487402980fa262433083170a8a27ac12e82fb028a432c85b8da503ce050c09f8377086609243538179005201fc1458ef115923d948678ef700661f6c0d0854706f213c2019d0bf020a00cc380810b1f7e089a03fc18d10b101f6230897f124a095400188f50a26243a02fc07d00fe1b34512807d00fe017c2a7826f0d9a060c2d481ed1b4e066411a8a2906260dda03fc07d15c60ad45878a1e80fb000c47a40679336019c495407b8006238203cc24911c2000203bc9350ada247a021c0430c26362a03aca6f14d629b42918003136901ae0388022803f455400f40699b6a1a72033c94101fa25ba032c05b00bb37944cf405b8a56016c02e898480c3178c124405d898625c202dc00311fa016c4b0841f0b8e38b43bb8dcb00e2250c815891480b7016c1dd85bb0cfa178c6e98b810bc213ac126844b089a074c856917f0242053c47e8249047a03da02dc5e30d8239744d0800f12863bec4c790c7000623f202bc63d12e100f601e800080a30c8c6438327065a33fa027ca09131901366388e1f0c01012e2708978805b00a408682b70059011e2fe853e808b356442a8d5a8087115c22f403f85fe1574002403d917a057201dcf471c9607241bd8087090e0a6c2ef84190346198c7028065203d00e633f8356806300e44c9402d808e0d2a00ec4dd09c624ec6e9893480271a7c1778009800623b2002c01d000a00f464e4005802635cc0028c4d00621f5c2338d6900122f947c9802c8013004c6b98005189a00c42338d690fae117400e8051009e00246148111016e02d46b78d1502320e7c20288c7213e359c01d88970bc614dc2508d7716f21582016c01d177602f44688d6e803b004c30280131ae601ec0098d730b4e00b402180451ad20e7c0098d73000a31340048c29022200fc5c680d5118e10d42d883cb0062117424b8ee106fa427c7008d67067e175c17487f103a600740998d3d037a070475e8d151aee07ec0e74045802635cc0028c4d08ce00c60188043802635cc0048457185100b60168be5002635cc0028c4d001230a41f98043008a35a4233817a808b004c6b9840500f5010e0098d73001230a4002804b189900b60098d73008a35d427f8d6f0196140464e80050fae31340048c2901b60444016803f00ba1be437e86ef009a384402190db01f1010e1d28042809b004c6b98005189a002461480db0222126c07c404b892e126c7d14045802623443024043835a0184099801c8063001462680091f4630a2009c005189a00c46ba8043002635bc0048c290a06327409a8fa308ba11ac14c8d688063010c0098d6f000a31340048c2901b6044402280310de605345f282031775011602180131ade001462680091852036c08880f90dda1c0c3728fa308ba318c0b380c517ca02dc7b7852507e64142021c0091852010c1d3804a808740c4018cc9d001230a40098d6f000a313406d8111005a093422e81010dfa140c6ba84731ad2082c15991468027004c0048a0702c5004e018814d1776004c126845d000a31340048c2901b6044402183cb02021be436e908117ca3b8c8c288848087010c81f4031849a11740048c29000a313464e8fa3006201145dd83e10097116c6b340458796001462680091852036c08881010df21b74840804a8063093422e8005189a002461480db0222040437e86eb0df21b7464e8013075601145dd80b90062012e5f28ee309fa35d2022ce0f0087374c53e403180ea413c147809307e608dc4a780d71a29004e7379041002240ba004c00900ae001462680df0026010c0188d66808701a46b78043000a31341298d7300ba40943eb81191ad100c60048157177601dc0098005189a037c0348d6f0086011436d8703027a12c46ba803100d235bc004815717760f6c06a8043025a0014626803f022e40941c984551ad20e7c202801d00ce0ba2022c3db00d235bc0218005189a410c840804d01762f9407f8d15008a35cc81282831ad101160348d6f0012001462683ab022a0114054401380d235bc0218009002600c68248d7280271be4382801317ca001462680df00d235bc0048157177601dc09e84b111a235d2009c009006202c4009403180f2001462681170dfa1be406f800900d235bc06a812d007e01ac68a804b1aee11ec66a81cb003a0e941cf8d671ad200c41a0805b111a1b1429b81a519d9) (ReplayFast.packedGroup 6 0x8427880150092008e78c808e802b025c00a84d1126d00562aa801500ae24b42bb843f12e100562aa819b0029008601c80230d6e000c30b86230c4202242aa802100e201ac02e82b1060612646c1887d1a890086033823f0cfe008426384d312763ef4027402180ee24b44cb830306d235ec1c28ee1070636ac0108025004e01b40378aa3005a069c2ff40778336134c48e84c71f7a2492033c96100ea247c033895c8073008c26b86b70006022401c84df12c201d448f8067833624d201cc07b124625e441189390c660b5417383031cfa14040b040239d0a1ac432f80890072008a032c0651335008e09480670046155403b80970cae019201cc6b50d62197c0448e850252008c2aa8077049a0da46c8909f1416366c730841d007102a617681da814f01f4050c31704ba3d2c03c40898112029c0548661014212642498a3c8153198401986610cba191c30b8071125a24a42d5863305e6145430f8cfd0a9e154c3d1892b124e1c6c2d6853102fe1cb448140a7814e022405086610c463d2c8ae86ad0d4a02a46d184d9124902a6330865f11ad029e32f824c814b01f409240898112188426984c709a2252c78c89688113029435186ad0cc20aec04480851a8d0296050865f014a1a940538ee7093201aa053c0a10c42137c26c8075098201a2052c06b0132028432e805b00d2144433c84430b85028632f807b014a0bc405040a58cbe0bc400880a50c7e1984411865d0c2e029c78484a30f461e8450c8a1d1d3a3b440db8a16814f197c47940a58cbe198449140a18c460bdc0508f128147134c4a6401180fa0042050c6a50009027e78482f3046e3ada027c94b09a2013a040c06909b601d2009c08101d5000e0018012813b000c28e400b8006002a04dc0030929025e00183e6812b000c10d40938006234a048c0031109023e0018330811b000c359408b80063072044c00314a5021600187508107000c8814081800626aa03fc0030d7901f600186c280f7000c4bd40758006258a039c003122d01c6001892e80d7000c4cf40698006261a030c00312e5017e0018a1080bb000c4a2405b80062662029c00313fd01460018956809f000c52f404d800623fa025c0031321011e001890b09a2245a021c00314f900fe001899c807b000c02e403987de252a01bc00307c900ce4d7800309a226c2018c0030a5d006631f830d003100a6001803e804724fc28c8928803f0a6c08440079346000e001800712e1000e2618003000e261200ec64b153d0046124803c801f126432687590f260d8c23640098bc204ba001c009000e007c35c800300e223f44a18efb131e1b3400840098012001c4d04009801e00240388003003a138c72987ab1b96001c47e8bc5128500264b2800912c1007e02d899a803b01c40088305000e250a008c0071229003e00f80071336003c35c84b4801f004417083c1003e001c4cd85af0cfa176c0e981d71ba601c400e800f097a135c4a18257058e1cf43d881ab1341004600f8007133616bc1e080110d2a1ae430d801d097d007e0038064803b01c400e800f800e003a00ecdd300e2000c003801d1342001c09c8dd300e225e402582ef0ca61a743d58dcb1b8e250a00ec9cf13ca26dc21889c680271af432f86b2801f003c4d040078026008c00e8007056a127400180610ffe341200ec00311e2148c4b5913702aa24da003c01f0046178c0098003003a0ad47938007049a3cc414b80510a5a064c355859d1e8a0a9c01891750052021c3af40318f0e140c4254029800e178c20d900322ea0a14098808711f208f4136401f8046178c009801d056a056c77d8097006612742618d59003e09348ba84751b59008e009801d056a00dc0118efb005235641268c6b150e007c8ba84c302b100a624e803112dd008e01b80230026000c00e82b50d7225bc24e80290d7223ec15a867d049a3cc4801917507561c8c2f084ed076e021c1de89950ae238a402740378046004c00e82b500661ae44b7849d006e3c9c126803910623224355827c80731ae427d8509098632342748982806f1ae4001802991c23412011c0130006007415a802900661ae42b582971d06213c01140339556354c2828f271ab100a611a80130006007415a808f01ae00a412485af0d7217648ab88cd0c2e187418090d70d261abc17082fb00623aa419b8d5901a21d148388c330e9e0a9440188ea806312740ac402981ae023c77d852d008e38a2011c8e31911004e00e82bb0cc23d9456480031de2004c35c85d90eca3a54146831300e63bec81c854d073a010c0ac401380623bc400e82bb0cc209e41458f651592000c15a867d1cd6004c011802900f60004344868b0b0a03bc4688df3087217541f984ed007204a462f8189188e2f7405f816d1bb100a67358ef105163d9456480050d5600cc01b849d00520cb46b0403783ee25ba019cd0f18ea04a428584ed20cd008e001807105f6008c470849d1a1d004e00182bb003a0b8417182ef002623c40388451219500c6778801d057619841458f650006228c4708e9501ed007600e80310012000c1778900806300c403882fb004612740198f27056a0a2c69b40338046127415a8028806300244a3801d1f6e2462014cc851de2325a004c009095e130c0118009003a130c0cc8936801300740cc800922aa00c2004c01d0332))) (q (ReplayFast.packedGroup 5 0x3e7c480070026373c3d0874f056a1e6c6d9801d001e135c2768e7312e9003e15a80070026373c325802b09221e9436582f1002e003c0214017802e0aec1458d4900fe100a00bc045002e000c0b58b60800f01cc003806b008200b401d805d04ba034c8ae8038807700fc01d8048807f00fc09c804d00a2012c2578090809b133c030404b93ae01a201dc03b000d0126003806b0c92163201fc03f0f5a1d3c03d8dbb00d501068aa804c807f001c0358649007e00ec34c403f800e138403d403b8ba601ca016c06100e200ec01687ac8077001c1858655221201ca005c5e3001500d62f18034806f044c01b40339e2a00da012ccbd006d007e2ec8036802316cc01b400f885600da005c0250016007c008800f0491002e00f8011004a003c470800a801f051c17b90c321f21aac007805f099e014a00fc0250776007c02a8ea105ee1aac03c40258126004603e803b002200dc01f824d0bc20b7411d80010ab63a0c73b89e90e7d004601b803f049a009412480010472028400882bb1f4e00ca01fca8700771a5c01b85c9000e01940118633083e08ec178885c806f25bc268803e806b0bdc0c8401f828e032200dc97509a2001a005c07d0001001e00580068027155c026400f85e20012005c01b0116002c3b5803f00e61724035800f19f6012a007c01b011601f4000801300161c7c01f80730b9216e4007854f012a15242ee8e8502a6065418080cf008208c402e81d71e9238e4752400f803601f4009806b00161dac039803f21ea16840288073003600fc069913900b9002e3a387330036003c26b8049014e022c02b801f00d2051c87c82f70015007e042807109ae006c26c84db00f6008c01b801f00b61964758401f9d4e0dec725808700761124243801f076e3c7401a4037832a392c01b40578112135c04c902d0101012639d805d205601ca005c07100160214893400f801e024201cc03900d1003e00d800f004601f425a400f80d6006c01f804900a23ec403d80610c6e423421f800f00b501261e5808e80731314028401b80360242016c74f140a01aa00dc02d0bb2018400d877b1e32012200dc061005a176401c807b09d23d8c00d8049899e014201cc06b00c2127431b80711e761e2c22e843f049a01ac038864f05620aec12a86d6805b00e403d806100d60174041802c80733ec4047402d8c9a36ec16f878c804701d4268895a801b024400684450045003600687ab1b961b242688937060e131c3c889690272111404d400d81220dbc726856709a225b4006895a802301f400884990249009e24087ab05d615fc73f8dc8804b178c0524015802a00867b18090802b) (q (ReplayFast.packedGroup 4 0x2e0038013000a02246e787a1000205d4001800920ae45344bb84c312cd002615a80071b9e1e84002863f06020c5c04f806312050016007801080030004005900d000e0bc40028001001600d4003859f05e2003400e90930f461e6c3d2876b1b661b2c004804722660c3428189e68013001c00c877112190006003859f001e0bc431f8001128e17142ca8016800300c433f8007001e0f8c3d1876b0b3e0bc40148005120a172411d817d13860004011804f03fa002200bc00d1271004600b8936801f0244007800707c61e6c6f0902b008d003e00780130036023c00f8011000e0eec01b8059005e075c09c81810b4a027200dc007001e004c04780330046006c18384e3004d0076003863d0c6625c2007c00f000e005c4ba87351215005e2688006801f07b416280070052373c3d0879b1bc22f148158301104e00c400f8da9001e13a4049400f8e9e24546dd890c800700f4001800709a225b2001c013000600a40038dcf0f421d3c32582b500561e6c6f0863f003a01fc00f8129126e2f1412b830120ae3d8c01180a912d1000e00380130c960ad40158129001e008c00380131b9e1e843a782b50f3636cc00e84630006024427489748007008c00380131b9e1e6c6d98463056a1e843a7801d0c7e005c0018301013e242a00bc02512e9) (ReplayFast.packedGroup 2 0x400280d30206010a000c03d000e004c00080090006002c2688974801714dc15a80071b9e1e6c6d987a10e9e45543c0854f00160fcc48490f11215002e23180228013001c0098dcf0f421d3c6dd800b0026000400f8003001200840028089011a000400f8015000e13c43bd8f190145))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22165 : (runProg 6 (evenMask 217) (s22165,get4 s22165 0) p22165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h32 h46 h48 h64 h78 h79 h87 h90 h96 h106 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22165 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4172,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1108,(R Z5257 u87 87),Z1108,Z1108⟩,⟨Z2005,Z7076,Z2005,Z2005⟩,Z2907⟩,⟨⟨(R u65 Z207 65),Z4548,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1358,(R Z5667 u106 106),Z1358,Z1358⟩,⟨Z2234,Z7432,Z2234,Z2234⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z515 u15 15),(R (R Z4920 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1553,Z5871,Z1553,Z1553⟩,⟨(R u48 Z2461 48),Z7634,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3430⟩,⟨⟨Z871,(R (R Z5031 u15 15) u79 79),Z871,Z871⟩,⟨Z1815,(R Z6531 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z7786 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4236 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,(R Z5287 u87 87),Z1128,Z1128⟩,⟨(R u48 Z2044 48),Z7129,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z274 78),(R Z4610 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1389,Z5717,Z1389,Z1389⟩,⟨(R u48 Z2261 48),Z7456,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3237⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6138,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2581,(R Z7666 u64 64),Z2581,Z2581⟩,Z3550⟩,⟨⟨Z958,(R (R (R Z5055 u15 15) u79 79) u124 124),Z958,Z958⟩,⟨(R u68 Z1853 68),(R Z6649 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),(R Z7842 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4364,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1205,Z5476,Z1205,Z1205⟩,⟨(R u57 Z2089 57),Z7216,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u26 Z2955 26) 57)⟩,⟨⟨(R u4 Z352 4),Z4693,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5776 u106 106) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2347,Z7501,Z2347,Z2347⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u78 Z632 78),(R (R Z4975 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1663 1),Z6338,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z7699,Z2647,Z2647⟩,Z3614⟩,⟨⟨(R u4 Z990 4),(R Z5149 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),(R Z6868 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2806,(R (R Z4064 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4476 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1277 121),Z5531,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2193,(R Z7342 u64 64),Z2193,Z2193⟩,(R u121 Z3038 121)⟩,⟨⟨(R u1 Z405 1),(R Z4726 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1500,Z5823,Z1500,Z1500⟩,⟨(R u48 Z2407 48),(R Z7566 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3376⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5009 u15 15) u79 79) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1764 u106 106),(R Z6446 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2691,Z7736,Z2691,Z2691⟩,Z3778⟩,⟨⟨(R u117 Z1056 117),Z5188,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6983,Z1963,Z1963⟩,(R u117 Z2846 117),(R (R Z4108 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4180 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,(R (R Z5265 u87 87) u124 124),Z1115,Z1115⟩,⟨Z2012,Z7089,Z2012,Z2012⟩,Z2911⟩,⟨⟨(R u65 Z214 65),(R Z4560 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1368,(R Z5671 u106 106),Z1368,Z1368⟩,⟨Z2238,Z7438,Z2238,Z2238⟩,Z3197⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4926 u15 15) u79 79) u87 87),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1558 32),Z6006,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u48 (R u46 Z2469 46) 48),Z7641,(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3446⟩,⟨⟨Z897,(R (R Z5035 u15 15) u79 79),Z897,Z897⟩,⟨(R u4 Z1822 4),Z6562,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z7807 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4246 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1136,(R Z5291 u87 87),Z1136,Z1136⟩,⟨Z2057,(R Z7136 u64 64),Z2057,Z2057⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4629,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1393,(R Z5753 u106 106),Z1393,Z1393⟩,⟨(R (R Z2292 u106 106) u124 124),Z7466,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3246⟩,⟨⟨(R u68 Z580 68),(R (R Z4961 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1611 32),Z6202,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2601,(R Z7677 u64 64),Z2601,Z2601⟩,Z3568⟩,⟨⟨(R Z968 u87 87),(R Z5065 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1860 68),Z6682,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2760 53),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4380,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5495,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u121 Z2125 121),(R Z7237 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z366 68),(R Z4698 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1470,(R (R Z5780 u106 106) u124 124),Z1470,Z1470⟩,⟨(R u46 Z2353 46),Z7506,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3331⟩,⟨⟨(R Z651 u79 79),(R (R Z4991 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1700 65),Z6358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z7707,Z2661,Z2661⟩,Z3619⟩,⟨⟨(R u68 Z1006 68),(R Z5155 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1919,(R Z6916 u64 64),Z1919,Z1919⟩,(R u53 Z2810 53),(R (R Z4076 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4496,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u26 Z1300 26),(R Z5550 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2204,Z7401,Z2204,Z2204⟩,Z3072⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4904 u15 15) u79 79) u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u26 Z1505 26),Z5830,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2439,Z7581,Z2439,Z2439⟩,Z3385⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z5013 u15 15) u79 79) u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1782,(R Z6490 u64 64),Z1782,Z1782⟩,⟨(R Z2713 u124 124),(R Z7753 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3789⟩,⟨⟨(R u117 Z1069 117),(R Z5213 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1972 u110 110),(R Z7021 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z2881 u64 64),(R (R Z4114 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4188,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,(R (R Z5275 u87 87) u106 106),Z1119,Z1119⟩,⟨Z2025,Z7108,Z2025,Z2025⟩,(R u57 Z2922 57)⟩,⟨⟨Z228,(R Z4574 u106 106),Z228,Z228⟩,⟨Z1375,(R Z5684 u124 124),Z1375,Z1375⟩,⟨Z2242,(R Z7443 u64 64),Z2242,Z2242⟩,(R Z3207 u110 110)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4932 u15 15) u79 79) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1566,Z6066,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7649,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3500⟩,⟨⟨(R Z915 u90 90),(R (R Z5045 u15 15) u79 79),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1831 4),Z6602,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R Z7826 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4314,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,(R Z5309 u87 87),Z1151,Z1151⟩,⟨Z2072,Z7160,Z2072,Z2072⟩,Z2946⟩,⟨⟨(R u4 Z335 4),Z4673,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1401 32),(R Z5762 u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u46 Z2299 46),Z7477,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3259⟩,⟨⟨(R u68 Z587 68),(R (R Z4965 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1618 32),Z6294,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2608,(R Z7687 u64 64),Z2608,Z2608⟩,Z3575⟩,⟨⟨(R u4 Z976 4),Z5100,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1865,(R Z6730 u64 64),Z1865,Z1865⟩,(R u117 Z2782 117),Z3886⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4398,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1234 u96 96),Z5505,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2141 46),Z7262,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z373 68),Z4705,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1475,(R Z5785 u106 106),Z1475,Z1475⟩,⟨(R u48 (R u46 Z2360 46) 48),Z7525,(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,Z3352⟩,⟨⟨(R u78 Z683 78),(R (R Z4996 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1734,Z6382,Z1734,Z1734⟩,⟨Z2667,Z7720,Z2667,Z2667⟩,Z3647⟩,⟨⟨(R u68 Z1013 68),Z5166,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u46 Z1935 46),Z6941,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u53 Z2820 53),(R (R (R Z4083 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4510,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u26 Z1310 26),Z5564,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2219,(R Z7422 u64 64),Z2219,Z2219⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5837,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7602,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3417⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1796,Z6495,Z1796,Z1796⟩,⟨(R Z2717 u124 124),Z7760,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3806⟩,⟨⟨Z1088,(R Z5223 u87 87),Z1088,Z1088⟩,⟨(R Z1976 u110 110),(R Z7030 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2894,(R Z4122 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4214 u87 87) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1124,(R Z5280 u87 87),Z1124,Z1124⟩,⟨Z2029,Z7120,Z2029,Z2029⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z254 u14 14),(R (R Z4580 u106 106) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1381,Z5704,Z1381,Z1381⟩,⟨(R u48 Z2248 48),Z7450,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6110,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7655,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3530⟩,⟨⟨Z938,(R (R Z5049 u15 15) u79 79),Z938,Z938⟩,⟨(R u4 Z1837 4),Z6622,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7835,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4336,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1186,Z5430,Z1186,Z1186⟩,⟨(R Z2081 u112 112),Z7190,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 (R u26 Z2950 26) 57)⟩,⟨⟨(R u4 Z345 4),(R Z4682 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5766 u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2342 u110 110),(R Z7482 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3292⟩,⟨⟨Z599,(R (R Z4970 u15 15) u79 79),Z599,Z599⟩,⟨(R (R u32 Z1629 32) u64 64),Z6318,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2623,Z7694,Z2623,Z2623⟩,Z3593⟩,⟨⟨(R u4 Z984 4),Z5113,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z6838 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2786 117),Z3954⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4414,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5522 u106 106),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2151,(R Z7286 u64 64),Z2151,Z2151⟩,(R u57 Z3014 57)⟩,⟨⟨Z387,Z4714,Z387,Z387⟩,⟨Z1496,Z5794,Z1496,Z1496⟩,⟨(R u48 Z2402 48),(R Z7551 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3359⟩,⟨⟨(R u78 Z690 78),(R (R Z5001 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1760 u106 106),Z6407,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2677,(R Z7726 u64 64),Z2677,Z2677⟩,Z3721⟩,⟨⟨(R u53 Z1027 53),Z5171,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1940,Z6973,Z1940,Z1940⟩,(R u117 Z2834 117),(R (R Z4092 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4524,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1341,(R Z5585 u124 124),Z1341,Z1341⟩,⟨Z2224,Z7426,Z2224,Z2224⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z4916 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1535,Z5862,Z1535,Z1535⟩,⟨(R u48 (R u46 Z2455 46) 48),(R Z7622 u64 64),(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,Z3424⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z6515,Z1805,Z1805⟩,⟨(R u53 Z2723 53),(R Z7775 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3828⟩,⟨⟨Z1101,(R Z5247 u87 87),Z1101,Z1101⟩,⟨Z1984,Z7068,Z1984,Z1984⟩,Z2903,(R Z4150 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4174,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1110,(R Z5259 u87 87),Z1110,Z1110⟩,⟨Z2007,Z7080,Z2007,Z2007⟩,Z2908⟩,⟨⟨(R u65 Z208 65),Z4552,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1363,(R Z5668 u106 106),Z1363,Z1363⟩,⟨Z2235,(R Z7433 u64 64),Z2235,Z2235⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z517,(R (R (R Z4922 u15 15) u79 79) u87 87),Z517,Z517⟩,⟨(R u32 Z1554 32),(R Z5872 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 Z2463 48),Z7637,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3441⟩,⟨⟨(R u26 Z882 26),(R (R Z5032 u15 15) u79 79),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1816,Z6534,Z1816,Z1816⟩,⟨(R u53 Z2736 53),Z7788,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4238 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,(R Z5288 u87 87),Z1130,Z1130⟩,⟨(R u48 Z2047 48),Z7131,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z2938 121)⟩,⟨⟨Z277,(R Z4611 u124 124),Z277,Z277⟩,⟨Z1390,Z5724,Z1390,Z1390⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7458,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3243⟩,⟨⟨(R u4 Z566 4),(R (R Z4957 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1607 32),Z6150,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2582,(R Z7672 u64 64),Z2582,Z2582⟩,Z3563⟩,⟨⟨(R Z964 u87 87),(R (R Z5056 u15 15) u79 79),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1854 68),(R Z6650 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),(R Z7847 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4366,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1221,(R Z5478 u124 124),Z1221,Z1221⟩,⟨(R u57 Z2095 57),Z7221,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u26 Z2956 26) 57)⟩,⟨⟨(R u4 Z353 4),Z4694,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z5777 u106 106),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u48 (R u46 Z2349 46) 48),Z7502,(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1689 65),Z6342,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7700,Z2649,Z2649⟩,Z3615⟩,⟨⟨(R u68 Z999 68),(R Z5151 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R Z6873 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2807 53),(R (R Z4066 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4478,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1279 121),(R Z5543 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z7361 u64 64),Z2194,Z2194⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z415 65),(R Z4728 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5825 u124 124),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u48 Z2409 48),Z7567,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3380⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5010 u15 15) u79 79),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1765,Z6458,Z1765,Z1765⟩,⟨Z2693,(R Z7740 u64 64),Z2693,Z2693⟩,Z3780⟩,⟨⟨(R u117 Z1058 117),Z5189,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,(R Z6991 u64 64),Z1966,Z1966⟩,Z2859,(R (R (R Z4110 u15 15) u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4182,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,(R Z5266 u87 87),Z1116,Z1116⟩,⟨Z2014,(R Z7094 u64 64),Z2014,Z2014⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z218 65),(R Z4568 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1370,Z5681,Z1370,Z1370⟩,⟨Z2239,Z7439,Z2239,Z2239⟩,Z3199⟩,⟨⟨(R Z541 u79 79),(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1560 32),Z6010,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u48 Z2472 48),(R Z7642 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3491⟩,⟨⟨(R Z911 u90 90),(R (R Z5042 u15 15) u79 79),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1825 4),(R Z6566 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z7811 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4248 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1137,(R Z5302 u87 87),Z1137,Z1137⟩,⟨Z2059,(R Z7144 u64 64),Z2059,Z2059⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z329 u79 79),Z4632,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1394,(R Z5755 u106 106),Z1394,Z1394⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7473 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3247⟩,⟨⟨(R u68 Z581 68),(R (R Z4962 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1612 32),Z6226,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,Z7679,Z2602,Z2602⟩,Z3570⟩,⟨⟨(R Z969 u87 87),(R Z5071 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1862 68),(R Z6686 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2762 53),Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4382 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1231 u87 87),Z5498,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2126 121),Z7242,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z367 68),(R Z4700 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1471,(R Z5781 u106 106),Z1471,Z1471⟩,⟨(R u46 Z2354 46),(R Z7511 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3339⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1706,Z6362,Z1706,Z1706⟩,⟨Z2662,(R Z7711 u64 64),Z2662,Z2662⟩,Z3620⟩,⟨⟨(R u68 Z1008 68),(R Z5156 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,(R Z6931 u64 64),Z1924,Z1924⟩,(R u53 Z2817 53),(R (R Z4078 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4500,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u26 Z1302 26),Z5560,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2207,(R Z7410 u64 64),Z2207,Z2207⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4906 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u26 Z1507 26),Z5834,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2441,Z7582,Z2441,Z2441⟩,Z3386⟩,⟨⟨Z758,(R (R (R Z5015 u15 15) u79 79) u106 106),Z758,Z758⟩,⟨Z1787,(R Z6492 u64 64),Z1787,Z1787⟩,⟨(R Z2714 u124 124),Z7754,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3799⟩,⟨⟨(R Z1070 u87 87),(R Z5214 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1973,Z7022,Z1973,Z1973⟩,(R Z2883 u64 64),(R (R Z4116 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4198 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,(R (R Z5276 u87 87) u106 106),Z1121,Z1121⟩,⟨Z2026,Z7112,Z2026,Z2026⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z249 u14 14),(R Z4576 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1377,Z5685,Z1377,Z1377⟩,⟨(R u48 Z2243 48),Z7444,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4933 u15 15) u79 79) u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1568,Z6070,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7650,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3501⟩,⟨⟨(R Z916 u90 90),(R (R Z5046 u15 15) u79 79),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1833 4),Z6606,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z7831 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4316,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1153,(R (R Z5311 u87 87) u124 124),Z1153,Z1153⟩,⟨(R Z2077 u112 112),(R Z7162 u64 64),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z339 4),Z4676,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5763 u106 106),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u46 Z2302 46),(R Z7478 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3260⟩,⟨⟨(R u68 Z589 68),(R (R Z4967 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1620 32),Z6298,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2610,Z7688,Z2610,Z2610⟩,Z3577⟩,⟨⟨(R u4 Z978 4),Z5101,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R Z6792 u64 64),Z1871,Z1871⟩,(R u117 Z2783 117),Z3914⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4406,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1235,(R Z5506 u124 124),Z1235,Z1235⟩,⟨(R u46 Z2143 46),(R Z7264 u64 64),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z377 68),Z4706,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1476,(R (R Z5786 u106 106) u124 124),Z1476,Z1476⟩,⟨(R u48 (R u46 Z2362 46) 48),Z7528,(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,Z3353⟩,⟨⟨(R u78 Z684 78),(R (R Z4998 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1738,Z6394,Z1738,Z1738⟩,⟨Z2668,(R Z7722 u64 64),Z2668,Z2668⟩,Z3651⟩,⟨⟨(R u68 Z1015 68),Z5168,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1936,(R Z6945 u64 64),Z1936,Z1936⟩,(R u53 Z2821 53),(R (R (R Z4084 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨Z175,Z4512,Z175,Z175⟩,⟨(R u26 Z1311 26),Z5565,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2220,Z7423,Z2220,Z2220⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4912 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1515 32),Z5856,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7604 u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3418⟩,⟨⟨Z811,(R (R (R Z5019 u15 15) u79 79) u106 106),Z811,Z811⟩,⟨Z1799,Z6498,Z1799,Z1799⟩,⟨(R Z2718 u124 124),(R Z7762 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3823⟩,⟨⟨Z1090,(R (R Z5225 u87 87) u106 106),Z1090,Z1090⟩,⟨Z1977,(R Z7035 u64 64),Z1977,Z1977⟩,Z2895,(R Z4124 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4216 u87 87) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,(R Z5281 u87 87),Z1125,Z1125⟩,⟨Z2030,Z7122,Z2030,Z2030⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z262 78),(R Z4584 u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1384,(R Z5706 u124 124),Z1384,Z1384⟩,⟨(R u48 Z2253 48),Z7451,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z4952 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6114,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2560,Z7657,Z2560,Z2560⟩,Z3531⟩,⟨⟨Z940,(R (R (R Z5051 u15 15) u79 79) u124 124),Z940,Z940⟩,⟨(R u4 Z1838 4),(R Z6626 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R Z7836 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4348,Z88,Z88⟩,⟨(R u32 Z1191 32),Z5453,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2082 u112 112),Z7196,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z346 4),Z4688,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5767 u106 106),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R Z2344 u110 110),(R Z7487 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4971 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6322,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2634,Z7695,Z2634,Z2634⟩,Z3594⟩,⟨⟨(R u4 Z986 4),Z5114,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),(R Z6847 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2787 117),(R (R Z4052 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4416,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),Z5523,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2154 46),(R Z7292 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z389 1),Z4716,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1497,Z5795,Z1497,Z1497⟩,⟨(R u48 Z2403 48),Z7554,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3372⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1761,Z6414,Z1761,Z1761⟩,⟨Z2678,(R Z7731 u64 64),Z2678,Z2678⟩,Z3756⟩,⟨⟨(R u53 Z1032 53),Z5182,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1942 46),Z6976,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u117 Z2835 117),(R (R Z4098 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4536,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1346,Z5586,Z1346,Z1346⟩,⟨Z2228,Z7428,Z2228,Z2228⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4917 u15 15) u79 79),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u78 Z1536 78),Z5865,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 (R u46 Z2456 46) 48),(R Z7626 u64 64),(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,Z3425⟩,⟨⟨(R u65 Z845 65),(R (R Z5027 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z6526,Z1808,Z1808⟩,⟨(R u53 Z2725 53),Z7779,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3829⟩,⟨⟨Z1103,(R (R Z5248 u87 87) u106 106),Z1103,Z1103⟩,⟨Z1986,Z7070,Z1986,Z1986⟩,Z2904,(R Z4152 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4176,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1113,(R Z5260 u87 87),Z1113,Z1113⟩,⟨Z2008,Z7083,Z2008,Z2008⟩,Z2909⟩,⟨⟨(R u65 Z212 65),(R Z4554 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1364,(R (R Z5669 u106 106) u124 124),Z1364,Z1364⟩,⟨Z2236,Z7434,Z2236,Z2236⟩,Z3158⟩,⟨⟨Z529,(R (R (R Z4923 u15 15) u79 79) u87 87),Z529,Z529⟩,⟨(R u32 Z1555 32),Z5923,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 (R u46 Z2465 46) 48),Z7638,(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,Z3443⟩,⟨⟨Z887,(R (R (R Z5033 u15 15) u79 79) u124 124),Z887,Z887⟩,⟨Z1817,Z6538,Z1817,Z1817⟩,⟨(R u117 Z2737 117),(R Z7790 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4240 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R (R Z5289 u87 87) u124 124),Z1134,Z1134⟩,⟨(R u48 Z2050 48),Z7132,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z302 u15 15),(R Z4612 u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1391,Z5731,Z1391,Z1391⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7460 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3244⟩,⟨⟨(R u68 Z574 68),(R (R Z4958 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1608 32),Z6162,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2585,Z7673,Z2585,Z2585⟩,Z3564⟩,⟨⟨(R Z966 u87 87),(R Z5062 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1857 68),Z6654,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),(R Z7848 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4368,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1224,Z5482,Z1224,Z1224⟩,⟨(R u121 Z2121 121),(R Z7226 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z361 68),Z4696,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1447,(R Z5778 u106 106),Z1447,Z1447⟩,⟨(R u48 (R u46 Z2350 46) 48),Z7503,(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,Z3319⟩,⟨⟨(R u78 Z634 78),(R (R Z4977 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1692 65),(R Z6346 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z7702,Z2659,Z2659⟩,Z3616⟩,⟨⟨(R u68 Z1002 68),(R Z5152 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),(R Z6882 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2808 53),(R (R Z4068 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4480,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),(R (R Z5548 u106 106) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z7387 u64 64),Z2196,Z2196⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z418 65),Z4730,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1502 32),Z5826,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2418,(R Z7577 u64 64),Z2418,Z2418⟩,Z3382⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5011 u15 15) u79 79),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1771,Z6462,Z1771,Z1771⟩,⟨Z2696,Z7743,Z2696,Z2696⟩,Z3784⟩,⟨⟨(R u117 Z1059 117),(R Z5191 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1969,(R Z7000 u64 64),Z1969,Z1969⟩,Z2878,(R (R (R Z4112 u15 15) u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4184,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1117,(R (R Z5269 u87 87) u106 106),Z1117,Z1117⟩,⟨Z2021,Z7096,Z2021,Z2021⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z219 65),(R Z4569 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1372,Z5682,Z1372,Z1372⟩,⟨Z2240,Z7441,Z2240,Z2240⟩,(R Z3205 u110 110)⟩,⟨⟨Z543,(R (R (R Z4928 u15 15) u79 79) u87 87),Z543,Z543⟩,⟨(R u32 Z1562 32),Z6022,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2507,Z7646,Z2507,Z2507⟩,Z3495⟩,⟨⟨Z913,(R (R Z5043 u15 15) u79 79),Z913,Z913⟩,⟨(R u4 Z1827 4),(R Z6568 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z7822 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4250 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1141,(R Z5306 u87 87),Z1141,Z1141⟩,⟨Z2062,(R Z7151 u64 64),Z2062,Z2062⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4644,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5757 u106 106),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7474,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3256⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1614 32),Z6262,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2606,(R Z7681 u64 64),Z2606,Z2606⟩,Z3572⟩,⟨⟨Z970,(R Z5072 u87 87),Z970,Z970⟩,⟨(R u68 Z1863 68),(R Z6706 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2780 117),Z3883⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4384 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5502,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 Z2128 121),(R Z7256 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z371 68),Z4701,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1472,(R Z5782 u106 106),Z1472,Z1472⟩,⟨(R u46 Z2356 46),Z7516,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3341⟩,⟨⟨(R u78 Z680 78),(R (R Z4993 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,⟨Z2665,(R Z7717 u64 64),Z2665,Z2665⟩,Z3635⟩,⟨⟨(R u68 Z1010 68),Z5161,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1925,Z6934,Z1925,Z1925⟩,(R u53 Z2818 53),(R (R Z4080 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4504 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u26 Z1305 26),Z5562,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2210,Z7417,Z2210,Z2210⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4907 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1509,(R Z5835 u124 124),Z1509,Z1509⟩,⟨Z2444,(R Z7596 u64 64),Z2444,Z2444⟩,Z3412⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1788,Z6493,Z1788,Z1788⟩,⟨Z2715,Z7756,Z2715,Z2715⟩,Z3801⟩,⟨⟨Z1076,(R Z5217 u87 87),Z1076,Z1076⟩,⟨(R Z1974 u110 110),(R Z7026 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2891,(R (R Z4118 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4208 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1122,(R Z5277 u87 87),Z1122,Z1122⟩,⟨Z2027,(R Z7117 u64 64),Z2027,Z2027⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z250 u14 14),(R (R Z4578 u106 106) u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1378,Z5686,Z1378,Z1378⟩,⟨Z2245,Z7447,Z2245,Z2245⟩,(R Z3209 u110 110)⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4934 u15 15) u79 79) u87 87) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1571,(R Z6098 u64 64),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3505⟩,⟨⟨Z917,(R (R Z5047 u15 15) u79 79),Z917,Z917⟩,⟨(R u4 Z1834 4),Z6610,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R Z7832 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4328,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,(R Z5312 u87 87),Z1182,Z1182⟩,⟨(R Z2078 u112 112),Z7164,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z340 4),Z4678,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5764 u106 106),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2334,Z7480,Z2334,Z2334⟩,Z3261⟩,⟨⟨(R u68 Z590 68),(R (R Z4968 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1623 32),Z6310,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2611,Z7691,Z2611,Z2611⟩,Z3589⟩,⟨⟨(R u4 Z980 4),Z5107,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z6820,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2784 117),(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4410 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5507 u124 124),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u46 Z2147 46),(R Z7277 u64 64),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z378 68),Z4707,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1487,(R (R Z5787 u106 106) u124 124),Z1487,Z1487⟩,⟨(R u46 Z2365 46),(R Z7530 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3355⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1744,(R Z6398 u64 64),Z1744,Z1744⟩,⟨Z2671,Z7724,Z2671,Z2671⟩,Z3690⟩,⟨⟨(R u68 Z1016 68),(R Z5169 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R Z6958 u64 64),Z1937,Z1937⟩,(R u53 Z2822 53),(R (R Z4088 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4516 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u26 Z1313 26),Z5576,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2221,Z7424,Z2221,Z2221⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z436,(R (R Z4913 u15 15) u79 79),Z436,Z436⟩,⟨(R u26 Z1518 26),Z5859,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z7617 u64 64),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3420⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z6502,Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R Z7767 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3826⟩,⟨⟨Z1098,(R Z5227 u87 87),Z1098,Z1098⟩,⟨Z1981,(R Z7036 u64 64),Z1981,Z1981⟩,Z2897,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4230 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,(R (R Z5282 u87 87) u124 124),Z1126,Z1126⟩,⟨(R u48 Z2032 48),Z7123,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z263 78),(R Z4588 u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1387,(R Z5709 u106 106),Z1387,Z1387⟩,⟨(R u48 Z2254 48),(R Z7452 u64 64),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R Z4954 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6126,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2576,(R Z7659 u64 64),Z2576,Z2576⟩,Z3534⟩,⟨⟨Z941,(R (R Z5052 u15 15) u79 79),Z941,Z941⟩,⟨(R u68 Z1848 68),Z6634,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z7840,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4358 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1197 32),(R (R Z5470 u106 106) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2083,Z7200,Z2083,Z2083⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z347 4),Z4690,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5774 u106 106),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R Z2345 u110 110),(R Z7488 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4973 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6326,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2635,(R Z7696 u64 64),Z2635,Z2635⟩,Z3596⟩,⟨⟨(R u4 Z987 4),Z5137,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z6855 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2788 117),(R (R (R Z4054 u15 15) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4418,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1274 121),(R Z5529 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z7332,Z2189,Z2189⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z392 1),(R Z4722 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1498,(R Z5808 u124 124),Z1498,Z1498⟩,⟨(R u48 Z2404 48),(R Z7556 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3373⟩,⟨⟨(R u78 Z695 78),(R (R Z5003 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1762 u106 106),Z6418,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z7732 u64 64),Z2680,Z2680⟩,Z3775⟩,⟨⟨(R u53 Z1038 53),(R Z5184 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z6977,Z1954,Z1954⟩,(R u117 Z2843 117),(R (R Z4100 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4542 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1347,(R Z5664 u106 106),Z1347,Z1347⟩,⟨Z2230,Z7429,Z2230,Z2230⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z493,(R (R (R Z4918 u15 15) u79 79) u124 124),Z493,Z493⟩,⟨(R u78 Z1546 78),(R Z5867 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 (R u46 Z2458 46) 48),(R Z7631 u64 64),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3427⟩,⟨⟨(R u65 Z849 65),(R (R Z5028 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R Z6529 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R Z7781 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3830⟩,⟨⟨Z1104,(R Z5250 u87 87),Z1104,Z1104⟩,⟨Z1990,Z7071,Z1990,Z1990⟩,Z2905,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4178 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R Z5263 u87 87),Z1114,Z1114⟩,⟨Z2010,Z7087,Z2010,Z2010⟩,Z2910⟩,⟨⟨(R u65 Z213 65),(R Z4556 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1367,(R Z5670 u106 106),Z1367,Z1367⟩,⟨Z2237,Z7435,Z2237,Z2237⟩,(R Z3180 u64 64)⟩,⟨⟨Z535,(R (R (R Z4925 u15 15) u79 79) u87 87),Z535,Z535⟩,⟨(R u32 Z1557 32),Z5998,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u48 (R u46 Z2467 46) 48),Z7640,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,Z3445⟩,⟨⟨Z891,(R (R Z5034 u15 15) u79 79),Z891,Z891⟩,⟨Z1818,Z6550,Z1818,Z1818⟩,⟨(R u117 Z2738 117),(R Z7802 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4242 u87 87) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,(R Z5290 u87 87),Z1135,Z1135⟩,⟨Z2053,Z7134,Z2053,Z2053⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z303 u15 15),Z4616,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1392,(R Z5751 u124 124),Z1392,Z1392⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7462,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3245⟩,⟨⟨(R u68 Z577 68),(R (R Z4960 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1609 32),(R Z6166 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2600,Z7675,Z2600,Z2600⟩,Z3566⟩,⟨⟨Z967,(R Z5064 u87 87),Z967,Z967⟩,⟨(R u68 Z1859 68),Z6666,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R Z7852 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4376,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5485 u124 124),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2123 121),Z7233,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2999⟩,⟨⟨(R u68 Z365 68),(R Z4697 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1469,(R Z5779 u106 106),Z1469,Z1469⟩,⟨(R u48 (R u46 Z2351 46) 48),Z7504,(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,Z3323⟩,⟨⟨(R u78 Z635 78),(R (R Z4978 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1698 65),Z6354,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z7704 u64 64),Z2660,Z2660⟩,Z3617⟩,⟨⟨(R u68 Z1004 68),(R (R Z5154 u106 106) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),(R Z6900 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2809 53),(R (R Z4074 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4492,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u26 Z1299 26),(R Z5549 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2198,Z7400,Z2198,Z2198⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z421 65),Z4732,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1504 32),Z5827,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2438,Z7579,Z2438,Z2438⟩,Z3384⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5012 u15 15) u79 79) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1776,Z6486,Z1776,Z1776⟩,⟨Z2698,(R Z7747 u64 64),Z2698,Z2698⟩,Z3787⟩,⟨⟨(R u117 Z1067 117),Z5192,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u110 110),(R Z7015 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2880 u64 64),(R (R Z4113 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1118,Z1118⟩,⟨Z2024,Z7107,Z2024,Z2024⟩,(R u57 Z2920 57)⟩,⟨⟨Z225,(R Z4572 u106 106),Z225,Z225⟩,⟨Z1373,Z5683,Z1373,Z1373⟩,⟨Z2241,Z7442,Z2241,Z2241⟩,Z3206⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4929 u15 15) u79 79) u87 87),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1564,(R Z6026 u64 64),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7647,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5044 u15 15) u79 79) u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1828 4),Z6570,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z7824,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4252 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1146,(R Z5308 u87 87),Z1146,Z1146⟩,⟨Z2068,(R Z7157 u64 64),Z2068,Z2068⟩,(R u121 Z2945 121)⟩,⟨⟨Z334,Z4648,Z334,Z334⟩,⟨(R u26 Z1398 26),(R Z5760 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2295,Z7476,Z2295,Z2295⟩,Z3258⟩,⟨⟨(R u68 Z586 68),(R (R Z4964 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1617 32),Z6286,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2607,(R Z7686 u64 64),Z2607,Z2607⟩,Z3574⟩,⟨⟨(R u4 Z973 4),(R Z5092 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),(R Z6710 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2781 117),Z3884⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4386,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5504,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2140,Z7259,Z2140,Z2140⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z372 68),Z4704,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1473,(R (R Z5783 u106 106) u124 124),Z1473,Z1473⟩,⟨(R u48 (R u46 Z2359 46) 48),(R Z7521 u64 64),(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,Z3351⟩,⟨⟨(R u78 Z681 78),(R (R Z4994 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1729,Z6378,Z1729,Z1729⟩,⟨Z2666,Z7718,Z2666,Z2666⟩,Z3641⟩,⟨⟨(R u68 Z1012 68),(R Z5162 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,Z6940,Z1928,Z1928⟩,(R u53 Z2819 53),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4508,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u26 Z1309 26),(R Z5563 u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2217,Z7418,Z2217,Z2217⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4910 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5836 u124 124),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R Z2448 u112 112),Z7599,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3413⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1789,Z6494,Z1789,Z1789⟩,⟨(R Z2716 u124 124),(R Z7758 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3803⟩,⟨⟨Z1081,(R (R Z5219 u87 87) u124 124),Z1081,Z1081⟩,⟨(R Z1975 u110 110),Z7028,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2893,(R (R Z4120 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4212 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1123,(R Z5279 u87 87),Z1123,Z1123⟩,⟨Z2028,Z7119,Z2028,Z2028⟩,(R u121 Z2930 121)⟩,⟨⟨Z251,(R (R Z4579 u106 106) u124 124),Z251,Z251⟩,⟨Z1379,Z5701,Z1379,Z1379⟩,⟨(R u48 Z2247 48),Z7448,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3211⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4935 u15 15) u79 79) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1592,(R Z6100 u64 64),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7654,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3527⟩,⟨⟨Z935,(R (R (R Z5048 u15 15) u79 79) u124 124),Z935,Z935⟩,⟨(R u4 Z1836 4),Z6618,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),Z7834,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4332 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1184 32),Z5423,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2080 u112 112),(R Z7166 u64 64),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z341 4),Z4680,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1413 32),(R (R Z5765 u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2336,Z7481,Z2336,Z2336⟩,Z3263⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6314,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2613,Z7692,Z2613,Z2613⟩,Z3591⟩,⟨⟨(R u4 Z982 4),(R Z5112 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),(R Z6828 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2785 117),Z3950⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4412 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5508,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u46 Z2149 46),(R Z7282 u64 64),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z379 68),Z4708,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1495,(R Z5788 u106 106),Z1495,Z1495⟩,⟨Z2401,(R Z7538 u64 64),Z2401,Z2401⟩,Z3357⟩,⟨⟨(R u78 Z689 78),(R (R Z5000 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1750,Z6406,Z1750,Z1750⟩,⟨Z2674,Z7725,Z2674,Z2674⟩,Z3691⟩,⟨⟨Z1023,Z5170,Z1023,Z1023⟩,⟨(R u46 Z1939 46),(R Z6970 u64 64),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u117 Z2833 117),(R (R Z4090 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4520,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u26 Z1314 26),Z5583,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2222,Z7425,Z2222,Z2222⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z440,(R (R Z4915 u15 15) u79 79),Z440,Z440⟩,⟨(R u78 Z1534 78),(R Z5861 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2452 u79 79) u112 112),Z7618,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3422⟩,⟨⟨(R u65 Z840 65),(R (R Z5021 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z6513,Z1803,Z1803⟩,⟨(R u53 Z2722 53),(R Z7768 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3827⟩,⟨⟨Z1100,(R Z5234 u87 87),Z1100,Z1100⟩,⟨Z1982,Z7042,Z1982,Z1982⟩,Z2902,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4234 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,(R Z5286 u87 87),Z1127,Z1127⟩,⟨(R u48 Z2038 48),(R Z7127 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z268 78),Z4600,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1388,(R Z5713 u106 106),Z1388,Z1388⟩,⟨(R u48 Z2259 48),Z7455,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z563 4),(R (R Z4955 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6130,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2579,Z7664,Z2579,Z2579⟩,Z3540⟩,⟨⟨Z942,(R (R (R Z5054 u15 15) u79 79) u124 124),Z942,Z942⟩,⟨(R u68 Z1851 68),Z6646,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),(R Z7841 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4360 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1202 32),(R Z5472 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2086 57),(R Z7201 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u26 Z2953 26) 57)⟩,⟨⟨(R u4 Z351 4),Z4692,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5775 u106 106),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R Z2346 u110 110),(R Z7500 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u78 Z631 78),(R (R Z4974 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1659,Z6330,Z1659,Z1659⟩,⟨Z2646,Z7698,Z2646,Z2646⟩,Z3613⟩,⟨⟨(R u4 Z989 4),(R Z5148 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R Z6862 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2789 117),(R (R (R Z4056 u15 15) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4472,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1276 121),Z5530,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2190,Z7338,Z2190,Z2190⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z398 1),(R Z4724 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,Z5816,Z1499,Z1499⟩,⟨(R u48 Z2406 48),(R Z7560 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3375⟩,⟨⟨(R u78 Z699 78),(R (R Z5004 u15 15) u79 79),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1763 u106 106),Z6430,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,Z7735,Z2681,Z2681⟩,Z3776⟩,⟨⟨(R u53 Z1043 53),Z5186,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1957,(R Z6981 u64 64),Z1957,Z1957⟩,(R u117 Z2844 117),(R (R Z4104 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4544 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1349,(R Z5666 u106 106),Z1349,Z1349⟩,⟨Z2233,Z7431,Z2233,Z2233⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z514 u15 15),(R (R Z4919 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5868,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u48 Z2459 48),Z7633,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3428⟩,⟨⟨Z864,(R (R Z5030 u15 15) u79 79),Z864,Z864⟩,⟨Z1814,(R Z6530 u64 64),Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z7784,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3833⟩,⟨⟨Z1105,(R Z5256 u87 87),Z1105,Z1105⟩,⟨Z1995,Z7072,Z1995,Z1995⟩,Z2906,Z4169⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22165 ok22165)
