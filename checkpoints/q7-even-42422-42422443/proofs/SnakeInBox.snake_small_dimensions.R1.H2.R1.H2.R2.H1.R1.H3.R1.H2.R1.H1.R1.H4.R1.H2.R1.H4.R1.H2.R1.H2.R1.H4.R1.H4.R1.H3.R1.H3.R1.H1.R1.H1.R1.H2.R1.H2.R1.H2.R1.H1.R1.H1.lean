import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33430 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 6789140497428692369440) (lf 90117)) (node (lf 11342766245) (lf 1080989262411497500) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 138555109113976) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 15571116136) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403029131) (lf 126452897726492) (lf 828753596270444582) (lf 10403029131)) (node (lf 62125695672361) (lf 112161863598126) (lf 62125695672361) (lf 62125695672361)) (node (lf 1117015867454570648) (lf 9298276023513268551766) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7986667575) (lf 120955674951692) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 14362001413) (lf 127555966140476) (lf 12013756563)) (node (lf 105016045559963) (lf 1117010363385823286) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 1022420479438716948) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 7969687075554907602964) (lf 3416479) (lf 3416479))) (node (node (lf 1319067) (lf 1144040758250029158) (lf 1319067) (lf 1319067)) (node (lf 5436416071) (lf 9372026955618059157562) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 16845684774) (lf 893027) (lf 893027)) (node (lf 3309881) (lf 7231916392896497319958) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335435) (lf 3408241) (lf 6936804522011184791584) (lf 1335435)) (node (lf 11745452195) (lf 442412) (lf 11745452195) (lf 11745452195)) (node (lf 981902380672499858) (lf 9150611993433217990732) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958547) (lf 7231790286609372577804) (lf 958547) (lf 958547))) (node (node (lf 918813498284261508) (lf 138547525812268) (lf 7010591507102250238000) (lf 918813498284261508)) (node (lf 1466515) (lf 9371873826633658515502) (lf 1466515) (lf 1466515)) (node (lf 14698504347) (lf 9371981940512506298464) (lf 14698504347) (lf 14698504347)) (node (lf 136905775456441) (lf 693632413309550606) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963853893275631750) (lf 16107044869) (lf 14765555780) (lf 963853893275631750)) (node (lf 16980091067) (lf 1144052852273938486) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 124809334931478) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244303) (lf 6494001592850987663380) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777233) (lf 139646432886812) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 125358150811726) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 124809335210040) (lf 2056431) (lf 2056431)) (node (lf 3227975) (lf 891795194960723990) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3506553) (lf 882793493264105504) (lf 319495)) (node (lf 90673421238059478307651596) (lf 16107044908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511405016791359471638) (lf 8855446074954330406990) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 84671790792716) (lf 2023635) (lf 2023635))) (node (node (lf 7600842263877932630150) (lf 442375) (lf 11811815472) (lf 7600842263877932630150)) (node (lf 1098981675520901268) (lf 1080966172666970166) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1843419) (lf 1022401787203895308) (lf 1843419) (lf 1843419)) (node (lf 1007675) (lf 7969786151448175050766) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 1026933971449659399) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 8265060181606887161914) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 16845586458) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195163) (lf 990895282047123476) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 16643981340) (lf 1351717) (lf 1351717)) (node (lf 100344827885064449117683724) (lf 123159664394326) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693613) (lf 16845865020) (lf 7315693613) (lf 7315693613)) (node (lf 3342673) (lf 87971265249306) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187973) (lf 3539327) (lf 990895283120865316) (lf 1187973)) (node (lf 105015240155279) (lf 1035951066443415596) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426882133) (lf 1135030259721961556) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 792710505600253964) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879456909) (lf 12483338298) (lf 127555697705016) (lf 11879456909)) (node (lf 1405154423445192728) (lf 1117004865827602486) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 2089167) (lf 16845471756) (lf 2089167) (lf 2089167)) (node (lf 1139548161054572732) (lf 9530114062) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 120409073868939) (lf 1117010363385823239) (lf 120409073868939) (lf 120409073868939)) (node (lf 1630279) (lf 8265105217603160948794) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1022418281489170468) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260711) (lf 990876590483390486) (lf 3260711) (lf 3260711))) (node (node (lf 783718705347707014) (lf 126450682986524) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1695823) (lf 131956428636256) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 124809065988176) (lf 7449927759) (lf 7449927759)) (node (lf 3359067) (lf 990893083426488346) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 6936723457217891975200) (lf 286731)) (node (lf 11879653541) (lf 1117019159478976540) (lf 11879653541) (lf 11879653541)) (node (lf 101553901283135817486237712) (lf 8412643151291691417676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 6493893502061884063756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476787339) (lf 8925921324) (lf 7969840207837843128358) (lf 11476787339)) (node (lf 132503030849705) (lf 119858445107246) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 9298167939321234718810) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 127552744914956) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 14630469637) (lf 990910678028714046) (lf 46731190542357)) (node (lf 105015911211163) (lf 1135026961187029046) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280644) (lf 1022435872601735188) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178761) (lf 6493974571253223391252) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 131948911886364) (lf 1564833) (lf 1564833)) (node (lf 5973286981) (lf 117661435084876) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 124806381568048) (lf 909387) (lf 909387)) (node (lf 3473723) (lf 7969822184643240591382) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3359091) (lf 7969822190140798730272) (lf 1597603)) (node (lf 12550758539) (lf 981886979388424236) (lf 12550758539) (lf 12550758539)) (node (lf 64327135043605) (lf 1117005965339295822) (lf 64327135043605) (lf 64327135043605)) (node (lf 974899) (lf 81373255860236) (lf 974899) (lf 974899))) (node (node (lf 43433863553039) (lf 11678031918) (lf 7969840213335401267248) (lf 43433863553039)) (node (lf 12416606373) (lf 8855419035764380090414) (lf 12416606373) (lf 12416606373)) (node (lf 139103322218715) (lf 9372081019704308629600) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641107641) (lf 6493974567954688507918) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825410071) (lf 16644087928) (lf 118760544075846) (lf 3825410071)) (node (lf 69823216705591) (lf 117660227125306) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777095) (lf 1022405086678351898) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178773) (lf 91269397528596) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164750401552) (lf 102260219002908) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13893214411) (lf 138552290541646) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 1022421581634715708) (lf 1859755) (lf 1859755)) (node (lf 3391821) (lf 10066984982) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1368199) (lf 3391869) (lf 7969885240535582031904) (lf 1368199)) (node (lf 26941189349391) (lf 1080976068271767596) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564384919) (lf 9150621001731984375886) (lf 14564384919) (lf 14564384919)) (node (lf 2056371) (lf 7010483400919983849484) (lf 2056371) (lf 2056371))) (node (node (lf 3288473615) (lf 8926167094) (lf 846777890384609336) (lf 3288473615)) (node (lf 34638441930803) (lf 13825065014) (lf 34638441930803) (lf 34638441930803)) (node (lf 17114603727) (lf 1022413881831981068) (lf 17114603727) (lf 17114603727)) (node (lf 2056379) (lf 7010609502809062080526) (lf 2056379) (lf 2056379))) (node (node (lf 14563942553) (lf 117656804573268) (lf 14563942553) (lf 14563942553)) (node (lf 55531042054213) (lf 7896134307331279798330) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 1022420480244023328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522845) (lf 990896381558767636) (lf 3522845) (lf 3522845))) (node (node (lf 10773348921001831055364) (lf 1008918473160097820) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121509793849541) (lf 136353804124246) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 1022435875420307518) (lf 16175177957) (lf 16175177957)) (node (lf 3473749) (lf 747682205907861530) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1253521) (lf 229381) (lf 882795692287361060) (lf 1253521)) (node (lf 96218744414351) (lf 11677384750) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769429) (lf 1117024657037197396) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072821) (lf 101164465455116) (lf 2072821) (lf 2072821))) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 990896384243122236) (lf 1543675923)) (node (lf 1405189058262794264) (lf 1008919572671742006) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 193520556769360) (lf 1022408384407977998) (lf 193520556769360) (lf 193520556769360)) (node (lf 1720444884832141422) (lf 5903633724897170210836) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537319477275) (lf 1117015860944044039) (lf 33537319477275) (lf 33537319477275)) (node (lf 98531217785703672605851654) (lf 9371909862027747311674) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 1044959919126413348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457325) (lf 6789122477532624715798) (lf 3457325) (lf 3457325))) (node (node (lf 1035923583015338118) (lf 981902372551442460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920481182758551566) (lf 126459138850916) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 1859664) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 990895282449776666) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 91270202834976) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1135039055815114780) (lf 15637815465) (lf 15637815465)) (node (lf 5839167571) (lf 1117004865827668044) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990184) (lf 5682263784414951669772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7453250302387237781643) (lf 1089580) (lf 855775194034716710) (lf 7453250302387237781643)) (node (lf 1080961229026295952) (lf 131953073193006) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12765696388194831515674) (lf 9372026973210245202010) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2039929) (lf 990873291411587086) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046451145187332) (lf 15033171973) (lf 8560181070686570725444) (lf 10182981046451145187332)) (node (lf 9224218816401005428890) (lf 1135030259721961526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132901) (lf 16845537300) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 720657309608706068) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 442396) (lf 1564827) (lf 1564827)) (node (lf 7047159881) (lf 131955086458956) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 15235153968) (lf 614443) (lf 614443)) (node (lf 3350935) (lf 846759198686937110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3506547) (lf 846764696245076000) (lf 303109)) (node (lf 26941055131661) (lf 13690830892) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308434414017740820) (lf 8855401038958056620110) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 111830139851395718072385586) (lf 6125012663782550487052) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593105863934074886) (lf 95666437783598) (lf 855780691592855600) (lf 9961593105863934074886)) (node (lf 12685090981) (lf 9371954891426951331886) (lf 12685090981) (lf 12685090981)) (node (lf 123160135155916) (lf 9372063007504822370404) (lf 123160135155916) (lf 123160135155916)) (node (lf 1121531563521802424) (lf 7969714093854136991758) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972893717) (lf 16912539772) (lf 14496235600) (lf 5972893717)) (node (lf 140200551866543) (lf 126456320278586) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608413863) (lf 1022418280818081818) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 792714903646765076) (lf 3293461) (lf 3293461))) (node (node (lf 1335331) (lf 13825064988) (lf 1335331) (lf 1335331)) (node (lf 13893198019) (lf 15033172052) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 138001326407740) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359055) (lf 6125039693076896153626) (lf 3359055) (lf 3359055)))) (node (node (node (lf 335879) (lf 3506557) (lf 10738073632) (lf 335879)) (node (lf 25841409253391) (lf 117653516222508) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 981902372551442516) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 87970325725196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 125353251864630) (lf 855785089639366712) (lf 5435957261)) (node (lf 34638441930775) (lf 15033172022) (lf 34638441930775) (lf 34638441930775)) (node (lf 17114554583) (lf 1022425976460066828) (lf 17114554583) (lf 17114554583)) (node (lf 1711436586065756220) (lf 103363622961166) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 50031738724379) (lf 126452897726548) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115941660810297348) (lf 8855364999165921312826) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 1022435873407041568) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277089) (lf 108861583835156) (lf 3277089) (lf 3277089))) (node (node (lf 1368103) (lf 1026933971449659420) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 125358956118106) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 15235317828) (lf 15906676941) (lf 15906676941)) (node (lf 3424599) (lf 6936768489915630878746) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646745) (lf 112159246352412) (lf 118758262374436) (lf 1646745)) (node (lf 8781442908838841073806) (lf 1080959575597170734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103972048137830297449857048) (lf 8486484176279750525014) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147495) (lf 103363488743436) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 13691297868) (lf 108864268189756) (lf 1812127763)) (node (lf 1531963) (lf 1144027563506122806) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 124809334865934) (lf 15101304993) (lf 15101304993)) (node (lf 14093884496544902529086) (lf 990874391325884436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888187405) (lf 1080989263955099748) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 9298140900131284402234) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 1022421580158320678) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211569) (lf 7969714098252183502870) (lf 3211569) (lf 3211569))) (node (node (lf 3825541159) (lf 1117010363385823260) (lf 3825541159) (lf 3825541159)) (node (lf 13893165199) (lf 139653278580836) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 1044959922616074328) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 990896381961420826) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 792721500716531744) (lf 1597573)) (node (lf 3020251171) (lf 837765192095219756) (lf 3020251171) (lf 3020251171)) (node (lf 14430134467) (lf 8412724216084984234060) (lf 14430134467) (lf 14430134467)) (node (lf 132507124957360) (lf 6493920523659648335884) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 81000833945388945089052676) (lf 117656804573228) (lf 108862791794726) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 7896134300734210031662) (lf 1466419) (lf 1466419)) (node (lf 14832853147) (lf 8855464099248444571744) (lf 14832853147) (lf 14832853147)) (node (lf 13872496543863466033208) (lf 6936651389728249266190) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10256632912558071889926) (lf 15301910628) (lf 1044942872669454404) (lf 10256632912558071889926)) (node (lf 68723570860077) (lf 1117019159478976566) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 1022420479572934678) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244301) (lf 6789140490831622602772) (lf 3244301) (lf 3244301))) (node (node (lf 1564815) (lf 119852807667740) (lf 1564815) (lf 1564815)) (node (lf 14564270277) (lf 13825114190) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 1022421581366280248) (lf 2056429) (lf 2056429)) (node (lf 3227973) (lf 855766397941694486) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1351813) (lf 3408249) (lf 7969849211738563002400) (lf 1351813)) (node (lf 33538124849165) (lf 14630469676) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106488855) (lf 8855419053356566134862) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 7010456379322219577356) (lf 2007251) (lf 2007251))) (node (node (lf 113811198713999) (lf 1080959577141149742) (lf 7969876242132420296752) (lf 113811198713999)) (node (lf 16443187349) (lf 12482723894) (lf 16443187349) (lf 16443187349)) (node (lf 138553499295948) (lf 9372063008604333998182) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056315) (lf 990883187016384526) (lf 2056315) (lf 2056315))) (node (node (lf 10268893333) (lf 17046757502) (lf 127557845188696) (lf 10268893333)) (node (lf 1597507) (lf 139650460008506) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 1022435873004388378) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277079) (lf 990893083023835156) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 15033171996) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 16643981396) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 1044959920737026108) (lf 7584194637) (lf 7584194637)) (node (lf 3178833) (lf 7010483408616565243930) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1187975) (lf 3408255) (lf 7010510435711887654948) (lf 1187975)) (node (lf 97318524510375) (lf 139646433132588) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804116066455) (lf 1144034160575987796) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131093) (lf 7010510422517748121612) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731956877) (lf 136347495350279) (lf 12348686392) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 16643981366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2089179) (lf 972854493581082636) (lf 2089179) (lf 2089179)) (node (lf 139104664395965) (lf 104463134605326) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111123) (lf 1026938369496236039) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 1008908577555513402) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 15235022880) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195173) (lf 14765162516) (lf 3195173) (lf 3195173))) (node (node (lf 88858040197222780681601030) (lf 1144027563506122780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 138553095848026) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523751535) (lf 124809335324742) (lf 8523751535) (lf 8523751535)) (node (lf 3211609) (lf 990888685379911706) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1812045835) (lf 117656804573212) (lf 7010555472807673069606) (lf 1812045835)) (node (lf 1450033) (lf 102266258800686) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 8855446079352376918102) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800663) (lf 104463000387596) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 688133) (lf 12617121852) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 981902372551442486) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 1022401787740766228) (lf 827491) (lf 827491)) (node (lf 1148555360443678910) (lf 6789095454835348815892) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10478020867438799962124) (lf 1144039658738401380) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489772093574) (lf 9298167921729048674362) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150634525732254580904) (lf 124805710479398) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473719) (lf 7305658333195195957270) (lf 3473719) (lf 3473719))) (node (node (lf 7046766629) (lf 1026943867054456860) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434569) (lf 139653412798566) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718383) (lf 127558584336488) (lf 17114718383) (lf 17114718383)) (node (lf 3514795) (lf 118757591285786) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3506533) (lf 7231862355198526914592) (lf 90119)) (node (lf 11879653543) (lf 1117018059967332380) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 139654620758136) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 16846225512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 136347495137287) (lf 8560118003799113007142) (lf 11476770955)) (node (lf 62125695672337) (lf 113261375242286) (lf 62125695672337) (lf 62125695672337)) (node (lf 1117012018962432152) (lf 9372062999808240975958) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114800375) (lf 9395896332) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 14362386518) (lf 882809985938522174) (lf 14161240211)) (node (lf 103916399648939) (lf 1135024762163740726) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859747) (lf 1022421578950361108) (lf 1859747) (lf 1859747)) (node (lf 3449251) (lf 990876590349172756) (lf 3449251) (lf 3449251))) (node (node (lf 1319063) (lf 1144050653720461432) (lf 1319063) (lf 1319063)) (node (lf 5973286983) (lf 9372062984415078187066) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 1022418282294476848) (lf 893003) (lf 893003)) (node (lf 3359035) (lf 7305703369191469744150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3441009) (lf 7231952427191074488352) (lf 1597579)) (node (lf 12550791339) (lf 123151745204268) (lf 12550791339) (lf 12550791339)) (node (lf 48933972369477) (lf 9150621000632472748108) (lf 48933972369477) (lf 48933972369477)) (node (lf 958515) (lf 666609716033650700) (lf 958515) (lf 958515))) (node (node (lf 112159649513604) (lf 95666437537838) (lf 8560118009296671146032) (lf 112159649513604)) (node (lf 12550824099) (lf 8043744282121173909550) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 9298240000213807661152) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775325369) (lf 7969687072256372719630) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1253401) (lf 16107217008) (lf 127556503011396) (lf 1253401)) (node (lf 16912982202) (lf 112162668904506) (lf 16912982202) (lf 16912982202)) (node (lf 108203214782563847118798886) (lf 1044959918186889238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260687) (lf 7010510426915794632724) (lf 3260687) (lf 3260687))) (node (node (lf 1297054836503805968) (lf 12482723868) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5302231115) (lf 126457662455886) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 1044959920468590648) (lf 1958091) (lf 1958091)) (node (lf 3260743) (lf 7969885235038023893014) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3187075) (lf 7969876233336327274528) (lf 581639)) (node (lf 90673421238057828838834188) (lf 16643981356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564384979) (lf 9298167932724164952142) (lf 14564384979) (lf 14564384979)) (node (lf 2023603) (lf 6125039685380314759180) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1105974) (lf 118759067680816) (lf 1187857)) (node (lf 1098979476094877844) (lf 1116994970222805046) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 15101255887) (lf 1022405085738827788) (lf 15101255887) (lf 15101255887)) (node (lf 2072827) (lf 990888684574605326) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 1035941173053407310) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 8855355991966666555450) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1022408385615937568) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 103364025614356) (lf 3375389) (lf 3375389))) (node (node (lf 55528357437477) (lf 16912449564) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124497688531386380) (lf 125358687682646) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501005) (lf 1022424880303865918) (lf 8389501005) (lf 8389501005)) (node (lf 3375445) (lf 6789140494130157486106) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253509) (lf 136348368306183) (lf 103365099356196) (lf 1253509)) (node (lf 131404458762415) (lf 1135030259721961516) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287348809) (lf 1144037459110920276) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114405) (lf 990888684440387596) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879587985) (lf 12483354682) (lf 7305766440476973973564) (lf 11879587985)) (node (lf 1405189058262908952) (lf 113255335444534) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1144037465285902542) (lf 1022398488803180558) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1139548160517701820) (lf 118756785979406) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 981886983751221386) (lf 1135024762902249558) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 47834058006599) (lf 8412679170193105797178) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 1022425978070679588) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309863) (lf 84672461881366) (lf 3309863) (lf 3309863))) (node (node (lf 8486285992611741450374) (lf 131948912214044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 136354475212896) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 15235514448) (lf 7449927727) (lf 7449927727)) (node (lf 3391835) (lf 101165404979226) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 747685504442744864) (lf 548875)) (node (lf 12416524453) (lf 1135033558256893980) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461298454544) (lf 9298086866831360507980) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 7010402336126691033100) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624270987) (lf 102263507337260) (lf 990895283255083046) (lf 13624270987)) (node (lf 132503030849681) (lf 123156980039726) (lf 132503030849681) (lf 132503030849681)) (node (lf 1558312547387064394) (lf 9150612001129799385178) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114783959) (lf 6124985643284297842702) (lf 17114783959) (lf 17114783959))) (node (node (lf 10182728842672787832836) (lf 14630821978) (lf 118760007204926) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 1144034160575987766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 124809334915092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 6789122476433113088020) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 139646432804892) (lf 1269911) (lf 1269911)) (node (lf 7047028805) (lf 119860458373196) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 124809335144496) (lf 909355) (lf 909355)) (node (lf 3506491) (lf 990893083158052886) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 990893083829141536) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 1008908577555300396) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308436063486623812) (lf 1135020364117213262) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811091) (lf 990874390789013516) (lf 811091) (lf 811091))) (node (node (lf 9961448974183116652550) (lf 11677319175) (lf 990895283926171696) (lf 9961448974183116652550)) (node (lf 12416606357) (lf 9298140893534214635566) (lf 12416606357) (lf 12416606357)) (node (lf 139103053766861) (lf 9371981942711529554020) (lf 139103053766861) (lf 139103053766861)) (node (lf 136904835801273) (lf 6789122473134578204686) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972893719) (lf 16643981319) (lf 14765572166) (lf 5972893719)) (node (lf 69823216705583) (lf 119859250413626) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777063) (lf 1022407285701640218) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195157) (lf 6789194534027151147028) (lf 3195157) (lf 3195157))) (node (node (lf 15100813465) (lf 1080966172666970140) (lf 15100813465) (lf 15100813465)) (node (lf 13758980291) (lf 139651802185806) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 1130507972691607612) (lf 2056395) (lf 2056395)) (node (lf 3440973) (lf 118757322850326) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1630343) (lf 3416479) (lf 108862389141536) (lf 1630343)) (node (lf 34637904994343) (lf 981897974504865836) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441649815) (lf 9298239990318203011150) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 720652911562194956) (lf 1859795) (lf 1859795))) (node (node (lf 5435957263) (lf 9060384822) (lf 7969840217733447778360) (lf 5435957263)) (node (lf 31339772796967) (lf 688182) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843407) (lf 1022418279878557708) (lf 1843407) (lf 1843407)) (node (lf 2072701) (lf 846754800640425998) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 119855827861588) (lf 14564139161) (lf 14564139161)) (node (lf 55531042086981) (lf 8043708259921224646714) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 1022421579755667488) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178785) (lf 104463537258516) (lf 3178785) (lf 3178785))) (node (node (lf 10773348923201055662084) (lf 1144026463994478620) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 112713566560397) (lf 138552827412566) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 124809335259198) (lf 16980517101) (lf 16980517101)) (node (lf 3490133) (lf 7969741122048971030554) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384593) (lf 1089564) (lf 7969876235535350530084) (lf 1384593)) (node (lf 131403384938639) (lf 981880382318624814) (lf 131403384938639) (lf 131403384938639)) (node (lf 103971162662587912732344344) (lf 1135043453861691476) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007269) (lf 7010609501709550452748) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 1080966174076698682) (lf 104466221613116) (lf 1812111379)) (node (lf 16711622825) (lf 1080977167783411766) (lf 16711622825) (lf 16711622825)) (node (lf 193520556769312) (lf 1022413881966198798) (lf 193520556769312) (lf 193520556769312)) (node (lf 14093884496544902529086) (lf 6789077440436839301140) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 1035953267547095140) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 8412697184591615311930) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 15235055652) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359023) (lf 6936696430122569564182) (lf 3359023) (lf 3359023))) (node (node (lf 1384489) (lf 1026938369496236060) (lf 1384489) (lf 1384489)) (node (lf 12322920480632667160590) (lf 131956697071716) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194343) (lf 1007696) (lf 16175194343) (lf 16175194343)) (node (lf 3539291) (lf 103364428267546) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 6789194540624220913696) (lf 1138821)) (node (lf 15637881001) (lf 1135043453861691420) (lf 15637881001) (lf 15637881001)) (node (lf 6107603027) (lf 1144026463994544204) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587504) (lf 5903624713299868942348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1155085) (lf 1105964) (lf 7969849215037097885734) (lf 1155085)) (node (lf 131953275027600) (lf 136351119769646) (lf 131953275027600) (lf 131953275027600)) (node (lf 12765696388194831515674) (lf 9372063002007264231514) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 66527500640313) (lf 81373390077966) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83572884127876) (lf 15033475168) (lf 108864805060676) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 1144037459110920246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 1022401787874983958) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 7969714097152671875092) (lf 3326217) (lf 3326217))) (node (node (lf 12819030159) (lf 112155286749212) (lf 12819030159) (lf 12819030159)) (node (lf 13490512069) (lf 136353133035596) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 11812167728) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3547567) (lf 7969840199041750106134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3539315) (lf 990895282852429856) (lf 565253)) (node (lf 33538393350181) (lf 13825065004) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308436063486509076) (lf 9150548944137946316878) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023669) (lf 6493947545257412608012) (lf 2023669) (lf 2023669))) (node (node (lf 96216999387275) (lf 95666572001326) (lf 7969849220534656024624) (lf 96216999387275)) (node (lf 12685090965) (lf 8855473078959908634670) (lf 12685090965) (lf 12685090965)) (node (lf 138553499295962) (lf 9298240003512342544486) (lf 138553499295962) (lf 138553499295962)) (node (lf 9187586568371679461560) (lf 990879888481452046) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3825475609) (lf 17046683653) (lf 1802320) (lf 3825475609)) (node (lf 17114325179) (lf 131953878499386) (lf 17114325179) (lf 17114325179)) (node (lf 135805726941383) (lf 1022420479841370138) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162391) (lf 990888684977258516) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 688156) (lf 2617548835) (lf 2617548835)) (node (lf 13893197963) (lf 15301640276) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1022435875286089788) (lf 1941613) (lf 1941613)) (node (lf 3408207) (lf 6493974574551758274586) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598023) (lf 3539325) (lf 118757993938976) (lf 598023)) (node (lf 34637770711055) (lf 119852807913516) (lf 34637770711055) (lf 34637770711055)) (node (lf 16577650887) (lf 1117010363385823316) (lf 16577650887) (lf 16577650887)) (node (lf 2007157) (lf 738667310071709708) (lf 2007157) (lf 2007157))) (node (node (lf 3288604689) (lf 126452897726518) (lf 7969849224932702535736) (lf 3288604689)) (node (lf 31339772698647) (lf 15301640246) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794263) (lf 124803965648908) (lf 1794263) (lf 1794263)) (node (lf 1711436586065690684) (lf 855761999895183374) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10404224881745549475850) (lf 136348368306260) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 125907840311491) (lf 9150512904345811009594) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807456308923179341512744) (lf 124809335013408) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293473) (lf 120956211822612) (lf 3293473) (lf 3293473))) (node (node (lf 30239724216359) (lf 1035941170838618140) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306960629901) (lf 126458467762266) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484301) (lf 16845930564) (lf 16980484301) (lf 16980484301)) (node (lf 3473751) (lf 7010555466210603302938) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646761) (lf 113258757996572) (lf 14765293604) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1116988373153005614) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136904298930391) (lf 8855419057754612645974) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 855760900383555596) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 13825064965) (lf 972880879511273532) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 117653516222518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272225) (lf 1044959917650018318) (lf 15101272225) (lf 15101272225)) (node (lf 17114783983) (lf 82473304375316) (lf 17114783983) (lf 17114783983))) (node (node (lf 33537319477269) (lf 1117018060839911524) (lf 33537319477269) (lf 33537319477269)) (node (lf 7896134315035445444742) (lf 9371927876426256826426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 1130507971215212582) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244337) (lf 990879889018322966) (lf 3244337) (lf 3244337))) (node (node (lf 7046766631) (lf 1144031961552699420) (lf 7046766631) (lf 7046766631)) (node (lf 1071970524325265550) (lf 131956831289446) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718439) (lf 14496325720) (lf 17114718439) (lf 17114718439)) (node (lf 3440993) (lf 104463939911706) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3539307) (lf 7969786161343779700768) (lf 1138823)) (node (lf 3959791659) (lf 11677319212) (lf 3959791659) (lf 3959791659)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 132506990739632) (lf 6789068428839538032652) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 81000834017446539126980612) (lf 119855827861548) (lf 120957419782182) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 8265069182209072152622) (lf 3959873587) (lf 3959873587)) (node (lf 121510733439131) (lf 9298185957018279116896) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643491687329514818043960) (lf 82472901722126) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10256777027746147745798) (lf 15435874309) (lf 13153992772) (lf 10256777027746147745798)) (node (lf 68723570860061) (lf 1135033558256894006) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074083391570215076) (lf 1022425977131155478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 7231862348601457147924) (lf 3326221) (lf 3326221))) (node (node (lf 855771900466610318) (lf 125351036895260) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15638012101) (lf 117661569302606) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1022425979412856888) (lf 1941707) (lf 1941707)) (node (lf 3293509) (lf 7969849206241004863510) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1613957) (lf 3424633) (lf 990896382364074016) (lf 1613957)) (node (lf 90671650296583557193433100) (lf 15033172012) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 65426780905495) (lf 9371927887421373104206) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007219) (lf 693631313797922828) (lf 2007219) (lf 2007219))) (node (node (lf 11745222795) (lf 102263507337270) (lf 107763951239216) (lf 11745222795)) (node (lf 12684927125) (lf 927843783054671926) (lf 12684927125) (lf 12684927125)) (node (lf 15101288663) (lf 1022395190134030348) (lf 15101288663) (lf 15101288663)) (node (lf 1024123) (lf 91268994875406) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 1035940073407561804) (lf 15571058792) (lf 10805780631)) (node (lf 4765294659) (lf 7600977394952135344186) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 124809334964250) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293463) (lf 101165002326036) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 15301640220) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 16912449620) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 12617277500) (lf 7584194605) (lf 7584194605)) (node (lf 3244369) (lf 720660608143589402) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253511) (lf 3441023) (lf 7010555471708161441828) (lf 1253511)) (node (lf 105015240155307) (lf 1117010363385823276) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076770979996205891734) (lf 1026943867054456916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 990883186882166796) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715087) (lf 139646903238710) (lf 990910677626060856) (lf 10805715087)) (node (lf 1515577) (lf 16912449590) (lf 1515577) (lf 1515577)) (node (lf 17114521807) (lf 124809334849548) (lf 17114521807) (lf 17114521807)) (node (lf 139104127525053) (lf 107761669537806) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627467) (lf 1035945571099918422) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 1080966172667183162) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 16845635616) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227941) (lf 127553281785876) (lf 3227941) (lf 3227941))) (node (node (lf 88859811084653856798556166) (lf 117653516222492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464460) (lf 139652607492186) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211023) (lf 1044959921408114758) (lf 7584211023) (lf 7584211023)) (node (lf 3227993) (lf 96767358402586) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1812062219) (lf 119855827861532) (lf 990888686185218086) (lf 1812062219)) (node (lf 26941189365801) (lf 7600896323561772761134) (lf 26941189365801) (lf 26941189365801)) (node (lf 136904298930329) (lf 9298167937122211463254) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800631) (lf 990899679556829196) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 1089620) (lf 990910677894496316) (lf 10403111059)) (node (lf 94905178124557991190806554) (lf 1008923970718318646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 1022405086275698708) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 6936669407425293664276) (lf 3195139) (lf 3195139))) (node (node (lf 10478020865789331144716) (lf 1080990363332509798) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466157489704943750) (lf 9371954898024021098554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579047833768) (lf 124809335062566) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178809) (lf 747680006884605974) (lf 3178809) (lf 3178809))) (node (node (lf 3825606697) (lf 1035951066443415580) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192783) (lf 136355548954736) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 1802339) (lf 16040714415) (lf 16040714415)) (node (lf 3375461) (lf 14765211674) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 90170691190816) (lf 155655)) (node (lf 12416524455) (lf 1144039658134208540) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 139654889193596) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 5903597691702104670220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 136348502523932) (lf 101166210285606) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 11677630510) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9150593986187843141784) (lf 9372081014206750490710) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130791) (lf 118756651761676) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 14362001415) (lf 1044939574134571070) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 1080983764853276726) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 1022425976996937748) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 84672327663636) (lf 3514795) (lf 3514795))) (node (node (lf 12819112079) (lf 360476) (lf 12819112079) (lf 12819112079)) (node (lf 7047028807) (lf 113263388508236) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 1022420481317765168) (lf 892971) (lf 892971)) (node (lf 3391803) (lf 96767089967126) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3457393) (lf 7305739403486046912544) (lf 1335443)) (node (lf 11745452171) (lf 139646432886828) (lf 11745452171) (lf 11745452171)) (node (lf 46734814781461) (lf 963883575726997582) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 7969660049559096819724) (lf 974947) (lf 974947))) (node (node (lf 112159850864772) (lf 837765197128482862) (lf 101166881374256) (lf 112159850864772)) (node (lf 12550824083) (lf 8855401021365870575662) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 9372026976508780085344) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641238745) (lf 990876589946519566) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1677910037) (lf 16107044871) (lf 1044943972181082182) (lf 1677910037)) (node (lf 1564735) (lf 113262180548666) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 15234940950) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293455) (lf 747678907372978196) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164750401552) (lf 918836583665713180) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6107537483) (lf 131955220676686) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 15235219512) (lf 1958059) (lf 1958059)) (node (lf 3342663) (lf 108861718052886) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171591) (lf 3219847) (lf 107762877497376) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 16912449580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564384967) (lf 9371954909019137376334) (lf 14564384967) (lf 14564384967)) (node (lf 2056419) (lf 6493974566855176880140) (lf 2056419) (lf 2056419))) (node (node (lf 1140973581) (lf 112159112134710) (lf 14765391920) (lf 1140973581)) (node (lf 1098981675118133396) (lf 1135009369000722486) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 17114603735) (lf 1022407284762116108) (lf 17114603735) (lf 17114603735)) (node (lf 2089211) (lf 96766553096206) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 1135020364855738446) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1022413883174158368) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440925) (lf 855765298430066708) (lf 3440925) (lf 3440925))) (node (node (lf 10773096719422698307588) (lf 17046683676) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124496039062568972) (lf 126458199326806) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389500973) (lf 124807321092158) (lf 8389500973) (lf 8389500973)) (node (lf 3391829) (lf 90170288537626) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1384581) (lf 8925921308) (lf 855774094523088932) (lf 1384581)) (node (lf 131403519221903) (lf 1144037459110920236) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769431) (lf 1080989262411497556) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040053) (lf 96766418878476) (lf 2040053) (lf 2040053))) (node (node (lf 792721505079378060) (lf 918836587491065914) (lf 855787288662622268) (lf 792721505079378060)) (node (lf 11511308765289750265880) (lf 963883575726948406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1843297) (lf 1022405085873045518) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 14765113358) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18143888236565) (lf 1144031962157006934) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687948871) (lf 8855401027962940342330) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915945) (lf 124805576261668) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375405) (lf 6125039690877872898070) (lf 3375405) (lf 3375405))) (node (node (lf 1035920284480454790) (lf 136347495596060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523106831) (lf 138553498501216) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 127558583386192) (lf 8523735119) (lf 8523735119)) (node (lf 3440987) (lf 7010609509406131847194) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3228009) (lf 7969741125347505913888) (lf 286739)) (node (lf 15637749925) (lf 1144040757645852700) (lf 15637749925) (lf 15637749925)) (node (lf 101553901350691461164236816) (lf 9371873843126332932172) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192074417) (lf 639588118269378572) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11476885643) (lf 102263641554988) (lf 103365233573926) (lf 11476885643)) (node (lf 97318457376912) (lf 125356003328046) (lf 97318457376912) (lf 97318457376912)) (node (lf 1558312547387064346) (lf 9150621008329054142554) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 16577781975) (lf 6493920524759159963662) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 14630469639) (lf 14765506622) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 1035951066443415606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598382910851810972958756) (lf 1044959918052671508) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227913) (lf 6936696429023057936404) (lf 3227913) (lf 3227913))) (node (node (lf 12819062927) (lf 11677319196) (lf 12819062927) (lf 12819062927)) (node (lf 5973352521) (lf 123158993305676) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 1044959919931719728) (lf 811083) (lf 811083)) (node (lf 3522875) (lf 101165136543766) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106501) (lf 3424627) (lf 101165807632416) (lf 106501)) (node (lf 26941055131685) (lf 1080966172666970156) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544182333624451366932) (lf 1144027563506171982) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811059) (lf 82472767504396) (lf 811059) (lf 811059))) (node (node (lf 9961593089371192508422) (lf 11678048302) (lf 103365904662576) (lf 9961593089371192508422)) (node (lf 12685041829) (lf 9371927869829187059758) (lf 12685041829) (lf 12685041829)) (node (lf 139103322218701) (lf 9372026978707803340900) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521933528) (lf 6936696425724523053070) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214797333) (lf 16912449541) (lf 127556637229126) (lf 2214797333)) (node (lf 69823216672815) (lf 123157785346106) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805324288199) (lf 1022408385213284378) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227925) (lf 6936768486617095995412) (lf 3227925) (lf 3227925))) (node (node (lf 15100813457) (lf 1144016568389681180) (lf 15100813457) (lf 15100813457)) (node (lf 14698520779) (lf 14362001492) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 1022424880169648188) (lf 2056363) (lf 2056363)) (node (lf 3457357) (lf 14765178902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 139271) (lf 3441021) (lf 972865486348484640) (lf 139271)) (node (lf 26941189316623) (lf 1008919572671741996) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134471) (lf 9372026966613175435342) (lf 14430134471) (lf 14430134471)) (node (lf 1859763) (lf 7969714092754625363980) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 117656804573238) (lf 990895284463042616) (lf 2214731789)) (node (lf 31339772796951) (lf 14362001462) (lf 31339772796951) (lf 31339772796951)) (node (lf 2089185) (lf 1022420478901846028) (lf 2089185) (lf 2089185)) (node (lf 1711436586065756268) (lf 7969840194643703595022) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 125353251864660) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 8265069188806141919290) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642341) (lf 1022425977802244128) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211553) (lf 107762072190996) (lf 3211553) (lf 3211553))) (node (node (lf 15369281699) (lf 963883575726948380) (lf 15369281699) (lf 15369281699)) (node (lf 121509793849485) (lf 139652339056726) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 15235268670) (lf 16175177933) (lf 16175177933)) (node (lf 3539285) (lf 990883187821690906) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1646737) (lf 229383) (lf 108862657576996) (lf 1646737)) (node (lf 7010555477762724118670) (lf 1008901980485500974) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103972048106303450790821912) (lf 1144050653250650196) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023543) (lf 846753701128798220) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 1116994971095728186) (lf 882808886426894396) (lf 3422724115)) (node (lf 16711622809) (lf 1117005965339246646) (lf 16711622809) (lf 16711622809)) (node (lf 193520556703776) (lf 124804099866638) (lf 193520556703776) (lf 193520556703776)) (node (lf 1720444884832141374) (lf 675621313334919188) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 33537051025429) (lf 1035953267681312868) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007486173379) (lf 8855419042361449857082) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835899561) (lf 1022413883576811558) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440943) (lf 7010483406417541988374) (lf 3440943) (lf 3440943))) (node (node (lf 2751782949) (lf 1035945568885194780) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 136354743648356) (lf 13893198023) (lf 13893198023)) (node (lf 17114734831) (lf 2056272) (lf 17114734831) (lf 17114734831)) (node (lf 3318163) (lf 855768596964950042) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 6936768493214165762080) (lf 1204357)) (node (lf 1400875) (lf 1144050653250650140) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 8855401037858544992332) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 6051198665889813790732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 42334217805837) (lf 112159246352428) (lf 990896382766727206) (lf 42334217805837)) (node (lf 1080961229026295952) (lf 138550143057966) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832853203) (lf 9372081016405773746266) (lf 14832853203) (lf 14832853203)) (node (lf 13872496543863466164312) (lf 5682272792713718054926) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 15033491552) (lf 972885277557784644) (lf 1237015)) (node (lf 1548349) (lf 1117018059967332406) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 1022405086409916438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178765) (lf 990879888884105236) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 113254932594716) (lf 1237135) (lf 1237135)) (node (lf 14564270279) (lf 138552156323916) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 16845766704) (lf 1958125) (lf 1958125)) (node (lf 3178821) (lf 990895282181341206) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155205) (lf 3252619) (lf 103364830920736) (lf 1155205)) (node (lf 26941055082509) (lf 688172) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 9298122896727891165262) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 6789095450437302304780) (lf 2056437) (lf 2056437))) (node (node (lf 11745239183) (lf 963865986829303854) (lf 990896383437815856) (lf 11745239183)) (node (lf 12416491669) (lf 9298194936729743179822) (lf 12416491669) (lf 12416491669)) (node (lf 1135030266232520908) (lf 9372026979807314968678) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1121531562716496056) (lf 87970459942926) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5972959257) (lf 17046741118) (lf 15570108496) (lf 5972959257)) (node (lf 17114325167) (lf 136351925076026) (lf 17114325167) (lf 17114325167)) (node (lf 135805726941351) (lf 1022425977399590938) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211543) (lf 96766955749396) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 14362001436) (lf 2885984291) (lf 2885984291)) (node (lf 14698504387) (lf 15435874388) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 124809335242812) (lf 7584194661) (lf 7584194661)) (node (lf 3440975) (lf 6789122479731647971354) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 14765260832) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 123151745450028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430036119) (lf 1135024762163740756) (lf 14430036119) (lf 14430036119)) (node (lf 8389599349) (lf 90169349013516) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436088337) (lf 131950321729590) (lf 104465953177656) (lf 5436088337)) (node (lf 34638307680279) (lf 15435874358) (lf 34638307680279) (lf 34638307680279)) (node (lf 17114554575) (lf 972854491970469900) (lf 17114554575) (lf 17114554575)) (node (lf 14020088513050675347516) (lf 7969849201842958352398) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404368996933625331722) (lf 136347495596039) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 125907840344261) (lf 9371873833230728282170) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751456828358694338600) (lf 1044959918857977888) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326241) (lf 9932767252) (lf 3326241) (lf 3326241))) (node (node (lf 30239724199971) (lf 1080977167783411740) (lf 30239724199971) (lf 30239724199971)) (node (lf 1062970472097464516) (lf 131956025983066) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 124807857963078) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 792718202181648410) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7379454317793767374980) (lf 8926167068) (lf 127554355527716) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 1135002771930923054) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762043081) (lf 9298140915524447191126) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147447) (lf 7969849200743446724620) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 13825515598) (lf 120958896177212) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 123151745450038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890961569) (lf 15234875406) (lf 123709890961569) (lf 123709890961569)) (node (lf 17114783935) (lf 5903651739295679725588) (lf 17114783935) (lf 17114783935))) (node (node (lf 33537319477261) (lf 1117018059967332359) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486430125394151096454) (lf 8412724206189379584058) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063144) (lf 1022424878693253158) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309873) (lf 87970996813846) (lf 3309873) (lf 3309873))) (node (node (lf 3288670245) (lf 1026940568519524380) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412365) (lf 136354877866086) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 15235481688) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 107762474844186) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 990888685782564896) (lf 1204359)) (node (lf 3020251147) (lf 1144009971319816236) (lf 3020251147) (lf 3020251147)) (node (lf 14698569923) (lf 9371954907919625748556) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 6936642381429482881036) (lf 974965) (lf 974965))) (node (node (lf 79174300680324) (lf 125353251864620) (lf 11140726822) (lf 79174300680324)) (node (lf 1532083) (lf 9150512897748741242926) (lf 1532083) (lf 1532083)) (node (lf 121510733373595) (lf 9371972933313251541088) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496542763149099064) (lf 6125012664882062114830) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 84023517546404981246148614) (lf 15436128358) (lf 8560262135479863541828) (lf 84023517546404981246148614)) (node (lf 68723570745373) (lf 1135039055815114806) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 124804636737558) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 990882087907393556) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 126450682740764) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 119860592590926) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 124806918438968) (lf 1941675) (lf 1941675)) (node (lf 3342661) (lf 104463671476246) (lf 3342661) (lf 3342661)))) (node (node (node (lf 122887) (lf 3449251) (lf 104464342564896) (lf 122887)) (node (lf 90673421238059478307651620) (lf 15301640236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12618104419557713788998) (lf 8412724217184495861838) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056439) (lf 7969687071156861091852) (lf 2056439) (lf 2056439))) (node (node (lf 113811198697611) (lf 442373) (lf 108863462883376) (lf 113811198697611)) (node (lf 846777896962130068) (lf 963872580610506806) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 15101288655) (lf 1022398488668962828) (lf 15101288655) (lf 15101288655)) (node (lf 1040507) (lf 7010555459613533536270) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 113258758045774) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 7896125300132025040954) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 1044959918455324698) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326231) (lf 7010609506107596963860) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 15435874332) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386436) (lf 17046683732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 15235252284) (lf 8389501029) (lf 8389501029)) (node (lf 3260753) (lf 7969714100451206758426) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384583) (lf 3473791) (lf 96768029491236) (lf 1384583)) (node (lf 97318524510351) (lf 1026940568519524396) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777753) (lf 1035951066443415636) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 6936768482219049484300) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456911) (lf 139647037456438) (lf 118759604551736) (lf 11879456911)) (node (lf 66524279136297) (lf 17046683702) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761487) (lf 1044959917515800588) (lf 1761487) (lf 1761487)) (node (lf 1139548161054703836) (lf 108861181181966) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111115) (lf 1080981567373705302) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878448541828) (lf 1144016568389894202) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835916005) (lf 1022408385884373028) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162407) (lf 693636811356061718) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952419553286) (lf 123151745450012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 125359358771296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 15235334214) (lf 7584210991) (lf 7584210991)) (node (lf 3277145) (lf 828746999200677914) (lf 3277145) (lf 3277145)))) (node (node (node (lf 5033385995) (lf 125353386082332) (lf 8560081975002093977638) (lf 5033385995)) (node (lf 62125695688749) (lf 8264979110216524578862) (lf 62125695688749) (lf 62125695688749)) (node (lf 1117015867454570696) (lf 9371954913417183887446) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798679) (lf 107761535320076) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 688135) (lf 118759872987196) (lf 12013723795)) (node (lf 105016045559987) (lf 1035945568885194806) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876195) (lf 1022413882368851988) (lf 1876195) (lf 1876195)) (node (lf 3227907) (lf 7010456383720266088468) (lf 3227907) (lf 3227907))) (node (node (lf 10478020867438799912972) (lf 1080990363466727526) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1646665) (lf 9371972912422530613306) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 1044959919260631078) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227961) (lf 91269531746326) (lf 3227961) (lf 3227961))) (node (node (lf 7046832169) (lf 1080987063388209180) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434513) (lf 138554572243056) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762097385646) (lf 1859804) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3391845) (lf 127553684439066) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155659) (lf 3408231) (lf 6494001599448057430048) (lf 155659)) (node (lf 15637749927) (lf 1080990361923141660) (lf 15637749927) (lf 15637749927)) (node (lf 101553310987325458780586000) (lf 7896134317226884448332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 6124958620587021942796) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403045515) (lf 139647037456412) (lf 846767994779959334) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 117659421818926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1117015867454455960) (lf 8855446081551400173658) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130775) (lf 14765096972) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 14362402902) (lf 12751339582) (lf 1220629)) (node (lf 103916399583387) (lf 1117012562409111606) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 124804502519828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 6125039689778361270292) (lf 3383707) (lf 3383707))) (node (node (lf 1319055) (lf 5637505052) (lf 1319055) (lf 1319055)) (node (lf 5436416069) (lf 13690896460) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 1022421580829409328) (lf 909411) (lf 909411)) (node (lf 3440955) (lf 828744800177422358) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3482023) (lf 828750297735561248) (lf 1597587)) (node (lf 12550758563) (lf 12482723884) (lf 12550758563) (lf 12550758563)) (node (lf 48933972254741) (lf 981897974504915022) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 990873291277369356) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 11677319173) (lf 846773492338098224) (lf 1171471)) (node (lf 12685090995) (lf 9150548926545760272430) (lf 12685090995) (lf 12685090995)) (node (lf 123709890977997) (lf 9372063005305799114848) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905641238713) (lf 84671925010446) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214797335) (lf 16643981317) (lf 13288210502) (lf 2214797335)) (node (lf 34638576148527) (lf 12482936890) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726957799) (lf 16845553686) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326223) (lf 990883187419037716) (lf 3326223) (lf 3326223))) (node (node (lf 1297089471455625232) (lf 927843783054671900) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107553867) (lf 136353267253326) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 16845832248) (lf 1859787) (lf 1859787)) (node (lf 3375437) (lf 120956346040342) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 3375485) (lf 891800692518862880) (lf 1237127)) (node (lf 1433647) (lf 17046683692) (lf 1433647) (lf 1433647)) (node (lf 16577667287) (lf 9150611994532729618510) (lf 16577667287) (lf 16577667287)) (node (lf 2056403) (lf 6936696424625011425292) (lf 2056403) (lf 2056403))) (node (node (lf 2214731791) (lf 113258757996598) (lf 127555160834096) (lf 2214731791)) (node (lf 1098981675520786580) (lf 13690830902) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1843415) (lf 1022408384273760268) (lf 1843415) (lf 1843415)) (node (lf 2056411) (lf 101164599672846) (lf 2056411) (lf 2056411))) (node (node (lf 12416458905) (lf 1144027564110495822) (lf 12416458905) (lf 12416458905)) (node (lf 55530505183301) (lf 927843783457488954) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 1022418281220735008) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490077) (lf 7969849205141493235732) (lf 3490077) (lf 3490077))) (node (node (lf 88255274378863047984037892) (lf 927853678659469340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531337228) (lf 131955757547606) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315497005) (lf 972881979761164350) (lf 7315497005) (lf 7315497005)) (node (lf 3424597) (lf 7010510430214329516058) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646725) (lf 102263507337244) (lf 104464611000356) (lf 1646725)) (node (lf 105015105904807) (lf 1135039055815114796) (lf 105015105904807) (lf 105015105904807)) (node (lf 53332287348761) (lf 1080990361923141716) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549861) (lf 990893082486964236) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 102263507550266) (lf 7969849227131725791292) (lf 1204243)) (node (lf 11511308765289750265880) (lf 981897974504865846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287299617) (lf 1022407284896333838) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 127552879132686) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236557) (lf 1035947769988956250) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 9150548933142830039098) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 124809335046180) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440941) (lf 6493974572352735019030) (lf 3440941) (lf 3440941))) (node (node (lf 1035923583082487942) (lf 139646433132572) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758551622) (lf 139653010145376) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735087) (lf 811088) (lf 8523735087) (lf 8523735087)) (node (lf 3473755) (lf 846761397710192666) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 990883188224344096) (lf 548883)) (node (lf 12416589993) (lf 1117024657037197340) (lf 12416589993) (lf 12416589993)) (node (lf 1728595) (lf 963882476215369804) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 78074720927756) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13624369291) (lf 360453) (lf 7231979452087373643814) (lf 13624369291)) (node (lf 131953275027624) (lf 126455514972206) (lf 131953275027624) (lf 131953275027624)) (node (lf 1558312547386998810) (lf 9298239996915272777818) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1144050661371723990) (lf 7010429358823966933006) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10182981044251920580612) (lf 14630838362) (lf 891820483728162884) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 1080987063388209206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 15234924564) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 7010483405318030360596) (lf 3260681) (lf 3260681))) (node (node (lf 1269903) (lf 927837185984806940) (lf 1269903) (lf 1269903)) (node (lf 7047094345) (lf 126457528238156) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 11811971120) (lf 811051) (lf 811051)) (node (lf 3309885) (lf 7010609507207108591638) (lf 3309885) (lf 3309885)))) (node (node (node (lf 172037) (lf 3473779) (lf 7010609512704666730528) (lf 172037)) (node (lf 33538393350187) (lf 1144016568389681196) (lf 33538393350187) (lf 33538393350187)) (node (lf 12544308436063486623764) (lf 8043744299713359953998) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 679987) (lf 5903651734897633214476) (lf 679987) (lf 679987))) (node (node (lf 81605370723237347941498886) (lf 918829990421299246) (lf 7305766433879904206896) (lf 81605370723237347941498886)) (node (lf 12685041813) (lf 8855446057362144362542) (lf 12685041813) (lf 12685041813)) (node (lf 1135030266232520908) (lf 9298276031209849946212) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1121531563521933496) (lf 720654011073822734) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825410069) (lf 16912523388) (lf 1044953867785797712) (lf 3825410069)) (node (lf 12819325103) (lf 125356808634426) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288167) (lf 1022413882771505178) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277077) (lf 7010555462912068419604) (lf 3277077) (lf 3277077))) (node (node (lf 123156108083344) (lf 13690830876) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758980235) (lf 14630469716) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 124807186874428) (lf 1663147) (lf 1663147)) (node (lf 3490125) (lf 127553416003606) (lf 3490125) (lf 3490125)))) (node (node (node (lf 204807) (lf 3473789) (lf 120957017128992) (lf 204807)) (node (lf 34637904994319) (lf 1144027563506122796) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134423) (lf 9372081009808703979598) (lf 14430134423) (lf 14430134423)) (node (lf 1728691) (lf 990879888347234316) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 119855827861558) (lf 103366441533496) (lf 3288473613)) (node (lf 34638441930791) (lf 14630469686) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698602703) (lf 1022421578413490188) (lf 14698602703) (lf 14698602703)) (node (lf 14020088513050675347516) (lf 990895281644470286) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50029725442067) (lf 125351037140999) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681079912863791333380) (lf 8412643141396086767674) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 124805307826208) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244321) (lf 990900779605344276) (lf 3244321) (lf 3244321))) (node (node (lf 1026913085091496068) (lf 1008919572671741980) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121509793800333) (lf 123159932829786) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 16845881406) (lf 16980484325) (lf 16980484325)) (node (lf 3408215) (lf 91269800181786) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384601) (lf 1105948) (lf 11006509092) (lf 1384601)) (node (lf 8781505959783715651750) (lf 1035923578652377134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103972048137830297584074776) (lf 8412697199984778100822) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817079) (lf 990895281510252556) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 13690830853) (lf 107764756545596) (lf 5570207763)) (node (lf 136351858360472) (lf 1135020364117164086) (lf 136351858360472) (lf 136351858360472)) (node (lf 15101305049) (lf 1022435872199081998) (lf 15101305049) (lf 15101305049)) (node (lf 1720444884832075838) (lf 7969669061156398088212) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 33537051025421) (lf 1080989262411497479) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023044291) (lf 9150566947541339553850) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803273) (lf 1022420480646676518) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 7305631311597431685142) (lf 3457327) (lf 3457327))) (node (node (lf 3288670247) (lf 1080981565829988380) (lf 3288670247) (lf 3288670247)) (node (lf 16040714439) (lf 138553766936676) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 124809335472216) (lf 16175194319) (lf 16175194319)) (node (lf 3375457) (lf 7969849208440028119066) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 7010555469509138186272) (lf 1335429)) (node (lf 3154485291) (lf 95661135872044) (lf 3154485291) (lf 3154485291)) (node (lf 14698602707) (lf 9150548943038434689100) (lf 14698602707) (lf 14698602707)) (node (lf 132507124990128) (lf 6124985642184786214924) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 80999653353768227677749252) (lf 9060384812) (lf 104464745218086) (lf 80999653353768227677749252)) (node (lf 131953274978448) (lf 139649654702126) (lf 131953274978448) (lf 131953274978448)) (node (lf 14832853195) (lf 8486529217773582450784) (lf 14832853195) (lf 14832853195)) (node (lf 13872496543863466164280) (lf 5903633721598635327502) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 47832447000599) (lf 15301640197) (lf 120959433048132) (lf 47832447000599)) (node (lf 33539064438813) (lf 1144039658134208566) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074085041039229092) (lf 1022408384944848918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 87970862596116) (lf 3195149) (lf 3195149))) (node (node (lf 1564823) (lf 5637586972) (lf 1564823) (lf 1564823)) (node (lf 15638012103) (lf 139651667968076) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 1022420481854636088) (lf 1941731) (lf 1941731)) (node (lf 3195205) (lf 103364159832086) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1220741) (lf 3375481) (lf 7305766425083811184672) (lf 1220741)) (node (lf 33538393350157) (lf 14362001452) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106587207) (lf 9371909873022863589454) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007267) (lf 6936669403027247153164) (lf 2007267) (lf 2007267))) (node (node (lf 13892722831) (lf 1035923580867362862) (lf 104465416306736) (lf 13892722831)) (node (lf 16443187365) (lf 9372080992216517935150) (lf 16443187365) (lf 16443187365)) (node (lf 138553297944780) (lf 9298276032309361573990) (lf 138553297944780) (lf 138553297944780)) (node (lf 1121530463204868280) (lf 90169483231246) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5973155865) (lf 17046683655) (lf 14765719640) (lf 5973155865)) (node (lf 139650796044462) (lf 138550948364346) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805189808295) (lf 124804905173018) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227927) (lf 828743700665794580) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 14630469660) (lf 11208532131) (lf 11208532131)) (node (lf 14698504331) (lf 16107044948) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 138003474776124) (lf 8389533805) (lf 8389533805)) (node (lf 3457359) (lf 6936696432321592819738) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1106053) (lf 3383707) (lf 127554087092256) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 136347495596076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577650839) (lf 1144031961552699476) (lf 16577650839) (lf 16577650839)) (node (lf 8121131109) (lf 6494001588452941152268) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436219409) (lf 136348368306230) (lf 120958627741752) (lf 5436219409)) (node (lf 34638307581975) (lf 16107044918) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794255) (lf 1022435872064864268) (lf 1794255) (lf 1794255)) (node (lf 1711436585663037500) (lf 990896381156114446) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12550627475) (lf 139647037456468) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 963872580610719802) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205487591464) (lf 10738229280) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178789) (lf 118757188632596) (lf 3178789) (lf 3178789))) (node (node (lf 56628540203047) (lf 1135020364117164060) (lf 56628540203047) (lf 56628540203047)) (node (lf 990904631520952460) (lf 136354072559706) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211047) (lf 1022435875957178438) (lf 7584211047) (lf 7584211047)) (node (lf 3178841) (lf 7969786158045244817434) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1006739467) (lf 9060384796) (lf 6789194543922755797030) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1144009971319881774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136903762043033) (lf 8486511197877514797142) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800679) (lf 990896381021896716) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 13825531982) (lf 1044938474622943292) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 131948912214070) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709823844512) (lf 16845488142) (lf 123709823844512) (lf 123709823844512)) (node (lf 17114718399) (lf 6125012668180596998164) (lf 17114718399) (lf 17114718399))) (node (node (lf 33537050976269) (lf 1144039658604183652) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 8855446063959214129210) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 1022425978204897318) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424567) (lf 90170020102166) (lf 3424567) (lf 3424567))) (node (node (lf 3825541157) (lf 1135026961187029020) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434573) (lf 138553901154406) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 16846094424) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 10335420442) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 96767761055776) (lf 1204363)) (node (lf 3959808043) (lf 102258474139692) (lf 3959808043) (lf 3959808043)) (node (lf 14698569875) (lf 8486529206778466173004) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 7010429357724455305228) (lf 958563) (lf 958563))) (node (node (lf 918813498284261508) (lf 126452897726508) (lf 14765309990) (lf 918813498284261508)) (node (lf 1466531) (lf 9298086850338686091310) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 9298194964217533874272) (lf 14698569883) (lf 14698569883)) (node (lf 136905775456473) (lf 7010456380421731205134) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777044238889312262) (lf 15436144742) (lf 118760409858116) (lf 10256777044238889312262)) (node (lf 1423171021246398492) (lf 1135043453861691446) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 57731273252903) (lf 1022435872735952918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211535) (lf 90169885884436) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 136347495350300) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044953874296258756) (lf 123159127523406) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1958115) (lf 1022435875017654328) (lf 1958115) (lf 1958115)) (node (lf 3162439) (lf 107762206408726) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3473785) (lf 7305793446681575456800) (lf 188423)) (node (lf 90673421184014633310388236) (lf 15435874348) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12618104419557713788950) (lf 8486511193479468286030) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023651) (lf 990876589812301836) (lf 2023651) (lf 2023651))) (node (node (lf 13892968591) (lf 1089590) (lf 120958090870832) (lf 13892968591)) (node (lf 1098981675520901284) (lf 1008908577555300406) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 17114603739) (lf 1022399588180606988) (lf 17114603739) (lf 17114603739)) (node (lf 1007707) (lf 792711605111881742) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 963883579015348302) (lf 14563877015) (lf 14563877015)) (node (lf 14161584323) (lf 8043699252721969889338) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 15234973722) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162395) (lf 846758099175309332) (lf 3162395) (lf 3162395))) (node (node (lf 8338730055520019054755) (lf 16107044892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12248998395249496195084) (lf 119861129461846) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693645) (lf 12617474108) (lf 7315693645) (lf 7315693645)) (node (lf 3293521) (lf 990879889286758426) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1646727) (lf 3506559) (lf 846766895268331556) (lf 1646727)) (node (lf 105015240155303) (lf 1080983764853276716) (lf 105015240155303) (lf 105015240155303)) (node (lf 53332287348821) (lf 1080987063388209236) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 7010555458514021908492) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805715085) (lf 12482723845) (lf 14765457464) (lf 10805715085)) (node (lf 66524279136281) (lf 1008918473160097846) (lf 66524279136281) (lf 66524279136281)) (node (lf 2089175) (lf 15234859020) (lf 2089175) (lf 2089175)) (node (lf 1139548161054703804) (lf 120955809169422) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14698373275) (lf 1117010363385823237) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878649892996) (lf 8043744288718243676218) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608659625) (lf 1022413883442593828) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227943) (lf 7969687076654419230742) (lf 3227943) (lf 3227943))) (node (node (lf 127005338427555) (lf 125351037141020) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062970472097415308) (lf 126458870415456) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523735143) (lf 16845946950) (lf 8523735143) (lf 8523735143)) (node (lf 3342681) (lf 7969822186842263846938) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9597722763) (lf 126452763508764) (lf 96768163708966) (lf 9597722763)) (node (lf 62125695688745) (lf 9371783754641110941742) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008925627905540248) (lf 9150621006130030886998) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798647) (lf 108861046964236) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1106004) (lf 14765490236) (lf 14161207443)) (node (lf 105016045559979) (lf 1080981565829988406) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892579) (lf 1022418280415428628) (lf 1892579) (lf 1892579)) (node (lf 3260675) (lf 693635711844433940) (lf 3260675) (lf 3260675))) (node (node (lf 12819112091) (lf 1135033558995271782) (lf 12819112091) (lf 12819112091)) (node (lf 4899528773) (lf 9298239979323086733370) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 15235072038) (lf 909421) (lf 909421)) (node (lf 3277113) (lf 7010555464011580047382) (lf 3277113) (lf 3277113))) (node (node (lf 7046897705) (lf 1035953265466703900) (lf 7046897705) (lf 7046897705)) (node (lf 62127843418185) (lf 139654083887216) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 2056412) (lf 1974385) (lf 1974385)) (node (lf 3424613) (lf 6493992592248802672672) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p33430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a52949c1492523038c03a528f86522b6a946c5a10c214a162d092852517159c30852898b424a1e2b78610a50b49d46e092850d922cba942cbef063626ea941c4ef1bfd4a06272927ca4ff1c5c4228734a4fb37fc93dc6c7096535ce0eb86c50d920cdc0f38d728e1f11c402a870f0fb949de93b870ca4f30e3409a84e708e210343ed9277906a1eea93ac6c9064549ce2d685a1233a01d44bcc04504ed1d6e41a875a92ef25dc4bc8074a4e3217492d9242a4df052c03a47e98cf2105424687e90ff21e2c42f82f70b161bc2936cbef0b8a28f2935c5f104e549a60948137087d499e8a4865d0b061b32249c2f724c6124a932c2a5054647fa90bc6c50bf2485a931c78d0f261faa930c6c50d1217cc37c52358d820ca49125177a2ee1f828f3d2350df11f4641e87d09027164c30391e71025461636081512309497e3c9878ca4bb1de492dc8271015472e3608329239549661b88538a4af21543c186eb8d7a1bac31482f2a4ab1fc42755253a2f6211a928c4150915493e0398296a49b0d946ee47a98f52492e42587f08f63215c3d851d389f6474a924c2391cbd491e33b85df0dd149162d3864b0949490e1b28520a3ef1fdc8fb52418b8e02548b9523f812a0d2c1e252119e9205cc81d4815873601d23f1c7e3102a4842900c5430c21450e36491410622450c15182a524011cfe421873ea47b1d4491dc70f00a9450636485af044e08a48a0477d906a1df23c0c7ed0f0148e620a843e8e0f1c1c3b252378b9a18428e6d1cd0dd148d6321830aa467176437452318be2185a40bc8170b251c063808848a45f0fdc30551cd8d7e215442c87070e02211c3f191cd0b061b4a8f2c6bf074a170c8f2522d844616c2915c8570fc147de35f848f091a16248fb46ef8d7a1bba0b0c6c90452058418852298bca1bba913d1770f61489633d86ec8fef1aec42a88590e0e1c0442387e324491c1638287f6a37301548dc82e8a44b123c24685830c421b32911c5d90cf61ba290cc45f087d12062e292190dd111f623e807109010a4e108828c851f0a4c035828ea443179c35e867b065a1baa1d8c3b3076200aa90fc6bd0d9a476490ec6bd0cee177c375521b89f6149236bc65d0dad48668ec86d2a42f0cc437c5215840e080428b521389fe140c0f15211891618ac2c9520f8e0e204c2c9520d8daa164c42388571025482e38287e8a4131af490286cd240f211c38387e110aa4572902c3a70bca1af430e86210dd245d4245520390961f8a900c3b7076a00aa8ffc3af075600aa8fec6e922eb45d43f151fb8a8a148a8fcd1d710b547de31386e8a3eb1404281802aa3e719e437451f1909e1eb641387aca3df16ec1fb83a3012a0f0a8f6c60923d721244258820a3d3451440f51e790ae207a8f2c8590e021f8c42a8707108e1b34310848aa3c717648f0c6bd0dd5477e27e86670b9e145a8eec0bf04460cbc13951db844609ca8ecd1c110a9475e41e8808a3ab087c12a51d386ca14928e8c80b104e1f4a8e7c5930fce209c40b516ba2d61bc28e6c6bf0916188436851cb85360bca124c5850b22182c12483e8a393087c14d82faa38f104421e46e98d7a1ba28e2c48b07861f8442b87a6a3871f848e0c857108d1dbe413876ea37f07842fb81e4a37b01240f085f7231546ee173805523731dfc387c81d0e1d0b1e19e8374857b0af431d82c6a36f038c0d751b58e5646ce422874ca36303340d140f781f203dc32851af853a0c2a04ec5f1014a02742e68085044a16c28d6c443088e1942824d04720920e0482651ab8206127c210504787060e3482351a9806e050c03a51938a620e5c8c951a7836e073a8d2c04b06820ea41b9503fa07e0e041bf9040a07f411c1c3903ea27f0fb489f8377067a0f5289fc39307a90fb61f6913ea347052c1ce919ca34317d48cfc3a90b61464e0249192a33b01241028074a33707ec1705199894216c28cbc3ad0b611dc63b88284a32b01b40358059232707940148376889b114c2268650a323012c1cb8074a0af415c3029050a31f00d404e518d9096201a3b8c7710eb321143ac40038092000a8c5c201009206dc0f2400383ca005c03a40018016000c000805506ce1c243cfc8430f3d462638388470da9461e35d87830f161c1c38288470fd2123424786210b061b528c2c2f90c5e124204fc0e1013d1eae36185cf0cce1b7a3b3c7670daa211c383878310520bcc2c786308ecf16042c2863105e620b441e87868e070d2c32f809509f2143c3ff87030ece1eac8c1c2430b220f128c0c06908fd45fe3d785930e0a20628bec41108be10f28bdc8570f0545e68ac84e8a2ef215c3f751758e0221628b9c3f522e30e8c1e1516f87ea13b28b6c6bd0f0a1e2c380870510b21fa43748589091d090e2e38242a2d7455c17b51698ba612c28b3c29d0589459622f84e8a2c713f428a51618e6e20d4390423d838209e411e515f8d8e0eb4252515d8d7a17941d386e90c4e122a8adc3990d5945668a287eea2af21648aac84b0f09090e04a8242a2a70fd427451518d7a1f843f187070e02211c42c86cd0afe1ba28a7c4690d3145362c98859109620528a5c29b05f1452635f84130915451e19e83930cc60d6a8a2c85710a9450e252864f06214506252841d083e00aa89fc34106f544f61d1836507cd15d6034806f052d15ce2b980730ae9) (ReplayFast.packedGroup 6 0xd5a1aec03b06b90d6e01d835a86bf00ec1af430b8d920c2a186c6c906190c3e364830e86231b24188451b89fa146a372c6c30dc91b8e36186e28dbf1b0c36f46dd8d861b728ddc6bb23751d562e48754a48b1b1c92252138092484a8a3c03b228d4a8611b82331ca9022e04585b0a53b2ff454a827d14894966328810524b14a662d48229044e1944946c419083600aa944d03521f2139c87e52598b5249626e9c1310066374a92cc5a7012247d2925c6370c7e1ab2906c6630ace1ab28ddc6bf0d7a32528c6c6870bde13fc2b09258a2b73b6412690968a2b198c8ad8514a11f3f6c0b38e64956b3cec0b28fe28d6f179c2ef8ab48d6b1ad431986b69e9339dc7a48171207541660a481ae9f6f0e541cc83429b0311e46c04fb182ca05c471f4ded830213da6efc5ef250d202e27d85e30cfe202a424d24b1091202e0eb852290131aec7db4783825e46ea383c7070f051b5632d85bd0d9f1aec36744a389fe202202bc92f0d7600ec3aa809f00ae246444885bd0cb622fc25188e104360c6436a87e1126a377c8e547e18d0624fa36ac29b11220c6410d803b0eaa246432d85bd0d760c946f644a38cca00ec3aa89190cb616f42f886bb00c60184032806704460a743f183150daa211c42b87e1065e0c4c0a6815f121646244818687094613fc001c003031e09da251c5b1029a194440584a31215202e2d886510742103c24847858d06485a3b4c8270ed114961d3914880af015c0328525242613fc0308035007222a448e88bf051a22440eb8d6d198e08d46ae46f182d634a2292c92f00761d5401b8057002e00e4032809f0a4a1b9c37889191152238427c85e7043e0cac0f088bf066e202433d829b123a075c84790590a0e148c403880b1096209c3c2877923960b6418a82db05791bc629286bb00761d5448c88a90b7a196c2f387e3117e0c5433d832d0de13c1e2f786128fc700dc01c866522cd149635d803b0eaa015c00b806503c220247838919115224d447088bf123a13e42de821f0bc619fc0eb84df09c2136448188f512160d941d387e3231a1492783c05700ca005c0f088090d7600ec3aa8037007224644548935123a13e42de865b0d0617b449f85e30cca0a74162831505fe22442d882170742483242ac73f02a51bc636a884710ae215437846d18d761b42721cfb11c8605ac78352859e2e05ac72848098ac21a1440452819e2e49de728816b1f81495e2f78616a38315842f58612a31310542464fb78d9e391e8e092568f6f209c3db4e379bee391c0b58fb69bef05940b88e369bdb0bcc6efd1890f05374e21392989b4f1b0410f832705e5349e2d286169a231dbc3c4476b90ae1daa670c1ed1af9098612e8261062525162f78610927f17b437c48098bd614ea400c7e110ae1fbc27447db8cf2471a3aac4fd0ea91dce404883d0f691d5633185670a291c764138800813f027c01a803b0b560f6401a803b11e237b46e983bb19c11c3641a870d00a91ae63e081a50f221d522d0c40b08e349dc02a409f813e18d431e9289251a15c42d08617250a25143b9929f0ac2150c35c86490bfe356c23886ab0e3a01d40a2865b0b7a13e416182c103820c5428586cf0ffe20f4426471d9b4e04cc6f680d501c203746708cf700ee00f4056871d10861d2c94081a688e337b431a863d253e356c06a86910d6237dc1c6813509ce102c3dd87b9106a210c3ed871d08e211bc21a893f06ee009c19e8dd3084e34440a18112927f377c02184391a4e04f403a80e101ba338467b80770159027e31a863d25124a342b885a10c2e4a144a28773253e15842ff869107c237b46ad80d525421ac46fb838d026a139c04f8379127e377c06e804300ea46a409e8d11253a349a04fcded1bee0e341f086470c7a10d423787db106a1eec206809f127e116c06e813d00e9027e1dc8375058e008c6e983bb013e3382950d2a108ee01d406e8445127d4a861f086c70d8a0de449f80dd00ea11ec2714dcf834e373c237529fa526231c358529d81d210e4237811b25231f5c399c8430e65360623d807491bb496c3f348c7828e4a423b9c5a10b7a16ac022804b07e61dcc35588c7127e2372415c84b105618c249fcded1bbe0f9467b48dd8c8e011c025863d08b624fc6fb84391bbd231e0238d268ee716ac02285a100960fcc02386c70d8a1dcc69388c705a6369a463c0491b011dce46788c724122372143c0550e1a20d43b98286a53706944b1c9630e6d4a6694c810d0fb31f64395c8450e554a661c48470a52b1d3c0d4528f81d2046a4a2c5a1128a185a8d9c28705ce1df43b94717a3661c5a3bbc83d0eed20b641e882d0c614a0e3a5927d90861c72939c1a51b9f1f6c4b1c8350e9d251694685610ae2150c94292890c7a18d493e86b125062514034813d0d9225fc146896317ed25fe9478b3692c7373c13084f90d72191c31e85ab0b4225fc6b98963179525fe33b85df12fe116a6b9c6770bbe0fcc4bfc3610de247e429049638cee177c378885d104e202c9218ba8928b15c42b0863d0c6a1ac4941854309f21ae432385ab0b4235cc145927300ea46441928261008e25fc22d83f30bbe19dc4a289629ae715c42b092830d922cdc498929517ee2b6c1958d72a5071b14602527da50649f2938c67d087a474429049458de249c44a25297908a1c5a94ac0750516)) (q (ReplayFast.packedGroup 6 0x4d7e3e287cea6bb1714366535b8d0a1502559c5e715651fa60a887e8a6b3118421f535788c210aa9aac5c325994d4e14e8310a6a347e4405525da4ba0b629a7c67b26214d3614e830c8fef1fdc37651898bd246229a5c5430a754d263898846a47b48f40d153478e1a1c829a2c07300de121a90cc41124314d0e32a92b8a6830a6c17a5187a30e0bd299fc0df07b14cf610281e6a67717e41118842a673470c2475337828e0bba99ac29d05814bb620892eca61f117c98753338ba20d6a998c3210dc94cbe2fd85b0a65b19e422f86ed22b213aa995c29d0ca14ca632e845f0da221242755327871e07fc238c47108114c96337865522a14c8e42c87010d994c862de865b0d994c7e041918ea623104c988453f8d0a14fa98ec65d0cf2117c98dd31909d545468a8848b0b06162436691d90dd14c4632e92c922a2122c42c9310a6331fc43f78701228a4c5e366857f0dd14c5623486590d2a20e441b92032627451424593118b121ba2987c36108794c362a186aca617150c1b085388a7f157429f5303a416123229fc5390a7e16542fb921526060782984d1d90d9d4c1e36793058f962142981c1b70a2d4c0619e8372a5ff1eb43e452e58caa19cc96c846122920d843f292e50a714bf632b841508c2489297dc4ad257d4be62f98689072a0e7429c456388f2158c35640b3844a02cc13952f7a0a2412c1f28eb4a5eb081c0f052f3837a0782978d20309154bbe1a6879100a94bb6230843ca5d7173c33386dca5d30e541cb86aca5cf1fe441b52e58ffe150c34a52e3a0a6412c21c8f748a2b15ac28a43558ba20d548b152e1844609da960c5cf258148961a59224a5bf1984933839d0d614b761098576a4ab4b2492a52db84e609d411081e4a5b31054230914925af10f43e887e4a5ab160c36747758eea1c2a969c22306154b462a391c58b7e4712912d225227d4b3e42c9203227d4b368e186cea597171436752c9a4061c0442b52c78b9e458a37dc6fb0e3d4b1608e92c38e661bfa960c66722c54afe2e986dca57b10ac3e58802a57712c436e52b98b861b3295bc5d309561b7295ad1c30da120ee1fa883aa56719542e192792563470c36652afa4a60bda956c7b70fcd4aae2e986dea51f11a42745279882a49c61d2848aa4cf19843575251842215da921c3a70915489621587c70fc9479e32c84690d29472606d8074a38b0d2c28451ab842215ea3dac7b50fa210f28c4c217102d461619e8376a297118434a513f874a45226b9c6bd1ae5124e3608492849317a4124513d8d7e47123b3c6bb0ecd37de27d927089031aec24048c7874a46123f4c6c10fd1215e35d9266813b00d404e451589fa1452425c0d524f1211633e924290871b148f3483d809644fa381c5c70e0520ee2f0913c84c31b24130483582e637da419c03f251d20c610788c6905f1af48c448298d7e4942413c3272391209635e9224903b110c8d5480d81c20a5a17bc6c105ed142627c8508821700bc085452189f614820e3c031038d072601881c8838b00c40e2434f80660d3a1a6c03306990d460198350813700b404d4097805a025a04cc02d0131047601f811c823700fc08d411f807e047a08cc03f0231043e017810e815700f405540af807a02ba056c03d015902c601e80b083b701040ed41d980820762088c02f0221072e01881ca83bb01040ee410d805e0432402c6c122950da6021836886cf010c1b346ed8d7a1bb2291c4fb0a451f1642587c48ffb212c3fe471390ae1c4a3fcc8571009004640e80108ec320743b04723903a1c8a3dec81d0f791e8e40e87a28dfb20d437e47a1906a20323ccc8350f311d7e41a875e8e6f20d439b472d906a1cb23c9c8350f411d263c987488fab1fe43ea47cb8ff21f2a3d7c7f90f5d1d1e3fc8746902f209c40b4811904e20923ffc83d10751f1e41e87c68f3b20f43ff47918f221e72407c79110211f7e3c887de8f831e443e047a58f221e923f6c7ed101d1e3e3f6878e8eeb1fb43ba47638fda1d8a37dc8450df51e5e42287968e8321143a0475d90861d72318c8330c61206e4188630903320bc3184713905218c22c9c81b0b251c4640c859280ab1c4c02a470b8e220152384c70b00a91bfe384805480231bfc00846fd8dfa004237dc6fb002145ae19585e70d7a054410f916a8f1b1e343c9886123c147ee2eb84fb23f548a635e922885e71b0417942fb8d820bea17ac6c105e90be636082f88d9b1aec36646d38d761b4a247c6bf091d122e35f848a891b1afc24644918d7e1242285c4f90a15143627c850c8a1f13e42874fb78a023eda3f0c6c50fc124fe362893ea553173492b409f8d86027a8dec201237946fe02491bea54f03848c7521589fa4852163c04b058d47762fd91dca54b17948f951af8d9246ba1f6c04b07d9469e10091a6a327081c8c952a38102463a0f0c04903c1078e02481e283cb01240f241e9809207a21bbc04b06ed0dee025837a86eb012c1ba437380960dca1bcc04b06f11be636286f883cf01240f341cf8072073a189c6c90625129636384a48dc31b0c37040a3806a028a0dfc503037d0d0e2808342822700dc08940c1808a03022a0c4ff0a8104860238120814300d405040a5806a029228bc4fd0a2d146627e85188a7f13fc29f453d89fe14f229dc4ff0a7514e627f853886b300ec1ac43578076) (ReplayFast.packedGroup 6 0x3aec8c98ee701fa048409c813d1d263b1c35a869312aa2584213845f1db625a4265930081fb013401380f31d261994335835b1db6109c4aa894f0d26141c76382b71d6d014e0218edd009a04fc1ca8665090501360208ebb00863b7467b8cf5009a04fc22583950242009c07e853706ed01360208ebb009a081410386b51d8e3b8c0d38ee6809b33d467b80431dba010475d804d1d6a04ec1b58ec700a6048401280fd0a6e0792029c0411d7604ec0218edd19ee33d402981bd03ca52b4177436b809a3ad409d80411d76010c76e8cf719ea0dac22a8121232a14dc07e436b809a3ad409d80411d76010c76e8cf719ea0dac0f28025037a014c090436b9dc6010475d80431dba011c67b8cf50a6214dca568ee701fa1a4c090886306d601d2029c45108b21942026c0530099069e349892a80a7010c22a8edc80a31d34395810a809b3b8c0208ebb00863b744ba851d0a6214dca56804d1dcd013e3a781a6809b33d467b80fd2956010c76e804d009e014c02894b31d8e1a4c4aa812100e204e474981a7084e1d3c76d87a1067a1554282835aa96704f407f49759dc6010475d80431dba461476d94b32316464c75b85191dce141c4a7895908c225d2a59d193296604f435a54b38242464c01286b5296308140f254af81e604e409054ad8a6214dc35654ab89ce3b829f8c41527e152a6151822706154bd62a092f50a71529e28d820d22c551a632b9468a94b03841ec54a38b9a037c1ed546388d219bca3184eaa943038c82c549f8cf64782a4ec5eb0ac21842a4dc191062149562349254a933172ca4bc3212701525641b8698a927482c42f92a4a6ab4d5493c461ba6121ba230cc61b0b2a1862422c4fb108952463278495093e4504189548f8d9a52368e19242a2ef45dc947548b8cc24ada3fcc7f9108d4a563869294a913153434a51a189fe4682a43d145248d519ea33850aa90b082414652e78d2a4b9c2905483854203dc1625481a3c2162c17948238ffe208a210c103084151fe2ad85eb0c21206640b8818a8fb1c743f348038f5e200aa3dc39b06bd51e61b292a510ba1edc1f354778b92159c28b82b50d6951d69219473a416214436954718bb216e42008606a8df190c15f546d853a459c15f8143022551ae2db86d3063a286a3fec7fd10414fce9f9885aa8d3153428454678ffa20e2a32c31b0da5518e8ac86e8a3d347a43745461a3d2181aa2fc65d0d9915962b292f30a815176352869f0ca1516e07b944ca8b3094c0ec53c1818e068a8d2c37706e646949e040ff824203f607f80fd0ca1515e007800707ca02b41b387278f4a1c9aa2ad4490dfd514e074810ea6b716542d183d887bf15dc9ad857c87af0f7c2cd83d6a8a30f4c1e685b08d73035435c8406a89f0a8c11383108e63042c17087810e6151360a08112a897147c0ed54498e660462a23c02d01a21bfaa22c59d0b5e0f6aa21c14701b62052a20c0eb02ca0432a1fc66b0a351cf63d2873c8e370d343c8871aa87b01a424253a980de4ea2a1dc119001a0762a1cc147035d50de2ff942ca86b0e5c1bc5431829250c452dc06d035d295e2ca85a307b5294652b846908ca294252bca5708be296aa19c4e5035d50c60a48484a85f1aac2bd542d81c60a5403781aea857037c82c54298226121ca13c66501ed47b62db91eca84b0e14386542380e60a52a10c1f7006200fc094923aa83f111423f4101820202041828162a83b1cb4390541b82021942a0cc0e90219505e10081e0a82b144c2be541388960482a08c43508fd503e07a8112a81b144c1ad540b81d605ac086540981020282a03c33d230a15741ad540580ee02b404c9403a52e1c7aa00c10b2786046a9ffc077015d1bae40b878910ba1baa9fec6250c5a4fee8f093f9a2ae0bca8f6d1ed0d994fde10581ce902b00ec40a53f5817e0cda9f9c7ff0d2d4fc6339846508794fbe3898836a7db0a6c3b346298c520bca9f5c0f102314fa606480c720314f9e03d80aca7cb03540658ea8a1730e341c390b8a7c70e346f247bf8fda1efa9f0c14305894f7e9a380b0a7bb135c25953db8e161fb42ac53d780d64f5a9ecc13d05dd4f5e03482eea7ab01c41775185872646129e9c7ff10b54f465c883f517494f3e18e93cd8b8a1b4a9e5d1d90da54f260f28270a78f104421751c9a39209ca9e2c0df01494f0e3958734a78317d42d853bf81b202929dec5e723c14eee3348321053a1b7c2ce8310a7730a741894c1587ea30529dbc70509d54ed60fc923aa7670cc411192170c860c4a9d8c6550da14ebe18e93ad8cba4b2a187c30d061e190c2d286f8a75716fc9bb53a980d20a529d3c22306254e961d283c4a747179c55753a1a4561d0a9cfc66f0dd94cee198933aa31313e48c4539d8cc21ab29cdc6790dd94e662e186d2a72f189c2c4848aa72b217c42886ef0dda15fc9c9c61d0d992d0e5a883f516854c3622e930ca72319ec56b538f80d2044a9c6c09507894e2e32f882aa71317d434683710a714e1e376858b0c520bea9c2d22916a14e0e32e86d0a70319a436f537f8cc21ac29bec67110594dee311858505f14de6209848ca6ef0d2c287537583f60ba29b9c3a70bd20faa9b8c3050ca14dbe8ba848ea6db0ec42d8536b8d9a47643765369863605448c353678d1a19429b2c5d126c719ac8b1453f8cc614fa9b0c58d0915))) (q (q (ReplayFast.packedGroup 6 0x57560a0940e81130374044404d807a0132029c39300a5534e06c94d2aba70e6467b530187264c0204fc599013d46f60db91bc858f0e4c16351a78072469aae8c5fb017e09daae7c3290f1a472aae6c21b06520bcaae5c68925e9453627d914d24394c8e991949eab530a84ad44569a612527a1aac56906a957260a8848eab8f498c17c55c5891e570e8ba91e0a7f715fc2c293faab830e74243526f841e49baadfc209052d0ae60a182b9056d565e1ab959706b556f61c680d70dfd56ee2e986e4aaff0e6cabf411d887203c408e55b9807e04ac3865363a6c6073aadbc07300da0a342f88296838f07cc28381b3038d1e4e33185168e2b0f9406587190e2a1e4c93e8367001602ba135c22504d6022aadac5fb07e556ce0ff81370e1956c6089801f231d56be07092a2ab5b46b423e55ab811e02342d85215a42a0792ad4c29f0055505e0db9416ab4f17bc1d485cd0b614cae364932aab4b17e419a86f8ab470e8c1de55a18cc24beaac1c6390c821ac2a1ed3e701e2560a13ac06d287909b613a85a504d9095e2ee8256ab3f13ec2eb920e834f173c0d3534190b245549a05333a6660f6aacec84f0e3a143aacdc6550c3537de1b285471bed4f0e07493c2a8330494a0c5449a4761f74237541b81aa4a523bdd4490ef5040e081941aab3301dcacc445980de1162accc0c50131565e2e88516ab2b0cecaad559383660762ac8c033070e48eaac7c39500e9563603d9536aa8b059c01680d5024e55123ecc6a30d5203da236c10d0fb211b2ac5c39502921114279847eab13042ca248728ab030e74ac05587a4765616397810eab07458408c5581829254b2abfc5130af155f628e81e4aaf714c40f2405180a20692abcc499096555de0a582eeaaeb05acaae557387360d6aab8c39706ed55be1e780a0aadb052c355839d090552f6a5e81a2aad7037c05055698216559e8da81a2aacb037c8c75563867a0e4c1ab5561873211faaafc0d107760262aaec0790131556e1c08366a537049c94d811aaab3046417395098f021cea9e1c12527865422aabc077018a02b2aaac39506e5554e1069190aaa303cc07e554f81ea5492a12c04328495536332829d2359005600a801d00e9552e009801b00e9509ea138112856f03dc08942a9856e0aa4328554980d2551e0368486aa8b00fc91e5543800e0262aa0c3cf06ad54fe343868506ed4bbe021833b25dd54f615582b90ca151060969440aa77020c04285b0a81b0e6ca06553984a602aaa9bc3e5015954d612680aaaa670cec28f8368aa6301dc1dd809aaa5f03648c7552d806a037c03a4265867e0d7212ec25d04ca16c2122c439023508ee11d8585048950561cd9414aa571c2c3c082e0aa5300c4095803f07224ed2a93c1f705a20b82a92c145022546060369180aa4707b40d981c8a7874f0c086404f81a6013a044c08904ba0302a90c07b015520d641a8e1102d23872699cd3302ea05a4660551f89ae12c2a8ec4990961546e21c8d22aa33134c23f551782260ad40a286b293f3021c8fa47758eea27e2a6ecd3909ce34da431d4dd10c55456596951386522b42a88c4e71b3d543e0638cec93c3109c4f0550d99f604c46a8550b824a54260748118a9db13f427f8bed17d635a62a58be8984715146114ce1a9da33846b45507826a04b468455058e9a068a699cd3302ce3332a81c01f022554060a28486a9ff044c1604a5b80e2296aa7ec0d7019233b2a7dc39906b553e627e850129c104e609c80f3022553de0a081aea9eb061c13b54f38c9a18dc15f54f1828253be06f81aea7ab13fc27e821327aa15e29f0d3e105dd53b60fc81f31ab953aea75817302d233e2a75cd0102ca34caa74c143281d539e27e850106b9538ea718708a9cb033406a8cd2a9c71cac08854e1879e0d72a6fd4d1199a05c468054d182e65342a6ec01b00b20282a6dc9e31a79536610782eea9af37942738df0a9ab010401e8ce8a9a701fc06054d182ea32f2a67d4cf1b1a07bc6be54cf83fa07cc6b64a0f872a283aa66cd0909ce341aa65c395090d53260b280eb1ba5531e4f18e00a98b09346794dc38c0a362a681cd03084e370aa61c54517f5530608d929108d52fd62a28bf4940f031491d49e3940e278aa5fc9af13660d2c4dd54bda8921d2aa5dc01f0141281e27f8a070a9626f2a5cc127023552de19b819a9a37010c01f8d1aa96b37bc3498da09b4b38046fa86931b49281e27e84ff140e151c50054ab89fe140c0f254619bc6139c6f7541385f24ba62c88490a32b37442138df49d8f10542464cf789fa14041ad47ed8fda1c2a507c4ff0a0211141bb4a09a52e025a501cdf51bd2139c6ac492b806e24aa4fdc06100c606ba4f1c4fd09fe280c50785451411278627e84ff13c627842a289de85eb455417a4975a8c2491a4b4c4fd09fe017c02e857692c3336c0b88d0a8eeb27ec2a289fc809f1c3402742858eea0a124aac63f0c6e4ba24a7c15d02b247d2495c0f510c702048fa47a189fa13fc038806f0aed116603581ae88a31fac92f82f486d70e9c24741a78cce1b9209ec5d90cde4782026c03f009a3a6a09dc5950b3a09ca07ec13f2825014e19e835a809b010c76e8455009a010475d80431dba464c77380531dc603f403880730726048476d80f31d26199421389550d260bbc76340fd80a63b8c0218edd0082) (ReplayFast.packedGroup 6 0x196442e885b0e3a1ffc211882cadd316bc13948198d7a13ec2ef8818adcf029c13b56e5a2f61fea8e7d1cf2c595b8e36785832bf944262599108adc326e49d78a3aadbf17248b156dd8d2211f45e0846122155b6eb01835386a60d0ab6cc5e50dd15b5e98587e4a55f4abc3684c978a9a325ab6ac31b0da14c2e339846108221f443ff843d2616452a9d6c31927594b661b292d8ada7470c9bc56d18b6a205a60dcc1b18860fdc65156cf8b7e4ddab66c6670a2d5b2e2e586dcad930ab4328537785b60d2c32c879d0f8e4ddc8e281c10d260af40838432a3fb47f489f56c78ab64e2295dc66925755b16a3d8610ad87037ca1c56c182be231ab5fc4ff24595af625586e4a6c320b490193608c631af431856818d824554b405667a48a599c252413d908e451409e5685ad0a589ab5dc20103c52a6e2f38a9aad7345d492153fd8f0e5ae2318d3fd0c6220b492f96b990b652029fec58f27f95ade93184909537179454d522d8be248b2b5ad0fd21de109c7a156b380ee031404d56b18732121ab29c4fb074e594ab57d5b70c315ab6333851aa84701b4a1156aba0aa3d640b88e86a5634ac429256a98cd24ada249c15109255a06b40882aad4f156c30a5667883a107cb3385b0ac4f1734b1356a587520f62ac4c0e9024a5622b51d2c302355a869eb81aead1f1184b475647ab56591a717c1771c5d5a7e9eb9438aa8f41640a49546a2ef0fec8bb8524ac8b57041ce9644ad3b0cc4969569b8be614e2b4cc39906bd5a5e2e7851aa57b11a432c964f0a9a4af438e8627107e1a52b4ac03b0072146a95ec65906964af4b2756938a864e22912c41324495a4602c802aac631044b18568f86ca10f29acc41126b15a361d683da847b19ac11e568b89f617841d38816a6fb13ec9be423d8b92185411e8516ad131184b43d14b2cf359e42155685aa5e0fcab41d53b01451d9e14d865d0ecd5896b1282f8ac6f197435d84112c6d5a062c7862d05e51d9e2088766acff141c1a7567d82d6393ab3dc34b2b4559e62a1834522c5340e6818dc8acef0a7446356758d0a14e2b39c63b0c861acab38c3a3102d1d9e3408766a8d30544b1644238d2a108ca34566f82ca10ba3b0c1d90ec21ce29f6c67527d959b62eb854b0ce2148ab35d283034946d68da81a4acd300bc01984308d2f152c3388696ac6f13ecb1b5667844a0884015566587ee568ab31c2b705855986083842e86ab19ac1aa565f816a0392b2ec5c10a11596e40193a4903710ac3e5881aacb313ec2f08816acaf498c17b5655882e1942b29c5e1241d452e32c914aaca312442c882f6ac0b1964b02535788224d5ab1ac6592c69593e1a59468ac9b02040b1564b82a25852a09d22b22f6504a8a5c6732295592606a929aac8f040c0b1564580de15f29d0d615274205eab21c5b50a9a181ab20c3f70c0d1ff62ed854d0b6a0d2c1fb94690ffa181ab1fd5c72c2958f63c3963b89221634416563988260544b179614ac6f19f4416534b8ede204412a860903a24d2ab1ac4fb0ce257e2b19c5f30d1214eab18c461085d58be36087e50fd620b492f858f05f558b6209922eac5708840ef81beac5350fcb148516a6b319cc9ac562987360d5ab13c3a907b558963168816a32f17348cb5623812a171c120562180de01a4146561f87460f12b0ecf411cde05c4819561b8b8e205ab0cc20f0519585e0bb9032a45f0e9c24843d18bb648ba1e5c3cb07a216c29d3c331274d584632f834b2c2258562099613874a1242b08d47d0a1d583e07080a4ac1b16542d183d49fa33f4480a560b865e57b27d9cfb302de39127e8ce5d02ce3f42b04c0550f82101ab03c5170a320e4c19e85d106ad581633984610d31580e025836f005557c68d3826f04ee0824af8560184220a5a655c54b195557fe036924eabfb104c24855fb8c9e0c1425254a7a94e15ec8b155f98d7e104c41555f785de0b0aafac06f040a044c16155f384ee57c606e8296918f088c19783128b270e942c9881724be1f9c46352f1a3e610549788858ab77020405154ff895a56ea9fbc29d29fe03d48b393f7058153fe14e946d039e01bc10594fe8ef30b6412a876f0ef151be319946eabdf150c30455ed844646baaf5c2790c3157a62de865b0a154ce61d293392641579e9f082beabcb195c32d8c6aabc7172c49f86330dbd57862a3880aabbf0e5c1b95309a612478292ec67f03ae49742a2880a9ae713ec6b9514d8d7a4532991c5b7264515a62db856888db04c423652ef86fe4bbaaacc1292ab11cc609787308acb190c2b252d98ce64b6294cc6c9253144f61d2913cab9f19ecae755b3872256caaa6c6c92a994a6e078929aaa4f049ca93559b8cde566aa9ac07b2a69515e0659456a8ef1994a3b55dd82664f02a3cc5e528f14ff62c393fca44b197c91255cd85365732ae5c5f32b95527e2ec949e823b04ac08e55db825e0442ac6c0cb2b1954de0659536aa670e2ca99424582560912a98c0cb2a61218e01a8862a80b0314a0254438426510aa25c1f3289550be109942ea80f0e6ca0345638d0a158aadfc0e12b7d55fe106957ea82b0834a0a557b840e55eaaa0c3992a8151a62da9468908b1784422547f8b9251fa9ffc0c527fd576610481cea7d3032c9f453e581ae4f92419c1251065209e3608826903b0cfc40e55d7841e2032a97c07f2a5d)) (q (ReplayFast.packedGroup 6 0x5d16b0987070f5545b68b689b6ae8721648aa973f93665c8451a516d86520a6cb90916d14715b3e4dd96cf135d5c0e27c89baac275cfcb09970306362612ba0c5bd28bd5cfe42c915513865c84522433d867a0d62884d1552406442262ac46518a953d60c494f4ae4717bc1f9570b87f6182ab0dc5e52c354dde2df9376ad4f17acb5353778ffe4dda9b6c5ef26d9530609594c0ae0b1e941b456718b8659c2b81c3192c255b7633a86592db9571633486e0a6ef11a49bb8698a2db05448b695c4adbb0a6c36096dca5d3054497456dd88265b7281dd03b02ea39daa44c657291130261fd840118114ba6360865908264ba2967d2cf23c15ae6b5c96e0ab8b0bec2c585912b895a3e8b09520ac7758ec4e1536787ea4d9c8b9568187221c32b1dc15117b1218692f88610f16482c20a91e12c7316242485171812a171c8b856138cea19548e54a5f8a962112383ca5f0e0e28d29b3c16709d9297e18a8819903257324a2ca5f02a2262247bc1512c25206692f886124691c1e38382f106451c1e40c87070cb20c541948675053618c42098bd50bb25c7c51c481989ae20643838659062a0ca433a829b11ee176431895cf0826086c51c48f7974a2f54209968090331c1c18a867510321f3c23496a92e4617642f28ba4903319a43618659065219d414d84a90c62103c20888f70bca573c10d84bb146d1c1e18a866926ce5a3c32c83290cea0a6c38387cf08d218c49fe841308221ffc51c8bbf0d2a086c2a195cf2712177c5e947078b960a6c4a292fb24ae150c13c8707136e26144d78413043657341d285c710321e244de871d0ab647144dd470786520a6c3838a392c7228c2383c29b0d82573438387870f162e2c905841302a258eab47c4d726cf19a432c8315065219d414d97050f9e11a431893fd08261ffc34a854326ce2e74b818a38a6cf0c54b8548f7946623d447b8b9b0436573cb4785df0b4e0edc1da936717455c2e2e596a92e461794b8589b0ae470ca4ae791e10436217c5198a310e0a454ab85c5d50bca184c5198b8504f21c1ab82c5cb0cb219d436e92fb09525c8cb8595cd0f121e2c90597410bca5c145c597070e0e5cfc27d827917a25c3c5e95741970a592c5ce573b8b164782b91c9b72e0a26c2b85ca392e0a28cab81c21b0bca573ab79c3fb09d15b6e10d96daad035a042f296f2adc317948f0470784361c1cb904a9f8bce2a7a8e5c29b06524fec36791cb2e755b6e2ec95ce8e0f1c1cb1156bf82de394254fc5e5153d206e27c834b10354d9ead49366ad134a348ff96db005559463359168ac5f1f3c56851698cb25a223e7c7cf2c5e0c84b2887cf2c5e19a4a4b91690dc159463e7962f2c7b057c9dd47cf8f9e58bcb1e833317cd58f65f2962f0cea1f3c32c963d171a4ae442391452e460cbc545563dac5e19d43e783250cb24c445e783ad2e1a2f842e6963d2dc22162b1ec6c92e46487454596bf17bd58be33a87cf064a196459686c105365c2c18a89b92e062f3c20981512c5e58f4b28570bae822cb414d86c10cea1f3c19286590f562f7427c89b92e062f3c209970aae071364b815741ae062cb43e783250cb22f944dc831b27da1d9c2098bc109a22f3ab81d70316595cfeb90821b2bd61e22b81cbe70cea1f3c19286592e062f3c4dc973f14754e062e59380ae7f0a6c18b86310822134c5e0573d863626e2b9dd3fb2611472e423858b22f6472ab7ac3a92de94ba6b17963d25d15ce642693ae847f085c13e823eae6f13fc9b35735a56e0eb4255863903221292b99c29b05f55c3e2f5970eae6319acb43572f8bd64c2ab01d6030a8158c632c9630ae5b16dc36655fd8b1a48acafe546d853a0b1407a946cae57480c20984910b1a57e2b94c4f926924c82b93c5d90bca3102b92c047008a066ab91c32d27795a1e23086592d0d4d9e20b9366ae430c5cae6568f86520a6c252814d2d1e1bb2b8fc21b2b9d5c760eb87870eee0b62b82c3292e095c6e03580b5816a4b6a96cc3a725b15c66b378804ae2f476495257158f1a0beab89c31b0ecd5c46136820725b55c3e2e496a6ae1b1764991570b82a220b4b17878722114ba60a89109a5d20bea3e7c7cf22125c2619091af0b3a525a969c32125a55c1e360821b2c370e8cb0d4dc7862a4e023e7c6910f9e5c1c5e78b2d15a22f9c194829b0d8219d432c923510b6134c23e8bc1082211846e3882cae0f2cb43e79702ae0b17948f0885924061492b81c41315a22f9c33a865905361b04b6ed23510b620b42c39360a5a31964968568fa2ae0bea3e7cb2d0f9e13645e7563583ae59b23e7c41315a20a6c9308bdf2c6a1f3c568867509be13845e0968f173d44265f2910917ce1a4435d8ad10cea19649888bcf09a6135c23e8bc12dba2e7c20884612e064a946f9843f10b60b5616a882ca213137c5e08ad117ca13645e792c90f9e19d4230923910721a4423e960505a24422b81c7cf2dc31c04b7057018cde48cab7fc82f22ea47cab7ec5d923e55bee2e08710adf356ac0b153618d7e1ba442d936110b1589618b821b0b765892b7bc4ff0ae63802b44c4112d1155ae040956aad0f1c4c3e188372d0d5bd62f7968500a60f52b5ec5d32d7957ae38e8769238a588c2a195eaade721648f056f182ca3d5ab77c5e70dd15bb63de877eadd720b43f2848a8847153427c866f0d7a) (q (ReplayFast.packedGroup 6 0x24dc4998675063a0254367884f109a214438e87ad0ed2496c3ff87470eca2eac2f7823d152e07345f885472bd2070cb2e8347097a2f6c1d283c302fa168406a876b02f105f633a82df0d3604d4098817c839b088c04a85ff0d9213f42e4866b245a0e841e283c3068a0e1ca1f9163038207342a1823b04864db406b858b043a0864073840b0a421eec19d86fc8ecb19540498b970b860c74367884f0e3a201c5f885c90ec9201e9688bbc8ecb024c5cb831d012a0f8c3b28bbc8ed7053446347658caa170c367884f0f5a0e8c1e28345108e48ac92d834b0a4a2fc45ed866b22c6150c42284bb1799090620a924281271954348967f1672024c1f1423d842e57844058bf10a8608f2049ca47063a17148c485a50baa17bc2f885eb17562a5c5fc821703ae483c04986190a86202c4038701275e2ef2049c093042e09e4ad7824127721d94192876b04a9483e52b84a70d9e2f6cafe8846a313291c18e85c50b9a1b2491b86172312483c1d683a917b62eac3678847245614945de520f8b9a185c91b8211053a48b431b850309fe13f40e7857900e20e6ca6c83d90586540c95351898422150c523831d0b8a173435d8a97051a1b3c427871d24b6462440585af17f252942ad83452cba2fc28c4c5430b9a496c4058bf909fe46842ad85b117562fc41d0918887c7291c9a18b9717ce195435d86750b8a4d74427884710a2496c38296d517565b842ea85f10bd62a5c5fc821703ae13ec907921b07c64a3c5de56e197ce19549ae85cd2dba2ef2b6ac84d0ffe17345f386750bde18442a191e717794d0e5f39343109e211c3d6922b148e49045d584d717b649e426e8bccad3705441b5568787462f6c25e8baaacff1c1c16e8bbcaca713045ed56178b9a185ab03c4fd2ded57f635f9652a45b1b2491655e58cba5b52aeec38b2cfd571e0b89616a32f1b1c8cb471587021c52a9ac0c92a69515e1c09456a88705a4aee542f8cf25b82a0dc6c72e6d4eae32f93aaa7db197495c52ff8b9a5a928e2c65f23894ba632f95e4a58f0114a214df3873a50ba6abc06b0af931c61d283c293d30a6cb8e8da690570c5c523481b8b2a1b7a3e7c6892d351e1e1ed83d714ae0eacab992368b1f1f943f5882d24be163c17c458d8cd24afa2c0d4172c0d0b76ae382dd0822104c3c384d9177d0b7633a829b1036571c34882dd0f9e11f42348df310550b7640d95c70cb219d414d84e51056163c27d85810b1a1b3442688470f8e1f443ff917b2cd237ec4f48461088258148a58df308560b7c16e84f50716355c6f39719283527a632c881b0d9a211c91587872b8e19d414d89e92bfa0c6c9f6832524c212fc63849e9897e45244f4482b8cb21b04b94882d109a5b5436685b3136a5cc44dd481b90361e1cae386750d220a6c41587cf08fa11a46f9482b89f613e441584611be613bc6fd482b936a2f2c5e18bc525d64984254832525d22efa40dc7870cb219d414d86c1105a20ac3f2883910361a542a192ff0d8219d414d86590e261f0c2158345105a1f94b438669258e26ecba293ad89b22f4297fc7870d820a6c32c8675105a1f9440d882b10721a549f785432d0e4bfc9d657478cd24beab43c6c10cea0a6c32c882d0fca270cba284d917b14eb64df974509b22f5297fc5ed0b96184240dd5c708d21184b1789b5179619a497d8b892c9612fc5df4787ab8e1c1c3c3841117991e1e3c393ad2b8e1964383867505361b045e689c5172e118440d85c90cd65a1c27d85810b1a2fe42ad9163148e0d1404a842b25fe0f12ba2c15126f11e1eba393ad0b9a1964383867505361b044e28787180a5ca4b6a974517e11e1e38387872d522f6aba3d5c70e0e2f32b8cc31b2e311106021803f08815d16426866b2e871f1c3ff9168a75b571c32c87070cea1a4414d86c1179a2ffc208846127de2fc4ba1847d1be620b4426866b148e5a1c9d685cf18095d0e383878717b61b0414d86750cb2571c5e6841105e22714ba18c0506365b54426882d064636eaba1c6c10cb22ffc5e6846108224fbc5f884a925d55cfe2e79694ae57019401c803700c60bbc15e47a98f5213a2ad1c34b07ea568a411c54d2912208cb8155c789a6137cae357038bb60fec30355c78e0e2f6c3c3c4130cb21c1c33a829b0d8227140a895fd180a1e1cae387cf2e061f949bc57038cb2584c41684f917e1571e2e5866902a2571c36f8b97148e0c5410d963eabfb054420986c12daa213442395fd10591e1e3838bff138a19d432c829b02a25cac41c84130cd25c0c2e995c70f9e479c36f95f9148e0c54b09821b0f0e0be2b81c6c1138a05442098659172e0e94b0a87e70fca1fac416925f0b0e589452355c78cd2054426594ff17560c5452394690436571ab6ec84d0ffe48048f356cfa6421fe4af0567987f62e72b09c5cf0cce11a432c87c70ffe584ab21c3450a864b026d3c29b1b4d584eb3c91e690372fc440d8b96a7df13e49f79488abf32fc42a68bfea80303a4a005377843e0bca1e8c5b907a145b62ed83fb2c851dde3bb93fc8e0f48d442c91550e0e1964b9f4707ac260a6c33a832910b2455438386692e8645b49bb84a92d9e5c844db95f90f565c0ab67c98525d228e29bbd6130e0e1b828b6d7432c2619a442c915510b61ffc38386750f9e1b84b6e84690d3245b425597452d9e5c8451893771479) (ReplayFast.packedGroup 6 0x14922abc6bd0bca0e8c37543c5874a104c2df834b0d7a13e466c913f244a1f9c3f2871d0f5a205c3e391c5078a0ef42ef843103f20e3c06881310aad487e1a5965b2755320622f8c80a41f19944e051c38cf62b628b4c66515d9459633c9310a2c719ecb5c51498bb21bba12bc27d04ad21261fd945f10924592637c6650cd230025f7c66517712f463328c02951b5b4ca2f4a5d88be430a4fac4130b7a523a4acc0eb128304b4ab4431f8cca19ac18f8bec8ea719ec8e545538be2465a18fc31f0cd62eca18fcbef063e19bc2a985b728be211c8a292328aa72fbc2a9865326ba19ac51e4553863e19bc5f793110cd62f44329831f0cde2fbc4fa962f08d221343ff869923ce07fc3e3885510a21c1442391450ea619ac5f585eb0a3a18cc66a86e909d24c2c09985e501aa0e3c2a9880f00aa2504267895893eb27d44239145063e19bcb778c6f151927d63358bef063e19bc98884c114ba4ebc4fa4c6f97de19ac63789bb275e28f2637c66b17de1d4c18f884d18de17dc319914926162f0a8a4c4bb17a131be3379310962f4a94985885a863f2c5c18f962f097e19ac5e8831f2c5e2c5c26287530be62fbc3358bc30ca618cc972930b0b0621343664be98b6e517a18fd20f08d22fbc3a98b170be619ac329863305e2137c26c8be9259249543f8831f09d12fa663789f514ba4c2cb9c4b178cd62c5a42bd1c327d9183e30785b08ea71d4c3358bf10cd645a45f48857065a2b4a42bcbef0ca619ac334926d243d2156017803308651d4e3a9962f0cd62fa425f8bd1099213145d092d917851d4e3a9866b22c51e3e27584e902660354a9547538ea611a45f7866b0cd213ac3f8870124da517a3a9c7530cd64eb23a9c46917de194c96487f1251e0c7e06a807d88260c7c42688470f8e48ac2179379025a059403e431f88264e0c9ae88570fca1f1c2178173025a068c18f878f0ea501f6209884d108e1f1c915842f26f24524075810b00fa2154394522d8b9a48b290dc4a722bd483e3359163165d2a363358a8ca2d345a4907865317de19c43358b170bbe1ba442c870126ba28f258bc093162d483e3358be8a313112423e51698cd618ec8b4884724562a3456982dd165e4e9c0a69379275945a63358a8d0cd62fbc32986d122c60c5431d969d165d458e16e8ad28ff316dcb3687f90d992fbe335866917dd453eae1882e98d30e9c4034c678cde4fccb804c6598ca31a42a38c66995f152c2a28caea27b2cac5978b27244a2c8a73dc5670c311fb62f689368aaf1fb42ab4cd9a27e51f49d54cd58cba11a4337931a957b0e541bb4abb8d0e1aca49bc5c9251520fe0718296900f1794978476b8bb24bc23b2c5c7012a44f23a3c3f522c91bf633786e88d37188436645a1804200940b144c3817e0fca24dcabb27122af2205c7370ebe50ea1f1c07701550d1e1948a20847b1944081849b02c508ee33086dc843b430c79a8427217505868229053084e3c5a083c13101d6561a049c107043a2ef44e28093180a59fc59c8691053a19a40b096bd172e08ec2548be708d208f418888c709ae291c05184d3042a2a5c5d585c7012a11f41d192410bd2336466a917e847b041cb3f815f167108ee5de89c50cd25af45cb8939126a069c8a18bf12b764fdc523834b005202541ae8e7a820f08740498c052b8a2f6c5de823d179a08740498c052cfe2ce433a829d0cd20d1c11d82db07c6041c16281c127761eaca4b814d17e216ccb0843e388c21964b1887cb10821a6211dc669053a0afc16081c1020e58c43e4871d275608ea1a3c093180a59fc59c8b970487174ca4b423d97b608745de8093180a59fc59c8675047a041c14e8669058a0b040e082db0f562fc41a393ab04862e5a1a3c7fb0e3a20fc205424387c620e49018242847b2f6c1a3823c881748ac5ed8bbd07c62e5cb0a814d27750f8e334865929fe453c5f343478f8648ac5de8bdb0487149426e8baa847b2ef4209821d0cb2024c602842f086211a45f384ad172e0d2c11dc7ab17e108760498c052cfe0c8459c4219814656ec11483108387075c5fc417d8b9a231c32692652459024e04989c482f317bc91b4093948e05e40498bff0b6e1954b3f8b39063a1b3c427884d108e20443e387ff24562ef414e817d0ba219ac8b48bcd03862eac2928bdb0976506c5f38bf90a965c0a0e1c09317fe16dc32a831d0d9e21343ff87c702f205f42e88bbd0cd645a45e684fd109e496cb3f8b390d920ea40e18a97039b088c99741c38caa1774b1a827d17f25a4c8f6417d81262ffc2db8655063a1b3c4268bbd108e48ac3ff86752bf2452c8f38bcd17ce12ec5ed84c30a4a2eaa0bcc09317fe16dc32a8b972572213c3d6817917ce10045238095248231c45d584d717b505e60498bff2cfe2ce414e8a47172e195495c884f0e3a2ef4b278bf10cd621343ff87c70ed21eb42db831d23de2eac0bc914b09862f320bcd1ef175602542a1854b17f24e245e696052c620b6c08382c3038208ec12186050b220f0a049c65507c6024c5cb85c302f22fe4523831d0d9e213c38e87ad0ed205f40e18bf1238a2ef20e1c0950b9219ac2ad81c282fb02542a1817d17e2172433581c3a2c6145c1a281c1230505f604a817d0a0e4e94b4383c482fb1c0c5de4179948e024c5cb85c307c61394b3f8b39053a17fc32a8939126a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c844288705109a06d45668b072d9e18cc16f842f098a0bc42ff8bef0ca6133426c962f239613ac5e8807d034226d2262cbef07fa2c1a217cae7036a2c1c18f8653178e31bc51b43fd8a162ca20dac1b50a122a1a0dac2df0c6606d42f68bef160e0c7c335921707fa131426d84d12c5e472c2a7867505ba10bcba096dd0b9a44f22a7cbef063e10bcba0884724562b3c2928ac887fb2b343198b0705be2fbc90b82dd165106d60da8bef05be2c1c31983fd154a2bfc90b82dd16c90ff65838bef15220ff416e8ad687fb0b7c26d8bef160e0c7c33486530c66485c26883fd16a227d45b6450b85ba2b32284c4df05bd0ff658e82dd16fd06d65f782df160e19a431981b507f910be5f782df160e19a431983fd952a485c116cb3705ba2b6a0dac1b5063e2c1c5f7854d0b6a08b41fe962f23d65d021fec2df25b213145df422d836a0b7c11684c90d3a2e72116c1b5160e0c7c2a68bef05be58bcba0884d0ffe479c33a8acf09aa134457241b58ca60c7c2da8b070a9a4c84427871d0a16204435d84f9085e176c1d391ed0c0e205c11681f507fa1dc40da442f85be2c1c5f7842f2c5e13242628b9a885f0c7c5f79321109e20444268b070a9a16d43299703085d0d261a4854f0a111a7626a84d1173510be23484130f8e10ac1a4842f244a4c8492a92c9108e04b43f8922b251e4de406a966f01d6042c39787bd0812153434e51eba3d65c0a96cc4bf05bd494e92986d4972b19cc1b285e117292fbe5f792d189b20b7a5f7c2df175e2fbc18f9321108e48ac27084df173209045d643718bb60dc2966c39706e949962df92cd238906d60fa822d036a0712916c1b90455483e18d89c4a39f0e9c8e751f7a176141c82e51698ce64bb216fc2df160e33560498adc8e630b74563469d88d25d0442687c710aa214438287ff109e1c742de91e70a1257a434e86270cea0d240fb842f0f1e00143984c6f8a9a177413e91ec98cf1c1c5724905865624125cac54725cd2b9e3348bca920b0cb455c4539865a5c32211cb590e0e2bd21b8c54d2c810b7e5838539063e19bc16f85e517290b7e16f8b070a720c7c2de83710cde194c31b84230e0e4c849b58847065a4514b808b99164e2edc54283a92459108e56582df960e14e418f85bd06e20ee4337865305be108cb8086e90bca2414b1791cb28be3354426931909d21ffc06a86990d2a04cc2a7855105c25bb42044905960e19bc29c84230dd2179416f93110982132c5734423863e31bc29c42df960e14e418f865305be5c042ec854d08464c8c1648c6685bf0b7c260920f0a722c1c3379311063e45a431989050dd2216c5e8cbd317aa5cbc5df490585be130458385390cde4c448fb42dfa41e2c1c29c866f063e16f41b883b90ca658bc8e5945f19aa2f44426884726d64c6427487c70fa21ffc8a280d510aa479c34c86e90a9e154416f82d10bca4d644828470a41f2c1c29c866f2622194c18f85bd06e20ee4263962f2396517c66a8bd1109a211c98c84e90f8e1ffc8a280d510aa479c34c86e90a9e154416f85e508e2134c48651f78bca132c5ce51e5a4564c4a29cc669160e0dc45dd91e51796104418f846117a22ff48fb8bd9241e18cc29c84cb175114e62308bd117fa104429c520f8cde2f9458b8ba902f2150c98a51f78cd20c7c5838bbb23ca2f2c2308bd117fa104431984d7175214e62f28df70a722fda8f2c4d30cd22c1c5ec8bbb0cde2c5c26e8ba8962f149454fd1752db10dc63348a9f06e22b6a29cc5eb162d0dc68f28b07063e19bc1b88539172b31bc37445398bca179c9324371960e0c7c2de8a9f0cde194c3198b9522d22b1c56a8ab927da4dac427884d108e0cac38e914514d2471437485f70a861794985853915920dc456651e5960e2a7c3378b9526222b3a5cacacb153f2c1c3838a9f164e47dc5ca8a9f063e18ec5c38baf267247940a69221118e2a128fbcb07172a0c7c54f87070c762c9cb609321108e45149108a84972b2fbc54fcb07063e19a49078a9f172a2f6491292fd2396131c5e54a9fa41e2c1c3838669166e483c583866f063e13e4334863b2d82135c54f92d123c2217435e8b95152a29148fb8ba8a5a30cb454a520f960e1c1c337831f0ca618ec2de920f25a24b64b60936b065a2a0296cc70716454b462de865327da4dac423832d228a1ba42f2926509ae2c92932c63b2d8248d626b8a82a41f19bc98885bd17164fb442788470f5a45143748589147248fc4db51f7842e586a579c70715e52b8e3838ae2a39711a4b175169a48e31be42c8701264129ee2f285e714f52fbe3348bba97a319bcb8093d329112c1e8b48c6f063e2f449078bef0cca4c84423922b2396451491a8b06a39705448fb5169a4ca135c5e88bef18de0c7c9079321108e451433c831b0ca6472c9529168a4cb134c637831f17a22fbc9908847228a48d49684befa4ca2fbc637831f2642211c91586650c764b6446396c1029a4de45eb52d998de2f4418f9321108e4514915866525b229cc2f386e90cf22f2426e84d3174e14945eb52d9a4422a4a968c665160133668ec86ee97a333645e852cd9006568a95cc45f278d4a2e18c91caa4db13c425246298dde1bb42c5862899b3136466c866517ad49963328b3499b349943328c6f063e16f43298cd8a4cb13843328ba699b34ac45dc46eba59a) (ReplayFast.packedGroup 6 0x32ae27f8503040607924bcccab0092167c2d4832f12f232ae32693d48cff00dc2818501010e03d4015418d9a320c84656818d066e32c41478d86831b300c6568cab1a320c8418a89470c7e13f427f8bf917e2291c4e28b3917fe19fc10d829b05e61e2492d91fb03a20b4c0c68d7b24cd06364a3859f0b5209bc138952f031a064c0c28cbf198e059c68a4cad9a320c844a3863f0c9a13f4281863718061abc96f86b10ae20a8c16181452a4a0054a1d83371b9932ae68c89470b3e165c6cc8cab0c2218dc1908337128e18fc32684fd0a060a8c161943b18064b7c3588571028a0054a924cab9a320c844a38d99066e291c4a38cab1ada360a655c9470c7e368c65692671955360e31f859f0b5213f427f8503054615cc96f9251275a360a6bdd36d2c0135c60a484f5236d35b627f85031a87081c0f24d199a8636a46b681971a3135be3a581a29adb251c6cb864d09fe18dc1698d6f23160afa6a1c9470c9a13f42818637057e0a8c4a3864d0c6e0b044e2863f1806251c31b86b3028a16a4326882b1672503c1884cc79a5a344c1698d30838713fc281824703d2070c19b924d1ae1070e12395871ada13fc28181e9128e18fc27e863717e224e449a8c03038634b44e28cc71a86038cb10828f23a61aba663ccb509fa14040b38d7b198e53840708c8f2c420a3c8e98d7cab0f24e449a8cd49adb091c27f924d09fe140c12381e91ada167c2cb8617196332c45ff556989fa014aaa9d5531ba94f8e9f18391071e37829f1d3e31be1554e6f2851f1af153fe0a391b6a9930ee41ae5481a9023802a62c07119ed52562de865b2b3a4c8265cc4ff0a0652c24a3ccb9128e167c2cb8610a90335fc28f8ddca7ab33544634cb9a7aa32e45ff53d5928e38028face011ba2141c6b54cd582ae056c8fa4c0399aa300a926c1c3152d251e4a3924ca41f2ce49078c04a49b18dc2cb86df1b7a30144e2831d148d251e4a3896926da084c3d0881527aa0acc3559494a353343ca648d3e92cb0f6425b4947a7aa1aac8d4863f0b3e169c32584ff008e0114025898107e6116c4a3924d12c946a627f8503042607946bf9481235213f49ea86ab0a0255cca4ad195177946a66d693d50ade084c8d4828b152d520627f81c383862b72a1dc59f0b2e0a2c30b541b96720c9c56e529f842618fc27e84ff0c6e4b7494f8daca7f3552c8c753f7873a36ba378c6f127e705c40b38cf89b5f08442bc4dad8b3e165c30b4ccd999a36b41dd8daea32b465468753d38a061404030969083c7081c0f146f18de233ea9e3c06500c20a326c1cd831ac208d46654d758c7e18dc3584c8f9aba141c6ba43df841a323c1ce83dea75b54bc1384dc39b8637e29c4cd6b1b2208d466f536d89fa13fc9b5c06d00d615da966c4ff0a024b32655c4ff195532e627e84ff17e215145fc4cb1952e09f45234cab995615342a28cb8995713f427f8cab19614cbe3028d90996b13f428195d8995b13f465684ff196a18fc31b932ea6b3169c27e85970a024d0e1ed835ca6731ac41ce925093f303ec4fc532f8d5e2fec2a38e00a393167c2d491c924254c6e31f84fd09fe18dc2b982070d624c661ce8576a62b53146be530ba6162f8a989c0cd025a05c40d1530bac5e318a976c3a5074e2e128e7c4fb0bc2473a973c0e32c314b962db9208a5b358bc5f152d1951209f451c52bfa0aa4a3e89b84e722654956860906f046a3a0a917c66f0cb2472c8f294948ee720ec3b98844a3d7105499251d38ade15c403a51b3a0aa05c40b38f59281e3fea8a6c5ef009601141d483f2a27b157459851099d063fdc0b58f549bef179437e4d118cc24afa659c3a725e1329e2b09674991f00e4aa948fb91f623fc03a4c838096563a637c1fb2365312e0e896e68bc75c1402a42558bc609525f7c5e710112f462ef821b0b8e45325cac1711cd5218620a886122120bec42c973a960f10549174aff8ab65b32573c6230d9d153e33e854e954b104433c863093d319fc4f449f589f25b421e3c8470da50efe1e38583077d15e627f84fd0af1202640489f50c464fe24fad1e10c3a202242ac329293d208e2db86ce8f7b19eca4045418632171410d878b10a20544367862305f114ee27c86c104365bea1a0c5410a760d04aef478f829a201212ac3271b4e075c68882548ee301f4a0b81e1040a0afa151c20d039d089e151822706251cf6a9d92a68d3b01f416282c104164cda334d217051d16069159145091e12342c4862723c115468a2922b082a58e48f9454f8bc2474a285c081005514263639654898b472c653845f1905110603e8039006e0b0a21fc07d00ca00e401b80632bed10be10095f4863f1a242f987cf0b0214ea166c43d24720da4166873d02310b7e2f08df680fb10bc03e8bef05be2c1c18f8653087e1102217cb0705be2fbc2178441899a58ba217c2df09c22c1c5f7807d08c20c7c3348653085e2fdc5ca8ba8885f19a403e842f17de2c1c319972f0fca11042928ba8888319a49688bd8885f4b44583807d0ce62fbc23082df063e19a4329863309c2131421784410be65b5a262c5b510462ea2220cc4b0a4a323a21fc4110ce6118435d85bd2e825ca4427884d10a21c743e387d10ffe1c141a48855088210fc8a596050aa20b343c7442f99662e54625407d8a1201f20dac54d0a8e2fca03ecae7063e)) (q (ReplayFast.packedGroup 6 0x375a2a4c7b927a637449f184fd29ae1524a668c7f1b3e33a40298dd699d307fc3dc8171019a00b46e88043284a1c6401687090e5613f4280835d0772331604c8007021531fe3dc8dd129ae1524a668171019a00b431f86370d664f4c9f1803b0c9613fc2738d9d0d2607fc4f68c491baa010ca1287090e321cac662845f1b2e33dc676805f00e627e4a55845b2aa631fa662d41903163472624d5691ba127b63dc81711ba20334a6e904700f200b427e8501284a1c64a6480988a931ee4066802d27a6374427e850119ee0d7402980710772503ca6e807902ce026438c8549284a375c2738dd48a9315240ff951093d7084c40a47138132566403c8cef069234e235cccc5056a332a079cdd109fa14042cb80f30b4e4d0a2a4c1ff03f2367415a8d6481e71ee407980d51bc503ce6248df90e2613f46e8864b01e6014c3dc950718924f8ca30863f1bde342c6ec802f00861ae469d80fb08b635342a446b989fa374407980531bb2378c38994e707721ee4a838c4927c6518467486b9032a33c22a4c4fd09fe27b42a489ea99d334846a6929a8e27374407984fd00a631243dc871319cf34ec0b28d0a8e27192c31f80fb08b64f5438945498a92151ca2447139bc6167c2cb95af0c2a370c5e340f3a806503c38987b9056603cc3bacd3b02d236d2079c5970e260ad462493e30f7251842cf80f30c2a33cc3ba813928011dd62cf85970c2a0ad43dc8d631a463384a978ce70eea33a2691c20f295533ce10784ff0a0634f469c8d2b026a07e43ba81e51a591dd6018877481e71c4c15a8c4927c61ee4a3084ff0a0603cc69e8d391a56278c09a803103f20bac0f28d2d0eeb010494a40f38e260ad4a018dd118921ee4a3084fd09fe140c07989e30eea0bac0f28cf319ee01b48c74cf399c21ee400f807f29aa33cca0084c7024133ce9f187b91ac6339c018929481e737449f187b90076140c2808df11a4604d402380f31ac600ac03f8cf28e27374462493e30f72518401d863f09fa13fc28185010c6e1acc9e98d670e264ce44f1804701e634f4015807f19e64eb46b182472bb23634b5d93148e2737442cf85970e25359e6248dd10b3e165c6b387138e2618526b3c7b927a631249f18d3b02d2378c6fc8da11b6a4c6c0ff82bb254e359c03f828f006233c4123803d268e5482389d2a7003e1c4a99cd4db13c6348e3dc8dd109fe348c99c929b086a4612a01d4c51ba1500609a81271a3d35de02180411aed4f566a68dd8a7a704d4909c1331b3d358e01e87b91ba213fc9d681a5048e1d2c3a8927d27ce0f841639213247600c46b2958d1ac5484e0f5921319c14eb6b359520a6b30354a8746b987ca1ae299ccd3d1bca348cb24932f9be2546c6ed531b8c7e18dc35994b51b862fea624cc491ba133d607894c08f731ee46ac818719e947ee2cf84fd0b2e13fc2b98daf0c2d274630894c68f7337442cf84fd09fe14043dc89d107c20b1c1ae95732ba647ec91b924b13c547ee6f283e51bb5311e092940093a31ee462384fd0a023744ab980a70b3e169cab483f31bb6167c27e859709fe2742823c4fd00a637524e8c9d313a2151430889d49b2f13f4280835d1bc60ee41e7959919a535366f784391a4110c62088430988f1ee42d383610b3e029c1f989b08f7337446cb87b9188e53e46a94c479a5200f4053863f0b3e169c27e85010c6e330c01686f1018a05bcae98d491aa255a415990471a9e0fcc6a6835d2ae6351c35983e50772355409b8693188d1ee66cb8dd10f724d648fd8cf709e201b4a7b524d9c024cbc6f451fb9ba2029c9ac85a70b52024401d863f0c961934322863709e2060c082925927a636a602d81ae8f73374427f87b9058e13748c247b99ba236a46cb8dd101be1ee427990589a27458441947b9a3f6037ca7383b9249a032c1c08183298a06bc27284070f761ee439b927d2b1a54dc69c8d13000e09128fdd1fb1bd149361e78de2a3f713fc1f082c707ca36a6a7383cf1bb1366627881ae81f7011c07d80ec9b2f06046ac4c4989fa1404ab94c4789fa13fc6248c470a8a15242384d8781ea1c4e67b80710225025ea0180968cff18fc32580470096116a33ac0f10235142e269847c88d7165c31b82b30dbd0d26022867e838b11ac8e5846e81df0b3c53440ed8a06140401a850a801b034c0d140058e9e1df43a687590e5604bc01781f72bb6042c17482e1000a003407780ed0cea196438681c503921c4c2e087fb06912fc60758bf09b0703141f14d19a83a042a68ac64d0c6e0b0a663c07f254d2fc6096810a928f07c416981d8888309dc655827284df0ca453c42618c7e18dc98d86ae8387151ca61418d95ba063419289470b52193422081c3064e2ce449c8cd50625070e54b818d064a167c2d484ff0386462c65a826e8387251c326863705860afc130818d064a167c2d481c3009232ac139867f06260c8a0e1c9470c9a18dc16182bf04c20634192859f0b5209bc13b80450385098656e818d064a251c31f859f0b52193427e85030c6e2fc459c8327088224e46018a970d5e35b4151826f04ee0b0c6bd80dd04c12fc60c683252e11098631f86370d5e1ac40a291d2838719fc1308322831b2b740e18a97031a24d44bc418d89fa2fc40c68c051a320c5459c829b0daa211c8bd82f30436291a656c63f09fa13fc31b93390d5d) (ReplayFast.packedGroup 6 0x15a43f180930bb24c8c46447e38caa19744a9456990ca018c030806500ce1f8c18a85690cba23ea2b4c0930bb215a445f48658126000c43288af116222949f68847228a228a432c09310ca239c45d865d0a71219604985b7065621fc18d88750126176432e932310c92a9632e970c90ff0cac43f48a390aa228a4b5d221117d259e19688be927717ac653487f843e2fba404c3191011024e04988bf1246000c43f88a8913b000c454487fa442216438093ed10fe23c4365805690ff3394383892890af215c89f4631a4664764b9640578b9a015a001c0930006224445f867b127618c4497887f11c20a74b609311121521fe33d928a8c63224444e8cb711c218c418b886a8c63227445f8cb711c20a6c0018329012624ec33d88910c625c7c55284130bb21794481887f1246463447a493b8cbe197448c8caf125d21fe00185df195e024c4b5896719de24ec68d887e9977190c03e85cb0ac232ec9334d1f807200ec2e8851a9a3700d401d834b012a39f2684c5cb0475341e2e3923e9a0b1a142b086ac99ff018c03282ee99f317642db861a99df174c01a803b19dd33ce8a28df699df0eb425583dc913b22744944ce599ca238244ec09319ca2272676c16720a133ae1d292f099d300fc9624ce5853a10fa671d15319bb45646fb4cd78a9625aa668c41528e9332e7898e4d02d63ef2663c5b70da5000e0018cc512691146228848c998b1a0cad248498b6e212265fcf152cfa3efa65dc2a70dbd32de19087e29307387478681671df5000e001892891b70d948e340038006024c44ec8e105ba22fa338c6710a96479a049c06300c2019403388fa8007024c9d9822301260cc42fc806300c20194033926100050f8e2de85c51139024e46d80931305025e03b80c5012e0f8a657c6672e7d323619d80550f4a50441b3433d87260cf20abc157054a231a503c02d007a281a645c605071e0a1a63fc0cb2b21312603e82b693f3049ca5e496392c6068a4f6d2d913b9218639e96168f731ee443080f3068a169c2cb83d5277e378c0658cf092bf13d40d7486190c213c443080c3035e257c65588610b3e16a4a7a962092bf1ee4a978883a9fa33ac0658d8890c31ee43018d4f019654bc67247b98f7203446f447b999a6032c65d8603030e330a301d4e50c06331c9ac47618cf60a6c43046eb86760d9a35cc7610231180e06980d51b1115561c0923a8a930e1491d4111a36a0442079cdd12ba6374427e85012ae603ca203c4fd0a06533caec8ce081e703cc0f5854909fa140c0e78cb919c106a60b3929a81e715246e880f327c61ee427e8501080e37840d494e10286335ca078d392a8a04e468f41a9880e31246eb85550f7237440798de101aa37c427e85012a0e342401794250e9e0d741e781a919ad15566e884fd00a6152416d85550d72101c66b87b91ba2378406a93e30e1e180c1dc8cf70dd634e4aa287131a3e1c6438681392a0d1bae9f184070aaa335c2a482db0d721c3c30183b90f72378406a8071281e541ca66870902e24a5c3958cc48c07539c6e844079ba203cc3dc86eb0f72101c2a48dd127c631243878603026a13f42808883005e1c2494b835d1ba203cc3dc84e7026a0ee41e78cd302e227b4acc818f19d9220e3dc840709ce15246e880f327c63124387813505b613f428094cd29c2050c1ae8ce90d72334c1dc880f8e124a5c38944079ba213f428094c91ba203cc3dc86eb01e637449f185490c063124203870f0f7204d416d880f11061ae466f870900aa4a5c3e0871312be3414a748d3492bf257c0a18cf719d2503c0368073081a17fc30282971a5d257e6838cf907ca063c6714883a9f23742407c0f31ba24f8c2a48c490e1e1ee409a84fd0a0200bc386874f0352538466f41a98f7205c40d444078e1e1ee409a82db1ba200ec27e850119ee0d7402f8071079e539435c870900aa4a5c3e084071baa334c3898ce91a6e05c404c9599000233b421c89f91a391c4e0b3955c8d7300bc018802d0d7232f2387ccb91aed1bae061935929ca01fcab746039ba213f402987b91bca0354a6b813527c6376c021855519ba00b438792948aab3744a7c80f28a93374407984fd0a02180c2a4855529c233722aacdd101e6180c2a4863f0c6e1acc3dc93d327c613f4280835d00a60ee41e78cd119ae334c66580430d26139c06a8be3095a129c3758139197a00bc44194d10aa91bae668804319ae18fc325845b197e10e44af94488c0713f428181eb0c0607fc0fc81cf1ac1180e0f584ff0a06368c0f881e51af915262a487b927a64f8c301870f0f7203340168dd109fa014c3758dda8e1f1ee46e8817102ce34346c38d3c8c071ee46e886030e1e05c40b38cff1b0e34c2387cdd10c0615243dc80cd005a4f4c9f195691b361bae02192948c0715243dc80cd005a18fc31b86b327a6374407993e309fa140463f86031a1233dc1ae805300e20ee46eb940f284a34e438c81670e25180e3dc80cd005a374427e86931106059c0ba805317c613f42808cf706ba01c41dc84ad094e33a42aa80431a3604e4682455589fa13fc02a870f0f82203c20684070c061bac2aa8c8d196e4ba495846eb995e151432e86eb191533a6683940f1a6d220e34988830f7131fe2a487b9019a00b431f86370d664f4c6e893e302e255a463f86931107220c94a4c7f99d2))) (q (q (ReplayFast.packedGroup 6 0x1ed41f34003800647224bcc00312f133560018cd49a37000c94f4cff8006474a641c003190505f6001817c99df000cb444ce58006580a66cc0032ccd335e00195a8929f000c4a74ccf8006524265bc003251932be0019298994f000c92c4c7f80063602624c003252520c6001883097e3000c8a04bef8006450a1d8c00307612fa600191fe969b000c8ce49fb8006468a3ddc003232100ae001802a80eb000c03a423783ae1eea119c2370466394a4fcce71046a418a3ddc54f23f250ba3a3c1e7267a081c35a45858b0a162c66c86cc883b107420b837a8813179433c86e922b21d1a057c1290231026e03b80c50e321c843dd809b015e09f420449e989ca48ba2aac0430aa903f609980fc93c303c44fc45bf8b7e59ea1b8c5b506e1108eb17842292f719e48a749778cba4ac247dc5ef11f510be03e842e92e727840794419aba610624b5c647086510b61fb842c839b1b240e64967807a31fa1a0c5a30681254e32c9356929b16fc90f47f98caa1fe249ac32713d124be2df96108217049408546eb86fe1baa1d9c16517e101861d98060807701f401d4017872a005a494c1ed2b25248e0639520923b01f499a491980fa4caa15fc07d057d0b1603e82c4858301f416049138286051435a490b8cbe57aa481c6c12c491e1e2e6878691f70ea4b4248f58b9a5bd2478c6bb2ce123b635e961a91d71734b5348e980fa51b2335c66b2c51239e01992ee91cb01f4a4148e18b72599246bc003073a0844949410b81d2042a46ac33f2ae5155606a855491a30eec22548c986364aba462c6610dc922fe2ca859b07e522ee1a59116915f18cc31c845a91531a1c22d48a5826a04cc34c48a3a27e51f48e2489da4f24ab441d489197d24764b7e488ba54e5c3a43ac1452a0221d4343847e90eb0514a14486b86460c14161c07d0585203e93981c48f4703cc66783bb1b890d9e016880e80171c8c3d180ad00160d9a433c0e904890d4619d837f06a121961c3803301aa04cc3844793805a031437f4419828a0e64243847f0d521a8c355953d056a1064acb4713829213cc243847f0d46110ca9e460986ca4fc22d9c0bf0bf60cbc970444b819a1c4a21fc387071e4442219c145189110b61d185db07cd0b9e1739509023d0f8e127824d21290d367618eb904963b5a148cf4302e239c209ec023004e058a07ec167236102f61c4834c812704ac09490da80cf00c49da406590d248f2028c13101aa139c0b9805080c704ac08d4061844a02f4048405788020fdc5a6403b8642459a01cc4330c4210b201bc00300ea49bc10886ae806b17242b387928033032c1f280b0802f112c07e802706ed004e168950a8007004c00188a911c200dc67f80170126000c01a803b126a22a445f829b064e00e416d925d123a138400c4039806a000c4548037917e219400b803700720af418a92531b4d00ee01a8865002e196c04989351246015c26f84d91122240c485831926a900d600988e0802f004c03e800300c200d400b80390076019403188a511d250fc68f85190b92078445d88e511160a44475827d00ce23b42ae8867166202540eb8e5680cf004c0018063114a00ec474888b007250fc2e488eb04fa177403e85190a86219432a91ec80c700e401d8063287e2462031c89107c6219418c85b310ca0c6444e8003002e01940f0886b1042018c03383271b4e497c42986cf0caa10fc4b9406791a2172446a406380fa024c031806100ca019c2ff85dd04fa182409e854312ee25ccb19887490d721948aa87011b4e1b3c32a88d68b67004c03e80390076246428c85c90aba228c49143e390ca00e401d85b3287e0f8a00cc003002e006403388af2b9510fe01c803b00fa14642a1943f0b922194311865526ee2fec3c4855d24b62354405897a8027024c49a829d000610fc00983330fc222a4462889080270a7421f80650006005c0f08037278e018401a801309c20ccc06087e1099a27ec48988a911ea248c43583fb119239840b8901891933a3479082531e5d231613e8922916316bc1ec486590ca24ba02bc86500ae23c2432c8650006018403288c50ca60a444548891124609f445848c590ca5caa458c865006a00e4444d0ad1cca08e482e48659112000c00b801900ce22c44328003278e2224657806500ce15dc2e585ed0c2d219600193c7111221944918889118a0c8418a88a3800622a4448827d11452316001801700ca0784b1948b18be61a2497a84e1115f137c1b948a3800622a448e88e1117e095610f825490eb21d466b4889812624d243fc1d70a9d21d62a6854712f5164e35f859290cb172c2f686128927087c24945399e5e397c0b89016812722744b3889d012614e443289230006018403282950bce1b9c01a8039112209f465b88e1117e0cdcb8f924920b52196494886510ba20440498539195e22742f38923123216d42a6860904fa2242432c96b11391f8e0b58fda827b00e401d96950a3216ccaf74093827a0c54049413d913a04f42f3853927020c84470971f117d04f609e809381264e0449746538b9615a633086de827b024c09e892e8a73024c497449d893a058a09ec315113a179c190888b043e573c4444093827a024c329865d0cb6347c4a64093913a22fc29c8092827b22744b38569012621943f188c511ae04f49f647e38ad21f8cb86809290cb) (ReplayFast.packedGroup 6 0x19cc8eb87ff26fa148421b86949203073c15f48ef9e1e05d470f48df83c2081410386ae8f5f1ebc1de48d98c5a58fa464c20d04260b0a452c28b017222fc30b45c38b8651cc93c488f8bbe1202434d1e5108d156e2ad96de9007177c2ec8ab28ff74bcc15f47ed805a033c91d411d807e04743e6c38325851ec6095846f2522018a3a4c4ed02ce31c226dc4db15051a6606a86990d2a229499345878b12161cb75426f920a09bc534471baabe0eec38d474581e205523a1cb9104fa2a0238ed30307891c0e1e286ed0dde482c9cb46cf91464c3491246cd8fce1fac35cd25f1205102e0fe8c8a801307bc20587210156001c00486b88d6f0514ab0462985a2047a30ec32b2779162e10482be878b217c1e286ec8b031a142ae849b8cc61aba1e2c85f22924e549c8885f0dde162c2c083c510be179437688250cf2126a2c5c3c510be48744128b1a8b030f142c042fb8536054417d458190be4e7c2c543c590be20941e28d09273e2b621e2c5810c3a18a436d86b7293a0f1442f921d17691ade42f83c50d6d18a630e858110be452432986288d6f45244128af68c3b217c9cf882515b1160642f939f0b02162e42886ed0dde209430e857f0d9a2c7a2c0c85f229221442c0858b0d6e48a437686ef0c3a15fc366849b16391ade42f939a8b17217c412458190be209442f86ef10be21442bf858127261bb22c0c85f243a2c6a1e2c4e509120f14259449b9606463457743c58826217c376861d0dde162424587e50f8e59a433c882524521adc24d858122924e7c32983c5273e1c0a1e2c3c50b1605444cf46b790be4524314c82515ad126e24d83e110a20c549c18581029a217c9cf921d0f1618a437686ef104a19b433c86cf0d6e1c7459846b7a73e139424484b1229a05f425885cd0e861adc36c87488e8712c48a685cd0d92179c25991a10db20c0ca4e8caf154d1b3e8a487451581126e18a885f22921e2c24d87450c524e1224dc31510be4e7c90e878b0c5248a437688250cf21d14598849b16a516062c086cf0e8a1d0a3a4c6c90bde0ea40bc92a904220a3403680dd294a13541f98cf72b4e0c0c226474589ca122419084b28e87217c9cf921d1662452491486ed104a19e4560871d9586126e2b0849a8b031b3c42f939f0e3a16043e18413273e452491486ed0dde209430e86790afe59a454683c5158a162e560865315850f162f3858b09ca122436484b30e86088c56b86530b962bb458088d923425b1c57083c516291d0e538865314e51c7642f921d09ca122438e86ef0bb22fcc32984b28e3b217c381d21d104a2c62367c85f0f164e1c42f86ee8cbf595cb1645bd82a22322297c6c30bd6172c2d8450fa2c2555a286c52f231513561d494a501ba46141f944bd8b8e1da43d680952305107e16989e0883b028c052801f271d0efe0168031006600bc78e8e15079e3c6a11fc5b727965bf20bdc17b1236249c11f892d083a24241df8921083e194a1dfc41d121208fc4968911077e107e18a886911f21d0c6b243bf8cc21eac36f89170ba60efc477423f847e24042698909097a107c49044bd921208fc48084bd126619dc98888f8897b1fb448b84bd09aa1fea20fc41f11f1135691584db11e6149447c441d847e134c480423f922208fc48b8031083a23bc6b0892d09aa4eac47c44d5922e23bc1df89210b961b0c01980f3005a1fec3d8883b11e617bc30b96c50e7a39f21dfc50d10060efa20ec41d1ac23444496441d806200cc20e9495125910760188033005e12ac48488f9082a117c32f80390f921f0c38e922b0a1e160c245423f922200cc017841d125a135449987ab0fda0c5449085bd11de522c48488f910d2117c3a1803911be1f243c28769111e229c2dd823e8b7b0efc3d3922b0f6249e441d86cf1211135626a88f8877f00b401983be89ab117c3a28033005e00e220ec911005e107448484d51266491c42d87c70b79135633e84d511e60d9447c865d082245f49af96688d9f135447945bd91f2197495c441d922200bc20e88f90cba4ae43e187c72456213496a882882f71c0c0bd841d0b7a23e432e93071a7116f62e2888e897b00c401985bd1a6110c634186b0883f197469c93052e5905ee381817b083b21a418e888e82f7249c38188f9121219740bd88ef129a12f4479417b91f221a432e891b005a00cc01784a70976240421887cd0f8e1d24426817b0daa1b3c0a689170b6e12f490d8663124223cc320841f083a00d42b383652a2e3d3a4a6c5c31a6a47c43674745a90e1f0a381c91b125a249c381888e8e8700b401781510e861d140bd470391f2359cad0866100622484477894d121212a497586e1122e0c543818868929b16ec016803100661afc4a683a5274a245c3d387ab2b3e086c6b24d67ab4200b40178d090ca612a418a88f911de21a448493a102a2359619088de8a1b16d428643c1805a00cc1d185b907ee0f020d5c1ab035a01d26b1c84523f24a9211bc32d046d358601880332929143601880330a8a14326a6c033005e472c01c43bf88020efa69ec62f05f11d163a284130f8e59a23a1c6230c4200b4017815102f6504c3a14d39882659a269ac02d0066587a698c65b0a1d08fe0168031047d34b609482d1015e54248cd4d2b81e2054a691c2d32b11347e0f381e900e600a41ba47b58cfa0d942f083a7082a)) (q (ReplayFast.packedGroup 6 0x35de125824f1d1534b60788d2c997709bc54b4af7825a0594ab39440955f1ccc23f8435106529ae21c895a93f30524ab049e98292036c0d749838d8e1b0c259493586520cac53547278b2e169c1ec471987ca563439386ea8133034437f870d24fa1c64aab83f50131219e433893503fa07bc841493590ce41dc0f990a290cf07c40ff81fb20f920d684281ef214902ae0d1928301551e7607a96f885c307dc1744013824a0b44009950905c11d6e20989e88eaf104c38e471b86a205d441a46fd8d1a116a2e0cb0f065a2aba2bbd36f0df90e6e0b6816f1c250d4671b89828013093400442c782ce0594714400fa3024162003cdd3084e001c007871a812f133404b41cba2663a1c1dd9120812f1a0c33080970dba1654084409793f2051c3418661012e04242ca85a30bda17cc36f85c1035e4dac036933f10161ab2084c1890df1025e4fc86830cc20d4435692c707361384ad2834501e6051c16d81810d8606bca2d80c301be038c0c4893f24c21be426c818325ba0b1c2ca84b1154e144c1dc8315012e525c08489f9028e06bc07180df132e072c4cd8505046a3adc1f2906c8a0b3b141f290bc839714144fc8147035e038c06f8181130a1e7428a81f503961d5c3ad87330e3215dc7168e8510ce39fa2bbc16b2d663a9a04bd255012d04260848935134d04264fc92c70d0619842bb810886a30e641a849f98d06198435892df06a1266e70783e51cfd265e74983e51ea1025e8608e831dc2441c8848096932707dc0fd905c9113222495089f8909f273c54689ae901732bc400c4d309611f8e79d8e931e0a3bcc794812915ed14563f18e6482131eac34181090a260ac493341098d0656942e785150cc200d48ef942d02121ac41a8c4df195d042602686ab2262430c8948e851eae3b8c8388351070200b4084955703ea4d1a2e0c2b10a3515de02684fd0d86144ca2d857721823a0c8378f55224e3b8401681f502620e0c40045778aee399479a816b03023f6a2bbc79d03ea00c41c6804d0aee17040988edd1cfe200638687212aad1e7678f8e55030205ac7e245c1871a01342bb81310e1a56f4390873310ce1704aab93e7030239022e0c1831d3515de7148e932aae060c39095b91de50d4628290c322523a1477195570e421d6c3cc8351223e144c83881f5046a072a1d8c46510020902154c577076226fcb5486430c76194c15386af0a8613643298315055200d465d8d650ada0a642e089a1133a266c4c989970cee47143ce93fc8b83194c18a82a9006a35944c289bb135e26cc4e291c52dca57321d8c57705523594360856d053e0a8432182990c7626fc3298cbb006a0c5415386af0a8626444378985136e26f44dd821b0b820bcc3c4925b2d16202c4d8898d09c217bc1d880bf1ae627122bbc84f13210aa64c886490c86193432782a9055a213c3d58576909f27046bb8d648b0f104c2c39360902f172c36f46218b8a085c35d83a70bd2362440b87e7109e490c310935c9b1318ac30f948e9037206c37c456d853a268c2b686432b4a36026c3c9b1137e26e44da89b31092270a6c0c991064e26326bbc2dd1365359e2d8822519ad15b64c88329138915ae321863b0d5e15ac2b680749acb0a744d14ae7882a4b5c12046078632086c2e28ae705e507364bc81cc877b16e440887ad077a590c3034d6189ba26c2404c21b10111ef68bd914505360ca43de4d3d80fa5b2269cd351244111be095843908dd33d6078838d19ea472c3d84d358b4e167c1f9436987ca563439383689a63021c046827299bb144c8d3446d887203a42364caf829211fa645c07d266131c666e96f28ecb0fdc3b24b9588be45e4b7e44c38bf6130a5a1c49903352ace2fd8ab285f3054417c9263105d253677e8fb902e238e2499c93312992d060de81e4934b264c4e58329134911460a88450963f3abc805824d20312bf62cb86dc93a719ec33b867915f9263e0cd80bf09c524d64e9898f126a265258ec4e71fed25364a68a2e963305ac0b38f0e962b139c7aa4b0381ba01d2580c12905a250f257bc2d328792bb679d8f171e0a38a47948ef302ce107a570d02d21ba139c86c4ac59eaa3c5c2738f568beb0ea42fa83f29587087cae74ac18fde13aa3b4c0950b76086c1d2964b02a20f0e3f387eb0f5a1da492f83c32c4618044814abf8092081c03a4ab3817e4b6a496c92d10b2491a247c7ad24061c142474ab1a2f24522553c6e114fb4aac25848ef84365cca119c23314f91d263a48e49205e05dc78747498e9205cc4774a8d88020fd44ea49cf93fa27241fb89ce8aef190c14f82a324cd141e3428576847308e42838a3c80af015c5a18b7680af015c5a083fb16752a067ed8ff70c0a3ff253ed05f046a39b250fc0bf0275287618b8a1c94333b846c18e82929b28641968a1e926724cc4a64a6d94da2dec5898327156129b65368a7d065a2afa536c32b065229b204bc24f012d29ce0a896fe85b319ec16c4039868a00e2538c1510e390056aa5801502c51dfea10877e944b01cc037847e943b086c2e38592933f141c1c593da929b28941938a1c92670cac1948a16925b455490181512b9212342c88d3c8e932e5479e448f874a16e42008749091d246e14f81ce922f11943da49118cba5b8a482c21f06560bda42ac07d06421b82339c661255514869a08854886f) (q (ReplayFast.packedGroup 6 0xccc8c7953b0ba63d3a3dac323057919ce23e86830df2066c09f847f07324b7c259960c8683264c41a4091909e138426c8a57144a17fc23e86832b4a460414a8d7913f23a34362845d096610cc6c3819703320244ab687cf1502406472e81670f69024633986db0d06569422e907711620f6404883ab19ae0d0416150778d064b7cad2930120ee14fcae5802906b541de34195a508ba079c83b4d8788fa1a0c51285ff2b4a460414a8d790d8a10cc4fc8d8508ba498437c935b073211fc09f814b03ce361a1a0d417068241de6c28d8795da1ed252bc47d0d0627e452b83d70df21adc1998d111b0d27e623e868313f24d6c0844da381a6368a576caed20be49da836c1771c7541a60b5816d1ce1417e57681651f5f05c47204ea99f5e3e143028fa88a3f41fc28f90bc9c3b387475447b592361ed282dd0c1213a43647d4905b1dc13e1e16982d721413b7e85f8f8701923b7a82dc0c9025200227c6c2d705a643527becf9d1efa0b3c7c65057806600c48344ddb9bb62e32257c4af1f79213e266884e8dc31984370484f89b211f434195a509c217fc8c08a2520ae1b1414a8d790866213a82bc4f3001d393e82a90ff02d23fea71fce3f1c9e40ca7c3cf87217d411e0708036a033399474486051d05402e8058f34a02f133423e500b9eb618147aa5007824e3a1c0558ee4a00301f415986ae9f7f07ec91e4fbda2664314302913a9f6337f42194fa7a3ee431a6cec651054e1aba6bcc5ff09fe13f498c924c909f12c42ff91331e3a213a68ec0dd006d32fe79a86051eb51c6e38d8cbe84c31ee468e82611af2353c69b841f1b39374e8288f5502ca3fda3c1cdd30f053c767ac905502ca3fea1f1ca811cba05947aa434d87c60d3478e90b49e5b4ee41914f099e6a05947ed4e5da0ae407a722c0ff033538667228e5d1c3205d47964e45a02a39140bb8f089f430c8c60f4f879f4e435c84d8edf1ef704a44364e5d82e205cc72e48b18b3a22c26c3c5ff1b0d3de6ae98f209edf0f5c01183af26653d3e19185d10579330666085b715b53cde139813b116102461d780909b0f0c8c1a88d869e630a7410c4e3f9c7e39bc0b38fe89c7f05a471f4e27a316389a731ce6320393cae0b281711c753ca611480c09cc7398c0b88f329e43165c2d383d487bb165c2d383dc857b0af416047b5937a26dc4d887b51369246e4dc83fb13610af648d82bc888316a42204f1f930a09f44c64f1d84a641ea78dc499096908b61168bba9df305b47df4ef199ae0b02746c05f00b611fa436c2d30011019643680649c4310fc71092949c6b0a7c1614e2f808600fc7b7486790ce3a343864c1987320cfcacb47cfa5f230643e74e2796820b0a660cacb15922b3c4bb8ada8e373ec478181671c4d0e6e26c84b286a31c6c1a8839b1c5e3bd265ece3502e23be2378c6f119864fcc65e816519812c0e1088b029c7f05d471f4e4f9c9e05bc7df4e2b9c5605c47784f199a66354a1f1c3e306993c365078d349e173cc40b68fd49df707fc725c133237138e6725816f1f7530f608183012df13066b19837300520782604cc09187a30241fb8c189ad33cfc0b28fe6983f35a460f8f149ad358740ba81731c4d307eae38e4e951b15342a58c1e939f38e46b449c78bfe273c54683fb138d3bbe1ca83789ddb05ac7254a439dda290a2dac5b50cae519ca444eed944259fc51348a19142290a775cbe307f62e9a56acad5159e2b343da8ac8965f2cc42a28b2e9dbb2a0c13e8a329cbf04b491e4e2187160e148874209841257cc1474d8d805e00cc0168e209b0b36346c24e15a24a0dfc88c4e0983f607d478c4d699cbe3ba40948f0a97eb010c01f8fa097db2fd46b48bec9b1b034c7044d859c12035c0678e4a9abf00bc018802d1c2933260798cc91b0a363411c8d5e9daf0fec2008b849d873b0c8688f9905a64242761cec31f0e0b3c7bd4ec385a20b5c8404ebf85a2278275cc4e129a535be03d8d6e97eb15345fa4eb78af615cc1069696887f03540d2874f0ea21c342aa843e9d1b00fc7464e1d81a63872757c5f925b53aa65048e1c9c7304b471c4dd783ea07ec8004a0981ae375a055c077236202ac3a6827d14111e4e3c9927d27fd3a3602180411ef139f601f8e7c9d17167411093629cfb00f474b4e61805e538a64bcc9717c5397e097812d024a3da2581c045160523467ed8e6511a242ea72bc1f1200d0b9616982e49cab395489a8385224d39561c783812259394e76294051cc9393603e82eb0d65382670480cd01aa3982704ce4501a24062062ce091d5203147224e059c1a393406880cb1c09393672580c51d5d383606680d5018e38323f1c9970fc538e609981271dd538de02280d900e938769f493e51d7d325e2a58c969c27082410782c29c1303340638e0881df3c847958f2f1c2603ba242c39d0909384e79082531d1937e64e991e09b3f16642d583da94631d0c51848a184fa2a4a44cc8ad04fa224a44ac12d1b3d170e44c88951142170c44d408b844a022c1384ddb87ee2e7a6c4cf371b123bb26ebc0c91d5d37566ea8a3107ee28ca6eac5ff04fa1d0c1fb8a829ba70ffc2018b8c9ba32d048c582c49b8704b40d14da38192033c7024111825a04426cfc131024a3dc26b7c0ad24fa35ba6cdc127026a3bba2a4c0430a91365e51d827d1515362677f8d2d1e89) (ReplayFast.packedGroup 6 0x12e436384169c071a1c800900b005e3aa4093803f086a20cc39c87331c06019e86090c701aa0e3c37f806703fe417415890a49c073aa421a80ab0d0e400480588330e661d2c39c802f024e034c78a8ea9007e1a1c7228e03226a3ce425884b9082f105c3308d9c9e730f3c891959103f607d487082b120e939160fe86050a9248ec893838b1c8a0f3cab14f15824e406460c91b092c71d2c3a68733252e550c08d4717824e03c44b1811a835306a441984010e2d3c0e419927f2ae937ee07894b89bd72f8cb178bb093073d644198fac85c313d44c1412f825e0b82237c38308dd06a606681a8893b023c24e417b8d2205ea6f3c5cb293922962f888a48c53049c3144da38b6e5c0a6cdc12528a5361e06f905a8883167c2204a0981a6282257fc12d1b3514be2e58afe875713fc297435387560d4a4b5c64112d50b3631782cc99cb17749a54107805e041a66cc65727dd33060a2942686cf03341b3440b81ae102a622c6bf239d30763638cd894af1a34672450f988a0fdc60e43f99c8208d47e240fd82ce336a055c0ab02960fe405586ab1f7902ae055814501fa0fe6ae08fbc81fb361c055c0ab2a5e03f2055ca571b46134c28780ab07f1295e07e942b09be295a1fcce1d1e3a0fe482a4a579b4603f40558cc108ea11dc71b8f1d09a646ec82a8fbd1eb2437c6fd8f031dda083452b81a287f33ce43a5927d009a44cc7ac90df218a3bb46f3802f03f60fe491e4cc188ba02ac78e84dd1981379e7fd93e71dc9368e07e86c315fa368c1eb84330d0e55226d1c4df25d6379c2ff8da29bcf03f4a1580ab01fa34449df9099064a137478a40059eaa379c86c8deb20de00146e14f159e3a117478a4f0381a6035485f4cc1a13212be1928f1487af0514ad840fd87ae03f40a284d3198212bcae08d878d0e37fc7d84cc195fa03f422383dc95fb18dc57e43dd8d8610ca1ebc0fd028a0f5c1cc8cf7090e0f743438145022603e478143dd8d86051424386870866574c1ee40fd89ba02ac6c39445198203f405581991e5903f60558d87198202ac1dc80fd288a06247964d87a266388c4e34cc19b0e0f5c6604717a4fe112a07ec0c51ff641547ac90df1d0e55d438b80fca1370bfc19b50998892066a055c18f015505fe7aa90d9220e004c7d440ab89a605fc0559095aa924a8a055c17f015617fc9758da3ac8a3ef23c1cbe308464c2a055c17f0156143e0a495c10f9d02ae0c5954f2d5603144e790551d0e3b9405590c484773a1c7ac8ee504763eb20bfc4dd02fd08ee287883282ff062c23b86912a9e10d411d817f035e50ac06187829983376c89947838f063eb47ac8ee5218a3a1c1dc901284771a1c22181911b46040466086c324ce08ec2cb945c998344347d690df05a233026d1d54f2d5638746d14e53a18214147295083a16e3e1416890a49a3f14c468f5081872a0dd283ec6c926e13ce66e181a302663ce2827c6c9060a33548d64ab18bfe32c483e826f1561404e41987350e724a5c39196b304fa360a7ffcc3d0bee0cda7c5d01f1d6a03240044e45a246391485d4f1592363c523a2c07b0e8939661268e589ea7079c1a6898c9e2b26e455889c489070e7434f84829e0724641914d87a5d60e646c396989baf17ecb7495b48f0701348868f592266437c8628fad05a200bc0fd87829843375c7ff81f720252a365468c208abf0cf42af91849df33d4c77c8f1502d23c0a77ccf5302e63be27a9cf41206605947f44ed78266049c7c548bf875222fc1ea4ddb9dae376a740d04f1ea605c4740507d97ce41ee51d8b2d2db62b42305d1e90c15308e82a8e8702ce3fea610cc23184141de07a8162a0b752eca265017873a529c2b95011873a46aa7d7cf09203d3d3e06580d71d893cae7a7905a9dcf13d4a154da3a0aa3cac86240d1819e03448604291852240d260ccee71cb90b1e94082c71f5e3c1224dc07d0d560ac460c8d9c867f34f419f849a95ab2b5484c449ba9f6503424d40c59b460312803c17502e638a2795d0071f593bb609681331e75386e1fb89b0997b32f40b381651c35388e7fd8f5902d63a1a077c0ef1dfe3cac7dd40ef81de3cac0b38e2281df3bb4788409181de553c0484a45862e0c6c5224f4f9f52427416990d881df03bc80b4ee7a03205c480540ef899a03ba56ac2d31f4903be0778f4f0121178e1fd84030bc503be3418ee7012206440c0818f1c0a1aac0c592612b4a1364270845d0bfe28948c081e7052a2b5434195a501dd2b567618ad481df273c004891b01de365c1fd8edc81df03bc75cc1711cc9002680f8eb51d723dd400490109dcf02447738f4f810246048c74ee79dce02440c886830df2569426c85ff26b60e6423f814b2752499c3e74ee78d0602440c886f90b2a13642ff8a2523020a5c258823b0f9d38868288e159d0605c47aa443f887e4a547108e149d7340b47ba82d320213abe9308eae9c8b181488d4091899a02426c3c3d70ba64bac1ed83ab06b532fe0dd81e094af0014839484f8c0a3b9a354c16502e63faa339c3a92b69147e28f90c68123213c048800f144a17fc23e86832b4a460414a8d791d72136436286732ada052c3548e450dee1f3c2e989f9aa76463a3e7c4b31f790f8e72e8a8107c6059465f467388fa1a0c51285ff2b4a460414a8d790d8a10cc4278091001e3ae426c86730dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d406e828f08ea091c33094a104c23444b0796ab138e019a17ec21f0b2502ae26980bb0d861b648d68005088e17fc06e82a724ce084440680bb0d861b648d684430892111c0028d710bfe15d406e847504c20bf4150829f051e12c41dc84330db6111421a82110d560a5c4e7805917d2529400683bf0b0248541e480ab11be2c94564832917550f262b68f9d21aa3d2c691909685fb41f417e819a877f0e641e4835b04ba04f484c43af8bee591a181d51517cd09860228d1c8177137405d423b992e100454641a9875e030206ec5752a92493c24340bb800a02ecb0784b9294208ea062c0c50a1e0fec60640bb800a17fc0d480dd20b2098405d92a709a612cc11dd1331d0e08ec48d426181ba508ca6980c11c063dba0d4c005086a380c13083031b3e11142238433089206a2181d5af28564262130c261065e0c8a130c00504b717fc147423bad5605148d941a99dca44ac89983e5047502ae70292f70ad638544cb81711335003612d82630b610016006924d001a19342ff87a112d24db41ce8075000a553c4644005801a17fc05595d30c6e165c27f90170f424db46f98449035e001425880a5099e376c69b8cd304c2059c6a74005801a17fc9b695d3089200141eb8726800b11142ff839d26da1e840d787b912d201d40f58abf09fa167c1ef95d309fe37cc4e787272a5e36446ac8de9082e0012062c4010a1d013e8ad824b049e3aea006c04f03020032033cf551432344c7d44013a14a3e1479a8013216d0036006804f01560e744058067001a17fc02780ab0292570470181af26d6036c035942b012e1b6c36186870d4a0f7421a842309ba060c22291ad077217fc1568b410a3609b41e485fd0b620c0c28a81a9037a09bc6584067801a013c055839d101602ac027800d0292570403381af01b6030ca1586c30d56160428e86870d4a0f7421a83b90892108c22291ad018a53ec19c8515221206a40de83bf1d4e3c147b190131c810efe1df8ef31e763a4c4cb8b008a2b394c2b68f4b1db23e748098e788847062402743ff8f021c921dfc16b1cfe383c1b4c38106d106f67a58e7902d63fca0d4c5151e69033e7f68e7302d63d12062d35b1e6e1592033ce030155013e02780cf212a02ac027951d019e17fc006839d2b8201bc2bd84df0d1a04fc0a5812300b65914055804f2a02117421a83b90ba255e436186d909a606a426e818f209e0314033964710da17dc295935b077e213ca0a8c03000a3bac2118c7104de237a0d4c68d06023ffa077c5990b560f62027c00d0156033c2ff804f2c8a200426983cf07a612cc36186d90a360ab48d6409b842655da027c449001a0e7406795012b82013c0a58123086a3f0480f8f17205a39447ba9285106607ec01f809b0e721fb41ff87ce809f02ac26984b1086a00341ce80ab019e540422484df0bfe13740d48d8509a61114ae0806f0af6052c09196450772174404d89e9197a03bc722803f096607ec82f83810d861b6429591ad037a2ac41e494150b62357c1818555009e1ce41fd862911bd2ac6091805b1b1a0f642aa8be90e72039c08d41a99f0a3f6c7328f3503524302067c449019d258e137941b1975237e5cc8b25173a2e7c5d5806582a21d5a002ceed137201942018004877f07ec41a40cf801a1a9434380ab019e0efc22184d320fa020425981010d8608f2436c17f0ad5213e18a826d15611c5e74b824d1ec915ae42781a2877f02ac40080ab019e003435286ab08ee1a1c22184d32af2063c83e813d0d861b6c0728103235a591c0b1935b003615acab9417f9d723cd2067c0ab10020034055817f019e1a1c35283dd0d5610d426984b30d8611148d682ad077d1c5679281651f910efe1df83cf139e374c38a901f1eea38bc81f8c2101ae4b0c4b14715939e3c24069952f0336105c1038715037a46fca28417f81561a1c00683dd019e134c25986c30d4a1aac23b8687073a36145768abf2cbe46b40de88de819f02ac40080ab0d0e00341ee86ab08ee033c26f84dd02fd12be8228719209505fe355839d08ba05fc257819a82ff38dc0cc81eb123605fa067c3b90137273c21a8717203e3944067809a8e2f21b47c28e651fb6033438b486d81a627a443681a293d3034c7798f631c5a3c54aba49639066046c0788ef490db1d2c39988330236258c0788e10909f1d2c3a68733252e213cacc89631d35213e71488331c591f3e6c28fa920a21c5c7fb471584ce32fa20bc7e302ca3d8c7f18ea710da3f3a1eeccc107ba49ea04dcf171ca23f047818f7480cf407c78b8e511eea404c75a400d8892026c21a84171d5200fcaa483d72546402c09288330e721ccca15900b1cba0f8c3a5802f001a019a375c16b1501105e2698447013655243e786c30866416421a8ea9201620cc399874b20324c4c72e409b81561a1c20b84490dd6026ca15901881371bac2228e551d5227a43439001201610d4068809b2182141485e8ec504ff20cc00587388137034437584451caa1a1c800900b1d52049401f89e9077200bc21a884f1dc244d489683e501361c3413f82810e2a5aca770c0d10d0e40048058125005e10d430281fd224e152476dc7391065213e4278ee09c07134c25946eb8892380a000c04d0e1a000437f87210f3e02b43758eda9e2b4a5c3a693129c8b3d440b88e7e9c07380c72e44178962) (ReplayFast.packedGroup 6 0x2ddc62f92a523b25792612c6390c821aba60bcfe51e7a05ac7354c1181222f82607d0b71f3a3b6486a8f7b212d302609d923097df376c5f04bed9cee05bc7f84beb8c7e1a142fe80a517d30f4c4fc46eba0161bac80c4b419e1a138a58ed10d1f5a437c8628d2d1ff511a6612846918652c1657f88951e252c060f881fb20fd2bee6ed93d08e4f03cc1a2872695db333c2524aeb95d611a464041b597da2fac0da8bfa95d731546354ab1985211946124aa98c9a32d41624a239446303c2348c16951b2c747e04a659ca2139c7414a458c6e18fc3594a2ba80e4bfa0dcc1b92bb101e603c807b1c1d08e6882906521ca39cc11c91028d4f1a9c35086508c2b16742d286149447119422f8c1081131b1c24b84d7011216c2057c2d1015d28660409076942b03d40154a1194220c7418d8a2a9423298c18b8b7893d32994511832914551d866448c7b16f22c440a8876093cb117c4f849db93b627924e3c12b138d278623489db88ca276a4e3c1371ed126ae01980312005034e069901b1d6240a47b88f7b2019268609981271f11262606a89e0863326ac50883191311267e82a81751d0d266e82a81731eb1265e2e9968c930701b46ab497f93a61ba2069c97f01a6031c760497fa036032475848f582523dc2445c5cd0bde23d447d953b111620f24b6c5b12a7648b24b4c1df04e125461028cbe925b19e433d8afa8e3b105438e4593ab8a164a48dc5d92dfd2456b6d8acc909f213c5d684691791237e2008b9490db11a467144c5898a315c232845f18d90ff65e483fd1759213e232845f1771203619489908c37197430d480b8442154a392c5e5187d164e40587250b25024e76b80931ee504be176812e901743fc402c805148a289c18e8b36900b268c4c2831913851fb687d87cfa066139c87a47a199fe1ab2392c15f17dd1c1e0fc899e8e0707f491d462997ca28ec18e89b88ba3031c6b745ab92fe1d8456d4593a57e164a2ccc67b1599164e5e08bcf17ce2f948b28bb08b0b2cb4b9e8be4815702ac5bc42a9855228522c0c59b0b46185a2b5cb0b2cfe2dca077c0ef26b6591a295ce2b1ee5133e599815117a912765bd967f1625126e6018b2b159e1c1c5eb44759cb63c9c0b8900e815702ac654433f994a2ddc3838b0e84970cfc23a824b049e381a23ace591c150cfe19f816b08ea092c1278e9c88eb3a7c1268fc6867f35dc791824d1d1d0aa64f389ad05ba268213cc59f0b2e47ec3084261828a5ac212ac39d0c3102ae3838b1080cb173419f403789a602ac0328037003601648c7847519ee169c2cb83d9096100061bf83e5000100de269806504aa2bf412a847500ca33dc2cf85a70b2e18dc23b86870962098401b851a84c30954190806509be133c0c6425589a6095201bd4a5006d095625980ab9bfa0196269954d00ca245412a83230cc2137c05584770d0e11d424d425580ca14aa11dc32f051d0196aa684df09a6095411d8323015611dc23a831500ca2c9c13c82890516379c03a894b10ee24b44a8406584aa02ac11d83231a1235c423b868708ea198413085cb0d86001424e82790be20a24145964700ea426419291ad05520194487449d815608ec19184770d0e11d433088e3093700dc145827884ab02ac11d8255064509e60558d091ae211dc34384750cc209842e586c3066e4264ad781032c8e1274258860d07b2126c93342558b961a1c330827908ee11d418a8939167200dc145949d152e2fe412a8adc8acb0a2414580748a770ca456b452b800a2f82055c4df2a9a02aa28dc5cb0c2d110e2e68f06867f4d6c30b412f85d601d2055c0ab062a146c09785cb067e2c9c26991c1176a19dc4d98baf22d648c4542433f815604bc28d833f09a6172c8e08bdf0cee2cb468484b1179e4aa42098b9f2a265ae219fc4d3015604bc684851b09624aa419f89b1164a237c211c32915910cfe36185cb0bca470423b8687062a110c29d852b006a1d54211833e8a772f4c51c8acf0cee5734194878c8a57179429283a724160f141948a210a762b4a221d1c111c62cac55c84130cf65ae4192826f0be25c6c295412f89a612cc0558687013e10cc7ac807d0d0e1a4421a8443089246b469e8983054e41cc39d90df0f0204ba28dc0ab16720c8c269851a8a5733fc309451b9a12271418a8bdb096205449548bab2d36145652387eb04362b7492f88048a1f481490386d0879345148ae423b89a6001411d8bfe8157134c1e480ab0642133e002823a88471aac24d936487bf47943f7423b976e2ccc5ea89bf17c22b5c19480648157134c0028bb7062a00141e480ab04762ff2055cbfd09ba02aa1e4c00517fd08ee9c188472456451411d91dd077e2c149108aa8877f1974209939122a108ee5ea865d08264544292867b15d502ae5db83bf079202ac209823b17490f261df865d07922db461c93830bca161472343bf877e32421eec32b15210f261df8be12592216438143bf8826313411dd48d270503769d786d5147902ae5b68329160900162ff8005015613fc65a80dd202203cc1a285ff2c0e47d4a7640dd815603cc1a28005196a17fc06e8cad2bae1c9a06ec4fd09fe17fc6f480dd0476581a06ecde901e60d1431f84fd09fe18dc2ff847508ee09849288f0d23ea302205dd48112d902ae26e84df01761b0c22384330156112400285ff086a)) (q (ReplayFast.packedGroup 6 0xa7403e815f2d7a0c344a7892d064a478c42e881109ae2c620e6c3a903990c165e7841509220e841d381cd173d08de5e08be10cf218a45f285d90b6e186c5d840ab979e47345f2400f965a2f9c00780ab1bd608dc62a8652846f200c007cbe701560c1400784ab1a1237aa007cbc10f060c1400780ab046e172c33086531a0a0c5418185f109ae0f2c1eb971f0bbe1c921ebcadf161a2ba41d18bd08797298452692011ac508de6f586611a0a2a2c5ef8ad1046e135c5cf430594760c5c182433f8d82163a16cc151160d0a5620a88f681572cb40558ca916220ca43b08a1114c65c7c2f284d7188502ae5f3831b0156003c16c82950cba2bd462e85df07950b663c1807d125a0c6c25185610d0a0744359830305b62b4414d877705b10a563a98ad0815702ac14a849d17c502ae14a8be3067e0a545f1962f16b20a545f180ab0bb20a545f185b70636566a14ac65b18fa2dec65283d719422c4c14d829487af196c5bd8ca918fa003c2498c9d09f22c4c14d868107ae318a32dc65b16ee2d84b7e88590e0228446638b788cb7196c40e87bf19462fcc18d85df239a321c26b89fc8f7f196c40e85d90dd221648aa87bf16225c8453147bf903a1efa32dc00f0cb62ddc5b08b792dfa2164380849326422dd232dc00f0fb6328c587831b0ea6196c2498c988fb724b435e800f0bb21ba442c84930fb631ec5888c9b053613e4630841127151f6e49687bf8bb21ba442c8701094b0c6c663449380fa1a142ae86ac852b32a46319637109a0a521ebc6bb0cba10449a495e487975c7c52a4255814a463ca2883cb0b9a02141ea421584460a320bec5f129a503760a294ca801f11f400780910d060374ad28be10fc2194c1928333062a26e426c84e102af2e7c5e78bc1165a2a2c1d384150925037600784d901ba1f84192833313722f3c5f28b2d18822b4206ecc11001f26e45f383d71116526444583d7042a003c8c08a2501ba05f438d814508fe044c0ab828d04a905f610a83d71116037451291811d1a003c052918f0b9a05f401080850fb6078477c84a3107a23ec27184a52bf62fac1618c250ace073a2acc38f0ab21efc20640dd944a4604746800f096612e424b84950b9a05f406e8a9b051a265c34f861895371adc1ec40dd8966135c74684b902fa2a6c8c0845d079e463c3aa80232aaa24b449d8c5b064a478431480dc98b74c7c9dc4c4d853a0b0a4cbc6f11231222e44583d70ca6265c62a488b932e138c1eb84b3013e3134b138f79111531360078215230202941918e3e9833339c6a940fd9aa603f469d499787ae085400786c709ae3a348c089970cc234242e592b7092e1254a4e8eef014a30642f886110ace51ec67f8343028a1bc46b3945c983328948c0828d14da095423f8145066e25324cbd1811d1a0f5c10a800f132e49141918ef9028a25ac67f859b0949265e51291811d1a0f5c10a800f092e12e4191899717d71734355812f2d5e18422e0d4eb1a91037642d88590fa21c0406e8c7b1886327c1b285c097bb3d0c81a81651fd5265e4cb86b7079e0d424cbc5cd0eaa0af40a295b107b1207633c867718ed105e2f893c887af105c40e8215001e4eec1eb494f9b2e2f821ebc4b323023c741eb8c22903b105c401cbe10bb22f3c5e08a7316591f6e35b83d4882f200c20b84d70d8e28948c08215001e1f6c24a829d2d822f8414e82971af22464a2e8beb1899200e20b8215001e522c8c08a11064640d47f586a902ce3d0c1eb8e708fb749148af896b1e39170663d87db18c1105e8c08215001e105c9dd85c0882f1b1c5129181042a003c2e08305062a2f84052829706a21adc0a2811308fe0094150839d2582073c15f8d790fb1002620b80088daf423c80f45c18972308c78e80a1028a540a17bc2f7087b2f3c5e08ceb17190c1683d8be085ef17649d1421593722f9c746894f09c608542f7845d05ee1b2466a83050ca634242e584b1060e467a182c14d2af218a421e42f7929e138c10a818f027a0bdc6848de709622af41d4972285ef253c0a682f71659085610a8be6852b0c6c2db86d6842b253c271954f144a46040c8800f042a0a5495182971e9247742e08e62852b0854aa791810322003c95183031e9108564a784e32a9e28948c08e8d031e064400795790962174c1d48215039a335414a92a310060c145e04803875220741ec4305860a38643a485c19b2e1702182c5d30d860534182830728ba46844018c19190e17044bd421589c628948c08297029a2f845d88bcf17822cb451d85d926f225ec18b87eb14da497c2fd8214929f553c8c08e8d029a003c363849909ae057c0ae894f132e342462d8bdd17cd316e04e8fa097bb2cb45ee831b17c92f765e08a8b0cf224124cbd54f23022f7462d918f132d316ea048bef1d012f76aa78323133510f65e78bc117ca28ec20a882f0cf217143f387e524161eb43e88851087a1b541b08bdd11f61d545c68345074a4e3217bcbcf17822f9451d882f2416150210ac14d04e60854a8982f696332e7c1e88b8c920b241430e494d929a2c6472481651c3d24168ab890498ab0c545e08be7179e2cb418187e89337266c87f40dd81ba1b5462d4c4d950239740b3901898830a6c9b445a381923dea059d1bf0165166e2cd85a30c2130fe03e82c11873190c35749fd994a27f463c8ca31882) (ReplayFast.packedGroup 6 0x568441582f9060a2ef45ed815117fe291c5cb8de70436171c6228bf8860b30ec6168c0d149e054410d8af1053658fa17cc82b05f2176c1828bdb02a251a41d38550860b316462b8a59182610543b242f9987630b46068769149d0b6626082d9060a0be421b83cb0bca5d1c5df8151074e28dc5e4833f17110be626082d9060a01f433c83470bca0f5c208974709360e9cb5c8329158e155c2e586df062a0be4521455782a22fec520833f8cb20c5c19f8a1c87af1794ba38baf170e28d418b82f98436287431682f8868f0c1403e85ab174a172c97d86df062a28cc5ce8ba7170a086c0a8882f0b921f943e387ff0ad50c16182834707ae2efca3487eb24be28dcb908acc87af1794ad083d702a251a44bd87e706522b1c510831704362364b8343d7ab422e2c30d8a390b8e13ec18b821b046e155a1a3c5bd175a50bc1eb8bae860b2e9432983151736108c3f48b9c85b3130416c83050b1e1662182c5d9060a2e6a16cd5a105b2181c1a383170c3a2efc3b48b888c3b086c18b861d0ed247bc56787a722f6573230ecb8b158e0a6c17c43478bb228e451b8151068e25ea303cb9d1466181c5c242d98bb22e645d68baf25da28d40a882d88b6b15342da461b97aa379c5e9432b86562e4a303c3170ed116f61948aca85b31b3416c4599977e05441d385d9179228dcb80885d10b24554481458fa54a216490182d9093515661fb83bc8aa31f9c3f586b9148d150630f833e893b19e49674491a06a39c40b38fea887b08844b442f580fa0bd21d4c4cb02ad02a60ab84cb01510cae3988b8685eb04bc35842518cde19e45b340a982ae133417a8157098202a41288c05166e2f645e58ba929260b62128c5f1098209441958b7316d22d54120920b10a2483c36a849d16fa24dc5c1432b96562ca46348b2484a30944195965304a30c6c12881510752186c56643cb98ce30ca1d4c31b02a21fa4417832924161504510425189822e745df8237285e216438091550c0e28e211bc329159d02a60548b370152055c2608237156e32146278c9505b205443f5925f104e2c8211bc237179619e45d482d92416217c30e8a94846f31d4555867907961872054c157098202a411b825116e62da45aa8b83241e1272128cb2b04a22d9c337931116ad094653d91eb19662d4a11bc23704a20cae1958bcc867f18ac312862d067e1242195c6231755094611b84c1087908de18d82370a1e09446198a990caa087c19585bc84a30c6c33c91eb22d62a7211bc4c1173a0c6c2c78bd68153055c17a84c10bfe1a4411b83a914fe2dcc5b48b550bd20e9c12087e724161edc92d8851241e1b545be8755260224ec59884fb06ca21142a7937307ce07cc12880a911e215621d4c237165208dc53d84c1075108de2608551179a166411b862385b2482c2a08a46846f0c6c11b8b0a8b3330ec55081510b32209c578459982a20c6c3c5925f2416214c4888c2c8aa30c6c2608551173617943118599063645ac543462395462b0c57c45518c4624d42a84623863609bc3f4461b85360ca48c345c98696242c3e48952845b08b4600456b8ad62e822d5cae31851163e6fb91d9276115ae2e4965085eb055c26682f48aa32b3cb898bae893b090490588512761124e8ba9700860b29cc5ce42f582ae0c142608bcd17960bd46398b6518620c6c28742f58b6e0bd45af920916910bd618d82f50a1e314457c832915490bd618d8ae5185e0ca433d815105e910de5798c52860b055c1828437180910f62b58c92886f483c5ff8bab0b6e13046688bda860b055c1828b37098258ec2d58bd887af45d416c43cb90b2480c5d482d917b10c160ab830509822ccc2ec83a9a3e621649018b2504822caa17ac5b70bb2478c98488590c460bd2182c157063619e418283a909822f542db85d92612202432e8a52860b0c6c1948ac9254a216438083050cba2b2a1d4c67902a21fda182d5e510462eda17bc8590e0251aa11bcc5905ee2ab20abc9b9001f055c11b94991bd6003c11b84d906661e142709261179e1afc5f08b9f17be2a2c51d83a9074e16ec10b96590fcd08de00784e1001e0c1426c8deb0fc20cd411b8bc0860b0c14270800e860b2f04596800f07960c145e7843717c62f840a8841517be2e7c1d383d6886f1a0cad2823687af124446e8a5e87972f0400784e1001e13641e58335046d0f2e930800e846f2cb45e78b9f15a22a2c0a88415074e5adc413415797ca18a4007823702ae0ccc3f08be30caa138418283ca82af003c270800f046e0c1450881570caa0f2e5e792b50751055e5f187e109c20c9419a815687532f041208b9e85971a5c1658436846f2f845f286290b6e003c27084d9046d0c1626c800e85ef0c9c3b3423797822f3c6688b9e8157190c358400f93722f9c11b800f05ee0f2c11b83a90b9a24b4007829d0d9218a405589790446231cad3830481572a2c2f380aa87970ea403e800f07960c84b5e43cb801e0a74b60892d0c522f945458a3b176217142f3861a875308dc00783cb07ae0c84b0583a887af003c11b83cb053a18a41d488c7029a2f945e08bcf171a1544423939887970f2c17bc32105ed0f2e31484d717ca2f045c68b9f2e2e4e62182c14d17822e7ca49830487532a2c2f3843c85ef194c6f5423797c2003c11b832100fa4aac00782370642582c17b83212c16))) (q (q (ReplayFast.packedGroup 6 0x9fc82546d98db21b6c43484b094a716841368a5329612966081964c94ab17dc1ba4a538d1a0eba41ec83d1805293e01780331e992936343847326fd292e34386610ad200dc3584a4985ae4212521ca432d7e3f02521c16902ea3902517cc03107a126c3f496d910b2480c292969b164d28a68168fe302ce39a250ec32f044649aa508c14d06d7126c60187e9107a0daa4fec0d52b21273ea4d830a938f380c78e417da77e4aa40be8616932f2ad481646a98d5205b47e04291852225ee8038e5102ee3c5a4bcc1711ead25a648a84ae92a729940b38a8c928b05a478249358c0a44e2499cf591ff605b487f492d809a48ec76d8000904704a4411490392064302404c8091995245627396f11ff112be7e084af1d6924467cd8ed521a6424c2d190b29217013c85b907f04a63b12000cfa51f3e3a6c0008fa8920742f476290bb0e323f6a47dc59d1a4d23de7d6909f21be43142d18ee491e30e0c1c4911291c33fe40b38e84801338744e78faf0012374a46ec53103c5236e90890e8908b21147f048d9a19a3f840b78e6691433e044738f82912b139c0b48fd691171fdc0cf80d290d31c9c83e80ee8fb72bfc3ed42e782520b9a430cead1ed6405480485a320411da63b48e4290a722845fd485188360a94082461b9cde186c7f448459ec23a947ec85a31f9920f633791c285cf0b44173482f8ba656ea415ca9107f62a0a411c2d119d12076759900f1ee640ac2d1901c8fb72254582812b1dd11efe3ed87bf225e0e2c88a4809901238940b38f00901305c40b28e3c8ed31da470b81671ded1da60b881651c6118ae3158768900f200c82683892081200e1c6838720851f6e1c687da8fef04d44e347a9871a1ea20d4d6a503520f623f7cfed02de39ca3f4cb25174e59fc56447db870e0e3c88e47c9a82e46f48ed47bf87120e4488c46d58daa42a23d4c38921d91e9e5688be7179e458c5cf43af89fe0eba3c2c03f007a3a623bbd02f1fca059479e47699ad240c23b3d0e50ecb3f9c7c890ad1a5a43223b0c6951e1636240b6906c8ea708e411989328e8734cc6a447319eba3a847ee8fd50b463f22316d0c91f22429c3168eca8e4b00ac65b83428dab432c7c98ecd0b464222366c1351b9d1ae67368fe702ce40c234bc151128a0fec52546959fce3cfc0b58e6c8ccf05a40ba8e3a88231044523465b840a46fa318c4e719e918b62d190868c5718ac0b481731dfd18ae7dd816d1e2118a684590e904a63b3a312cafb17dd188ea5485a08c3f0ccc3f044518536114230ec0e117d1186e0b58f408c0f05048db86168b933cec7f1816b1cd116fe7f590691e8516ae02c8da88b3358848db4451882a11422c7d24717e50f261fd84ed0fe21fbc90183c88aef19f446d456ba3ca2b022adc55b1ba64f14884455b830256ec71045598ab2301c2008c308ab30fec60a4557a26e3d5c742849902d63fe22a8c0912261153e1fd8b9485f32ee417c8b26897b117c55843b187f60ec224ec3a70aed124e1fa87a92481123e6008b372cfe2b6a1e1c3c31809118633786550c6110de9688bd485fb177417e442b922a2ca2196c32d159d108642e8859091e217a208ca21065a286a1fbc27d15090fae7d9816902ea38ca1e5c74314910ea61498610868f0ea40ab84cd068d0e1618e8cd0868f0e14602838517960d1c1c28c6917510f0e54a832d15b50e161a383c307950dae54f836a868f055c1c28157068e594a1edc5cd07b50f5e2f083650f6e496c1f58c4b0a9d0d1e0ab84c1068e2efc5d792a50cba2164380935d14710f2e5d58bcd0482482c42893cf148d0f0e1e58a3317360c741e143cb874e143c2f2831d25e228da1e1d3cd082a19e4434438589822f621a3c4c117390cfe2fb8272860b176424e429582ae132c05440958b76086c0a88295074a02541e142f9acfe2b2a16fc3a5143a0c5c2a042d98f8659ba166c3171471094609e8420829f09f454340a982ae133416c80a902ae053c1288b5517022da45ae84c116e60e9c29287e70fca1f1c3e882cd1706254c8b4834506ca2cc403e97470ab62d1497e8b7c859b1eb4ad08653168a0c541668b7d0eaa00d41a281c1097a28ba166cd07145d09460a782d90152055c1668251164e0b7c5a48b670a4a482c42f8df685bf055c05482d9029e0b341288b2718d22d445a997470b96104c59d92fd24e22d3c3f286672e8509461a3833f04a21b0c59384111666172c17c84ad09824bac57e8b6f0f0e2dac23082df166217ac43042f9882213045b78b3f0cb21184952885b0f8e1ffc2158695068a0d2c2a192c116d50b3617c8b292b420f5c4038b24829f0b6459c815701520b6418283cb029e2d245ab8b67092614920a7c2510bb247cc42c9203029e1494593414f8bb247cc42c920310b61ffc3e887c7082a2d1c5a9865908c258148b4914b105e254c9b09269070a0cec2a5814f05990f5e1d383a516750f2e16c82f902ad0cfe2608b4a860b56841828b55168a2da45ae83f709822dcc29287e70f5a1edc47085bf085a0d141e58b7c860b0cfc18243cb86ca44f4960433f8bb25684330833f074e4bc45ab8b3d0a4a47f43f3866d0ab21b3c5b1433f867e0d1e2608b5e867f5684952885d0f5a130459f91ef14510c162ec95a116922cec2608ceb16950be62608b2a85b3055c26680a902ae0b6460182d90982) (ReplayFast.packedGroup 6 0x6040c181890683116499b800f2862213c133426384c6099a156d4171c6a078213ace7920ce08d485b42679ff23eac88590dd1a5a430a131c6930b91000600082618d8649d211dc53d0d1d0406b918a632ae21852049caa32df1000608080012a5e024c26f84dd09a6308c701822b864228ba049c0012a5e156a004c3231e5a0a744638f288003040403e8001032e002421a909907fe115c227845509be134c32882af0f063c7416384b1079e25a46e9400980020404007918902720982000c10100fa066c13a804d045610d426f823b01260c842c685d3079e0f3400482b3055e0aecad6844d066e1e0c0068a7b13562b8470e8267097a264c00088f10dfe03c406ec73300c5002613a823b012616341e683cf0ba60c8411584df009a04040cd807d00120cdc3c1800d0a6638747d782ad054e23d4545400984ea08ec04985d3064208ac26f8101033601f48d684452a924d1414f82a713f246fc19b82630011024e11584df086a013413a810100fa0c8c70189c7053a037415982bb1ff641547d68ee50126437c8399137089a37ec063803103ee1f3489542679dc6447c8988719225108ee11584df009a04040cd807d058e308c15982af057656b4514844d11c212f470183210f060cdc123895314ca3ad4824900525ee1e4a115c2750202066c03e855b04760ccc19a86f50dee0c8c2c685d3079a5144a9d896d13f208ac03493d7053e598a11dc55b001e013413a83b90202066c23e823b06425cd42c685d309c60f3c1e683e115320d0415982bb15c226acb5684bd066e17ec006945113f238744c9826713063cac7c587bf09ce24d4238434188fa09866e98915109e414a11dc47d0ab6003c13a810103360c5419182ff098a0acc15d8527079e2ac4a2889ab12321a3c2f5853504760d0413044c588fa3c74a2884b31ba6175424a89151232414c33684c514a21204575455b80fa040416382af2b5a2384427800e84eb04040cd855b09b2137c19983230efe09d22adc1010336156c26e84d310ce22843bfc41d0efd22861908f1d058e1b6c051960f014a5a0c011802100da01ac9eb91bf066e29540044867896a0daa2adc86704ea10744338275055e003c080807d2b5a213c4704275801e040478e82c70db6028cb0780a52d06008c70e806d04ea156c48a89a107de0dca433c10103360c8c1978867083a040425c8c2290cf3c74163960f014a4f5c561482f8e72018a3bfc4b1184514ce2268435058e54bc1e78dd314be035425743ff88ae113c48c436b95d23c72080c14d07fe137c26e84d302020c841b5410187fe040415781910316063c03e844d235a55e429940019eee07dc000453385760acca07806920e6443482a90df1f5a44dc89592a32a4e38341c1877e87ff040407a82af00fa553c00783ff09b214cc19082510ca21bccb7c86db257d14ceabc92be87ff0404a078069254601bc038813905760acc03e853306420ffc24c86db0f3a12c4271813d2342569c2bd95972d490ffe2c683fe8a67063c0c8813905760acc191957902be138c1f085328f93441c273910a87ff063c0c8807d0dba172c1ff84e3155a44ca1ffc3e107fd14ce3e483ffa0e644347728e8720aa437c1ff8fac820314cc24c810109be2284a9780812b5e4a8c0359579064216840c88adf1d5e08aa296c6250ab50406299849900fa06440c7818b105e0c8436d85a110ce56bcadd92a3079e040452c806b018614b434693d703ca09b4560452d80d601b403e84e3153214b49b193d7058514b62968eb690cf14cc4178499029a228419088669143003c23e884f12f121ae13685371bad219e26e836a905f55e429947c9956a4a8a299c19100fa14cc19196ab031e062cad792a327ae21ac3e488f68a671b7441796aa850f0a1c4504527a57e003a130cae1097a29ec70e804d0a66149c29a8e551f163cac433952b09ce1c8456a958d1dc5037603e896b04c246b406e915f117e138a4d5c0330062415c4d584e720d52bc6021803f17ea38bc2738fa28c1f18343074ae9883a308a524cf7d05a22922571c2d11f590ffeaab83ff2a4d2b7e26f84d90d8a01f4add92a314b21bcca288ab4958754bc25a80a50146134c26b806d00d6008c010837303c2002255acab5001d297e6e9844d235a297a3cec5a50b5a167424c879c91c32384829453d828a532c242853c9517374c53d89151e2e0584403810720a512f60998a8a88d312f42344ac192c6303a55bc18916392ad613a92be956312542594aad89ae1892555c6251e552a964b181bc95471b1c8cc4a9f92c6443254ec0f3068a3c84add4835960220d254dd0fd1eae05b47fc4a998b9a17bc39e92a8951b185c2e695ba82cf337c6ac81671a7d0fae1f58fd0951704a409b8f70836b13f427f8573036a380253fd2ff096105dea6f8cc31a9205dc67d499f933e43fa4b0c9611aa51e4e0fb879294f72a347fc4a73a12e3e347ce4a5f922a26869718a5e928b3a0c6768ff68d532f7435489451e2d0d461a88499183d1a4e3758bfb0d263a247fe816b1eb517d67f78e7502d63d1a296c52d0be923d661081fb1c1207d40b28fc28fef1fdc4d088f52051298e30a852d2e45290e73681671fcd024600280908923290c24846e389621b8a530ccfd1a8a059469749799d0a25e48294935a18624d48984a5fa0923c5c75a8f7525ee)) (q (ReplayFast.packedGroup 6 0x18fc325864d0c8a18dc0c1834081fb00ec049864d09fa140cb6180fd148900ee01d8961153a306201dc09301e60d1431f859f0c96165c31b86ad00761264abc86df084e1b6201dc63f0c6e1ab43588a030126192c37883ab056214b4a97846f09ba137c01d92cd08b6065c2208a6d1b9914b650180931c0611be049800e826f04dc09a8d468887010401f8d1682fb193427e850301fb0a8c16140938126110c23784ef02fa03f2237c52d020218dc31f86b108de14b631f86370886086404980f3068a192c2cb817712c21bc424c8869292e12da221c0f3068a110c29684ef1e421072296c443020218dc31f86b1088611be10c85a90c9a0acc1884443888613bc6fe44438126110c10c86370c7e1ac4272852714c218dc31f86b109fa1ab427f859f0b2e16a432683110626149c30b92dd12aa1c3c1be86910a060ac4a9794b111060a1c0cb80f300661f6c02a87df1a4a37d42378ddc8a4f167c2cb92a701c2575c00d9287025d110e31b863f0d5a167c2cb8427ab5e185c9b692a287571704a758d2902da33ea143c1f503de357211dcd330e86330c0b78d2884331394263829482fb2584080c63f0c6e553ca7486b0812703cc1a2863f0b4e192c31b84f109e6492c3588f210426051c080809301be361cab593bf0f7649b469a8d3b1bc637bc6858dd919e2109c1f28c2702a22d1a049c4f30c6e18fc358810109e22bf4049816b900a36d2080c4f101e60d1479084f30b5219349e289cf01270acc6f6809281a7185c9b640939a76336c0b58d0a810b000c09c80010006014e0c586a88007000c029807d0002205c04284d90966393a042c5ed2b5e2a32029c0030bfe000403e808502021b2414e944f062259dc186952f04321dc42d28083263e0c9404983b9254e01a406193d70c2a247415f82a300a65c3c2898113056e039c336868f086a13742268deb0756222c22180d3100e05f47da90271d56409438c902282fb08ec60186ed10b6217c3e38705050e05f4276423b83f6395a0bec17d0bca08ea143c9271a9a23e211dc70b24761e0439c82e900c6518c7b38717050d05f647984708203021400081011ab637040b48d40820302140be800304760404262c5ef0be212f6a6994b682fb000c25e85cd010a05f225ec23b010a000c9df84b90336172c19b85f12d0505f630b85f102fa52da221c1690e62139c44a8fdf1d463f2c2d18f5e87571b5431684e710c108ee00080851c9d08ae00e805b02250406070861d0149024e01f803d0f0a39f40b48e94810b000c0008085053a273c98f8069281e4f5c48e4085800601f40c78093093204f4ad7957909621b0c1e68a59010a138c08095a6812700044cd940f1432553c02d84d30b25021626e8a2e8007000c0008490800700040c88003010a578cabc4085800206440018085012608ecaf6822a8477000411d85cd01ea1264a0795792c421b0c2f896f884773c6c2e584990dc63c6a049c08529d200040c88093235e169400184990c46021407a818f143a0a743b8815b0d9201f415f823b09c6113452b83430b5e16740e783ab0a2618521d5d3630a861c94601891f118634e4456423b80021264311823b068701bca07423b839e29fc28984430961024e0018499010a28443ce80f50bde4f7436185cb01250216000829080a701f421991ad0475000e4cf800180a6060c02983ab028253bc000805303120eac1598141068603cc1a285a70b2e06042d58a5b08b246dc0c3800307b2021425884d71555115e8fa938914790eae00084fd00a6193428184572d860eaa22bc63f0c961934322807d03020d021a1c05300020d0c06f94f72d86193427e850307570b0c22c81ce8687000402981810b3e165c303863f0c961934322807d068316ac0c38ca6810b348466d8d3b1b9605ac68582b30282368469691b71b15014e00081b5010a00043268053196a04e470993d90585021600080850369098e02f805d0af109866ac8d0f02ca05c469f95af19bd08aeb10940e810b0004029863f0b3e192c2cb861104f24fdc1cb845b1406003a029cdad00030984000807d0302296c22c8183030e0624029843509ba021441f933704560abc15d844d28b651343468027004a15ec0f2959704da3cac481894f009e20aa115c00108b24cdc02984dd14b6021426f883f09a606240c185ab030214b4aa3826301be4c7c1158f2c84c7098c517857d0af6089c9dc8851045233ba091c5f125b502160008459266e014c26e84350312061c0c18a5b030201f41a0942b01be4f14ab293f9013a4c7c2e68023010a048c0a082ad051a3cb41d583750dba0f3c52788351e56099c7a7838d125a1f8a1a0c0010302014c26f84dd09a611641a080e3051a59dc51743418002014c26984dd09be06240c3818106820abc47d8313145d0d0660488fb1e5a0c8455241058c4a3b7a029c0530002062422c883f0302060c1a040538002060422b80e308b20a34b3b83230b9617c48db8141266e06240c3818314b616ac02984e124c224fc71383790c86190413b82c3020a16bc110822500560d0cabf861080a700040c0845701c611641469677064602748db8141001e50c402984e32d5244242ab846907ea288a029c0010302115c0718459051a59dc19185cb013a17c40c384d70c2212f433992ff230a014c289852e897b172c95d44578002) (q (ReplayFast.packedGroup 6 0x14449580ed01c2050cad840ed8b52193418880070b3e13f42cb84ff0c2e15cc926821913c60c646dc40e78b3e165c4e84051807603ec07680e70c9a13f428183cb000e03cc1a2859f09fa165c27f86170ae649340289195000e13f427f8c6480a3001c27f84fd0b3e165c30b85731b7237c46aa8de500a2343207dc03b0b5219341d583110c9a13f428183cb000e167c27e859709fe185c2b980fb249a0c6201dc03b050d034e07980331ab2059c0f6403b800e00ec159809301c256c4038806f04f20a5a049c0070b3e13f42cb84ff0c2e15cc9268da517f500ee137859f0c9a00ec65a8093246e575c1614093800e47ec03894d902f900ee1dc8131031a139400380f3068a167c27e859709fe185c2b9924d17f636941588cb9080e00ec020896f191e35f201dc00709fe13f42cf85970c2e15cc926816b01e600cc02a87c1081a37a2003c007012600ec079834501fa13c479080d281fb001c2d58092800f109c00380fd012613d4080864d09fa140c22c89008203024ca7f86ab0b3e165c308924d012600ec27e850308b2073c28040fd8c6e18fc3588dfd01fa18fc31b86ad0126296c68d40fd89e2024a003c63f0c6e03f435780fd000e0ac404981012856528422b40fd800e024c2cf84fd0b2e13fc46b8617263203f46fe410189e6024a07ec09309ea1162003c6370c7e1ac404980fd01c618fc31b814728721e8427295d70566001a07ed24b0c6e18fc358818d012600ec27f85031a36255438782b3056252c407e40938712024c080864d196a0afa05dc0f3068a13f427f91f50175024e0498527056a1aac01d80f3068a13f42364527871213f428181010c9a0f2eaec82c487130404049864d07120afc31f859f09fa165c27f86370c2e0f2c357438981261aac6d6924d071200ec280c0f3068a13f48fa8a00896f0e2422b41ed83da4a52239ca25052d034e07984fd01a511be2ef897488db47d44dd4101820237f2213c03b01e60d1479084268203024c080803788e600da080c10101260acc0a2863f0c6e13bc23f839d0d5d040631f863702021abc27e85030546040468a445781e60d1427e84568203040427f8501012600dc55e86ab056200ec079834509fa32e4a4091f513fd040627780938c6e18fc358810129d2024a1a0c0f3068a169c2cb83d91392161466640938202024c50185a90c9a11ac15983110681116e19984e2884f03cc27e94be871303cc1a285970a06082c9b1416b8c06353c06b8d448203280c049803b01e60d148ca89dc81a721f443b834b10e1024e31b863f0d62024c0a181010b5219342cb80d3118a503c188816a83db35ac0f68d7e81a7165c080856901a60a1e07983450b4e165c1ec826f898212da069c093028618fc31b86ad2b62167c2cb80e101a5024e2728093000d03ee6d98db912e63402049d24b0b3e13f42cb84ff04de03ecad7861701264b72137c69109ca356407991a91be904de09b92131aa10636079838707123782098d5072a19040631f86370d620acc080400781e637d41c4803b0d2203cc6fa8de91a1e001c66f41018c6e18fc35881010d5a150c27b803b0d22167c27e859705da1334260818d050e5684190960f1af617fc94384270aca0cdc1378130884f21f443d8871114621da143c0f3068a169c2cb852712c905de45189b6826303cc1a28dc91a0637143d1884b1a95040631b863f0d621ab401d859f09fa165c27f861725ba0df44aa870f05660ac46b680fd81e60d146fa91951bd23644687813101ae0a1c730409392aa0df401d869101e60d146fa91951bba343c2368d24807703f401d80932942165c07e803b0126167c27f85030a02185c08086ab2962493452d905901b62fcc786837529010406080803b0c7e193427e84ff0c6e109c35741018b2e00ec04980fd294218fc2cf86370c2e0404357936d20b104062cf80fd0b2e00ec04994a10c2e00dc27f8501157a140c35594b1249a04020acc03708fd03f601d809302b205dc01b954f08b6024c0bb815901fa18fc31b86af08d6380a0bbc4ff0a0200ec55e815901fa024c31f859f0b2e140c31b86110d5e0ad4387800f295e52c467094810f7203cc01984ff17e634946ee8de91ab2049c19d85e282b3024c01d85a90c9a19142cb863702b200dc26984df02ee0eac4e782c1031a06440c795af14a615a413795791b95056601d80930c7e167c0ac89610de2064424c818f0df22d020acc093007618fc2cf846f031e064478681590df2138a0acc0f3068a12640ac8f2110c511be01d8a0f01fa18fc2cf859709fe140c31b86110d5e575ca5883e3020352045f940fd81fa00ec355809301e60d142d3859708de0f642968a4b006e12e40808f188a5b00ec07e8145073a024c23f446f807605141ce86ab012618fc2cf864d09fa165c27f8637045611fc82380370c2e109e15f83cb841a4c6207ec03b0d56167c32684fd0b2e13fc46482c3263232d430b403b8c6e18fc35884270076024c07983450b4e16a432684fd0b2e18dc15a80fd00da016406d80df01c64cfc68d8dad0302062415983130882332423780970dca547c1e5446f897205aa1e5c0f3068a13f40c6875304de37543d183ca884f18fc31b86b1007653a46ba803b084e0acc22dc7751aa5109e01d846b0a590d062c28dbc81fb024ca1c403b8076060401d809301fa) (ReplayFast.packedGroup 6 0x375c559962b00c221ac1b683cb005508d64028dc70276258c73c816f1fe504160c48181269a0864b4f40a9851206240c0934d0432060c0c384d909be138400784b108b220fc9e2934d0152041415a8235100a186a082c459107e4f149a68105046b025c99b4105900a43d47f490ab1cde418402b82350d2d02a69a6807d08221b9409d80a902091046402862521e9023e047855b0b550a26047855b0822051c14496a0882f0ad408980270cd5104604793c5031206049a681830ab64e044028411028246dc7f590eb1f2e433c69690ac8823023c0c085be87871ce412787232a410a260478187030206242ad845905125284a7f91b702820af416085672ce50a269a68653100a1f841448963097243a2144c4590be249ac96d85610c2902a6a0b87fa811f023cadd80a9083a3be2054c08f014a01a4035806d0146020c00f8021004656ecb078f31277e156c0428653096a135c26984d906e6048449d84170979023e2ad80850ca6023c144960b015212d471f81910fc240ec1e1831d08210a26047855b010a194c40240a98ab60214329815f097238fa047c55b010a194c25c90330ab602142ab8e3f183e06440c7818b0ad2023c26b84d30aa61f3c054408f8fc203d42d081631b6e43a4181808d011e1f844b185f11a6209dc297828b0512079448987ed190624ea2b4c7e10ca60a74185822329521dc431484a3211643a47ca82d714ee285c53a8a6f0cee223a2adc2192932070a2abc0850ca612d478d84d30aa61ae4273800e8aa71304042865309720d4471f954f21f5152e0cb9260852b0c8414a400b81960f94005454796562ca49598b2284e323ec13842e5938a0b944db436586ca2b9a256c09f0c3239ec2b886ab0d3e0fdc3da43ff80fa579a006c00d0c2d0146b1095d900a108de11b8b2a860b1a1c65b842685530aa413784a90a8e26da154c4cd04de12b42a3854b060a0aa426589b308260ffa154c9ad13960aa426589d91bce131c50689f309f6178412087e72e0e262a182c5530a96151c13784ad1366131c18243ff934626444d8867b07fd0c164d789bf134626444da83290609154e2a389c48a97151c13784ad06424eec3d5814d11d207044d789b3125e26ea195c32b1645151e10c853304dd14f62dc85c7148114d613e8a788a675c240c893ba889b1a1c03e86b1054e11321ffc3292d71001e00383fe8a5f001c3074003800e000a042c007010914b6003861c8a4f001ca594255800e0952284c0071b39140e00386a68113001c0444501800e202a27fc0070aa503be00380ee801b001c00640ff800e03fa27ec007187913d600396468117001c04544b7800e3302253c0070e2511b6003896a88d7001c43a4433800e10ca22bc0070e7911360038508847b001c11e4443800e56aa220c007232d09ae003826a8573001c15c443d800e569a213c00712311036003953a84bb001c12e4103800e040a15bc007056d101e00387d887ef001ca1343cb800e23921d5c00728b50e2600391a48693001ca2e40f7800e03da04ec00701390d16003844c8683001c8d6432d800e16c216fc0070ca10b2e34382f484df09bc0e182cb094e26da165c4cd0386270c0e1826f059626cc209932505be459426389f085bf4c4433b82df0b9a52744de42dfa2ca132c26382de85cb26fc97289b085bf27bc97289cc8597070c4e2428786362caa142c5cd293909e641b869884c716742d2861084c3054416f423b865a2a22103c9c1134659fc4c841ed8caa5cb442687ff0d76175c2a582cb0ff1070e27284c7068d06d600382ab0d4d0636272834682230294b07806b022105f60fe828482d719744d9416787ee28d20a7c14f146d04de20e84908263001c35082b8823b081c7134111a77e028c052826d004202ca080c9c11366264416e89a2815718ec0554095862e025207ec16512b103ee5268a4a807704a401d40f38bee10f2076c0331919026601e809881cf04d440740d380621c1a049c12b023900ee0f882e4800f37f401d805b000e01644af80ed0075001e01d805b00be001c04984870076016400d918f01ce034a076c67f000e098c0258049008e13fc6fa8d25290229ac6ee40e7812600ec02d805900ba017c00385a90c9a000411d89cf0175034e33f800704c6012c02384fd09fe21e4442887d1102151c99740bb89320052049c0070076098c277805f04f2024c926804b009232d405d40938cfe001c131804b008e13f427f895d12e225f40e1932e807700ec04984fd0a06034caec94f281a7034c01d8093000e193431b82b501d9034e0498aa9007700ec003800101ce024c01d80071b5e01c48db8093000e165c31b80f30dbe36bc038806d27ee00ec2d4864d140603ec06983112b6208ec1a040fb800e55e41d589ec81e7024c0038daf00e24fdc01d8001236e280c4dc40d3807624ac3938f1a8127001c2cf85970126184c0da4093800e167c27e859709fe185c2b9403b89de13c401d80fd01e611ac04980d30692503c0c884412c41034e09c80931956110c65a87b9026e063427280d281e700ec07e80fb09ca1ee413080f3068a35646879195022103ee2cb80070b3e13f407d40fd895a583c04980a5000e4f5a07dc4ff0c2e024c2b984b6807713c401d40ed841e4f82028d4d9057d00ee1438051125600ec32684fd0a0603b4aec82bf0076))))) (q (q (q (ReplayFast.packedGroup 6 0x3f6c00b82db03d6062c00940d180820d0c7ed4099808206447ed404d806e2892020c0d103b23b140268017026603b404c814d008207ac035859b218207740ab8435030a463c8628f09003e0f3c094952503b50776860859b09ce430c2228a2483b71f7486190b90389061621a80c7253606120ecd52f01d904a61e790c113fa42ea076c0990772053400b8e650b4e407c36b813308964a5c3a691b08133010400b80ed1d8a169c80f8133029a07ac03590c10252029480f8e650dae02620c2c4551f0904a61c78387071a431c85d90c3088a157a076c06f00d6166c07681af203d03b686093bf1cca07ac0ca8f8507e25512020c04101a3169c80f4041a18a01042cd84d32182055c27380d0808301042cd84b08083010486240d1944a430a020d0bd0086005c0f580411cca00b4076901f03063e1409490c101a20e0491d86ff03021ce493e8fdb2b1a03c476280af030a42da076c0411cca0ee400b81eb0266430485e804307020d9ca238fdb24fa03b4aab81b3831e3b12076c18f0a0901061dc90bd0086005c16d81eb079e430485d8387006606cc80f813301aa010407686ff20ba0f84282875d041a0804a69907f0a3e091c0cc8195210607720d9d0bd002e060c7c28129032616140764193830e1412020d0bd067600cc1c38043002e07ac037806b00e604cc06a88650dfe1e5c3ae95dd218e2afc83f81b301da0f8428294d3048e0102076c043070e00cc0f586ff0f3e239c03780730b365654b0480ed14b9010600b81eb128e07647c282cf032642da00bc06f00d601cc8528b4d0416084c83f905d218e06cc2d3901f002e076c860838b217a01041dc90c5079e42ec7d3833b069e1e6c3ca87630f3e512ca99824707c2534c2824041a182084c0ed820b20ba01ac039806f169a41fc0f5806b28123f6c0208127025a3e1409c8f348083035401880410dfe49f4ac685788717005c03580a5214a082c1098017218a431c1c583cf23ed0e2e852821303b6082c82e803100d601cc0378b4d20fe01042d3901f218203540f5838b0e121d64a91438b824e04d40968f852186554479a41db8716431a00bd0a50b4e407c10990c71cca005c0cb81911f0a3f6c0ed838b871e43020edc1eb2a8a43020e3ce65203e05fc0ba8077856642b200bc5a7203e3994105905d006201ac039806f169a41fc0d9821303d642dc00b8ec500ee06547c2407783d601ac039806f169a084c105905d20fe06cc01885a7203e399485b80171d8a0334863812700ee430ca948739097a063c7ed4077824e39940668213218e01ac039806f169a41fc10581eb0b3601dc79a817f0ad6068a03bd05d006201042cd8d95083242ec1c587090eb2071c1598888802f033483f8041218e01dc12995390e421d7ca2c81db05ae147428f8f85002e430c09a96808b4f166c22c423b84762f6a2cfc1ff0a91166e15490c48b2f0ad482e4585830e3d3a2bed563217515ee081964c8af34efc762457380fa0ada2b5caaf0e9515a684189908aaf062c7c243f1871a0e041c390c3217a42ec1f88445260114fe0ca8ec4895b03a4a10958488f72c547ab43db842e09f467243d582a229c41e286270c5e482cae485910b125c5217dc3290cf60f1490595c90b2216243c682fa850b000487d41ab898e13341ed83d50ade15c42b38543050a568404f818d035611ec34f86a509ee14fc82396170552583446a8427095906ae27b853f035609ba29fc88110e6221c6b1887889ef17342f7845725510f6e1ed83d50ace1e1cad084f104dd0f6e1ea856709de1e1a137c26f09ed0f5630c859b0a7e0f6c2e686110be20f542a9c0e129090f5630c85cd0c22166c29f83db00fa0f5495380232b6e565a29fd5a104dd14b601b8aba8a331d34395810a8a2f462c0db91bf2ce912f607882d70231026603b803d019a00b404c9294894f14b4b074417856a145a208c4df02ad0f2e33186870aba14fc22286ac878f137426383c70796131c2698bce87975c9ca8989b90dde2164901969b173d0f1e26384df17cd0d663d58a3c820b117c08243578642582a181c2a909ed0b8e209856a847300041444235a7f61ef41e3423389f215344094105a4161c143ea8ec709d613a44c49238819f04a43bd82e281530a240c4818103064d3410c84590152033c0ab84dd278a20fc0828625269a439485386950eca0ad411989e8820b4d3431283030fdd033e9e28289031206049a6821914b6060c06781051f1e305c87290e90282044c258802709ae134c1b98caf0ab2438c21c90e6820b08643f7862509ae0f2a067c0cf051206240c0934d0432116441f93c50152060c0c3807d020a201436182350962135c31287610282044c1d5802528de1eac0e7423580fa1b9409d8962820b033c144818903024d3410c8459107e4f140c187670c4a135c2588fe91f2a42ac69688d8819f0a240c48181269a086422c883f278a02a452d8183030e051ca1c80c3020a08d406789630c4a091c09d82391b623f9c7658e6d214e3e4434a84a7026254840168113082e43cc87b8721004e0d643d481fd2b7108e66e38804819f4d3403e80cf056a1044089802706ae04c428c86250471104636188051b55033e31280ce846b06240c0934d04320a2422c883f278a02a42d5818704690f2e2588bec846b4d3411a90eb1b8216fc4b182b50556) (ReplayFast.packedGroup 6 0x72602d80591b31071e2ec860a838b0f7c27441b3919e234c4658677262106c68bc86e88347177c45b4193919a22d40eb895a82ff016402e821502fe0a320c2c939030a216492392291285061647f87010cba4b249ae889a82ff012402285f104ed05662f2849c82ab176cb8541538d064dfa099c683273904a61478cb10021047e55c831b13210466012842e81db01f466b82de8133214c04c40d3a3962792068c963015f1f2481e4061881a0182056c091137d029e000820681330a3c0084055806e1132020c39509de507a01ec0e9128100c694e80108033552401b9180802f139419d8033008607e402a87a50f22577420083f501a6556c348843508f9004e29483ef2869004600990c3002e407c86084e70b3600c400990c3002e407c00c8f850b3600447ed86312181004600881b28027005c80f80191f0a049c0088ec5031e00f43a680131cca1b5c8d8401380223b1400b901f2182066400c8f85031e3f6c0788127007a1cd408c9083029642dc25e907f07e2035401f801301b238dc64189fb0732431c85d80330e1207e482e85172aed00f60088ec5031e3f6c0cc80190026166c6ca8797007a051402080d91c6e320c1cc839d277e549421990bd2176431c1dc84470676577423e905d080e02bc2b44041807a4a5c0088ec5002e407c8608199216e063c7ed80d500323e142cd8d950dae234475f8040807b1cac0088ec5002e407c0c78fdb07663cd200cc53f002300447ed803d2a9e3cd40c58f8501d2006203bc6a32aed006600c8017203e031c4a0403da182005c80f90c30032031c2cd84e7071a039c018c43502ad00660088fdb0aae005c80f90c500223f6c2cd8d95003242940e380810062430caa78f3502e642b4153807d03220004351823d2e1255e2018c0111fb6005c80f8019214a4304093859b09ce0e340078435038a1f5c399883329d23cd200cc017203e00447ed859b00620064aa790c32182049c273838d001e10d408f9291038900660088fdb00620b6c00b901f024e431479a817f005e542c39c90c10e4600f400c8834807b00f42aa812912ce15f485e401980223f6c86290c100fa029c0098d95055a389c12385f7003242f40c884990a6e04ec8ed84f480630b6c08a81912105004600b901f0026166c068824701da05547c280f100fa00440b480af00ee42b482e90a5000207dc348955905a641fc0f081e7004a1a14a9286b0802305547c28017203e049c0638159002e05547c2901f024e031c0d180d102aa3e14078807b02a6087c3a28017203e049c099832501da031c01e874b0e9a1d3c3a8927d0e661d643be80ad1bf602642f48681082a0a6c0c286810bd242943bc82b5002200c482e4185802e407c09382470026364c6c7841f20fe47540f094170eda06c482e8993105a072432b82e882b31d04a824155832e04ce00b80ed029a029c0cd80d1216e094c83f8247002652bc26f81e1044e258a076c14d002e407c0638f351f5e03b4395874d1b8503b679a8017203e04b40a68faf01da1742079c159090d03b600b901f1e6a05347d780c71b860f8479a8017203e51040a68faf01da3e14075807b014e1d2c39f8155091203cc28290c081e7166c22a84e32602152c777821c81db3cd400b814d1f5e146479a8017203e05347d780c71b85004621a83e103a6075491d801106fa0d8c19c8373217903460a68017203e031c491927d0e96034400b901f12461c8439b80ed1f0a37ec21a812724fa1d2c063803d0b36365409990a5288642b415d905d132600c4386837d030a003c23580f2830b005c80f892324fa1d2c0768f85024e4f02099c017203e248c0768f85024e49f43a580c700ee068a079c017203e430c27390c080ef005c80f816900ed03b609c8017203e248c93e874b029a031c068cf351f5e370a057c14d002e407c7848169057642b204cc12727d5005e0c18f850302061c0c48fdb1d8a42dc078801720fe094c16b80990e421cdc3af80af2a1624a409990a48133061c0c08fdb031242dc00b907f1d8a094ca908f4f2181005e00b843503063e140c08fdb01e206240c38ec5007e004c2cd809901da00a40d880f3036e2acc82e837b006242f421c90c301a232ba076c017086a166c0768185195e430a0c2c01703063e1421c90bd0b3610d4009815708c6117c0958189030e02641238ec503023f6c01f81e52af60cfc86382252aca43047328f4f005a360c390872d2b6656e4a0590a503f204ce2cb8f3481db0264123801703063e140c08fdb030e3b140c4803f00260df407690c3087242f41cb83932182431c85d8f4f0066548439095b32b7242940fc865b20ba3a2c13940ed830e004c0c08fdb1d8a0e641ca90c1217642f419d957d06d1026600981e103020624113809881a301ec1cc90c12176563419d86fa8133062485b801303ce49844b1401783023f6c0c38ec500f6060c7c280f1031242dc00b90c300c61ce439190c11e9e5634a9c9521015a42f483f824707c2347c0c08fdb03063e1407880172186018c39c8723030e3b148608f4f031242dc03d953920fe548412390c72a52505c82e40178292004c2cd8017190611148c04017830e43047a781831f0a06047ed80f1031242dc762859b1b2a42f448181930702005c13f87391e6a02bc020c4192149005e391958d2181004e04c80d10082)) (q (ReplayFast.packedGroup 6 0x4e402942d781e200fc06a9454859f031ca978ed08547433c0f881ff211a33748804261830e3b42119c511054508c62798cae845f134c0ab421f886a003a02ec21100b9080e10180508417082c0b481731df902561008095062e290450d82f1100a0c5410f8358812b08041178261046217742ec80950bb62a5c26d814e8463080411782611522179c2f48cb109c22e92117c3a502a2150429e8a4105fa286a10fc21f0bba0e940a886c113ea1e244138a2084033c7c4df41a7834e0ee410082a90971080670d9132834f26c470d8201045e1eac4dd87fd0a6608cc4d4405780ae270410089b1059e0aa40d38230859f08043d589b913620b3c4ef886d14090b3e95e916d13ce33cc40f42338d820e8c2ed85b90ffa08cc10d8986846326ec3fe89b284030804117c0571381080602b8e1b045e08040029131239626ca117c2a902ed08064dc89e108fa44c20bbc057136208040bb84cd136e27044dc9177136508064d8805709b205de4e089c51bee217440883711376173c645820680af198402b86dd02ee071e15489b882ef015c4d883a30bb6386c0bb89bb038e27141de82ce838f139433083b90dbe024409985430aba26f43b989b509a212c20bbc4e500ae19844d881770dbe0244099854324ca26ca0bbc9b11c36271427c89850b720b5c4c8867b2446071c42e82310f5a45ca02bc9b11c3616e42e78985137613e402b89c505ae05dc36d90f9045e08044c8417782ee26e41dc85cf137616544d88e1b1366499445d85430a8a0cf4b3a89bc85af23b4167c85d0593488c4c84177855219842e78e1b13760ee44d9834b02ee0d7c88b41778ac626f42a284c102ed07ae40689a280af173c4dd86610d06015c25f89b70d9e26ca02bc5cf137626144d883a30bb6386c2dc85ff13720b2436d82cf00ae3c7c0084057a676015c360821b03d626ca167ccc5051d0b2e147883f040653d2164c0970dc2024495f427f804e0dea13cd31f2bae58642f8825484e317bc2e683a9255109bea5181ae84a717fc1478167002108f61fd846e84574edc1e24057998a015a05cc08f017222948c98270832706cc038819280af0ee41158b35099a0cd4ad284e109b24984319823d166210442328057102e00041374057886a015c2a8825284df269c1fa883b244e13a2129cb7700ae2d4448b8b6c847b08ac129823d16e210d41dc854684a72cdc11592b3047b13842668b5316de08ac5f1889d16621a24ad2422b89be2ca20e2c6570cde104c171922523ca09e40e2421d85ee5bf2109c6590cf61af42c382c90eb5034e6f580d313b5082e7dc816d1e1d080633d81c683d713e41a587af0e2107763e8857683b7172c3298037089a4aea0ecc31d2595075617289c281db0a6c1794003800603b20e9c0030609072600182ca8367000c17a41a380062bb20c9c0030f4104be001812e830b000c2c9417f8006159205dc0031de1028600189ea811f000c67f408d8006307203ac0032a59017e001958080bb000c40a405b800632da02cc00318fd01460018c48809f000c418404b80062fc2015c003005501160018074803b17b42e686170c22084400e80e3051a06049d9401d853a01f4362804b0682012c00e84cd008a1f8423e404ba93209bc208839b257d01263f08000808b17b436282ff088210f422d401d808a137c00e40479f563dd42738fa8808b17b4b0b401d866617b4421830f011a24fc32094a924c21f8414e969d09c2000c028962106aa53641bc82c106a6285200ac5bb07b5000e00180150b55006e2d783f2802b21bc00a81c304320644b84401590de070c9dd8218800708ac00180590092006c022805d231e0a5c00e819100290076163886e802b09b4008804f113222e2001c0a10b5602ec365886f00b601640258049008a011c02e805f003a064c0e98015014206148a685b3096a0644047800309ba05fc18a85c31276274c1a681a3090106160508059003a21bc0e9801b0326072405d86cb009601240238003231e24ec11595790366061423a82d70a55074e437855b009621bc0238003127600740c9814d02be134c26b81d510b2074a0eac0bb10de1c049e7888d0e02455418d946526f61b420e9c97f248e17944a14193839224e2050c55b10dd00760e480bb10de012c02397250ab60c94001893b003a2604469882510b21c049e7889e803b21bc2ad80bb0d96016c02c801d0036064c05081d3096a044c38d41d3803621bc02c81930142074c05d86cb011e0c5419184270cda02ec0e48939111e224a0e9c86f092a08ac38d419390de016c02c805d00be074c11581d503264fe41a8419383aa134c43780470ab63a3405d86cb068e08ac025800312760164024801b231e0c8c40487692cee117c0c941d590de08ac2ad80bb0d96016c02c805d00be12cc9fc871a83a74534437855b2e4a072405d86cb03a61224271822b1c0624f44ab8ef9062a143a0e9c1c912ae252c192921d10ba496c2ef8677229a02ec36584d3129224f4465887f1166225c1978805090107260e484cd10de016c02c8047035e000a0e4c7e1064a02ec437833309b2137c47189071186243c18d8450817724c4a4c886f00b6016400d805d00be07240e984a9095616ac050822b01760b1a0e9c07d2d95072603e96cb00b2016c02e949900be00540e4886f00b2006c8c7822b058d) (q (ReplayFast.packedGroup 6 0x172c4df40a7815a1634053818903220daa053c0a700fa1b742e58111198a01f436e85cb137e57141908315138a26144c896db1345029eae28321014e571400080ad00fa1b742e5833502230a3c1008010815b01f436e85cb015a15d40c991b70b1a583c611940f2d5502b605695c506422a7c03e86dd0b3a16542c6811104e6064c0a7818f1845064e0ca858d2b8a0c8403e86dd0b2a16742e580ad1372053c95f8193040e4bac361828f2c1e57c488689a50ada072c13286b705be1a8c16141958b1a5714190807d0dba172c05689b9029e4afc97580110402044488689a52d32072a0c9d5c5064202b44dc814f040e00dc95f416d966614ec5ff414f80fa1b742e5858d015a57141908459107e44348998963143e1892056c07d0dba172c2ce85952b8a498437c84110d06000405692bf059611640c38eaf1ea5052631d8c38825b01f40c94125898e076a08dc14f178d043e1948520821b199c521410b84161dda031c063063100ee31c803a80c3110c03040eb85522ac2073c2a92af103762668410819f08440478296819b0af42b38c3e8187443457190de80f729245394079a63e0952039cff302da3d2a031c06306360c5c5334063945a0c745bf4053aa5e061c61140418d0e00dc358403d85a2033a01dc641056d00b61ce8abe802f29f425940138026005c0669034802f004c0c38ed1019643e2009c041219e00ec00b90fd0026117c944803d1da213940298f97005a3d0c07494ff002206040c480631fd60f0c8754041805a005c00996b5007643f422f90f9071a4a240298f971e8603a401782db0546208c020401380a63e5c0168f4301d20494087801721fa014c7cb8073087243c421a90f9071a00b47a18125005e00fc6e0872f247601e486784ad03e207ec0ff9063211a42b488081b70a622374009823307da0964196407980a63e5c01f802d1e8600bc092801721fa43e41c6872f247601cc21c90f1086a00ec94484e529fe00440fe81ef05ad01ce00b90fd00a63e5c0168f4301d201cc06e872880e7014c7cb802d1b363d0a01ec03b002e061c944403b802e00ec21a81c7005a003c1548ded126500ee00b90fd00a63e5c0168f4301d200eca60803b002e43f40298f97005a3d0c07490ff0f620aa48e5403b802e43f41c690f8802f014c7cb802d1e86049400b84e5007640d4066803d0a32069201ec017007600b4154899a807713cc00bc12d002e43e40168f431fd600ec81a80d515ed00ee7f5801721f200b47a1803b12663b9c834403b9fd6014c7cb802d1e8603a4092810d27861ca493e873f030e062476890eb00f600ec1938d2a8077032ca904017a1f211740298f97005a3d0c01d807306fa0e641ca839d21de43c4212842921fe030c419950b086a10ec23e803d002e06740298f971b7e36ec0ab818909d643ac16a87f2802f00b481a8079220243c487790f900a63e5c0168f43024a00bc01f80e7211a145c83181f9002e10fa073c02f007e07cc72f40c3a20243e40298f97005a3d0c092802f0e6a1ce4395803d0a92167c0fe90cf215a53fc0858079824e1aa201ec0d50196098481a403ba1f2014c7cb802d1e8603a4092802f007e00f40a48caf090e10d4348811b0e761ce43c08079219e00ec84682030022035c0fd923b0702562c878407980a63e5c0168f43024a00bc01f804f0d56004488080d7071e1c0a005c381001500f603c8feb005a00f405ec127133500f687c903501aa00f203cd035005a3d0c87c80d501f901060c490ea807b014c7cb802d007a3d0a016d0f901ce01040298f97032a3fac10f80c301c6036c06f80111da239c401682cf21fa04ac1c6824507c20f94878930121de01e439a8739252e1c8c503953104f6548203cc0e7032a3fac10f80c30082038c00880db1da2037c738802d059e43f41c6824507c201b41f290f106e600a40298f9700d603c403180792a4254d412381e1211901e6020821f01be39c407381951fd6030c071801101b63b4401682cf21fa0e3412283e107ca43c498090ef077601b41b9833900f21c8438f8799252e02f4075955f08be003a122c0531f2e03c49f387210e6e56e412281fd03de43c416bd10123264232167c041043e01b40738230843f01040a0943321fe039c1548156832b575402040e7808203ac07390f108a601040a08dc10ae5039e02980e706c222bc87f88012556380a075c4f121fd01060ca80eb00824a244dc412780fa049a0cac2a921fd03ae07582a92b8a070a075c0eb025b01f487f8127aaf2126453e40eb80823fac81a90ff0552014c7cb90fd21f24a2410f8630808340d40298f97007e37040a280eb0226553c21990ff004e1244223848309de0104aa0847d220239548778691080e03340198efb219d03ae07584ef21fd03ae4dc90ff206a03340a280531f2e049c01f954f00823fac87880e708fe1adc1be839d21de43e48808033002e418c15a90cf03fe3efc75f82d72a8a42b487582d31ce2154c12f908c81cf37042238432819b03341678e7080a7060c1719289032a062c7f5903500a63b4407390f105ca3d0c09680eb21f23464ac640e7827e0b8c27280e7072a11fa172c0e7295d0b8e02981c68547433c0fb82a2838f071c87f42a38546418a073d03501ce031c0ca8ed081cf112487e845521e20e0c81a843500a6131c94480e680a7) (ReplayFast.packedGroup 6 0x1fac92d925f10fe369c4de83150be61a2440b8015137d05d60ba8415091a1fac92f89a3130a23bc4c84175838e10d4021845b02b313844e241478d86198434382de826f0f1c5964125965e2cca046c043038e12c202bc1c70c49010e0468057008601f426981251712174c25596bd19160c542158a36824b08bc02b84d70086134c5cd83fb011a17642dc83a3175a2b34911885d0f5a0ef4ad18bc280af010c09284d3178d010e092804300ae26fa031c45f09d5015e046813700ae051cb1e81250086198403185e514822cccb8f8ad6828f04dc0218125045e0234952885d0f5a29049208b90826f010c09284d71749010e02b866100865af409b808d045e135c1908b250a9e2c9a021c435011a135c0ac822f07f604dc04686792466217c382885d10221edc3d685d90d7a135c0d38147074645bc92088df085a0f041e89471077a06840cf804306c605f412489f51765051e0928b23040a0c841ab8f31051e28c405483ea826f02341178679246621648aa885d0f5a135c09b8147034e5c840ba9241158d05d60468679246621648aa814709ae04dc0d397211591051e09b8435011a135c0a3815984262e120a3c125026e135c0e38625034e023411786792466217c382885d10221eb45ca96f309da2e1c47c88fd08ce118c0d085b907a251c49b3917302fa05d44824137828e04dc26b8a32828f04dc02b86612d7a0c5404684d710322b2209bc137045e02342a78a34826f08bc02b86612d7a0c5404688190a9e2b2a02bc1472d52071c02b80a7000202a424c81370d51015eb548125011a1b9c26b8057135d051e046822f028e0fd42f28679086a213c0d84147838e135c09296a9045e10d423e8a230c4a44c2092c22f011a135c0ac8d091bce12ac0928147170a2e1c5c48b8f254a117c0ee885a828f135c046822f02b2342425581250ca60c546f38147048a0934519424587ea0e8c122840928f22ed212ac1c7000105660a382f1045e023437381c702b109365d185df1592108cae691571bf109161d185e50d7a26d45e28a3722e213ec10d85c722fd051ea4c89a3011a52641228b3509ae2c942f2822f164e518c0ce8146848b135ca4c8b25045e023468484ab024a2c9c5918409165102360e3808d08220912117c1c7045d09160e3808d17cd08de8c08472811b023426c89c4846b30b422f8c3684670a9c055408d8466134c0e384d9179a01f4b5e8315075a12ac2e98bbd011a3424000408d88be322c59c8a470436135c5d58bff07f616ec27487f50fe61fc440887d122aa05542bb8cb117f217dc56e878f011908ce26c8b9709ae2ef42698bab179a117c2498a46845b1a0c40d422b8c861a8c16040ff827e03fa114c1591bd5087e11b8bda843313745944213838e2e7c5cc88df1735084612b898c841f059c5db420d89c226c2006c5f10019082e04a8b32840f19f41b241cb900a072a102c15f1645080e08d8010840317e48ed41bf85624cf40df41ff853a1a720a5c14b0d5612120fcc07d054e0b7a0f7c43719621c7408d405780ae27520e0c54d0cae479c66c85b510720a640e087c52cc20b12098c3dd07a901862fd8060824f2a5c90e8a8f22924e7c376922915222a4c33c8a83231a2a1a03bc07711f607e203bc1ff00ee0a743648127062216941318937037204c415f412783fe0a740f7940f00d208544e7407780ee07fcaa7812680ef049c0ff829d03de01f4364830d062211b42198077057e06e4a3f84470dea1a3a093c29d0606049c95f89b904020c4471f8229254d080609392bf060626e4ad7899e824f07fc14e81ef024e0ad41ff412786060a74100812706210806a4c829d057e088c13181b90aa6144c4588303097107fe14e82c5058207bc0ff83110b4a088c0dc9621040107fe14e82c5058207bc0ff91af2bda58842d281b9040324dc177407780ee0b7a0ffc30903f107ee2f683330df107e614e89ce83e7138c22d87e083df083c2c541eb828a06120edc8050025072e1918012838b07ac4e24159907a300c17c815909364c440e2848e82b30be4601820702b208b40ed817309a60ff20e2c20702b30be4601883d0bfe072c24d841303de0bec0a888c1117a2b640ac848d23961f940e2961315a507be2098b351572196410991cb23ca1d5c16c822a839701f40f78315039507be17c8c0309a60ff423e884f050a12ac195840903b7135c3f441cbad7a0a220e3c2a9014d05ce32e931d0cf24a940e3885925721c040b99382838f1f0c3e39145109a4c5a0d6c1fb05cd022e112808b04d609ca0d5cf331e4e0934748405f841a017a0d3c1a7135d06362e683d8828f086404241438552021202cc4c709ca063414a8652809f0aa418181ad0356050c1818147011e34240e3820f00b2098c0c38189009e3cb46e8404f8606098c02792e72b6e09da0e3c303028e06de04786188357060418141438606050c04f81ab098e04c4332811328ee3414013835d0c32013c1cf84cb06f5016625182050d0a016409641a58c36559477c4063862a5af40314195813e13da0c9c329053619ec11a41778cf210548f288470da615fc2c192f0829f40e47b68439206d00c61478030815b01bc03885071225029e05680a72b8a0c8410c40ad8b1a26bc05695c502ee0c5419089851346086c0a789c50bb2573c4c8414f8992029a056c07d0dba)))) (q (q (ReplayFast.packedGroup 6 0x2940538045038e2f8400a804317aa2ccc52083170436248449284cf2a5e02c4548820b012a09ec1e78bb714123f047538ff71fea067c12783870cbe11c2058ca09002a01140e38a41062e24844928be100862f541238fc11fee29ec009819f0002102c3488cc5006e3ff45ff814b05f631bc7f140a5802a02940828151011e03f4a978109038e2cb40588b390bb2005419283c50dde2ae43ea84210cf62c8c5938413162e2c9426e8673261e2ca2084c1c7165a02c459c952f0336045455c867b24462c9c42d8b170fa22c9490c8218820b005405280fd008628e459582cd0026043c662810881fb011400a8043086e054405fc535144d029605280a68163331427084df166a2c941d88b28814b0054047952f1412029402281c71d4e3fdc54080bf129e0fec0588edd04fa093c2708a2707aa291a05fcff70c023a9c5048015038e091c0588a3b165a104418b8be72e3e2b42058cff71f8201f400a8043038e29ec0cf83fb01621c843be8017073a00540e386c3000211ac34886ab26ea265a052c08f002a54bc0228043038e10dc51c890d12122f3c123828105063f047538ff7033e0fec20193de811f03f402280150086023c26780bf1481023e0478015058e0acc0e3811702a202fc0828a47014a0002082c1c71476041400a4117811e00541638315008628e408b810982122f6a04ac045008610dc04a8a3081fb005424881c7144e010c0228b3304fa29e400a82c70b762cac596807d0d860acc08b800101fa1a1421986b0822f0acc052810f84aa0052084d6db159d03f600a8b39008a2ccc55c922308422c8c2e9807d166203f43438109021e150c09284170d65043e11e84dd1649042634386c3086503f659881c7167201145998043165252bc634876b131e2c941d0832527ea17ec6b98605172a2c9a076c045002a010c0e3841114762cb45f08bcf17ce0c5c0a8810f15a102fe00a82c709220aec1fc40a580fa071c0488430811f124400a40799c0a2682032c6c3014a463c2e9840c8073011436185752c1e038406785d304f21ad407d8038808b0114348801500ca17b42e581c700f20424303864300021a7203cc0450d22071c042801480cb01143488015038e0004042818103124d341144045802a071c02285cb00fa000436f40458d86005403280450bda01e404b8683025a194c25b804300fa172c3f084fd058d01160e380430ca6019404e8045011e138a04ec687006e04b2022c0650086071c2718045013a588205cc1c70086138a032c0bf00d2194c1908d0900fa172c02181c7096200641198065017246dc08b92570c3239ec46a814709c502e603481c70ca600640368de70172064405789630be205fcb8d4065838e02fc0328be6817301a468481c7008612c4329801900da172c07681390566010435a84e30172495a076cd09002a010c0e382c7032a138c07e8146817f01a4329807d0b96005402186c30bda025c34187e109fa0fdc28d8457058d023e6848043038e4aa4258406582b2194c1908d090dce01f42e58043038e1b0c04784e30d0e03ec01b81f905da1ab4096920d0836113c2b788d5096203b408b80b90a36131403240b982fe2c0ca5b408f9bce172c2f784dd013a023c95484d504e1023e0468d08808b172c6ef85ef038e1b0c0978045011e1ad4309814908d6384a04ecd090b96010c0e386c3017e02e4034809d02e902e66ef85ef02fe02e47834175896219cc515817882b3071c00a808502b22cd4190818103124d320acc1c717c6010c5eb801505f62b62082c2fb144103f62e580150d86113c163952f079a066c006833681db010cb2680ee802b26144d980fd0cc203b42e980150dbe26d419084df0209045e8db8581267d041607e80ed038e174c33086df002a26d401b81c501f60ac417686870d860ae44dc8105236e5b0c0c48274820b02bc0cb8047188e2b1207ec015136a35844e081750a4a482c42f8df701fa2712080c28f040503f626f8015136903b60e380430962029a05bc4b110a900560e38043136e005419289b9016e49844de867d01da27042328365041903b61929709134633146c040b7802a0c94b8481c480bb0f5c3e98608802b010c00a89b68073071c11b4015838e26e400a803901da49e44d780fd138a0f143ea81c7138a19e44dc9279135e1b0c4d98829048245f41d089b106c217bc27b92ff255205e41f984c32c4202dc02e40fd8fc2007408040ed81fa01f43f5925f102e0c5419089a301da264201cc01501fa071c4dc89bf0072069c4d7927924160f140ac40fd930a086c10b89a31aca4b4c4c64039937e105400a843513221a04082920b0e0a1f2c3ea86810ba6071c20a89b913663b1c245824108be45f490c814d074226c427584e906c204540ce84050336130c07e952f016e00e40d441058ba6071c03e86bf13721e2c42083c5138a041418a822d1366270406981c122ee479c16e8671137626c42a189a3137a073418f410581da5c244d140159366071c4dc8175002a0f1490587d50cf245f4292882906c226c41d08105137e0664b914105838e26e400a867902ea0f1490588290b12478442e876f0742164429289b10faa45f41b0921926f22614082932d022e130c2e8821082eb010c4db4015808626dc0ba89c5029a4eec03e8985082a268c2708335136226344c892430fce) (ReplayFast.packedGroup 6 0x2c89b4033806601b4118403389e653da005d28f0066415408186870192061c06b839722563b94005913281af038c0d940c9820604ac21a80112266035c0c3818103123b947fd910d049e5a3c33a40338206045434384350d6a1ab4457914720aa061c0c08105025600fc89d91211dca3fec00883910066032407881fd2d45041627294fe820704140819055226e1a4421a92bf226603541c686cc820b060c7d641039f5a040c2638dea8207060c95f40fd9d923e3c87390e30016439200ac01503b503ee00a81d481df00540e14009802a0022075c01501d503b600a8e0281cf00541a340e5802a306a068c0151e59033e00a920e8197005419140b9802a2c6a05bc01515b502ce00a8b088163005454a40af802a30d2054c0151425029e00a89f6814b00544e140a1802a282a04bc01513ad025600a84b2812700545fb4091802a2bba047c015166d023600a8ba8811700545e54087802a3012041c015189d01e600a8bfc80cf005425c4065802a302a030c0151855012e00a84b48057012c11381a306260ed41db82a50055002e21c800a80b700540734057802a4a9c0418f2c808b05040f54043802a201201dc8fb01064a9a005c00b28ae20ba01cc015177500c600a8bd8805f00540e5401b802a2ca418d8bca802f00c400ac1c70086005405b8243002b006c0c48017008a00540e3801b08b220fc01784df0302010c01c816d099e3f4a01cc039002e011400a81c70036116441f802f09be03b426e8181008600ec5d58bdb07f605447ea403b8072005c0228015038e006c22c883f005e137c07684dd0086018485883d52cf100e6022801b005e137c07684dd033a010c5998b2516560f2459c4017805e071c0228137003600bc0e3801500721a1c0c38181008a116441f807d0d8600ec00b826d00ae07940109565075606f200bc03b003600bc00a84df007213740228043196210dc1ea83c514f2482c00b8147081e490c5924017803600bc0e3801500721a1c0c3818108b2296c327829f03c2005c0d9806701be092a02bc02f0036071c01c8687030e015c0228459107e1b0c13681df067e089402d800306de005c37e403b808a00540e3801b08b220fc0c3802f09be00e44b1826d03a2010c10f813b0d0e137452d807d0d86005c0d986df1b8e03ec11986ad03f20ac42a1840f007658acb8d85d500ca2ce40a88515091901960228061166219dc29191d710b648cc2c740618086087c00d819d008a108c1e4816c80af060c00d403b80b602cc0f0402f8036071c52d8caf003600ec04b81c70086138c0c18189030e06040228459107e01f4361802f00c201944b1826d1bae287c55980570a6e03da032c015038e050422c8a5b00ea011441f8fef1cea05bc87382b304cd01860e3801b08b200ec0c480970086138c022883f00fa1b0c1d58685156601e402281c70036116441f801080af17ec6eb827301162acc110836d005500be00d81c7030600ec0c480970086138c0c38181008a116441f8a5b0d8601949e2956501be4c7c02b85d3004600840309439071246fc4b18911005e01e600a81c70036055c022811b08be010c21b803b012e32c403c813116b500be7e98f7f1e5e41e475e90af2162428401781f11f0e032c0494079808a059c22f811a80cb006c00a8189030201940de801b038e00ec04b815700f2117c59385bd177901e65e68acd06522ca2032c01b038e005401d8189012e010c27181870302011422c883f00fa17d44b1826d1bae52b4559405781be019201dc01b0073071c00a807d00024aac054401b808a071c01d80430072006c270807d0322137c930822d00ae11740488bc7174a2f541038bf280af00e402180150076064400d8cc50d061be42ca807d045a1b0c0818163010e0114147857b01ca054c09982ed056602840778e210036138402b401b814e006c046406780fa1b0c35681b50d61006e01c801b01ea549401d82b30d6a010c2d0807d0d621a146a18163010e03b4022940f0aea01e200dc0ed0076010c01c85a100fa071c3618067003654bcad792a30af601ac342918103ca01e60c8826d01a1006e00a829100ce006c0218039027a1b6c01d80af012a01e455e807d0d86023c05286a30a1102be0218250814b0524161918b0172130c0c885af2ba1023e01c803b00fa010c361869f0206023c0b1409581da00e40a68045002a010c1478963066e07bc29c408f8086071c361806109c5006e36d806701da00ec0218039027a168402281c70466063c0c884e3015e258c03c85fb011e1ad4161811d2e2255c400d8208811f17ec02282eb29622acc13b95ff0b5e0ddc2614079807600e403e80430d861a141d740678d86023401d8687011e01f40e380430db612c411986ad007213d426e810302c6021c2bd843501da04f402280ef2ae6062c1a283cb0bfa091c033801500f211ec27381711d09023603e92ab0119023e01d8017814e01f402181c7006e005a01dc015038e000401d4057808a015a01cc08f007201f400a92ab2c1e124201dc07d0086071c5534039838e0054000803b011e005401c82c68077011404795ff038e1b0c159803b021e11ac0a9403b811e071c00a800105660abc02295ff038e15d4147807d00861b0c01d80a708d61b6c35886b50d0a033c27185fb09aa12c201dc6c30076051a047c011011e)) (q (ReplayFast.packedGroup 6 0x4e403f80770076052c00d8963066e053a03fca7b251205a424883fb25c612bc057807f01b2582c06040838286000400983fb14f611a40b4905280db135c269849509320184363806c80e3044c1fb868504fd01b603e801d010601b403883970d5a1a141bd8023004e044c16392a707c605e2041c07d003a0de434286b1014a0ae435440738296051c0a9406180ea134c52d8caf02ae007426c8181030e125426b818900e60fec030800101f5018652d8caf003a055c0ce80a9015e0184b7e8c2d019e4ca404140a9884e59dc02e8685286e1d1c48540738306062426b8187030201d42698a5b195e0eb4054809101a6059c0aa94352772007426c896300e6032c07e40a98312296c657801d0d8e53fc05c80a90002005205cc0ab0d6a0b0c09281b902d901d61d6944d004e00940c48141035e036c26b845914b601d48db801d00fa1b1c1d584d302ae136405c868503ca02340be8091027655ca046c26d07f6242c5cd808d043a2a8205cc01d015200ba030c85910be1c0438284eb00c601842528b46815f2d240578ae5017230da088c061198e211c8a29233046903ee2348a9a814b01f411982de803b029407d89b5003a19e408881b7136d044626b801d130a26c42e281b1254903ee07d84d3136d03ee00e81b7003a19ec4c8401d805e271407d801d135e13644db8857136503ee01780fb065e044207dc0a501f626d40178049138a19e408895ed062a05ac67c40fb8366137c07d41b7a62226ca0d9c0a509a227142db82c903632164380945f136503ee26e80fa834f3ef404841a384d206ec0f1406180c2117c057419f81960b020c9cf9921223b4c85885a321a1063631a863d0d6102fe04a8ffa811f06340c9808f033e096c2db83250252004405f805d04fa2884a4f88590e02517c12940bf84b602fc008419f865e00ba0cacb2711222ca2047c193002e0cbc047419385e200ba0c6c049005d01e630f8078809317fc02440178bfe005a064c0c900f1034e0698078813317fc04c404f809e01e2082c10500f100ee01d8078813b027403c405980b201e20bfc1f300f105f60c6807880ef01dc03c4143828601e20bcc1b700f1048e091807882ef065403c40ad8bfe02b20bac26300f104462ff8110819b033403c412d825a01e20b8c26f00f103ee2ff80fa825317fc094401d803a01e2006c00d00f105be144807882db14bc03c4085810a01e20b3c8fb00f1058e2ff855882b3341403c4155981201e20a9c61500f105462808078829713fc03c41498b0201e2072c5ff01c9051e0bf8078827b4aa403c413b9cf601e201ac03500f104de4758078826b110403c4133887a01e2098c5ff2b7d04be3aa807882571f8403c409f813e01e2093c5ff2bad04962b38078823b158403c411b851601e208bc60d00f104562f88078821f17bc03c41018bda01e2078c5eb00f1038e2e6807881bb15c403c40c78ade01e2058c61700f1028630880788123186403c405d80ba024430f80b1152e26340638847228a049c50d831d01422a1c2698a6904764d3c54240c7816226349e78a1a81430174048861f152e02c40bb92a5246a2a22048c05d131a02440508a968123263407780c7064a0a7402e80dd061601dc47d80e301210376000898c815302a40af80012699031e4c680b10dce2a4c50d865503b2476409340a1803a041202ec04900f2263454b80b100ba0874543405d931a02c450d831d00f2012454b85d909a629a4544867b23990126024805d051d012605084e109b24ecc02440a189c21364024818f01e10126024898d020203740248a8900f216dc02488ab114e2a0c2ed83a707f602843d987f110420f9c1f484e909da05546d184df0706031c09a817d070a2a1a080c0b10093133426f824709c201e40808049002e00444a78edd1092083a084c0e104f10416077823880af56bc02b40f186620802024c0490cd101e65db807901e204145ff810917aa135c2698ba5178e05cc4df410980f204141df8bfe820b01e427084d9174a2f544bb85c5148103c65f080ef137d017602e921681af0a7415f40d38bd6585a064c05d03f5019620083fb00c900ae0af802a81371aac04d40b98636064a026c04d268902ce055839d0291025e8c080968153139425d80e6814f109c06540a1a4061c0434d9242812f2894146405180e201a423b81c8809f013c35582eb08f2014430c409191f60a4c131405d899a0126345815701921a24024805d0122267426c84e11332081c4ca409180920174510868309b20004064868909c2004c18e80b90166081c048405d80920324341846515b1012602e809700921a0c32180a70131012604b805d0092032434486830c86028408880a7812a12649d340a18002004c18e8a3f03da290204bc4d900ba0074025405d8d061a2c02e800108fa034c89b405d8dea1a2434186432d3a0c2ca54830d031607a403d93d70026060498f94e900ee25ec088404989c2136437a86f301921a2434180490302035c000830701e202a405080a7012e0e9c02e40d78c86035a078c001015202840538097131a21fc8e8860880931bd432193a7002e012418640d7ad3a01dc00b404980920292064c68b019213345e040c98d161a0c32180c9150e5a7427280d681931a2c51b80c909b213845df86211735035e00089b481931a2c045400b806e) (q (ReplayFast.packedGroup 6 0x37408e802b00523caa015c00503ce05446a1402989a6135c00284d90332009c76181a30296079a013cac9016e2b2c56e817315990096008800500261ad40a1401f83ce04640f44019800a13640a5831129a60cdc5a14017812a0042009c01101d605048db80132d3e025400286c7036a0242009c01329e206240c381830022025422c8a5b000a038c0a091b700fa004436384d909a60eb400483d9289a0eac013802506b604dc90a868f0246064c01a896305764d32009c06700230044009814101be03bc0d7401381de00440028013002e006401484e302ee007a014c01f0d8e457c320846d0572560a00fc41d002100660028084802f001404280050d0e027c02883f68027001408086c5002203240428013081a038c065816e80271a0c00281010d8a028c00280e3002603840584013800a10cc0964011984603bc0088141236e00140a481708023308c07781410022014c002810502de044c159818300fa001401380f90026137434380370a5a22a408e804c80270acc1578005031204ac03e84e30066043c0098a5b07e60ddca9f811d0d65004e2d7831301950046002818902de00ac065400b91923932002c0ef000a0004017960b0092005c0948461013100160028157003e1904323807d0062004c005806700320acc158852700225b0c88480610129004616383cf024e0f8c6e980110d56101448a880314f6011c80290531e2e058401f81f5020d0066018801f000a3094ac1839d08da32bc00c82c68017193c0058c252b0611b478e8e2300be0b0a005c2b31e3a5b0c711400580fa004c00280ed00820acc005401f803e1a1c0538012803f007c01c8029295e05048db8013056600c455b402980fa004c02b8039003e0acc01986b10d0a1ad40a091b7295e055c18a869100c650d4008803d0052138a01ed131031200f2014c07502c600a411f80c4807b449c7d4910721b210e40d64039803e004c159807d00aa00e401e806389ae025201cc63d0072063201ec06300aa015c0098157003e0acca5782bb007a01f4018869105be019427183d3079e0024a1f911b20ae3ea482890d920de02b401f81a103ee01c4725837f224d019627180091289018e0338055803e52bc018808f00a6066a00fc01f00aa00c41634055803e00f4018805529421bac71182e10691015604780310026032c0c380a8803f00c4009801f01be018a00fc055003300c4009952f011e066c09f8121003e00648c74063811e4c7c06840558062015435a812707c50156a97803d1192055c02b807d00624afc04a86c709ae0b7c28186850586389c0478131011a374a01ec013055e190c3248031014a00f478e942b1c4500f600986490c860294157803100aa374c04a80090079015603e8013054e01040598cae807b135c6ed40318062016c02a81812d5600f404d95af034d00f6018805b0322062c3488f591f5a443486f80e9007901560c0805b00aa4afc0ab40558062004c0028055012a002e21a869100163d64081913701d21ec41c6913280af012402b403180260accaa780572b06029c343866d062a01240318cc7010e022c0a6891b02be00c2031c049029a211c915914502be48cc5e68ec717b5015e0658012809b42041ba83970d6500e6a9280950d8e03da016c6b9021a38e2009c04d00260054a74808f2699006e36382b8802700b40328013012a4152009c02d00d2004c03680cf09a6055c00d96fd10be1c14031803906360652016c069002601b4067804d00f600b408f80b6805b01a4009816900da01f4026813900ca134c03f8fe31ec60b441698ff31f9e0cdc12f8057150205148c0802c80ff0644061818f168501ee0b4807b1236006c028940f017d01ee143803080db013409c960b01ae505c036808f00f501b600980b7063a2882034c04d00fa1a0c362843308610196032804d028206bc06d91b70026023c021890b04da0172032c065011e004c02191af2c162542032c04d0282199402b80330d0e0fdc0768dfe80af02ac35886b50a1a0afa026c01300ca060405e804d1df2019c77c80090c550136026818100ad0196047934d0085015e04a8932809b02544cd402980ca0392004c0230a16008c03084d9001a023c0118495093200bc9a68427053a089c9dc8019009a1a1426b88c700ba079410a80091215003607186c7075a00a402b807709a64604034806d1686003419b406d80fa04e411580fe80d3038c00e83ad0d8e54bc12e81a90d6e0d4202bc0370052038c3638499075a135c02b800d012d015e00c83ad00ae05f41cc80f3027e00245a1402981c61254363807d0932007409e809101620d2434f8115053a10cc4b183370216253401b94d301fe2d0a011c4d9003a018424c84d309ae055c041806d092a1b1c03f8315014a19b4342802900460fec088905280531a4400e891501aa139c0bd813905660aec83890dd22522bc40fb83811c95008e26c801d00c2126426984d702ae020c363849500fe02943428023058e00ec01480af032e0342014c6a102120242011c0e3075a04e415982bb0d6a00d406380dd015e0f641ad8023004e00a408981e500d20304b3b80ca81831b1c0608b4301a6426c0b640d38fee3e2a057c7f70d6a0eb4363803b029605b43a394d31f1501fe269815700c2126453d84d9003a135c041806d251212443548169079e) (ReplayFast.packedGroup 5 0x74005800501de0214001800102b60a7403e800b000a01dc1838301000e074c04e8041006e01ac0ac81bf022a046c05a40078016000c00280ef0002057c3648077060e05fc099804b01ce4afc0058003000a03bc000815f0d9201dc183817f026656ec025954f00165aaa001c001000603d400681128007002400780ef000e01f400080050302064400180cb02de038c0088013022a043c4b184e30e921a1c2bd4013801201f4000800509ea1a840504011800a027c0044003801e03bc000818b031e06440c08009000e003400286c702ba127c5a184a100221a8c04d81f90006236c0b78fb700e6258a008c0ef001e134c00081810322062c0c78b4301960612007c009000200140c8812a800f002400380ab033d001e0658001000e003c0c08c1e801f0b04150864f001a0004040964d017612847db9518801b0024002806f05da032c066800100b6002417680cb028a01f421880ef00a20112004c009001706040004009800a03bc042400780b600060068007058e00440008014800f004400080150012004c0088005000e01e406540098022003407080cb053a231c00c40078012004ca978011001a005c12380cb053a003c01b86870016007c15680070035007e004802100260044065800f0d0e109c20784d300020344192800500b213743d3400f800a004c0048059001e007c010c005257e026c048401f8022005c065829d000203441238009001a54bc1619417032e006e00681ab108a059440e40178022032cb3b805c801300340088013002e001402c952f0002032c14e8079118e017404a806709a6135c0048135001e03c400f801b163e038400c401b801a1c5401381d717462ed45fc8bc502e6024a00bc00500b24f14ab296c3079e008409780cb08b2073c626401380220004009801583120342009c013001a3c72009c00502850046000935300290006002803b000200341634001800200342d785a50b5a1674008801301960014111859902cd004e2d785a50b5a16740028011002653fc0b34013800a11640664011800a02c402784f301710006009801700020034711400180220aa400040199c260a32008c011269a005200bc0df263d004e002803b001a00140a1871a80230014008818901090046006802b002207fc1548ef880231334015800d066e010c11282a90349003600882a900220014009814301d6005c36384d709a652bc00682b30556006c0da816f0d46008c0ba8019005900360088067002e001426c80110026050c006801709a652bc0088013004a002400280e309a6003c24b86c7005205b408b84a7011200b45a1802b85fe032a014c0050286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33430 : (runProg 6 (evenMask 217) (s33430,get4 s33430 0) p33430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6011 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h90 h91 h96 h104 h106 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33430 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,Z7400,(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R Z4890 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2044,(R (R Z5650 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2869,(R (R Z6710 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z206 65),(R Z4032 u78 78),(R Z7582 u104 104),(R u65 Z206 65)⟩,⟨Z1195,(R (R Z5235 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2291 u106 106),Z5814,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3015 57),(R (R Z6870 u46 46) u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4433 u32 32) u96 96),(R (R Z7768 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1476,(R Z5478 u91 91),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6130,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,Z7063,Z3331,Z3331⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4708,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u4 Z1825 4),Z5583,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3586,Z7230,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,Z7434,(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2131 u106 106),Z5695,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2917 57),Z6740,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4184 u86 86),Z7634,(R Z277 u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5267,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u111 Z2336 111),Z5846,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3087,(R Z6926 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4453 u32 32) u96 96),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R u90 Z1533 90),(R Z5508 u91 91),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2634,(R Z6218 u46 46),Z2634,Z2634⟩,⟨Z3385,Z7095,Z3385,Z3385⟩⟩,⟨⟨Z773,(R (R Z4812 u78 78) u91 91),Z773,Z773⟩,⟨Z1871,(R (R Z5602 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R Z6518 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3645,(R Z7272 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3863,(R Z7462 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R (R (R Z5123 u32 32) u86 86) u96 96),Z1100,Z1100⟩,⟨Z2213,Z5734,Z2213,Z2213⟩,⟨(R u121 Z2937 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z330,(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R (R Z7677 u64 64) u104 104) u128 128),Z330⟩,⟨(R u90 Z1337 90),(R Z5427 u91 91),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z5966,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6977,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4531,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),Z5525,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z6292 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3443,(R Z7133 u46 46),Z3443,Z3443⟩⟩,⟨⟨Z864,(R (R (R Z4835 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨Z1947,(R (R Z5618 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u53 Z2760 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3696,(R (R Z7306 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R Z7527 u46 46),(R u68 Z164 68)⟩,⟨Z1163,(R Z5173 u86 86),Z1163,Z1163⟩,⟨Z2245,(R Z5772 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2973 121),(R Z6823 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4370 u32 32) u96 96),(R (R Z7732 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5451 u91 91),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R (R Z6028 u64 64) u128 128),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R Z3207 u128 128),(R (R (R Z7026 u64 64) u104 104) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z645,Z4611,Z645,Z645⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨Z2697,Z6358,Z2697,Z2697⟩,⟨Z3503,(R Z7184 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4863 u78 78) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1977,(R (R Z5634 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R Z6654 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3733,(R Z7349 u46 46),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,Z7413,(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z4895 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2053,Z5657,Z2053,Z2053⟩,⟨(R Z2881 u64 64),Z6719,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4130 u86 86) u91 91),Z7592,(R u65 Z213 65)⟩,⟨Z1215,(R (R Z5239 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨(R u121 Z3036 121),(R (R Z6883 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z453,(R (R Z4437 u32 32) u96 96),(R Z7787 u46 46),Z453⟩,⟨Z1487,(R Z5486 u91 91),Z1487,Z1487⟩,⟨Z2581,Z6150,Z2581,Z2581⟩,⟨Z3351,Z7070,Z3351,Z3351⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4764 u78 78) u86 86),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u4 Z1833 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R Z6470 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3594,Z7243,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z7439,(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R Z5107 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2156,(R Z5714 u106 106),Z2156,Z2156⟩,⟨(R u57 Z2922 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z291,(R (R Z4202 u32 32) u96 96),Z7647,Z291⟩,⟨(R u90 Z1316 90),Z5288,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2377,Z5852,Z2377,Z2377⟩,⟨Z3094,Z6934,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4458 u32 32) u96 96),(R (R Z7826 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1566,(R (R Z5512 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2645,Z6234,Z2645,Z2645⟩,⟨Z3412,(R (R Z7106 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4816 u78 78) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1900 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z6534,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3672,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,Z7469,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1132,(R Z5134 u86 86),Z1132,Z1132⟩,⟨(R u111 Z2222 111),Z5744,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2941 121),Z6784,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4330 u91 91) u106 106),(R Z7691 u104 104),(R u4 Z340 4)⟩,⟨Z1342,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1342,Z1342⟩,⟨(R u111 Z2435 111),Z5982,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6992,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4556 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1726,Z5533,Z1726,Z1726⟩,⟨Z2670,Z6310,Z2670,Z2670⟩,⟨Z3458,(R Z7141 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R Z888 u26 26),(R Z4842 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1955,(R (R Z5622 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u117 Z2780 117),Z6582,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3712,(R Z7326 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7540 u104 104),(R u68 Z168 68)⟩,⟨Z1167,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1167,Z1167⟩,⟨Z2254,(R Z5783 u106 106),Z2254,Z2254⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z6838 u64 64) u128 128),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4398,(R Z7737 u46 46),(R u1 Z389 1)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5457 u91 91),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6050,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7038,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z655,Z4663,Z655,Z655⟩,⟨Z1788,Z5558,Z1788,Z1788⟩,⟨Z2704,Z6394,Z2704,Z2704⟩,⟨Z3531,Z7191,Z3531,Z3531⟩⟩,⟨⟨(R Z969 u91 91),(R Z4868 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2001 u47 47),(R (R Z5638 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2822 53),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3739,(R Z7358 u46 46),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R (R Z7422 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z4899 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2086 57),(R Z5669 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2906 u104 104) u128 128),Z6732,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z225,(R (R (R Z4138 u32 32) u86 86) u96 96),(R Z7599 u104 104),Z225⟩,⟨(R Z1231 u86 86),(R (R Z5243 u32 32) u96 96),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2320 u46 46),Z5834,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3052,(R Z6897 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4441 u32 32) u96 96),Z7801,(R Z466 u26 26)⟩,⟨Z1498,(R Z5492 u91 91),Z1498,Z1498⟩,⟨Z2599,(R (R Z6168 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3357,(R Z7076 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u4 Z1838 4),(R (R Z5594 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3613,(R Z7251 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R Z7447 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R (R (R Z5115 u32 32) u86 86) u96 96),Z1079,Z1079⟩,⟨(R Z2161 u46 46),Z5721,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2929 57),Z6766,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4214 u106 106),(R Z7654 u104 104),(R Z306 u15 15)⟩,⟨(R u90 Z1325 90),Z5297,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5861,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3101 u128 128),Z6941,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4464 u32 32) u96 96),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u4 Z561 4)⟩,⟨Z1594,(R (R Z5516 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2649,Z6250,Z2649,Z2649⟩,⟨Z3418,(R Z7112 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z811,(R (R (R Z4827 u32 32) u78 78) u96 96),Z811,Z811⟩,⟨(R u117 Z1909 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),(R Z6548 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3680,Z7294,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3878,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u4 Z146 4)⟩,⟨Z1141,(R (R Z5148 u86 86) u106 106),Z1141,Z1141⟩,⟨Z2230,(R Z5753 u106 106),Z2230,Z2230⟩,⟨(R u121 Z2945 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4346 u91 91),(R Z7699 u104 104),(R u4 Z347 4)⟩,⟨Z1347,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2439 111),Z6002,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7000 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z609,(R Z4572 u106 106),Z609,Z609⟩,⟨Z1736,Z5538,Z1736,Z1736⟩,⟨Z2681,Z6330,Z2681,Z2681⟩,⟨Z3472,(R (R Z7157 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z917,(R Z4853 u78 78),Z917,Z917⟩,⟨Z1969,(R (R Z5626 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u117 Z2785 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3719,Z7333,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4004 u78 78),(R (R Z7560 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1178,(R Z5218 u91 91),Z1178,Z1178⟩,⟨Z2268,Z5791,Z2268,Z2268⟩,⟨(R u57 Z3001 57),(R (R Z6847 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4422 u32 32) u96 96),(R (R Z7753 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1447,(R Z5463 u91 91),Z1447,Z1447⟩,⟨(R u111 Z2484 111),(R Z6086 u46 46),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R Z3237 u47 47),(R Z7049 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z663,Z4680,Z663,Z663⟩,⟨Z1808,Z5564,Z1808,Z1808⟩,⟨Z2710,Z6414,Z2710,Z2710⟩,⟨Z3546,Z7197,Z3546,Z3546⟩⟩,⟨⟨(R u4 Z978 4),(R Z4873 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u111 Z2021 111),(R (R Z5642 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2836 117),Z6682,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3759,(R Z7366 u46 46),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R Z7428 u104 104),(R u65 Z23 65)⟩,⟨(R u53 Z1030 53),(R Z5059 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u121 Z2123 121),Z5687,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6736,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z250,(R Z4156 u86 86),(R (R Z7617 u64 64) u128 128),Z250⟩,⟨Z1235,Z5259,Z1235,Z1235⟩,⟨(R u111 Z2325 111),Z5839,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R Z3075 u64 64),Z6907,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4446 u32 32) u96 96),(R Z7806 u104 104),(R Z514 u15 15)⟩,⟨Z1509,(R Z5500 u91 91),Z1509,Z1509⟩,⟨Z2610,Z6194,Z2610,Z2610⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4805 u78 78) u91 91),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u68 Z1859 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6498,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3635,(R Z7259 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3859,Z7456,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R (R Z5119 u32 32) u86 86) u96 96),Z1093,Z1093⟩,⟨Z2198,Z5728,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z6770,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z317,Z4240,Z7662,Z317⟩,⟨(R u90 Z1330 90),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5867,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3105,(R Z6967 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4468 u32 32) u96 96),(R (R Z7848 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1659,(R (R Z5520 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2660,Z6274,Z2660,Z2660⟩,⟨Z3427,(R Z7124 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z6562,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3689,Z7298,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,Z7492,(R u68 Z160 68)⟩,⟨Z1156,(R (R Z5156 u86 86) u106 106),Z1156,Z1156⟩,⟨Z2235,(R Z5767 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2949 57),Z6809,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4359 u91 91),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u68 Z361 68)⟩,⟨Z1363,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1363,Z1363⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6011,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3203,(R (R Z7008 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z638 79),Z4599,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1761,(R Z5544 u106 106),Z1761,Z1761⟩,⟨Z2692,(R (R Z6346 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3489,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z938,(R Z4858 u78 78),Z938,Z938⟩,⟨(R Z1973 u104 104),(R (R Z5630 u32 32) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2808 53),(R Z6638 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3726,(R Z7339 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4016 u78 78),Z7569,(R u1 Z180 1)⟩,⟨Z1182,(R (R Z5222 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2285,Z5798,Z2285,Z2285⟩,⟨(R u57 Z3011 57),(R (R Z6855 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u65 Z422 65)⟩,⟨Z1472,(R Z5473 u91 91),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6106,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3259 u128 128),Z7057,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z676 u46 46),Z4692,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1816,Z5570,Z1816,Z1816⟩,⟨Z2716,(R Z6426 u104 104),Z2716,Z2716⟩,⟨Z3577,Z7220,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z986 4),(R Z4883 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2036,(R (R Z5646 u32 32) u96 96),Z2036,Z2036⟩,⟨(R u117 Z2847 117),(R Z6694 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3763,(R (R Z7391 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3782,Z7403,(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R Z4891 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2047,(R (R Z5651 u32 32) u96 96),Z2047,Z2047⟩,⟨Z2871,(R (R Z6712 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z207 65),(R Z4039 u78 78),Z7586,(R u65 Z207 65)⟩,⟨Z1198,(R (R Z5236 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2292 u106 106),Z5815,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3026 121),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4434 u32 32) u96 96),(R Z7770 u104 104),(R u65 Z431 65)⟩,⟨Z1478,(R Z5479 u91 91),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6134,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3333,(R Z7064 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4726,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u4 Z1827 4),Z5585,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z6450,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3589,Z7231,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,Z7436,(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R Z5095 u86 86) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2138,Z5699,Z2138,Z2138⟩,⟨(R u57 Z2918 57),(R Z6742 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4194 u91 91),Z7641,(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1279 121),Z5277,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,Z5848,Z2339,Z2339⟩,⟨Z3088,Z6927,Z3088,Z3088⟩⟩,⟨⟨Z546,(R (R Z4454 u32 32) u96 96),(R (R Z7817 u64 64) u128 128),Z546⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5509 u32 32) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2635,Z6226,Z2635,Z2635⟩,⟨Z3386,Z7098,Z3386,Z3386⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u53 Z1874 53),(R (R Z5603 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),Z6526,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3647,Z7273,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,Z7463,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R (R Z5124 u32 32) u86 86) u96 96),Z1101,Z1101⟩,⟨(R u111 Z2216 111),Z5736,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2938 121),Z6780,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z7681 u64 64) u128 128),Z334⟩,⟨(R u90 Z1338 90),(R Z5428 u91 91),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u111 Z2432 111),Z5970,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6978 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4536,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,Z5528,Z1706,Z1706⟩,⟨Z2666,Z6298,Z2666,Z2666⟩,⟨Z3451,(R (R Z7136 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z877,(R (R (R Z4836 u32 32) u78 78) u96 96),Z877,Z877⟩,⟨(R Z1948 u46 46),(R (R Z5619 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2761 53),Z6570,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3707,Z7309,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3963,(R (R Z7530 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1164,(R Z5176 u86 86),Z1164,Z1164⟩,⟨Z2247,(R Z5773 u106 106),Z2247,Z2247⟩,⟨(R u121 Z2974 121),(R Z6825 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4372 u32 32) u96 96),Z7734,(R u68 Z377 68)⟩,⟨(R (R Z1417 u26 26) u32 32),(R (R Z5454 u91 91) u106 106),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R u111 Z2448 111),Z6030,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3208 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4616,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1770,Z5553,Z1770,Z1770⟩,⟨Z2700,Z6374,Z2700,Z2700⟩,⟨Z3505,(R (R Z7187 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z966,(R (R Z4864 u78 78) u106 106),Z966,Z966⟩,⟨Z1978,(R (R Z5635 u32 32) u96 96),Z1978,Z1978⟩,⟨(R u53 Z2819 53),(R (R Z6658 u46 46) u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3735,(R (R Z7352 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R Z7417 u104 104),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z4896 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2055,Z5661,Z2055,Z2055⟩,⟨(R Z2883 u64 64),Z6722,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4134 u86 86),(R Z7593 u46 46),(R u65 Z214 65)⟩,⟨Z1218,(R (R Z5240 u32 32) u96 96),Z1218,Z1218⟩,⟨(R (R Z2316 u46 46) u47 47),Z5825,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 Z3037 121),Z6888,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4438 u32 32) u96 96),(R (R Z7790 u64 64) u128 128),(R Z461 u26 26)⟩,⟨Z1495,(R Z5487 u91 91),Z1495,Z1495⟩,⟨Z2582,(R Z6154 u46 46),Z2582,Z2582⟩,⟨Z3352,Z7071,Z3352,Z3352⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4767 u78 78) u86 86),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u4 Z1834 4),(R (R Z5590 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R Z6478 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3595,(R Z7244 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z7440 u46 46),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R Z5108 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2157 u46 46),(R Z5715 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2926 57),(R Z6760 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4203 u32 32) u96 96),(R Z7648 u46 46),(R Z302 u15 15)⟩,⟨(R u90 Z1317 90),Z5290,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2382,Z5856,Z2382,Z2382⟩,⟨Z3098,Z6935,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4459 u32 32) u96 96),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1568,(R (R Z5513 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2646,Z6238,Z2646,Z2646⟩,⟨Z3413,Z7107,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z791 79),(R Z4822 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u117 Z1903 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z6536,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3674,(R (R Z7286 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R Z5140 u86 86),Z1134,Z1134⟩,⟨Z2224,Z5748,Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R Z6787 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4332 u91 91) u106 106),Z7692,(R u4 Z341 4)⟩,⟨Z1343,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1343,Z1343⟩,⟨(R u111 (R u79 Z2436 79) 111),Z5986,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3158,(R Z6995 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z592 68),(R Z4560 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1729,Z5534,Z1729,Z1729⟩,⟨Z2671,Z6314,Z2671,Z2671⟩,⟨Z3469,(R (R Z7144 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z890 u26 26),(R Z4848 u78 78),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1957,(R (R Z5623 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u117 Z2781 117),(R Z6586 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3713,Z7327,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7541,(R u68 Z169 68)⟩,⟨Z1174,(R Z5214 u91 91),Z1174,Z1174⟩,⟨Z2264,(R Z5786 u106 106),Z2264,Z2264⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6839,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4406,(R (R Z7740 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u90 Z1435 90),(R Z5460 u91 91),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6054,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),Z7042,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,Z4674,Z657,Z657⟩,⟨Z1799,Z5560,Z1799,Z1799⟩,⟨Z2706,(R (R Z6398 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3536,Z7192,Z3536,Z3536⟩⟩,⟨⟨Z970,(R Z4870 u78 78),Z970,Z970⟩,⟨(R Z2003 u47 47),(R (R Z5639 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2833 117),(R (R (R Z6671 u64 64) u104 104) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3741,(R (R Z7361 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,Z7423,(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R Z4901 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2089 57),(R Z5671 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2907 u128 128),Z6733,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z228,(R (R (R Z4140 u32 32) u86 86) u96 96),Z7600,Z228⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5244 u32 32) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2321 u47 47),Z5836,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3072,(R (R Z6900 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4442 u32 32) u96 96),(R (R Z7802 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1499,(R Z5493 u91 91),Z1499,Z1499⟩,⟨Z2602,Z6170,Z2602,Z2602⟩,⟨Z3359,Z7077,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4801 u78 78) u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1848 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3620,Z7252,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,(R Z7449 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R (R Z5116 u32 32) u86 86) u96 96),Z1087,Z1087⟩,⟨(R Z2162 u46 46),Z5722,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2930 121),Z6767,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z310,(R Z4216 u106 106),Z7655,Z310⟩,⟨(R u90 Z1326 90),Z5303,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5864,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3102,(R Z6942 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4465 u32 32) u96 96),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u4 Z563 4)⟩,⟨(R u79 Z1595 79),(R (R Z5517 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2656,Z6254,Z2656,Z2656⟩,⟨Z3422,(R Z7114 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1913 117),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z6550,Z2753,Z2753⟩,⟨Z3682,Z7295,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3879,(R (R Z7482 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1146,(R (R Z5149 u86 86) u106 106),Z1146,Z1146⟩,⟨(R u111 Z2232 111),(R Z5758 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z2946,(R Z6800 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z351 4),(R Z4352 u91 91),Z7700,(R u4 Z351 4)⟩,⟨Z1349,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1349,Z1349⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6006 u104 104),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7003 u104 104),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4578 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1744,Z5539,Z1744,Z1744⟩,⟨Z2689,(R Z6334 u46 46),Z2689,Z2689⟩,⟨Z3473,(R (R Z7159 u46 46) u104 104),Z3473,Z3473⟩⟩,⟨⟨Z922,(R Z4854 u78 78),Z922,Z922⟩,⟨Z1970,(R (R Z5627 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u117 Z2787 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3721,Z7334,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4008 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1179,(R Z5219 u91 91),Z1179,Z1179⟩,⟨Z2274,Z5792,Z2274,Z2274⟩,⟨(R u57 Z3002 57),(R Z6850 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4425 u32 32) u96 96),(R Z7754 u104 104),(R u65 Z415 65)⟩,⟨Z1469,(R (R Z5464 u91 91) u106 106),Z1469,Z1469⟩,⟨(R u111 Z2487 111),Z6094,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R u111 Z3254 111),(R (R Z7052 u64 64) u128 128),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z664,Z4682,Z664,Z664⟩,⟨Z1813,Z5565,Z1813,Z1813⟩,⟨Z2713,Z6416,Z2713,Z2713⟩,⟨Z3547,(R Z7198 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z980 4),(R Z4875 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2026 u104 104),(R (R Z5643 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2843 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3760,(R (R Z7369 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3809,Z7429,(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5060 u32 32) u86 86) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2125 121),Z5691,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2911 u104 104) u128 128),Z6737,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z251,(R Z4160 u86 86),(R (R Z7619 u46 46) u104 104),Z251⟩,⟨(R u57 Z1248 57),Z5261,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2328,Z5841,Z2328,Z2328⟩,⟨Z3076,(R (R Z6916 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4449 u32 32) u96 96),(R (R (R Z7807 u64 64) u104 104) u128 128),(R Z515 u15 15)⟩,⟨Z1510,(R Z5501 u91 91),Z1510,Z1510⟩,⟨Z2611,Z6206,Z2611,Z2611⟩,⟨Z3380,Z7087,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4807 u78 78) u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1860 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z6506,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3639,Z7260,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3860,(R Z7457 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1097,(R (R (R Z5120 u32 32) u86 86) u96 96),Z1097,Z1097⟩,⟨Z2209,Z5731,Z2209,Z2209⟩,⟨(R u121 Z2934 121),(R Z6773 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4314 u91 91),(R (R Z7666 u64 64) u128 128),(R u79 Z321 79)⟩,⟨(R u90 Z1331 90),(R Z5420 u91 91),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u111 Z2428 111),Z5954,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6970 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4494,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),Z5521,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,(R Z6278 u46 46),Z2661,Z2661⟩,⟨Z3428,(R (R Z7127 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1937,Z1937⟩,⟨(R u53 Z2757 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3691,(R Z7301 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,Z7503,(R u68 Z161 68)⟩,⟨Z1157,(R Z5162 u86 86),Z1157,Z1157⟩,⟨Z2239,(R Z5768 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2951 57),(R Z6814 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4366 u91 91),(R Z7723 u46 46),(R u68 Z365 68)⟩,⟨Z1394,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1394,Z1394⟩,⟨(R u111 Z2444 111),(R Z6014 u46 46),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3204,(R (R Z7015 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u79 Z639 79),Z4604,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1762 u106 106),(R Z5547 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2693,(R (R Z6348 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3491,(R (R Z7172 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z940,(R (R Z4859 u78 78) u106 106),Z940,Z940⟩,⟨(R Z1974 u104 104),(R (R Z5631 u32 32) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2809 53),Z6646,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3727,(R (R Z7342 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4020 u78 78),(R Z7574 u46 46),(R u1 Z186 1)⟩,⟨Z1183,Z5224,Z1183,Z1183⟩,⟨Z2287,Z5800,Z2287,Z2287⟩,⟨(R u57 Z3012 57),(R Z6859 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7759 u46 46),(R u65 Z424 65)⟩,⟨Z1473,(R Z5474 u91 91),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6110,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,Z7058,Z3319,Z3319⟩⟩,⟨⟨(R Z677 u46 46),Z4694,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1817,Z5571,Z1817,Z1817⟩,⟨Z2717,(R Z6434 u46 46),Z2717,Z2717⟩,⟨Z3581,(R Z7221 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z987 4),(R Z4884 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2038,(R (R Z5647 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u117 Z2848 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3775,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R (R Z7410 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z4893 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2050,(R (R Z5652 u32 32) u96 96),Z2050,Z2050⟩,⟨Z2878,Z6716,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z208 65),(R Z4040 u78 78),(R (R Z7587 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2293,Z5816,Z2293,Z2293⟩,⟨(R u121 Z3027 121),(R (R Z6877 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z436,(R (R Z4435 u32 32) u96 96),(R Z7785 u104 104),Z436⟩,⟨Z1479,(R Z5484 u91 91),Z1479,Z1479⟩,⟨Z2560,Z6142,Z2560,Z2560⟩,⟨Z3337,(R (R Z7067 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1828 4),(R (R Z5587 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z6454,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3591,(R (R Z7237 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,Z7437,(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R (R Z5101 u86 86) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2145,(R Z5708 u106 106),Z2145,Z2145⟩,⟨(R u57 Z2920 57),Z6743,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4198,(R (R Z7642 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),Z5281,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,Z5849,Z2346,Z2346⟩,⟨Z3092,(R Z6928 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4455 u32 32) u96 96),(R Z7821 u104 104),(R u4 Z548 4)⟩,⟨Z1553,(R (R Z5510 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2639,(R (R Z6230 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3388,(R Z7101 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z780 u15 15),(R Z4814 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u53 Z1879 53),(R (R Z5604 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3651,(R (R Z7277 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R (R Z7467 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1102,(R (R (R Z5125 u32 32) u86 86) u96 96),Z1102,Z1102⟩,⟨(R u111 Z2220 111),Z5737,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2939 121),Z6781,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4322 u91 91),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u90 Z1339 90),(R Z5429 u91 91),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u111 Z2433 111),Z5974,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4548,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨Z2667,Z6302,Z2667,Z2667⟩,⟨Z3454,(R Z7139 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1949 u46 46),(R (R Z5620 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2762 53),(R Z6578 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3708,(R (R Z7319 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3990 u78 78) u91 91),(R Z7533 u104 104),(R u68 Z166 68)⟩,⟨Z1165,(R Z5177 u86 86),Z1165,Z1165⟩,⟨Z2248,(R Z5775 u106 106),Z2248,Z2248⟩,⟨(R u121 (R u90 Z2976 90) 121),(R (R Z6828 u64 64) u128 128),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4374,(R Z7735 u104 104),(R Z384 u104 104)⟩,⟨(R Z1418 u26 26),(R Z5455 u91 91),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2454,Z6042,Z2454,Z2454⟩,⟨Z3209,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z653,Z4620,Z653,Z653⟩,⟨Z1782,Z5555,Z1782,Z1782⟩,⟨Z2701,(R Z6378 u104 104),Z2701,Z2701⟩,⟨Z3527,Z7189,Z3527,Z3527⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4865 u78 78) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1984,(R (R Z5636 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R Z6666 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3737,Z7353,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,Z7418,(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z4897 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2056,Z5662,Z2056,Z2056⟩,⟨Z2892,(R Z6725 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z218 65),(R Z4136 u86 86),(R (R Z7596 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5241 u32 32) u96 96),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5829,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 Z3039 121),Z6889,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z462,(R (R Z4439 u32 32) u96 96),(R (R (R Z7793 u46 46) u64 64) u128 128),Z462⟩,⟨Z1496,(R Z5489 u91 91),Z1496,Z1496⟩,⟨Z2583,Z6162,Z2583,Z2583⟩,⟨Z3353,Z7072,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1836 4),(R (R Z5591 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z6486,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3596,(R (R Z7247 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1077,(R Z5111 u86 86),Z1077,Z1077⟩,⟨(R Z2158 u46 46),(R Z5716 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2927 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4204 u32 32) u96 96),(R (R Z7651 u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R u90 Z1319 90),Z5291,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2388,Z5859,Z2388,Z2388⟩,⟨(R Z3099 u128 128),Z6936,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4461 u32 32) u96 96),(R (R Z7832 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1571,(R (R Z5514 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2647,Z6242,Z2647,Z2647⟩,⟨Z3415,Z7108,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z793 79),(R Z4825 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u117 Z1905 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),Z6538,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3675,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3876,(R Z7474 u104 104),(R u4 Z144 4)⟩,⟨Z1135,(R Z5141 u86 86),Z1135,Z1135⟩,⟨(R u111 Z2226 111),Z5749,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2943 121),Z6788,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4336 u91 91),(R Z7693 u46 46),(R u4 Z345 4)⟩,⟨Z1344,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1344,Z1344⟩,⟨(R u111 (R u79 Z2437 79) 111),Z5990,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6996,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z599,(R Z4566 u106 106),Z599,Z599⟩,⟨Z1734,Z5535,Z1734,Z1734⟩,⟨Z2677,Z6322,Z2677,Z2677⟩,⟨Z3470,(R (R Z7151 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u90 Z899 90),(R Z4850 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1959,(R (R Z5624 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u117 Z2782 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3715,(R Z7328 u46 46),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7551 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1176,(R Z5215 u91 91),Z1176,Z1176⟩,⟨Z2266,(R Z5787 u106 106),Z2266,Z2266⟩,⟨Z2999,(R Z6842 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z395 1),Z4410,(R Z7742 u104 104),(R u1 Z395 1)⟩,⟨(R u90 Z1436 90),(R Z5461 u91 91),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6078 u104 104),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7047 u104 104),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z658,Z4676,Z658,Z658⟩,⟨Z1803,Z5562,Z1803,Z1803⟩,⟨Z2707,Z6402,Z2707,Z2707⟩,⟨Z3539,Z7193,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z973 4),(R Z4871 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u111 Z2014 111),(R (R Z5640 u32 32) u96 96),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2834 117),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3756,(R Z7364 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,Z7424,(R u65 Z21 65)⟩,⟨Z1023,(R Z4902 u78 78),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5676,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2908 u104 104),Z6734,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z248,(R Z4144 u86 86),(R Z7601 u46 46),Z248⟩,⟨(R Z1233 u96 96),(R (R Z5245 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2322 111),Z5837,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R Z3073 u64 64),Z6901,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4444 u32 32) u96 96),(R Z7803 u104 104),Z493⟩,⟨Z1500,(R Z5496 u91 91),Z1500,Z1500⟩,⟨Z2607,Z6174,Z2607,Z2607⟩,⟨Z3372,(R Z7078 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4802 u78 78) u91 91),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u68 Z1853 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3632,(R Z7253 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R (R Z7452 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106),Z1088,Z1088⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R u121 Z2931 121),Z6768,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z315 79),Z4220,(R Z7656 u46 46),(R u79 Z315 79)⟩,⟨(R u90 Z1328 90),Z5305,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2398 u78 78),Z5865,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3103 u128 128),(R (R Z6945 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4466 u32 32) u96 96),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u4 Z564 4)⟩,⟨(R u79 Z1599 79),(R (R Z5518 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2657,Z6266,Z2657,Z2657⟩,⟨Z3424,(R (R Z7117 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1914 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),(R Z6554 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3683,Z7296,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1151,(R (R Z5150 u86 86) u106 106),Z1151,Z1151⟩,⟨(R u111 Z2233 111),(R Z5759 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2947 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4354 u91 91),(R (R Z7704 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1353,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1353,Z1353⟩,⟨(R u111 Z2441 111),Z6009,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R Z3183 u46 46),Z7004,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4579 u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1750,Z5541,Z1750,Z1750⟩,⟨Z2690,Z6342,Z2690,Z2690⟩,⟨Z3475,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3475,Z3475⟩⟩,⟨⟨Z928,(R Z4855 u78 78),Z928,Z928⟩,⟨(R Z1971 u104 104),(R (R Z5628 u32 32) u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2806,(R Z6630 u104 104),Z2806,Z2806⟩,⟨Z3722,(R Z7337 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4010 u78 78) u106 106),(R (R Z7566 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1180,(R Z5220 u91 91),Z1180,Z1180⟩,⟨Z2276,Z5794,Z2276,Z2276⟩,⟨(R u57 Z3003 57),Z6851,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4426 u32 32) u96 96),(R (R Z7755 u46 46) u104 104),(R u65 Z418 65)⟩,⟨Z1470,(R (R Z5466 u91 91) u106 106),Z1470,Z1470⟩,⟨Z2493,(R (R Z6098 u64 64) u128 128),Z2493,Z2493⟩,⟨(R u111 Z3256 111),Z7053,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z666,Z4683,Z666,Z666⟩,⟨Z1814,Z5566,Z1814,Z1814⟩,⟨Z2714,Z6418,Z2714,Z2714⟩,⟨Z3550,(R (R Z7201 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z982 4),(R Z4877 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2032,(R (R Z5644 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u117 Z2844 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3761,(R (R Z7376 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7430 u46 46),(R u65 Z25 65)⟩,⟨(R u53 Z1033 53),(R Z5072 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),Z6738,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4166 u86 86),(R (R (R Z7622 u64 64) u104 104) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5265,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2330,Z5842,Z2330,Z2330⟩,⟨(R Z3078 u64 64),Z6919,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z517,(R (R Z4450 u32 32) u96 96),Z7810,Z517⟩,⟨Z1520,(R Z5504 u91 91),Z1520,Z1520⟩,⟨Z2613,(R Z6210 u104 104),Z2613,Z2613⟩,⟨Z3382,(R Z7091 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z758,(R (R Z4808 u78 78) u91 91),Z758,Z758⟩,⟨(R u68 Z1864 68),(R (R Z5600 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z6510 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3641,(R (R Z7264 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R (R Z7460 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R (R Z5121 u32 32) u86 86) u96 96),Z1098,Z1098⟩,⟨(R Z2210 u47 47),Z5732,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2935 121),Z6774,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z323,(R (R (R Z4317 u32 32) u91 91) u96 96),(R (R Z7672 u64 64) u128 128),Z323⟩,⟨(R u90 Z1335 90),(R Z5422 u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u111 Z2429 111),Z5958,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6973,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4516 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),Z5523,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z6286,Z2662,Z2662⟩,⟨Z3430,Z7128,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u46 46),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3692,Z7302,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R (R Z7511 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1158,(R Z5166 u86 86),Z1158,Z1158⟩,⟨Z2242,(R Z5769 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2952 57),Z6819,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4368 u91 91),(R (R Z7726 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1403,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1403,Z1403⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6022,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R Z3205 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z640 79),Z4608,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1763 u106 106),(R Z5550 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2694,Z6350,Z2694,Z2694⟩,⟨Z3498,(R Z7182 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z942,(R (R Z4861 u78 78) u106 106),Z942,Z942⟩,⟨Z1975,(R (R Z5632 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u53 Z2810 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3729,(R Z7347 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4028 u78 78),Z7576,(R u1 Z193 1)⟩,⟨Z1186,Z5228,Z1186,Z1186⟩,⟨(R Z2289 u106 106),Z5801,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3013 57),(R (R Z6862 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4431 u32 32) u96 96) u106 106),(R (R Z7762 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1474,(R Z5476 u91 91),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6122,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3321,Z7059,Z3321,Z3321⟩⟩,⟨⟨(R Z678 u46 46),Z4696,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1818,Z5576,Z1818,Z1818⟩,⟨Z2718,Z6442,Z2718,Z2718⟩,⟨Z3583,(R (R Z7226 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z989 4),(R Z4885 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2040,(R (R Z5648 u32 32) u96 96),Z2040,Z2040⟩,⟨Z2857,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2857,Z2857⟩,⟨Z3776,(R (R Z7397 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3786,Z7411,(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z4894 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2052,Z5654,Z2052,Z2052⟩,⟨(R Z2880 u64 64),Z6718,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4048 u78 78),(R Z7591 u104 104),(R u65 Z212 65)⟩,⟨(R Z1207 u32 32),(R (R Z5238 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2294 u106 106),Z5819,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3028 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z440,(R (R Z4436 u32 32) u96 96),(R (R (R Z7786 u64 64) u104 104) u128 128),Z440⟩,⟨Z1481,(R Z5485 u91 91),Z1481,Z1481⟩,⟨Z2576,(R Z6146 u104 104),Z2576,Z2576⟩,⟨Z3341,Z7069,Z3341,Z3341⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u4 Z1831 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z6458,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3593,(R Z7242 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7438 u104 104),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5102 u32 32) u86 86) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2151,(R Z5709 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2921 57),(R Z6744 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,(R (R Z4201 u32 32) u96 96),(R Z7646 u104 104),Z281⟩,⟨(R u90 Z1315 90),Z5282,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2376,Z5851,Z2376,Z2376⟩,⟨Z3093,(R (R Z6931 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4457 u32 32) u96 96),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u4 Z551 4)⟩,⟨Z1564,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1564,Z1564⟩,⟨Z2644,(R (R Z6232 u64 64) u128 128),Z2644,Z2644⟩,⟨Z3390,(R Z7103 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4815 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u53 Z1885 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3671,(R (R Z7279 u46 46) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R Z7468 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R (R (R Z5126 u32 32) u86 86) u96 96),Z1129,Z1129⟩,⟨(R u111 Z2221 111),Z5740,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2940 121),Z6783,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4328 u91 91),(R (R Z7687 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u90 Z1340 90),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z5978,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4552,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1724,(R Z5532 u106 106),Z1724,Z1724⟩,⟨Z2668,Z6306,Z2668,Z2668⟩,⟨Z3456,Z7140,Z3456,Z3456⟩⟩,⟨⟨Z887,(R Z4838 u78 78),Z887,Z887⟩,⟨(R Z1950 u46 46),(R (R Z5621 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2763 53),Z6581,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3710,Z7323,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3994 u78 78),(R (R Z7538 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1166,(R Z5188 u86 86),Z1166,Z1166⟩,⟨Z2249,(R Z5779 u106 106),Z2249,Z2249⟩,⟨(R u121 Z2977 121),(R Z6835 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z387,(R Z4382 u106 106),Z7736,Z387⟩,⟨(R Z1419 u32 32),(R Z5456 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2472,Z6046,Z2472,Z2472⟩,⟨Z3211,(R (R Z7036 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z654,Z4630,Z654,Z654⟩,⟨Z1787,Z5556,Z1787,Z1787⟩,⟨Z2703,(R Z6386 u46 46),Z2703,Z2703⟩,⟨Z3530,Z7190,Z3530,Z3530⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4867 u78 78) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1998 u47 47),(R (R Z5637 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2821 53),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3738,(R Z7356 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R Z7419 u46 46),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R Z4898 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2083,(R Z5663 u106 106),Z2083,Z2083⟩,⟨Z2898,(R (R Z6730 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4137 u32 32) u86 86) u96 96),Z7597,(R u65 Z219 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5242 u32 32) u96 96),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5833,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3050 u91 91),Z6892,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4440 u32 32) u96 96),(R Z7797 u104 104),(R Z464 u26 26)⟩,⟨Z1497,(R Z5490 u91 91),Z1497,Z1497⟩,⟨Z2585,(R (R Z6166 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3355,Z7073,Z3355,Z3355⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4773 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u4 Z1837 4),(R (R Z5593 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3603,Z7248,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,Z7444,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1078,(R Z5114 u86 86),Z1078,Z1078⟩,⟨(R Z2159 u46 46),Z5717,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2928 57),Z6764,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z304,Z4206,Z7653,Z304⟩,⟨(R u90 Z1320 90),Z5294,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2395 u106 106),Z5860,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3100 u128 128),(R Z6940 u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4462 u32 32) u96 96),(R Z7835 u104 104),(R u4 Z560 4)⟩,⟨(R u79 Z1593 79),(R (R Z5515 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2648,Z6246,Z2648,Z2648⟩,⟨Z3417,Z7109,Z3417,Z3417⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u117 Z1907 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),(R Z6546 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3677,(R (R Z7292 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3877,(R (R Z7475 u46 46) u104 104),(R u4 Z145 4)⟩,⟨Z1137,(R Z5147 u86 86),Z1137,Z1137⟩,⟨(R u111 Z2228 111),Z5752,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2944 121),(R Z6789 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4340 u91 91),(R (R Z7696 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1346,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1346,Z1346⟩,⟨(R u111 Z2438 111),Z5994,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R Z3180 u64 64),(R Z6997 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z606,(R Z4567 u106 106),Z606,Z606⟩,⟨Z1735,Z5536,Z1735,Z1735⟩,⟨Z2680,(R Z6326 u104 104),Z2680,Z2680⟩,⟨Z3471,(R Z7154 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R Z913 u86 86),(R Z4852 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1968,(R (R Z5625 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u117 Z2784 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3718,(R (R Z7331 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u68 Z171 68)⟩,⟨Z1177,(R Z5217 u91 91),Z1177,Z1177⟩,⟨Z2267,Z5790,Z2267,Z2267⟩,⟨(R u57 Z3000 57),(R Z6844 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4421 u32 32) u96 96),(R (R Z7747 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5462 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u111 Z2481 111),Z6082,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7048,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z660,Z4679,Z660,Z660⟩,⟨Z1805,Z5563,Z1805,Z1805⟩,⟨Z2709,Z6410,Z2709,Z2709⟩,⟨Z3540,Z7195,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z976 4),(R Z4872 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u111 Z2020 111),(R (R Z5641 u32 32) u96 96),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2835 117),(R Z6674 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3758,Z7365,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,Z7425,(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R (R Z5058 u86 86) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2121 121),Z5677,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6735,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z249,(R (R Z4152 u86 86) u106 106),(R (R Z7604 u64 64) u128 128),Z249⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u111 Z2323 111),Z5838,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R Z3074 u64 64),Z6902,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z503,(R (R Z4445 u32 32) u96 96),(R (R Z7804 u46 46) u104 104),Z503⟩,⟨Z1508,(R Z5498 u91 91),Z1508,Z1508⟩,⟨Z2608,Z6182,Z2608,Z2608⟩,⟨Z3373,(R (R Z7081 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u68 Z1854 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z6494,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3633,(R (R Z7256 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3858,Z7454,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R (R (R Z5118 u32 32) u86 86) u96 96),Z1090,Z1090⟩,⟨Z2191,Z5724,Z2191,Z2191⟩,⟨(R u121 Z2932 121),Z6769,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z316 79),Z4236,(R (R Z7659 u64 64) u128 128),(R u79 Z316 79)⟩,⟨(R u90 Z1329 90),Z5312,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5866,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4467 u32 32) u96 96),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5519 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2659,(R Z6270 u104 104),Z2659,Z2659⟩,⟨Z3425,(R Z7122 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1917 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),(R Z6556 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3684,Z7297,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3881,(R (R Z7488 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1153,(R (R Z5154 u86 86) u106 106),Z1153,Z1153⟩,⟨(R u111 Z2234 111),(R Z5760 u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z2948 57),Z6806,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4358 u91 91),(R (R Z7719 u46 46) u104 104),(R u4 Z353 4)⟩,⟨Z1358,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1358,Z1358⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6010,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7005 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4588 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1760 u106 106),(R Z5542 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2691,(R (R Z6345 u64 64) u128 128),Z2691,Z2691⟩,⟨Z3488,(R (R Z7166 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z935,(R Z4857 u78 78),Z935,Z935⟩,⟨(R Z1972 u104 104),(R (R Z5629 u32 32) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2807 53),Z6634,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3725,Z7338,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4012 u78 78) u106 106),Z7567,(R u1 Z176 1)⟩,⟨Z1181,(R Z5221 u91 91),Z1181,Z1181⟩,⟨Z2278,Z5797,Z2278,Z2278⟩,⟨(R u57 Z3010 57),(R Z6852 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4428 u32 32) u96 96),(R Z7757 u104 104),(R u65 Z421 65)⟩,⟨Z1471,(R (R Z5469 u91 91) u106 106),Z1471,Z1471⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z6100 u64 64) u128 128),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨(R u111 Z3257 111),Z7055,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z669,Z4690,Z669,Z669⟩,⟨Z1815,Z5568,Z1815,Z1815⟩,⟨Z2715,Z6422,Z2715,Z2715⟩,⟨Z3575,(R (R Z7214 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z984 4),(R Z4881 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2033,(R (R Z5645 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u117 Z2845 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3762,(R (R (R Z7387 u64 64) u104 104) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R (R Z7433 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z5088 u86 86) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2128 121),Z5693,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),Z6739,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4172 u86 86),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5266,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u111 Z2334 111),Z5845,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3086,Z6923,Z3086,Z3086⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4452 u32 32) u96 96),(R (R Z7811 u64 64) u128 128),(R Z518 u15 15)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5506 u91 91),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2623,Z6214,Z2623,Z2623⟩,⟨Z3384,(R (R Z7094 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z771,(R (R Z4810 u78 78) u91 91),Z771,Z771⟩,⟨(R Z1865 u104 104),(R (R Z5601 u32 32) u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2742 117),Z6514,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3642,(R (R Z7271 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3862,Z7461,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,(R (R (R Z5122 u32 32) u86 86) u96 96),Z1099,Z1099⟩,⟨(R Z2212 u47 47),Z5733,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2936 121),(R Z6775 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z327 79),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z7674 u46 46) u104 104),(R u79 Z327 79)⟩,⟨(R u90 Z1336 90),(R Z5424 u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u111 Z2430 111),Z5962,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6976 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4520,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1694 65),Z5524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,(R (R Z6290 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3441,(R Z7131 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z859,(R (R (R Z4834 u32 32) u78 78) u96 96),Z859,Z859⟩,⟨(R Z1946 u46 46),(R (R Z5617 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2759 53),(R (R Z6567 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3694,(R Z7303 u46 46),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R Z7525 u104 104),(R u68 Z163 68)⟩,⟨Z1160,(R Z5168 u86 86),Z1160,Z1160⟩,⟨Z2243,(R Z5770 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2954 57),Z6820,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4369 u32 32) u96 96),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1404,(R Z5447 u91 91),Z1404,Z1404⟩,⟨(R u111 (R u79 Z2446 79) 111),(R (R Z6026 u64 64) u128 128),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R Z3206 u128 128),(R (R Z7023 u46 46) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z641 79),Z4609,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1764 u106 106),Z5551,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2696,Z6354,Z2696,Z2696⟩,⟨Z3501,Z7183,Z3501,Z3501⟩⟩,⟨⟨Z956,(R (R Z4862 u78 78) u106 106),Z956,Z956⟩,⟨(R Z1976 u104 104),(R (R Z5633 u32 32) u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2817 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3732,Z7348,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4030 u78 78),(R (R Z7577 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1189,Z5234,Z1189,Z1189⟩,⟨(R Z2290 u106 106),Z5808,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3014 57),(R (R Z6868 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1475,(R Z5477 u91 91),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6126,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3323,(R Z7062 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z734 79),Z4704,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u4 Z1822 4),Z5582,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3585,Z7229,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z990 4),(R Z4889 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2042,(R (R Z5649 u32 32) u96 96),Z2042,Z2042⟩,⟨Z2859,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2859,Z2859⟩,⟨Z3778,Z7399,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33430 ok33430)
