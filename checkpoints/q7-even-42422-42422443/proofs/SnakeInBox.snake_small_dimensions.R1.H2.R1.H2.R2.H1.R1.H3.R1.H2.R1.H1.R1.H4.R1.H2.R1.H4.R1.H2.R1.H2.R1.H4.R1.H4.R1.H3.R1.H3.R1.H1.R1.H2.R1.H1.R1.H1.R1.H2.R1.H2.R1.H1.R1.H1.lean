import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s17467 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9298194940028278063156) (lf 155659) (lf 155659)) (node (lf 1116994424494424216) (lf 114359544709146) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 9003074083391570215076) (lf 3424567)) (node (node (lf 14027202705) (lf 1022431474018287628) (lf 14027202705) (lf 14027202705)) (node (lf 12027736550504451858498) (lf 14899789894) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2056363) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 1022435873809694758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 131406606508239) (lf 2023635) (lf 123158993305676)) (node (node (lf 8781505959783715651750) (lf 2056412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8120901657) (lf 208915598835772) (lf 125359358771296))) (node (node (node (lf 1646745) (lf 9371954898024021098554) (lf 1646745) (lf 1646745)) (node (lf 12685107381) (lf 7231970443788607258660) (lf 12685107381) (lf 12685107381)) (lf 62129454243913) (lf 3195205)) (node (node (lf 1243022086067363858) (lf 120956211978260) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 13490512069) (lf 16175177933) (lf 3441021)) (node (node (lf 1384489) (lf 1022431476971077688) (lf 1384489) (lf 1384489)) (lf 62128917192777) (lf 958565) (lf 131956697071716)) (node (node (lf 434227) (lf 990896381021896716) (lf 434227) (lf 434227)) (lf 23220273178) (lf 1148555360443678942) (lf 139654620758136))) (node (node (node (lf 1155085) (lf 9371981929517390020684) (lf 1155085) (lf 1155085)) (node (lf 12819341489) (lf 101166210285606) (lf 12819341489) (lf 12819341489)) (lf 136904835899593) (lf 3359067)) (node (node (lf 5972893717) (lf 1022435873004388378) (lf 5972893717) (lf 5972893717)) (lf 13758980235) (lf 17114734831) (lf 1753174)) (node (node (lf 12416524453) (lf 15235252284) (lf 12416524453) (lf 12416524453)) (lf 8265082710607389065360) (lf 7986798679) (lf 123156980039726)) (node (node (lf 103915996995749) (lf 14899331086) (lf 103915996995749) (lf 103915996995749)) (lf 1144037465621446862) (lf 3162383) (lf 9298086850338686091310))) (node (node (node (lf 5435957263) (lf 9371981942711529554020) (lf 5435957263) (lf 5435957263)) (node (lf 14161584323) (lf 104465953177656) (lf 14161584323) (lf 14161584323)) (lf 909355) (lf 3506533)) (node (node (lf 12483518602) (lf 1022418281489170468) (lf 12483518602) (lf 12483518602)) (lf 130306155323533) (lf 1085498367919587536) (lf 102266661453876)) (node (node (lf 3288637453) (lf 16845946950) (lf 3288637453) (lf 3288637453)) (lf 122610110881991) (lf 136905775456473) (lf 138550948364346)) (node (node (lf 3825524759) (lf 14765162516) (lf 3825524759) (lf 3825524759)) (lf 1013431976446263456) (lf 3195173) (lf 9371783757939645825076)))) (node (node (node (node (lf 1204363) (lf 7600977394952135344186) (lf 1204363) (lf 1204363)) (node (lf 105016045559963) (lf 7010510433512864399392) (lf 105016045559963) (lf 105016045559963)) (lf 108203214755541699262988326) (lf 3211577)) (node (node (lf 3422724115) (lf 1022420479036063758) (lf 3422724115) (lf 3422724115)) (node (lf 1035945575462789314) (lf 127557308317776) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7584194661) (lf 3539315)) (node (node (lf 98967322140834) (lf 15235072038) (lf 98967322140834) (lf 98967322140834)) (lf 8781650092566125297862) (lf 2056371) (lf 139651667968076)) (node (node (lf 1450033) (lf 5903597691702104670220) (lf 1450033) (lf 1450033)) (lf 136903762043081) (lf 139104127525053) (lf 139653010145376))) (node (node (node (lf 1006739467) (lf 9298239979323086733370) (lf 1006739467) (lf 1006739467)) (node (lf 138551150198964) (lf 999903581887250468) (lf 138551150198964) (lf 138551150198964)) (lf 66527500738601) (lf 3457357)) (node (node (lf 12080840853) (lf 15234924564) (lf 12080840853) (lf 12080840853)) (lf 14027399365) (lf 1957999) (lf 3359103)) (node (node (lf 7046766631) (lf 1044959920468590648) (lf 7046766631) (lf 7046766631)) (lf 101553901350691461164236816) (lf 16712114405) (lf 131956831289446)) (node (node (lf 12148170915) (lf 107761535320076) (lf 12148170915) (lf 12148170915)) (lf 16913268957) (lf 9408965512754617893054) (lf 8855247898978539700270))) (node (node (node (lf 13691363466) (lf 9298185947122674466894) (lf 13691363466) (lf 13691363466)) (node (lf 12819243169) (lf 14899527718) (lf 12819243169) (lf 12819243169)) (lf 9150666052579048063176) (lf 3490139)) (node (node (lf 12416393367) (lf 1022413883174158368) (lf 12416393367) (lf 12416393367)) (lf 1679437) (lf 16040911055) (lf 1966192)) (node (node (lf 15637881001) (lf 15235268670) (lf 15637881001) (lf 15637881001)) (lf 14430134419) (lf 16712130791) (lf 139649654702126)) (node (node (lf 134702859460757) (lf 82473304375316) (lf 134702859460757) (lf 134702859460757)) (lf 193520556769360) (lf 3178773) (lf 9298185929530488422446))) (node (node (node (lf 3288604689) (lf 9372081021903331885156) (lf 3288604689) (lf 3288604689)) (node (lf 6778593349) (lf 114361826410556) (lf 6778593349) (lf 6778593349)) (lf 1958125) (lf 3457383)) (node (node (lf 1297089471455625232) (lf 1130507971080994852) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 8117504253868195217548) (lf 1085498367650955440) (lf 125356405981236)) (node (node (lf 1433647) (lf 1044959922079203408) (lf 1433647) (lf 1433647)) (lf 9076798002144061571270) (lf 136904835801273) (lf 123158993305676)) (node (node (lf 1515577) (lf 87970996813846) (lf 1515577) (lf 1515577)) (lf 843875) (lf 3359023) (lf 9298077846437966217268)))) (node (node (node (node (lf 1597587) (lf 9371864826031473524794) (lf 1597587) (lf 1597587)) (node (lf 9224227824150619963546) (lf 999903581618815008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9076870068535266394278) (lf 3359035)) (node (node (lf 10403094675) (lf 16845488142) (lf 10403094675) (lf 10403094675)) (node (lf 5436416071) (lf 15571058792) (lf 5436416071) (lf 5436416071)) (lf 8389501029) (lf 3424633)) (node (node (lf 125356406538405) (lf 1130506872374657072) (lf 125356406538405) (lf 125356406538405)) (lf 8781650092566125265038) (lf 2007157) (lf 125358687682646)) (node (node (lf 11879702697) (lf 6493974566855176880140) (lf 11879702697) (lf 11879702697)) (lf 1117015867454570696) (lf 1139548160517701820) (lf 138553766936676))) (node (node (node (lf 9597722763) (lf 8412643151291691417676) (lf 9597722763) (lf 9597722763)) (node (lf 69823216705583) (lf 114360215797796) (lf 69823216705583) (lf 69823216705583)) (lf 132506789404901) (lf 3260753)) (node (node (lf 117657945956498) (lf 120956346195990) (lf 117657945956498) (lf 117657945956498)) (lf 15638077641) (lf 7584210991) (lf 3473791)) (node (node (lf 3825606697) (lf 1022421581634715708) (lf 3825606697) (lf 3825606697)) (lf 132506252353743) (lf 16443547829) (lf 136355548954736)) (node (node (lf 1482805) (lf 14899314700) (lf 1482805) (lf 1482805)) (lf 123710025162959) (lf 3383707) (lf 9297996778346138517550))) (node (node (node (lf 113811198713999) (lf 9150621006130030886998) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416589985) (lf 8560145030894435418160) (lf 12416589985) (lf 12416589985)) (lf 9150666052579047833768) (lf 3408225)) (node (node (lf 14563877013) (lf 1022435873407041568) (lf 14563877013) (lf 14563877013)) (lf 12249124497688531386436) (lf 16040714415) (lf 98967723868206)) (node (node (lf 3959808043) (lf 13154148420) (lf 3959808043) (lf 3959808043)) (lf 186924762071060) (lf 16577781975) (lf 138550545711156)) (node (node (lf 9002839869819446395028) (lf 7231862348601457147924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123710025212065) (lf 3211543) (lf 9371981913024715604014))) (node (node (node (lf 10805715087) (lf 9372081023002843512934) (lf 10805715087) (lf 10805715087)) (node (lf 112163609419970) (lf 999906882167013438) (lf 112163609419970) (lf 112163609419970)) (lf 1941675) (lf 3457387)) (node (node (lf 123156108083344) (lf 1044959919126413348) (lf 123156108083344) (lf 123156108083344)) (lf 8707854109071898083468) (lf 1666396741098553394) (lf 139650057355316)) (node (node (lf 97318524510375) (lf 120960775381080) (lf 97318524510375) (lf 97318524510375)) (lf 9076798002144061472918) (lf 9187586568371679461560) (lf 138552156323916)) (node (node (lf 8120639529) (lf 8560117995003019984918) (lf 8120639529) (lf 8120639529)) (lf 1859747) (lf 3178801) (lf 8855401024664405458996)))) (node (node (node (node (lf 1253521) (lf 9371873833230728282170) (lf 1253521) (lf 1253521)) (node (lf 4094124085) (lf 127554087092256) (lf 4094124085) (lf 4094124085)) (lf 62129454243941) (lf 3506491)) (node (node (lf 12013723795) (lf 1022418280415428628) (lf 12013723795) (lf 12013723795)) (lf 7047028805) (lf 1024109) (lf 3219847)) (node (node (lf 1035923583082487970) (lf 15235153968) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 62127843434573) (lf 8121131061) (lf 139652339056726)) (node (node (lf 16174686377) (lf 7674638245168773726220) (lf 16174686377) (lf 16174686377)) (lf 9150593986187843141784) (lf 210015244697662) (lf 138553901154406))) (node (node (node (lf 10403045515) (lf 9371909871923351961676) (lf 10403045515) (lf 10403045515)) (node (lf 17114325167) (lf 127554355527716) (lf 17114325167) (lf 17114325167)) (lf 136904835915945) (lf 3490133)) (node (node (lf 2214797335) (lf 10067140630) (lf 2214797335) (lf 2214797335)) (lf 647243) (lf 8523735119) (lf 1474612)) (node (node (lf 11879653543) (lf 1022435875286089788) (lf 11879653543) (lf 11879653543)) (lf 123709085556881) (lf 991351) (lf 139654889193596)) (node (node (lf 33538930286613) (lf 7010501416418004992014) (lf 33538930286613) (lf 33538930286613)) (lf 1144037465621446862) (lf 3293449) (lf 9298077843139431333934))) (node (node (node (lf 1187857) (lf 9372026976508780085344) (lf 1187857) (lf 1187857)) (node (lf 104465954111648) (lf 14765391920) (lf 104465954111648) (lf 104465954111648)) (lf 893003) (lf 3375461)) (node (node (lf 1269787) (lf 15235022880) (lf 1269787) (lf 1269787)) (lf 121510062301381) (lf 13577312605488510992464) (lf 126455514972206)) (node (node (lf 3288686629) (lf 1022435875957178438) (lf 3288686629) (lf 3288686629)) (lf 1540295949653041222) (lf 13872496543863466164312) (lf 117660227125306)) (node (node (lf 3825623079) (lf 103364025614356) (lf 3825623079) (lf 3825623079)) (lf 123709890961569) (lf 3178785) (lf 7600896326860307644468))) (node (node (node (lf 11879456909) (lf 1022407284762116108) (lf 11879456909) (lf 11879456909)) (node (lf 125358017413317) (lf 118760409858116) (lf 125358017413317) (lf 125358017413317)) (lf 1958059) (lf 3441009)) (node (node (lf 11476967587) (lf 1022413883576811558) (lf 11476967587) (lf 11476967587)) (lf 114912858300559) (lf 2007251) (lf 125356808634426)) (node (node (lf 97318524477583) (lf 15235481688) (lf 97318524477583) (lf 97318524477583)) (lf 8120901719) (lf 2089211) (lf 138552290541646)) (node (node (lf 12416622745) (lf 14899396630) (lf 12416622745) (lf 12416622745)) (lf 107598678076773038304280612) (lf 3424565) (lf 8855464075059188760628))))) (node (node (node (node (node (lf 548875) (lf 9371981916323250487348) (lf 548875) (lf 548875)) (node (lf 34638576115739) (lf 14765211674) (lf 34638576115739) (lf 34638576115739)) (lf 57731273252903) (lf 3473719)) (node (node (lf 7674638256168252850316) (lf 1022435872064864268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 127008023109831) (lf 127556637229126) (lf 127008023109831) (lf 127008023109831)) (lf 1663147) (lf 3424627)) (node (node (lf 1351717) (lf 138003608813606) (lf 1351717) (lf 1351717)) (lf 122609573945487) (lf 2023603) (lf 125358016593996)) (node (node (lf 8781442908838841073806) (lf 1859806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 103972048137830297584074776) (lf 208915598770236) (lf 126458870415456))) (node (node (node (lf 1646761) (lf 8855464078357723643962) (lf 1646761) (lf 1646761)) (node (lf 16980091067) (lf 103365099356196) (lf 16980091067) (lf 16980091067)) (lf 66528037642341) (lf 3260743)) (node (node (lf 98966248267922) (lf 124809469132820) (lf 98966248267922) (lf 98966248267922)) (lf 14027399367) (lf 16980484325) (lf 3473789)) (node (node (lf 2751782949) (lf 1022435875017654328) (lf 2751782949) (lf 2751782949)) (lf 101553310987325458780586000) (lf 7852564533) (lf 136354743648356)) (node (node (lf 3959857203) (lf 999903580276637708) (lf 3959857203) (lf 3959857203)) (lf 139103322218701) (lf 1148555360443678910) (lf 139654889193596))) (node (node (node (lf 1207006482650996746) (lf 9372026965513663807564) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12819341473) (lf 7231979452087373643814) (lf 12819341473) (lf 12819341473)) (lf 136904835899561) (lf 3391835)) (node (node (lf 3825475609) (lf 15234973722) (lf 3825475609) (lf 3825475609)) (lf 13893198019) (lf 16175194319) (lf 1835104)) (node (node (lf 15637749925) (lf 16845865020) (lf 15637749925) (lf 15637749925)) (lf 8855446076609906966672) (lf 974951) (lf 126455514972206)) (node (node (lf 103916265447589) (lf 127552879132686) (lf 103916265447589) (lf 103916265447589)) (lf 139652943757518) (lf 3211535) (lf 9371873826633658515502))) (node (node (node (lf 2214731789) (lf 9298240002412830916708) (lf 2214731789) (lf 2214731789)) (node (lf 13624729795) (lf 14765457464) (lf 13624729795) (lf 13624729795)) (lf 811083) (lf 3359079)) (node (node (lf 1318945) (lf 1022420480512458788) (lf 1318945) (lf 1318945)) (lf 121509793800333) (lf 1085498367919587504) (lf 112162266251316)) (node (node (lf 4093943821) (lf 1022435876628267088) (lf 4093943821) (lf 4093943821)) (lf 135804653084887) (lf 136905775456441) (lf 139650460008506)) (node (node (lf 4228177943) (lf 127553281785876) (lf 4228177943) (lf 4228177943)) (lf 1013430876934635680) (lf 3375405) (lf 7600977391653600460852)))) (node (node (node (node (lf 1335435) (lf 7896125300132025040954) (lf 1335435) (lf 1335435)) (node (lf 103916399648923) (lf 7674638256163890004000) (lf 103916399648923) (lf 103916399648923)) (lf 108203214782563297027211302) (lf 3227961)) (node (node (lf 1812127763) (lf 1022431474152505358) (lf 1812127763) (lf 1812127763)) (node (lf 1035945575865450695) (lf 14765719640) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 8389533805) (lf 3252619)) (node (node (lf 125355601207458) (lf 16845684774) (lf 125355601207458) (lf 125355601207458)) (lf 8191291231262545068174) (lf 1859795) (lf 123159127523406)) (node (node (lf 3288719377) (lf 6493893502061884063756) (lf 3288719377) (lf 3288719377)) (lf 136903762043033) (lf 1139548161054703836) (lf 126459138850916))) (node (node (node (lf 1812045835) (lf 9372026955618059157562) (lf 1812045835) (lf 1812045835)) (node (lf 1564735) (lf 8560145024297365651492) (lf 1564735) (lf 1564735)) (lf 66528037642313) (lf 3490125)) (node (node (lf 1237015) (lf 16845537300) (lf 1237015) (lf 1237015)) (lf 14564270277) (lf 7584211047) (lf 3383707)) (node (node (lf 3288670245) (lf 12348842040) (lf 3288670245) (lf 3288670245)) (lf 123709085573325) (lf 16712114357) (lf 136354877866086)) (node (node (lf 12550824099) (lf 114358605185036) (lf 12550824099) (lf 12550824099)) (lf 138553499295948) (lf 3227907) (lf 9371756733043346669614))) (node (node (node (lf 13691388045) (lf 9371981930616901648462) (lf 13691388045) (lf 13691388045)) (node (lf 12685090993) (lf 8560118009296671146032) (lf 12685090993) (lf 12685090993)) (lf 9150666052579048063144) (lf 3539291)) (node (node (lf 14563877015) (lf 1022420480244023328) (lf 14563877015) (lf 14563877015)) (lf 44535388921869) (lf 16040911023) (lf 2031736)) (node (node (lf 1400875) (lf 16845881406) (lf 1400875) (lf 1400875)) (lf 117661905731730) (lf 16712130775) (lf 102266661453876)) (node (node (lf 6936804533563976614036) (lf 6789122476433113088020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 193520556769312) (lf 3195157) (lf 9371972905825460846638))) (node (node (node (lf 5436088337) (lf 9298240003512342544486) (lf 5436088337) (lf 5436088337)) (node (lf 6778626117) (lf 118759872987196) (lf 6778626117) (lf 6778626117)) (lf 1941731) (lf 3309929)) (node (node (lf 1297089471455625232) (lf 1022431475628900388) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 8707800064226900869260) (lf 1085497268139327664) (lf 126455917625396)) (node (node (lf 34637904994343) (lf 13959454800) (lf 34637904994343) (lf 34637904994343)) (lf 8191327264458147414166) (lf 1121531563521933528) (lf 125358016593996)) (node (node (lf 3825639465) (lf 6789194535126662774806) (lf 3825639465) (lf 3825639465)) (lf 1876195) (lf 3408175) (lf 9371864822732938641460)))) (node (node (node (node (lf 1597603) (lf 7896134307331279798330) (lf 1597603) (lf 1597603)) (node (lf 9224218816401005428890) (lf 114359947362336) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9076843046387410583718) (lf 3391803)) (node (node (lf 12013707411) (lf 1022399588717477908) (lf 12013707411) (lf 12013707411)) (node (lf 7047028807) (lf 15571075176) (lf 7047028807) (lf 7047028807)) (lf 7315693645) (lf 3449251)) (node (node (lf 1368103) (lf 855780692867924016) (lf 1368103) (lf 1368103)) (lf 8781650092016033906830) (lf 8389599349) (lf 126458199326806)) (node (node (lf 11879702673) (lf 7674566187574735667212) (lf 11879702673) (lf 11879702673)) (lf 1008925627905540248) (lf 9335178535360133824700) (lf 139653278580836))) (node (node (node (lf 10403029131) (lf 8486430127586663841868) (lf 10403029131) (lf 10403029131)) (node (lf 8523341871) (lf 118758262374436) (lf 8523341871) (lf 8523341871)) (lf 136904835916005) (lf 3342673)) (node (node (lf 14362542231) (lf 124809469149206) (lf 14362542231) (lf 14362542231)) (lf 15638143177) (lf 8523735143) (lf 3506559)) (node (node (lf 7046832169) (lf 1022424880169648188) (lf 7046832169) (lf 7046832169)) (lf 123709085573265) (lf 8523817079) (lf 138554572243056)) (node (node (lf 31339638579237) (lf 127552744914956) (lf 31339638579237) (lf 31339638579237)) (lf 140202833862871) (lf 3211529) (lf 9371783754641110941742))) (node (node (node (lf 95667176464522) (lf 9372026971011221946454) (lf 95667176464522) (lf 95667176464522)) (node (lf 104466222612656) (lf 104465416306736) (lf 104466222612656) (lf 104466222612656)) (lf 9150666052578913616040) (lf 3440993)) (node (node (lf 12416458905) (lf 124809469231136) (lf 12416458905) (lf 12416458905)) (lf 12249124497688531386380) (lf 1974385) (lf 112161863598126)) (node (node (lf 12550791339) (lf 15235317828) (lf 12550791339) (lf 12550791339)) (lf 186924761907220) (lf 2039929) (lf 139650057355316)) (node (node (lf 9002857884217955877012) (lf 7010510426915794632724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123710025179345) (lf 3227927) (lf 9372026949020989390894))) (node (node (node (lf 11879456911) (lf 9372081028500401651824) (lf 11879456911) (lf 11879456911)) (node (lf 1026932878649893058) (lf 990906279982137406) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1958115) (lf 3285391)) (node (node (lf 2617548835) (lf 11006664740) (lf 2617548835) (lf 2617548835)) (lf 1695823) (lf 2023669) (lf 112162668904506)) (node (node (lf 105015240155307) (lf 124809469689944) (lf 105015240155307) (lf 105015240155307)) (lf 9076798001593970114710) (lf 1121531562716496056) (lf 139651667968076)) (node (node (lf 8120639513) (lf 101165136543766) (lf 8120639513) (lf 8120639513)) (lf 1876069) (lf 3260721) (lf 9298122882434240004148)))) (node (node (node (node (lf 1384593) (lf 8855401027962940342330) (lf 1384593) (lf 1384593)) (node (lf 68723570860085) (lf 7010510435711887654948) (lf 68723570860085) (lf 68723570860085)) (lf 66527500755045) (lf 3522875)) (node (node (lf 14161207443) (lf 1022420479438716948) (lf 14161207443) (lf 14161207443)) (lf 5973352521) (lf 893005) (lf 3375485)) (node (node (lf 126455112851618) (lf 16845766704) (lf 126455112851618) (lf 126455112851618)) (lf 62128917192783) (lf 8389566565) (lf 125359358771296)) (node (node (lf 16174686353) (lf 990888684440387596) (lf 16174686353) (lf 16174686353)) (lf 1117015867454455960) (lf 210015244632126) (lf 136355548954736))) (node (node (node (lf 11476787339) (lf 8855464088253328293964) (lf 11476787339) (lf 11476787339)) (node (lf 140200551866543) (lf 6789194543922755797030) (lf 140200551866543) (lf 140200551866543)) (lf 136905372803301) (lf 3408215)) (node (node (lf 3825410071) (lf 16845553686) (lf 3825410071) (lf 3825410071)) (lf 614467) (lf 8523735087) (lf 1523770)) (node (node (lf 12416524455) (lf 124809335242812) (lf 12416524455) (lf 12416524455)) (lf 132505178579089) (lf 8523800679) (lf 102266258800686)) (node (node (lf 31339638464533) (lf 7674638246268285353998) (lf 31339638464533) (lf 31339638464533)) (lf 123160269340878) (lf 3326217) (lf 7896134300734210031662))) (node (node (node (lf 1140973581) (lf 9372081019704308629600) (lf 1140973581) (lf 1140973581)) (node (lf 103366442483872) (lf 14899609648) (lf 103366442483872) (lf 103366442483872)) (lf 892971) (lf 3391845)) (node (node (lf 1270046982567772170) (lf 16845635616) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 114912724033677) (lf 13577312605488510992432) (lf 131953073193006)) (node (node (lf 2885984269) (lf 124809469542470) (lf 2885984269) (lf 2885984269)) (lf 1540295949653041174) (lf 13872496543863466164280) (lf 123157785346106)) (node (node (lf 3825623063) (lf 999903580813508628) (lf 3825623063) (lf 3825623063)) (lf 123709622460577) (lf 3211553) (lf 8412553066105004310580))) (node (node (node (lf 14026940557) (lf 1022408384273760268) (lf 14026940557) (lf 14026940557)) (node (lf 1630279) (lf 14765555780) (lf 1630279) (lf 1630279)) (lf 1859787) (lf 3457393)) (node (node (lf 12013838499) (lf 1022418281623388198) (lf 12013838499) (lf 12013838499)) (lf 122609573945543) (lf 2007219) (lf 131953878499386)) (node (node (lf 131403519221903) (lf 16846094424) (lf 131403519221903) (lf 131403519221903)) (lf 66526963769431) (lf 2056379) (lf 139651802185806)) (node (node (lf 16711622837) (lf 127553416003606) (lf 16711622837) (lf 16711622837)) (lf 107598678076771388835266596) (lf 3473717) (lf 9298185932829023305780))))) (node (node (node (node (node (lf 286739) (lf 9372026952319524274228) (lf 286739) (lf 286739)) (node (lf 11584834534455804051498) (lf 127553684439066) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 108203214782563847118798918) (lf 3522871)) (node (node (lf 1543675923) (lf 1044959917515800588) (lf 1543675923) (lf 1543675923)) (node (lf 963883583378350274) (lf 14765654096) (lf 963883583378350274) (lf 963883583378350274)) (lf 9224444023323630321834) (lf 3473779)) (node (node (lf 6778429477) (lf 1044959919260631078) (lf 6778429477) (lf 6778429477)) (lf 131405666967695) (lf 2056419) (lf 131955086458956)) (node (node (lf 8781505959783715651726) (lf 2056414) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 136904298930391) (lf 1711436585663037500) (lf 136354475212896))) (node (node (node (lf 109962438312080) (lf 9298185936127558189114) (lf 109962438312080) (lf 109962438312080)) (node (lf 139100906021045) (lf 7231979450987862016036) (lf 139100906021045) (lf 139100906021045)) (lf 62129454227529) (lf 3342663)) (node (node (lf 10201768082) (lf 1044959918052671508) (lf 10201768082) (lf 10201768082)) (lf 14564270279) (lf 15906676941) (lf 3506557)) (node (node (lf 3288670247) (lf 124809469427768) (lf 3288670247) (lf 3288670247)) (lf 101553901283135817486237712) (lf 958517) (lf 138553766936676)) (node (node (lf 483379) (lf 8560145011103226118156) (lf 483379) (lf 483379)) (lf 138553499295948) (lf 1148555360443547838) (lf 6862999539014284247086))) (node (node (node (lf 9664831626) (lf 9372081008709192351820) (lf 9664831626) (lf 9664831626)) (node (lf 12819308721) (lf 8560145025396877279270) (lf 12819308721) (lf 12819308721)) (lf 136905372803273) (lf 3440987)) (node (node (lf 5972959257) (lf 16845586458) (lf 5972959257) (lf 5972959257)) (lf 13893197963) (lf 16175194287) (lf 1867876)) (node (node (lf 12416589993) (lf 1022431477373730878) (lf 12416589993) (lf 12416589993)) (lf 8855446076609906933904) (lf 974935) (lf 136351119769646)) (node (node (lf 103916265447573) (lf 5903633724897170210836) (lf 103916265447573) (lf 103916265447573)) (lf 1843297) (lf 3244303) (lf 8855401021365870575662))) (node (node (node (lf 3288473613) (lf 9372026978707803340900) (lf 3288473613) (lf 3288473613)) (node (lf 14161600707) (lf 14899675192) (lf 14161600707) (lf 14161600707)) (lf 811051) (lf 3408231)) (node (node (lf 158331889188880) (lf 1130506871569350692) (lf 158331889188880) (lf 158331889188880)) (lf 130306960629901) (lf 8892402629997261095088) (lf 113261777895476)) (node (node (lf 11068532865974057386020) (lf 124809335406672) (lf 11068532865974057386020) (lf 11068532865974057386020)) (lf 122610110881943) (lf 136905775325369) (lf 113263388508236)) (node (node (lf 11437512784544570687526) (lf 84672461881366) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 1859683) (lf 3440941) (lf 8486421107193269551156)))) (node (node (node (node (lf 1597579) (lf 8412634134196832010298) (lf 1597579) (lf 1597579)) (node (lf 9224227824150620029098) (lf 96767761055776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 131407143297191) (lf 3277113)) (node (node (lf 3422773267) (lf 1044959917650018318) (lf 3422773267) (lf 3422773267)) (node (lf 1646665) (lf 14899937368) (lf 1646665) (lf 1646665)) (lf 7584194637) (lf 3375481)) (node (node (lf 1026919682362613922) (lf 1022418282294476848) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8781587041621250719886) (lf 1859763) (lf 126457662455886)) (node (node (lf 7583703087) (lf 81373255860236) (lf 7583703087) (lf 7583703087)) (lf 136904298930377) (lf 1139548161054703804) (lf 131956697071716))) (node (node (node (lf 1812062219) (lf 9372062984415078187066) (lf 1812062219) (lf 1812062219)) (node (lf 4228341807) (lf 104464611000356) (lf 4228341807) (lf 4228341807)) (lf 108807751488355205487591464) (lf 3440975)) (node (node (lf 1252047977019793426) (lf 1022420479572934678) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 15638012101) (lf 8523751535) (lf 3408255)) (node (node (lf 3825541157) (lf 15235219512) (lf 3825541157) (lf 3825541157)) (lf 132505178595533) (lf 16980549861) (lf 138553901154406)) (node (node (lf 12550824083) (lf 118756651761676) (lf 12550824083) (lf 12550824083)) (lf 16913244364) (lf 3416479) (lf 7527109347266800336942))) (node (node (node (lf 1215997189231337482) (lf 9372026966613175435342) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 12685090977) (lf 101166881374256) (lf 12685090977) (lf 12685090977)) (lf 8855486620552901755048) (lf 3318163)) (node (node (lf 10805780629) (lf 1022421579755667488) (lf 10805780629) (lf 10805780629)) (lf 42336231399437) (lf 17114718415) (lf 2064508)) (node (node (lf 385067) (lf 1022431477776384068) (lf 385067) (lf 385067)) (lf 5973254165) (lf 17114783975) (lf 123157382692916)) (node (node (lf 9002857885867424759972) (lf 87970862596116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123710025212121) (lf 3277077) (lf 8855473078959908634670))) (node (node (node (lf 5436219409) (lf 9372026979807314968678) (lf 5436219409) (lf 5436219409)) (node (lf 11953940561512800755778) (lf 14899707964) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 2056429) (lf 3359083)) (node (node (lf 15100813465) (lf 1022435873675477028) (lf 15100813465) (lf 15100813465)) (lf 8707854109071898132620) (lf 958563) (lf 131953475846196)) (node (node (lf 26941189316623) (lf 15235416144) (lf 26941189316623) (lf 26941189316623)) (lf 9076798002144061571222) (lf 1121531563521933496) (lf 126457528238156)) (node (node (lf 3825639449) (lf 96767089967126) (lf 3825639449) (lf 3825639449)) (lf 1892579) (lf 3440943) (lf 8412679166894570913844)))) (node (node (node (node (lf 106663500726410) (lf 8412643141396086767674) (lf 106663500726410) (lf 106663500726410)) (node (lf 9224227823600260169882) (lf 14765260832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9076870067985174806694) (lf 3440955)) (node (node (lf 14161191059) (lf 1022405086275698708) (lf 14161191059) (lf 14161191059)) (lf 5436416069) (lf 893029) (lf 3473785)) (node (node (lf 6912598055) (lf 124809335144496) (lf 6912598055) (lf 6912598055)) (lf 1712209) (lf 8121131109) (lf 131955757547606)) (node (node (lf 16174686383) (lf 87970325725196) (lf 16174686383) (lf 16174686383)) (lf 1117015867454570648) (lf 210015244697710) (lf 131956831289446))) (node (node (node (lf 11476770955) (lf 8855365009061525962828) (lf 11476770955) (lf 11476770955)) (node (lf 12819325103) (lf 14765293604) (lf 12819325103) (lf 12819325103)) (lf 136905372803303) (lf 3375445)) (node (node (lf 1253401) (lf 138003608682518) (lf 1253401) (lf 1253401)) (lf 5302231115) (lf 7449927759) (lf 3539327)) (node (node (lf 7046897705) (lf 1022425979681292348) (lf 7046897705) (lf 7046897705)) (lf 132505178595473) (lf 8121147495) (lf 139654083887216)) (node (node (lf 31339638579221) (lf 6493974567954688507918) (lf 31339638579221) (lf 31339638579221)) (lf 140202833862863) (lf 3227913) (lf 7600977388355065577518))) (node (node (node (lf 113259362508938) (lf 8486529217773582450784) (lf 113259362508938) (lf 113259362508938)) (node (lf 104466222612640) (lf 990899681972748336) (lf 104466222612640) (lf 104466222612640)) (lf 909421) (lf 3490145)) (node (node (lf 14563942553) (lf 1044959918857977888) (lf 14563942553) (lf 14563942553)) (lf 12249124496039062568972) (lf 62129856913489) (lf 113261375242286)) (node (node (lf 12550758563) (lf 16845930564) (lf 12550758563) (lf 12550758563)) (lf 1761367) (lf 66528440295513) (lf 112162668904506)) (node (node (lf 9002857885867424645268) (lf 96766955749396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123710025113761) (lf 3277079) (lf 9372080992216517935150))) (node (node (node (lf 14026940559) (lf 1022395190134030348) (lf 14026940559) (lf 14026940559)) (node (lf 125357748953282) (lf 14765506622) (lf 125357748953282) (lf 125357748953282)) (lf 2056431) (lf 3375473)) (node (node (lf 3422855203) (lf 15235055652) (lf 3422855203) (lf 3422855203)) (lf 44535523106831) (lf 2056437) (lf 113262180548666)) (node (node (lf 97318524510351) (lf 1044959922616074328) (lf 97318524510351) (lf 97318524510351)) (lf 1777753) (lf 1121530463204868280) (lf 126457662455886)) (node (node (lf 11511308765289616048152) (lf 114359276273686) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 57731139018789) (lf 3309873) (lf 9371954894725486215220)))) (node (node (node (node (lf 1646737) (lf 9298122885732774887482) (lf 1646737) (lf 1646737)) (node (lf 8389107771) (lf 7010555471708161441828) (lf 8389107771) (lf 8389107771)) (lf 57731273498697) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 1022431474555158548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7047094345) (lf 16175177957) (lf 3391869)) (node (node (lf 126455515512999) (lf 1022420481854636088) (lf 126455515512999) (lf 126455515512999)) (lf 62128917192781) (lf 1024117) (lf 139653010145376)) (node (node (lf 1080961229026295952) (lf 103363488743436) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 2834506) (lf 1720444884563640382) (lf 138554572243056))) (node (node (node (lf 13624270987) (lf 9298185946023162839116) (lf 13624270987) (lf 13624270987)) (node (lf 139650796044462) (lf 8560081975002093977638) (lf 139650796044462) (lf 139650796044462)) (lf 132506789388489) (lf 3424599)) (node (node (lf 2214797333) (lf 1022420479841370138) (lf 2214797333) (lf 2214797333)) (lf 13893214411) (lf 7449731119) (lf 1671244)) (node (node (lf 15637749927) (lf 1044959920737026108) (lf 15637749927) (lf 15637749927)) (lf 132506252353681) (lf 8523800663) (lf 113261375242286)) (node (node (lf 33538661720085) (lf 96766553096206) (lf 33538661720085) (lf 33538661720085)) (lf 139653010940118) (lf 3195149) (lf 8486430111093989425198))) (node (node (node (lf 2214731791) (lf 9150621013826612281444) (lf 2214731791) (lf 2214731791)) (node (lf 4765294659) (lf 7674701319752812838968) (lf 4765294659) (lf 4765294659)) (lf 909411) (lf 3424613)) (node (node (lf 10403070090) (lf 1022408385884373028) (lf 10403070090) (lf 10403070090)) (lf 130306960662733) (lf 13577312605488510795824) (lf 138550143057966)) (node (node (lf 4093992973) (lf 138003609075782) (lf 4093992973) (lf 4093992973)) (lf 12618104419557713690646) (lf 13872496543863466033208) (lf 125356808634426)) (node (node (lf 4228325415) (lf 104463537258516) (lf 4228325415) (lf 4228325415)) (lf 1013431976714764448) (lf 3244321) (lf 8855274923874838855732))) (node (node (node (lf 11879587985) (lf 1022420478901846028) (lf 11879587985) (lf 11879587985)) (node (lf 56630687948871) (lf 114362497499206) (lf 56630687948871) (lf 56630687948871)) (lf 1859755) (lf 3482023)) (node (node (lf 11476983971) (lf 1022420480646676518) (lf 11476983971) (lf 11476983971)) (lf 131405666967751) (lf 2056439) (lf 139650460008506)) (node (node (lf 105015105904783) (lf 1802339) (lf 105015105904783) (lf 105015105904783)) (lf 8120967257) (lf 208915598835820) (lf 131955757547606)) (node (node (lf 16711622825) (lf 87971265249306) (lf 16711622825) (lf 16711622825)) (lf 9003074085041039229124) (lf 3522869) (lf 9371972909123995729972))))) (node (node (node (node (node (lf 1161964990027153418) (lf 9372080995515052818484) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 105016045559987) (lf 7010501426313609642016) (lf 105016045559987) (lf 105016045559987)) (lf 108203214782563847118798886) (lf 3178809)) (node (node (lf 1812111379) (lf 15234859020) (lf 1812111379) (lf 1812111379)) (node (lf 1035941177416278210) (lf 14899871824) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1941613) (lf 3506547)) (node (node (lf 10773348927599102173218) (lf 11140882470) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 122609439694991) (lf 2056403) (lf 138552156323916)) (node (node (lf 8781505959233624260750) (lf 15571116136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 123709622509721) (lf 139104664395965) (lf 138553498501216))) (node (node (node (lf 1138699) (lf 9371972912422530613306) (lf 1138699) (lf 1138699)) (node (lf 16980091061) (lf 7674701308757696561188) (lf 16980091061) (lf 16980091061)) (lf 66527500738633) (lf 3375437)) (node (node (lf 12080816274) (lf 9932922900) (lf 12080816274) (lf 12080816274)) (lf 15638012103) (lf 16980484301) (lf 3539325)) (node (node (lf 3825541159) (lf 138003608961080) (lf 3825541159) (lf 3825541159)) (lf 101553901350691461298454544) (lf 16980582645) (lf 139653278580836)) (node (node (lf 12550840499) (lf 104463000387596) (lf 12550840499) (lf 12550840499)) (lf 15034196172) (lf 1148555359906676926) (lf 8486313017503677579310))) (node (node (node (lf 112159850864778) (lf 8412679181188222074958) (lf 112159850864778) (lf 112159850864778)) (node (lf 12819308705) (lf 14765309990) (lf 12819308705) (lf 12819308705)) (lf 136905372803241) (lf 3473755)) (node (node (lf 10268893333) (lf 1022407286104293408) (lf 10268893333) (lf 10268893333)) (lf 927853687049044106) (lf 17114718439) (lf 1884262)) (node (node (lf 15637815465) (lf 1044959920871243838) (lf 15637815465) (lf 15637815465)) (lf 8855446076609772716176) (lf 17114800375) (lf 138550143057966)) (node (node (lf 101716973625493) (lf 6789077440436839301140) (lf 101716973625493) (lf 101716973625493)) (lf 53332287299617) (lf 3260687) (lf 9371909855430677545006))) (node (node (node (lf 5435957261) (lf 9372063007504822370404) (lf 5435957261) (lf 5435957261)) (node (lf 1613893) (lf 104466221613116) (lf 1613893) (lf 1613893)) (lf 13355938164704931299370) (lf 3424615)) (node (node (lf 158336117121048) (lf 1022421580024102948) (lf 158336117121048) (lf 158336117121048)) (lf 8707854109071898132676) (lf 1085498367919390896) (lf 123157382692916)) (node (node (lf 11068532859376584917004) (lf 124809469624400) (lf 11068532859376584917004) (lf 11068532859376584917004)) (lf 119311441649815) (lf 136905641238745) (lf 117661435084876)) (node (node (lf 11437512784544570687510) (lf 6789122477532624715798) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 827491) (lf 3457325) (lf 8855355988668131672116)))) (node (node (node (node (lf 1335443) (lf 8855355991966666555450) (lf 1335443) (lf 1335443)) (node (lf 9224227824150620029082) (lf 103364830920736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9076870068535266394310) (lf 3309881)) (node (node (lf 10134659219) (lf 15234875406) (lf 10134659219) (lf 10134659219)) (node (lf 4899528773) (lf 1818844) (lf 4899528773) (lf 4899528773)) (lf 925805) (lf 3408249)) (node (node (lf 125356406513826) (lf 1022420481317765168) (lf 125356406513826) (lf 125356406513826)) (lf 8781650092566125297806) (lf 9224480056518695862450) (lf 139651802185806)) (node (node (lf 11216124826914795094032) (lf 82472767504396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 136904298930329) (lf 1139548161054572732) (lf 136354743648356))) (node (node (node (lf 5033385995) (lf 9372080998813587701818) (lf 5033385995) (lf 5033385995)) (node (lf 8523341883) (lf 107763145932836) (lf 8523341883) (lf 8523341883)) (lf 108807751488355205353373736) (lf 3244369)) (node (node (lf 10201784466) (lf 1022435872735952918) (lf 10201784466) (lf 10201784466)) (lf 14564335817) (lf 7584211023) (lf 3441023)) (node (node (lf 7046766629) (lf 16845832248) (lf 7046766629) (lf 7046766629)) (lf 132505178595529) (lf 16980549813) (lf 139653412798566)) (node (node (lf 837768498751226002) (lf 14765096972) (lf 837768498751226002) (lf 837768498751226002)) (lf 138553499295948) (lf 3514795) (lf 7896044228741662457902))) (node (node (node (lf 1216014781417381898) (lf 9372081009808703979598) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 12685025441) (lf 7231979457584931782704) (lf 12685025441) (lf 12685025441)) (lf 9150634525732254580904) (lf 3375457)) (node (node (lf 12416393365) (lf 1022431475360464928) (lf 12416393365) (lf 12416393365)) (lf 44535388872717) (lf 17114718383) (lf 2080894)) (node (node (lf 483371) (lf 1044959921273897028) (lf 483371) (lf 483371)) (lf 186924762071108) (lf 17114783959) (lf 125356405981236)) (node (node (lf 9002857885867424759956) (lf 7010501419716539875348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123710025212113) (lf 3162391) (lf 9298194936729743179822))) (node (node (node (lf 9731956877) (lf 9372063008604333998182) (lf 9731956877) (lf 9731956877)) (node (lf 125907840311491) (lf 990899682912272446) (lf 125907840311491) (lf 125907840311491)) (lf 1941707) (lf 3391851)) (node (node (lf 15100813457) (lf 124809335046180) (lf 15100813457) (lf 15100813457)) (lf 8707854107422429315212) (lf 811059) (lf 138550545711156)) (node (node (lf 91277957943850287122169894) (lf 16846028880) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9076770979996205891734) (lf 1121531563521802424) (lf 131955086458956)) (node (node (lf 8120639541) (lf 7674674279463350894614) (lf 8120639541) (lf 8120639541)) (lf 1859779) (lf 3457327) (lf 8486466143189543338036)))) (node (node (node (node (lf 1188989886728962064) (lf 9298086856935755857978) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1548349) (lf 14899478560) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 3473723)) (node (node (lf 10403111059) (lf 1022407285298987028) (lf 10403111059) (lf 10403111059)) (lf 5973286981) (lf 8389501005) (lf 3187075)) (node (node (lf 95668787273890) (lf 1044959919931719728) (lf 95668787273890) (lf 95668787273890)) (lf 53331750412365) (lf 991349) (lf 138552827412566)) (node (node (lf 132503030849681) (lf 90169349013516) (lf 132503030849681) (lf 132503030849681)) (lf 1117012018962432152) (lf 1720444884563640382) (lf 136354877866086))) (node (node (node (lf 13624254603) (lf 9371873843126332932172) (lf 13624254603) (lf 13624254603)) (node (lf 17114325179) (lf 14899511332) (lf 17114325179) (lf 17114325179)) (lf 136904835915977) (lf 3424597)) (node (node (lf 1677910037) (lf 1044959918186889238) (lf 1677910037) (lf 1677910037)) (lf 630859) (lf 7449927727) (lf 1425454)) (node (node (lf 11342766245) (lf 1022431477239513148) (lf 11342766245) (lf 11342766245)) (lf 132506252353741) (lf 8121147479) (lf 139654620758136)) (node (node (lf 33538930286629) (lf 7674566188674247294990) (lf 33538930286629) (lf 33538930286629)) (lf 140202699579599) (lf 3260681) (lf 8412634127599762243630))) (node (node (node (lf 113261375783055) (lf 9371972933313251541088) (lf 113261375783055) (lf 113261375783055)) (node (lf 104466222547104) (lf 990906279042613296) (lf 104466222547104) (lf 104466222547104)) (lf 893027) (lf 3514795)) (node (node (lf 14564139161) (lf 10738229280) (lf 14564139161) (lf 14564139161)) (lf 121509793849485) (lf 62129454063665) (lf 125356003328046)) (node (node (lf 837765199679471754) (lf 1022431477910601798) (lf 837765199679471754) (lf 837765199679471754)) (lf 48934106488855) (lf 66527500640313) (lf 113262180548666)) (node (node (lf 4228325427) (lf 101165002326036) (lf 4228325427) (lf 4228325427)) (lf 123709890961617) (lf 3162395) (lf 7527109350565335220276))) (node (node (node (lf 10805715085) (lf 1022405085738827788) (lf 10805715085) (lf 10805715085)) (node (lf 125358017388738) (lf 1044957172092174398) (lf 125358017388738) (lf 125358017388738)) (lf 1958091) (lf 3408241)) (node (node (lf 11208532131) (lf 16845668388) (lf 11208532131) (lf 11208532131)) (lf 12322920481182758551622) (lf 2007267) (lf 117660227125306)) (node (node (lf 105015240155303) (lf 14496325720) (lf 105015240155303) (lf 105015240155303)) (lf 6510288983) (lf 2072827) (lf 136353267253326)) (node (node (lf 12416622761) (lf 14765178902) (lf 12416622761) (lf 12416622761)) (lf 107598678076773038304280644) (lf 3375413) (lf 8486529193584326639668)))) (node (node (node (node (lf 1384601) (lf 9371909862027747311674) (lf 1384601) (lf 1384601)) (node (lf 8389107765) (lf 7231952429390097743908) (lf 8389107765) (lf 8389107765)) (lf 66528037642343) (lf 3547567)) (node (node (lf 1220629) (lf 1022435872601735188) (lf 1220629) (lf 1220629)) (lf 7047159881) (lf 16980517101) (lf 3416479)) (node (node (lf 126455515504802) (lf 1022421581366280248) (lf 126455515504802) (lf 126455515504802)) (lf 62127843418129) (lf 8389566517) (lf 126459138850916)) (node (node (lf 1466419) (lf 7231979437793722482700) (lf 1466419) (lf 1466419)) (lf 2834458) (lf 140203773386943) (lf 138555109113976))) (node (node (node (lf 7453250302387237781643) (lf 9298194953222417596492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819341497) (lf 8560118003799113007142) (lf 12819341497) (lf 12819341497)) (lf 132506789388457) (lf 3227993)) (node (node (lf 3825410069) (lf 1022431474957811738) (lf 3825410069) (lf 3825410069)) (lf 13758980291) (lf 16175194343) (lf 1687630)) (node (node (lf 11879653541) (lf 12617277500) (lf 11879653541) (lf 11879653541)) (lf 8855446076609906966728) (lf 1040503) (lf 117659421818926)) (node (node (lf 93091568025198314593337380) (lf 14765113358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 139653010940110) (lf 3244301) (lf 8855364992568851546158))) (node (node (node (lf 3288473615) (lf 9298194966416557129828) (lf 3288473615) (lf 3288473615)) (node (lf 13356277955) (lf 999903583229427768) (lf 13356277955) (lf 13356277955)) (lf 909387) (lf 3457381)) (node (node (lf 12483518610) (lf 1022413883442593828) (lf 12483518610) (lf 12483518610)) (lf 121510062301325) (lf 132506789224625) (lf 139649654702126)) (node (node (lf 4094042149) (lf 15235334214) (lf 4094042149) (lf 4094042149)) (lf 122610110882003) (lf 13872496542763149099064) (lf 126456320278586)) (node (node (lf 4228325399) (lf 114359142055956) (lf 4228325399) (lf 4228325399)) (lf 1013431976714698912) (lf 3277089) (lf 9297996781644673400884))) (node (node (node (lf 14027071633) (lf 1022425976460066828) (lf 14027071633) (lf 14027071633)) (node (lf 12027664488512367419458) (lf 14765572166) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 2056395) (lf 3359091)) (node (node (lf 12013854883) (lf 1022431475763118118) (lf 12013854883) (lf 12013854883)) (lf 114912858267791) (lf 2023651) (lf 117661435084876)) (node (node (lf 105015105872015) (lf 1859804) (lf 105015105872015) (lf 105015105872015)) (lf 8120901705) (lf 1711436585663037500) (lf 138552827412566)) (node (node (lf 16711622809) (lf 96767358402586) (lf 16711622809) (lf 16711622809)) (lf 9003074085041039229092) (lf 3408183) (lf 8855473082258443518004))))))
set_option maxRecDepth 524288 in
private def p17467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34c03e45078d3e1a042784335909220f428384fd09ea0cd4563856e8bff2bdc2e945cb8d32172a2cec5dd01d50cd619a8507867a2d3a19ac4470bfe2d341968334880b078448543bd810a02b219ac579004a0e2c5a541e782d2063a055c849086a111c169883d08ea1f6c27380ab09fa13d42b78475090215e42ff840508fe079c1de81830236004c00783350a0e032c05743bd89fa13d42b785ff0af201d40bf80250716032c1de8927116a078448141e789fa13d42b7857903ce1674309864306062612321c07500ad16f656d85bc8b3b0dd43ea87cf096614ec2ce86a90d5a1aac34f86350c8614841a7839d04d60ae43dc832d0f81184e08e890b112205b448d43358bfe0cd4012838b077a181614483128a0f15e428384fd077e0a1c1b9895d0efe1e6413e87788bff0e3c19e8024880b13f427a856f1296079e11581e7004a035412c41e7845601fc12c40ab88ea1f6c273883d015608ac240847503ce061403a8ac683cf15e42bd81e7105e08cc3d841e7845e08b43ea40ab909215a423a87db09ce10d4223841705a620f40fd81ff07e604441f385790a0e13f4012833d066a184c14581e7015617fc4038405100117fe30285fe8c272d4405581e783d215e42ff8605100e200429d81e68c0b086408288e5047e23a22ffc57b0fbe041447b41e7834a053c2bc81e70bfe181434f861f0c261ad410282191616201a300c6930c012d462bc850709fa2d42341c6930d0613c25a8c36f16952cd62ec85c18d2e170257bc68b0bb91f6e41e8b350fb5101629d84b306de09ec2ce8af708091f6e27e84f50fb615ba5a3c6690c2d2cd65ac8b5092871a642de491181aa01f603e8024909320f427e847509ea138c270856d16a62cd2169c83d09fa11d427a8b5b05a610ec27184e1166a15b2169c83d08ea2d7c1698145088e138a41ec4fd08ea13d422284e1055e15aa169cb5b167e0b4a3edc19b158d0b4e5af8b5b168e11d42bd84e705a6250c0fd883d043e1f6a41ec21b16b90b4e18a857b104a00940fd833506761fec424883d02220ae424d821911ca0b4c0b0891096bf2d6c5a384fd09ea15b4223844508ea009459f84e700fe096a5aec21d0ff52d6e5a3850909fa15ec27a8b530876250c0ff856f125e03440e788ab03721fec10e87da96a713f427a856b01ae15b25a3c4f509fa2d1c2b684450ade2d4c5ad838516a12d6e1c98b5993020f344c24b578b7a1a642e84b5587ae0ea25a9c4f509fa2d1c2b7838f16a30ea44c04b4f86762d361d2898096970ee44c24b498c6a0d425a3c1fb0af608a25a2c5b50d1618ba5a1c24b09c52d0603a802481c3035c01240df81c2002406f4b3f833606640124b3d873a147422c857c960f15e42678b06967715e42a684c70b452ade1178aa48c832adc3204b1f963e168a31ec6930c792ce61fa8a36966f035c59ac14516670204012461b8c3e186a334c67d0cd12cc61bb8a8c965f08bc5704b2d8ca20f2a595cabd0d352ca629d84b30b292c9e13e84048b1b127c2c64b25855a0092591c315082e13822ebc6970bad177e2ef85b78b6e005a305c68b0c15183e326860e964312842704b1f8a06083258ec4ad0b2919c626284e688cf19c42334b1b8982168258cc54f0b4116b62d6869c962f0adc1ce4b158af6054c11a821096271aac3204b11803a0084078459b8972166a578c4c10b4d19562d68643073d16be2d78654872b12b45784391949207844fc4371872200841ca436b86e214041b54b0f897614fc1198596961b14ec585c4b30b2d102e1f4840a96130fb426482830aa21052583c23b0b4519be09e813707fd19b61f683f1023116c62d8866d08cd17ae233816f0cde1a7c2f546498b5e1922582c57d16071a6c580c5b10c822ab257fc34307392bf634f864295f716541a1c3430c852be620c840695ef199c357401587de0fc400a4af58a7a1652314c67d0c512bce1d184a70b212bc629f859495df16c435485968ceb136c34e869f0ced17a62478ae509b617a4355867495db146c2be4aeb87d614b425183fe95d3054c0c24ae7831a137256ecadd0d5117b62f686678d26199a572c14d031a05ba54aca9508cd2b8e23386470cfa19c2570c1a504090b4e1ce82d30c821aac3134adf8c822b76355869a8bdf19f42f745b78ce616da0eac13701ee04320e5c1cb09f60752073c0bd010e028407385cb15b71a642ed409580c60392049c0950126143a56cc1a7041910361f6840d09092b5e07b810b021214c40e74ad582760092051c09101452b4e50c84d71425178634c85e095a304dc07b811a82ef05dc567c13902392b362bc8547159516162d8869b0b092b2e26782390b452b262bb84a30a5a1632563c1fd03fe0092562c2b100492b0e22d85850d3616c4308867f040a1194278445b88ae116c278820515831a0c3498614957f00641c94abd8d56184255dcaa30b2d2ae655483c8956f1aac32743438b5a1ab219fc33f003a0d0a54dc3e70a46125454d4ab5894e0e9a559c1a703a52ac61f583fc955f174c34585c4955b0ae41ce4aab855615aa554c44b0c9d163e2bb858e954f147c24c821f0afd2a9629f859895471ab4550c69f0c252a7e0d18204953b15dc2c64a9b820a0fea54cc6410c8616c42d6869b0d5a15f422a8594952f119c3568a958d3e19ba225c6ab0d51112622480230895) (ReplayFast.packedGroup 6 0x2ef25e1c4c90aa20a0c2074bc18566114a5dfc1050a460fe25dec5210ff11f3e10d87ce977714742c04bb98a5e2a725c8c23704462e3c5c88a9c976f14d43414bb58a5e089c54e4bb3820a06fa532c26b07f5082e105850e87230e445324bb18a622ac25b7c52916dd2ebe231839c975b151c2d24b8b899e2e2a5d5c4990af923a611b82210b4e11e447447cd89761f325d4c54917452e7e11a8b9e974f151c5d14ba586f20d6a5cdc1a517352e8e29581fb0add2de629f8b788cfb12f433e4ba1882e10425cfc15317092e762dc869a8bbf177c0724b9b83421f725ccc0cb01652e5e03b82ea972b04ec08e4b938036007c0784b9188d211c43314b8f89e613ec2d1847904192e3600c83468413082406f4b8b8472164a5c4c4a504e9261628e8984820304041924a998a662a62576c49115d92e1e01a804496df15245b74b85844223a25c1c50f170309841384b7f8a9a131c2d04b7d846a2c9a54cc51315312dee292868296f3147454ccaf915320e74356845f0b292dde13d835896eb105c13d840e96df10cc337c40f082611a4265866f16de045a5b9c41706ea15625b8c0fb02112dbe07b83fe96db097c142494b92961a92220c5130a6e2cf41bc839d04f61914220840e96d70e8c5784b69898e153415282b3081d2d9e341864507392d8e28d8b6292f725ec1ce4b65827a045a5b1c49112f52d8607f8116953f147454f4b5f894614b41c14b5d854a0a9c2b54b5b80760c325acc6730ab218c434644418cba105c2ac43fd88820ff25a9c5070d592d46324867e95e7128c5794b1b84d62c6a5a7c5270d3e0acc2b74b4d8b5a1a3a5a5c14908992d1628a841b0ab52cb657c8b2c967b0de41ce83590c7a1912593c15304192c7e08285f68beb16cc2fa818e8d17124c3454b1b8d262c5a58cc6ad15fa2c5a585cadf0afd2be657e85ad16792bde2518ab095e714b45584af1894e0e0a577c03900a92b9619582bd06112b6e2678ad98a8e16820c9c19303220092567c2391597133c2d34ac187ee2aee1a786390cc12a7e24b857c94d7088c5644985892e2c5c4bdcadf0af925be2538a9c92c31334485495d86fa0f224aac07f01e1252e2d783c88d5713341da85a08d3f149c2b64699828e1132349c34f0c6e1912348c011015d0dae28b837d0ab10d261b58369069202ba345c26b07ed1a262a38687899a1682316c62d0c7a0d62342c07300ad19f60a68466861711dc185467b86f215622fbc5230bed17a60c685e887fb0fac1fe46738a822c9a331c579163d196e2588ae488130fa420443f787ce0fda203c3e9080d195e34f865a8b731aac2dc46318d56198a2f9c6730be5171e33985c68c4719cc318461f8ce6188a003c68b000d174e34585d28bfb187c2fe46398cae18e2315c6570c55119e33e84668cd719f433d465d8d261a422fcc6930bf118de34986368c671a4c32e461d8c3a18ca312c61d0c491936326866a8beb19342fa46218d321882278c68909e119fe34384f08b771a1427845b98cfe13c200bc5bb002d16ce2dc80168b5716cc00b40078b56001a497c4ab07d22be21fcc3e707f10fee1f383fa8bf715e42fd44818af2120223ac3ed08e922ae25088aa815715dc05549278af22bc22c6c5770b19246e2bc8b1a921715e458c490380f20112337c3eb0cdd23de2bb8af291d315ec56c48e5806601122d4c579159516962bc85a48b4715e42d145a78af2169a2d0c5790b41164e2bc85a8842b15ec10a441587da10521ffc3eb07fd104e1f6841288230fb4208440f87da103a106c57b0419083e2bd820e842315ec10842138af6084a200c3eb080116462bb85928b1715dc2c843838aee162a01ec49d070500ee029803b007a121234ec0170142172c2d9409d8ab21a3c34f869d0af900fe287809d007d22d65078a69078e29aa01fc47d08f600fc00a42f980ea0be401e80548c0b14a421d856a8aeb1254082816487fb14a455583fc86db0034162860484cb0dac1b68265050d15ce2b984f30ae9034e1c680d29157130c19684e69093130c222832f09c120f6225865890030fa425b8543100116160a785849003045420345ed8bda05ba3efc53f15de1a6a2fbc3e70cb217dc1fc81bf082e07a42b647db8a3612442bf45fb8a8e12022f3c5fb0baf19f42f340db8bae036a3e7c151153d1f06261833109cd184621a84bf09c5161610285850c211ee6597822f15751aa60d7850e8d2f054411682048d0306fc32fc65f0cfa17ea2f2c65d0d26179231fc5ef0c2d184e56084f08b6b048c482450989860cc427044c584d628ba240c4c10b4511d625f8410878713140ca84e287070fac294843b07f90cd633e865e864f1a2c2da801685a70c9c080cb45002d02ae30984f5107a21242238475066a139c16980ab086a105c1f985090a0a120426983830ad2066c01280cb01a218fc0ca811107862b3c080463f8a3612441f381d1039e040c10b83f909fb15fc202c65d0d261a821e1c8bb125e0464202438392de13d427e807d11b601ac2a9856f12f60a6c06283c7064e18bc345863f07060d541e182890022097c4aa834d115611fe06780a487870d542bc847f08ea25841ab88bb130a03240128073061a0f0a309c2f3066a11d4273883d0af213f427a819b167e2b1c2b7838b071e2d2a03ec91100fa15ba2e7c6970b9d034e1c7802480fb)) (q (ReplayFast.packedGroup 6 0x180e0a881a5022a07940b785ef0c0532e65168163134d302e2798c0a9967124428d83f89807319c60145ed822a17b46594cb78a8e168a65ac41b1001319e005800f01b9195e24a85230846319c32b8bbe8a3f147c59587ce996710644004cb1834608646064c6783de14e42ad4c0787d2319a5fec445180d10e62818438967b14dc59e47b98a7e1ee258dc2b317f92b5e2908b1a8bd312c42f44137826e2b5a657c1a5195d2d962638b64993712b46154c6f8552326a631c0bf18c5170e02d85c2968b14d45a24c6985560e5a321c3030c85316e06a8c6e97cb05245f24c3b87b631a2604c489181119ce25a867297bb04fc0854bd980c22f722f8c06d17b10ef605b83bc831f017c0c78c5b0be10a861508c3a96db0aac626446d85422db2055c46d015532be0a7822f04092d962a68b64952f0fa454b8b0c995b097c2074cab85be139a654c2b3073503860a280e0994f01ec0254ca5855e0e5a2c8c4a70b212ec60848bb10215328e29483fe994313441864c9f98fa029264ec07911c9326e03d80249183051c4604be98102051c26f819c81ef03dc5f44c9989860af42508484981f125c6074c978a9e120264ac0730075324e15a82d09923149c5b5428785460a1a647c579099e168427f848497f300745fc4c8d899a133c26387bc991710d42b94b8997120bb2174c2e905da129461d4c8980ee23925acc54106f22d62643c02900b6010a642c06b0172177a641c1bb03e932061ec8c7f81aa0e6a63ec00900892f9606b8be498f70ab413a4c7985c6011a63bc0d70ad20acc1cb425f84be0a8413849618056010a1dbc54f076e258263ac02900b6013a639c43b093a138a638c4cd0b4d31be15783db073131b604980a498d7006400e839a98d30abc03f834098cf141c332840a98cb000402143338666034a01bc035006e121261ac13718692586266859282f70edc4b0417582ea05ec2424c63810e06ec0504ac587a203c255fc0d10149253e00e8abe81e7048c0798106929b05240a083fe918302045624015807200522e2c05d0b8922fe46083c7117d22661e38922837b06dc470891d037a2262468c05d1115225644a80c111a123c64a6894f052a25a22dacc630b6a23c244fc0c5017a227a037c06f0062014a5edc3eb07e22f6a44dc0d10735225e15582748373031c04780a4836f06e444d81b7112d06e60dc81bb11c5318e097812911b9253614e829912993186031806b110125ce1718276838f071c4ad491792d20f1c4ba48f991f2245c092890491f304cc09488f892cf259c1e38972913b227c1e3889c98bf261c398c3eb07da1cc262ec0cd0151315e04880a68e631cc462b841f08461c7a62dc5c10099256e1f583f112b5316605c80ac92f3261c4bc85571259315e1f583ed0e52106c3904c5587da0fc408d4c5387d60fc40a1810c98a3124c1358ac0989f254c1a68978989b0fac1f782748c9b19342d94c4b92f225b41e388d884e70b6415482728e630fac1f687230e62312620c872a988f033c05442db855201ec16d834697ef01ec5fb4b5d89fe13dc5ae495b82820432459c52307ea06fa1abc95b12e60d5c4594033812200cc00a4c4587d60fb4010801f0899310e0408344988312b42998596987f11a42388184987b0a941cb4c3b84be09d261cc099015d30de09d811a8163023c06380b0986b03dc0844c33835605541064b65882a2d942074c318802050c5584c098a2a3022617c547184130b603c808105d52e5e03f8b96985714fc2cb4b2d86fa2cb25dcc4c11841089624f8225177113ae346855c89d313ac23484e89853128419b84e08ce70fa43394c278a4e1632320c64112b930962a785a496b312bc1f4841f16b1032606480b28c6318c434d4551850615441b4459d864e1672611c4230ab1308611b85a2983f13044854c1d88ce16ea60dc3b516fd30661da86888cc30cd4323462b8c561982555c279055a2aaa0dac1b50b71305e0a18110982b0ab413c4c13834216e236ec6dd0a421b5a608c2ad04e51b7636e85250da1303e15b82d08dbb147436e84a30a3a2ed436e4c0d829e0812605c503039911fe0d38ab308fe0732604c42307ed195e32b868e8a3f147c10d857e96c314742be443988722d8420a4c07888e00922b0c33f068e01d4189409b8ace15842874099813602642874c05806201bc02242f185e211bc1744c03835605541094c01819a0292188c47109060bb2185c30b06212ffe1e38a8c97fb114400f839897f702041a34bf980320e625fbc2df068d2fd603d834497e711a423b82ec97e3135c549426d883209b233ac48b0ce92fbe149832697db19a42dd4beb81f604325f4c137022d2f9e04880a497cb15a410045c38052013c02189430b85174605085d101592a8e2cb8aa304092f6e09f810c8ceb19d42be45d38282042a2e2c0b917b6022c2e285d301592f8e1a5850e86f714dc1bd835897c316e43464bdf880a0fda5eec05f00ba282a5edc02d009d2f66035806113690a6e14d896892032564480840312e910be2d9864d085d16065a6858097af19743574bd581a202a25e9c0d5072600740784bd1835a084a5e7c077009517462e585d0979b01bc0254bcb8976165a5e4c52f044a069c54e8471042508ee11d8153160e140c10a4bc7841e084428184790b4529962498a64978b0adc16a4bbd8a4a) (ReplayFast.packedGroup 6 0x69428b85390b7218d44508379069e099c283868f197607a45a4809f19ee105c591863b12e21fe441f87ff0f2120fe0d285391646145c283863b114233dc2dc863506f20d3c20b8b49013e1a3c65d81e904ce25c43fb8ce88ff3105c1bc851707e618e420d87f7107e218c3fc49718a5e089c5da858f15ee072c0e784690a0606a42d0810b07a222c609f825a9143021436046ff9592163437f871483ab07546804863898230a23ffc49d1a411fce29c81a50fe607bc2ae868f12ee141a3fcc51710c632b45f0885e8fef15345bb8cf88fe3107c20d87f88d1b1fdc5f087fe8c9f1fc45f087ec8b0314b4251868c862f0c5c57641f384d607ca18bc41b169907ce18b8c92810b2c8c28b80850ba21b0c1be817b0d7e2ab43228b130cba193c0f940858a72145c5c586c306fa2c8c1aa8553034a307c1d48ccb0b0234c41f489710d8e2da41cd80b501a2032c45080851161332e0d2853916462e2c36186cd183f0df428b817b0d921afc5f08aad0d8a307c3224b8b9646153c28b8539034a0ecc5c58b7f0d6e1b2466586c69a6b12bc18d84d89a6708b43d54b65955a2132591c45d0d9d10562518bb4858f0df435086a50cba16bc1b58b23079103f62bc8b65082a004c00580fd058d2d365a6836a996b2bb43188cb4983f128c296837d0a2e18dc32e8c1e9a631a0c3508baa99d31e6420f879c9997107c3a145818a7207bc10d85810ab91a5e0d28696983f33a41b54be187ce2f8428a45d18766307a042c0850ba130260a882048dff1bfc6048710984712e466541f38a7215640f9855c8797125c248870283e7155c1e583c900d60a740f945df862a0f22177c47705dd07ce0f981f10bbd117629c851708b9145628a8c2296332c642cb4d29866e34a23e0c49f0f8131662e78c589643130c5904d2f86360f22696c49f07851ee60a787b897db2fb406b83dc8f7312b43dc4d2b803600641004d29894219c25f6c3dd194a0f7a3a1c3e917da200231cc3e704d618e239ec73d17861d0a3abc75717861d7a604c51707ce3022693c51707ce1a0a2f4c41f022a17a2551c2bd15452ad6113852f176a2ad42c74d25813e072a56ecadd15d9342e6858aac9a470f9c60e4d218a621a3268fc4bf06b1335628b8cd49a3b00640ce4ccd893633325cec3e7173a2bb2346c3790a2e1a32337cab104be19ba604ccc7181111760d2845c9a37045430a860103c92cf615c8b3c995b0fa46564b21865a2c82656c41f19ed2ade5a3880089d7304c275445d956e333c357845d0d052ebe350869b0d062c4c5d74b2b829e08746568b2b0409332e15a8cca9a3304546704b1d8a662c7257ac4ad15e9345e0ca88aa999f16543578ccf0d5933de28b8cf69a2b0fb4224898699df12240c68bbf0bcb17942ba4c5d831207a412c468d8b7218d43468cee9587311c62e82549547130c1968ac305420b9a338c1950ce108c611884bb02a22a8a5a4c51706f216e45a44b53831a136a0d9c423091214cc28b86b10d5e2d4c19a865d07f206cc2ad4d1389762bea5a9c3e70a66145c5a94d1187d212cc60e4d0f893e162a686cabd0cb10c3664a830c9a17191c672c2b919c934262d185a5099a0eea683c49d15612dce25c85948aa32f0c5b9855099bb0fa466e4bcb84622f2a5bac48b16092156211885486b314dc1bc863d0cba0d645ba867a995b08745dd4b3d84fa2cf2620cca7198a139a218c4bf086117ae1f484b7022a17aa57dcafb162d20f6620883d181110c62188cad156134163248b169a072784545834d14f5333e3418afd175d1196550846495870cb45618cce99a7334c350446588ca141a667c4a1065a333a680c54d08e933fe029830c99fb0cb415e82ea8c830c6c3208aac99f7191c5564cdb99520acc66d4c138a72304a67cc4c7081d33de29b8be10cf533d6155827899e709f46034cf187d212d415c8466976f0fa45db4cef8cf633a6674834e8aab18dc28e83e70d1609ac3418555069d2b0e602830c89df069428e8ac288cb1194277820499db14a45594ceb89a20c3a674c41704ce2ac2673c549081d339625e8466958715145614ce3822a196a670c4ab083e14d42034cd987d23362354c5411839024e04980a68cff004400986a889ab09ac29083e7056e123419a862908ce1a2c26a82d08c5718ac5e24639869e18e433f42c7858e121266fc3e9096a119a09bc1370395337625a85b084df004c1378ab28cf7145c33d4cbb8a2e32ea604c26b181119ee29b867a99b7007c2294cd98a821a0a5d0c5ef0cd605bc26d81131741335e263854d082133561bc835090d713344354cd38a2e1a0a666c2b7199921ae15e886a99a30b2c26e4ba58a6e2e92667c2bd05d9333657183a09997126c233486b86560c3a431c863083621aa1fdc52104d60fec1d0c2b70741332601b8046998f16e432c43fb8cc20fea662c0790095330e234847705cd33062908489084609ac15b83f70cc20e821ffcab307fe09c265fc037120532f600b861d064532ee29b83790ab9319e03d88e490e310644384b5b88f211f42418b5a9863107c4304bc9986a10020d5c1ab18ce08525accc3108a22ac21ffcab300460ab408483fe95ff145c5ac4ab3880230c408445d395fe2bd22c8c52f1792319c048447f87461642048c1a708fe024455985d3039d11fe0d3847f0216007c0a080a5039d))) (q (q (ReplayFast.packedGroup 6 0x2f1416a834f011a019c060869c813f120c173404181b60d7424887f90836108c20b800707ce13cc07b80410f2a216457686a30d421a6c31e8b13155a132c426852d178609ec1bd8852808303dc3fc853901b60d74248841b082e001c28884fb09e603d40428b610d461a8434d85d70c6e1974589834f06a21574556826707ea027c0f480411096206423a8221026d010625084f709ea130c1968c990c7613940a580410312059a07bc4170b5a1cf400387f901b6108c2d685990fa6053400387f901b6108c20b85990fa60d7424880f70f8611744294599973e1662265c4c9099621343e982b90cf90aee27b84f5057500de01b80448b5b0d7406d87f90836001c5b185ad155a212a2d6c0db0ff2106c00384230c8a21b22ccc085105511765e1884c8827021440f435d8a5e001c39c40f782d21fe429b837901b61444279845d15da2e7435086370c7a197466a867b1976027c20b81e90b3208840e580f7082609ec0ed835c8b33001c3fc80db09e614dc1bc8aed0d42197428a8d1f1055117604287f886b30d643fc80850ea9116657686a10cba115629c836a86b314bc1ac84f3000e21142638c2110890d6600383590ee50ede21184b1031a19d21acc23701b612443fc851109e6131c57686a106b21d9c1db8b050ec90dfe2028a9e868710a40968cb2857712145c382ea85072ab41a18b7281eb0df4361402f892a19f2003c59905061b0c2978007005e1ab457e8b17155a1de43228770805f166422e87f90a6614bc2ca84bb0b59001e2cc87f90a5e1d5c2cc87f9050614cc06d83e70a221ac435786ad066a19ac3418afd073e2c5c1ce8aad005e023422c845f05761d64211845509b2136c1fc837f00da0c8c07a80070c5d1d66297879c8eaf2c743ce473f95ba2ca239ec4bf185111061d884408b332a643fc44558a662c745eb8514850711743fc85330a5e14441418b290b2a16645878455097216b41be8b610d4218f432e836b0aba105c0ef8ba50e7a2e7c3ab87588e7b1cf439f45ad8ec22e7c3a342838ff214cc06d852f09e61abc356865d15fa16b41be836b0a2a105c20d8aed0f3a1e6425f8359081e1dfc1418aad0ef1117622e87f98a561b2a322cd29066e128429884f709ea130c64c88ab03362d6c1508cbf0c7510b60a88ce486a72c2c55642d584d60d4a168c2b7092609ac1f38661162e2b5c3238645066a18a423386370bbe0b5416884b306a604bc14e8067018210b2315c26b0c56193a3f8c1a50c262cba3f7cae3155919ce20c867289fb13f42ef47c387ce33943518aec8ebb036c2488511160917260ce825881b714ac29880db0f1d154627985a88883144427c855081b71fc42e4875d16fe036c361875d076a0ecc2e484c70f8614c42888441108e15f624c8b0488831444279844106b21164350857c8fdb122c5b0475d8a621e4a1d0c3a115be2a7a2e4c7c3153214c43c9853109e617242d182370eb9172623c85c90b3e2e14298875c8b9314c429584c1089223a43f687ef083e2a4a06dc08501b62cb43e14593846e2e1423c859281b70df43e181b10a222eac350863706a202f4350869b0c6e2c4c1a8839f073a021c050802f01b617223fbc23704422e3a3f9c4cf0b451d76042875c8fe32a643e147ef810a1d7a04ec5350916107c04e47ed810a208a318c48b19c218c42be47c38a5e14c43c8472d810a209a326c4af09621f0a1fec5290982151c1fe442d8c9a10b20d9c1b31639198658b86610c9d1c5e26683088dff0c24302c2a505110ff624e843b18e618141fe84e1166e15b2377c5330b29189e58086268d1f068429285068d1b0ac45a540b38052013204cc0b3015e152c04c468b8a4e0e0a340cb51162d03f625080fc8ca72bac61a841084df0fac68a41ab894a09ba0aac1550355193e2908a648c77128467e45df8a421a2a2c0c495177d15fe24f8bb48a5b105c20d840f10d9115e24a8bbf020a1a02218c4a109c50f9620d886483e7124c0f943418d2e2d1c68c431f834a346c34b425f855e0d020f8cbaf0afe115c22c8b6683ab153467c40fd866e139a042c0850a72069407e845708c6145c4bd808481fb145c6984085810a154c0ea85df03aa0fa4591808512fa03f438b837912ee0f345bf872c81fb0754591897d07d20f9c042855301fa0de44bb83cd159e2dfc38f81f1003e035c065811d125622e40f0890683e331a41cb82b315e503f60ea8b2312fa0e8c1e2858107ca0fa41f38579010a1c4429684a315921c4c263854d16fe2cec60d85a901260f441e7823f0ece03f445388d712d624ac12f81f112a210c438a80bd063e18e614a859c8b03075404285530b02177e361837106fa25da2c0c1d507d22c8c0428539034a25f42c0837912ee0f345bf879907d20f9c1138ac90e3d160638b852f044e0e8c37f41d59646021428b85390aa6069428385b90d1e18d431c86c306e20df41b5855d069e07bc3fc81d50dde145c283868f06d6105c1be863b0d06194c2c087f70c9e130424f85df09c1193e3f8868c83ab099c20b8539034a1fcc57987ed0c9e106c1fa87ef03aa28ca3fcc0850c721b0c1be855306e22ad43a7c3a9151518e60d285170a72141c34788a1197607bc3fc8751034a14e459185170a0e18ec67b868f197607bc31c85810e9d18e620b83790a2e0fcc31c841b0fee1a3443187e48ff3) (ReplayFast.packedGroup 6 0xfac2248149062e113c0108459040215fc15982a7051a134c20983f1023611cc23e850d08d6139c0208251048a312c106812309361bf2091c8cb127224dc47188fd126a03140358123002e0b4c30e82f50652222460284268937087439c44898b02343465844838566117223ac149062d11760a380da88b311cc235824b09cd1156239846b16850e062208381100d110610f821d0fc1104e1f583ed0292104a214c47308d6139a213c87d12660b3c49b4413855a113a204c49109f90fe662788a887ef04b409888de876f0fb41f88199032a04621d8c4ff09ee15ba1b3c3ed07de0d9c14443a590e221a21d0c3810432238a1c0c10510d10df61f583ed06f90dfe0dd88ec86fb1ff420c880286f723d448c8161110d0de609e866c80370fac1f6801d003611321b5c3ed06d6108c20c886e86d70fac1f68c3110cd0d7626b891886b70fac1f88bdc86b3041447a43518346148c0a781050aea179c0df40978ade0acc34c4015812e00521a1c2b308990cde6358325855e0d1218fc14d19dd0c5e15880da850714cc1414313855e2d02186c0f50ab90276289809c85ab2a1c54082f513810b1e26682bd06250aee25c86ee84f710643af41db8a4e2bc20ecc2a5055e0c220ebc43519cd07260ba803a832f1acc552408d896e02320b7c4b3029e126c54b4167828a06720acc2bd19d504de2a28b7a81ef150c18f40db87da0fac227408d845a1a5c08a863f02dd01060a1810a806b029c62b8bd0800f144406d87f9000e14dc1bc803515da2e74350863d0cba15740ed835a806b1fe42978085006a1d82003c0db0ff20564361800715da1a6c58986a103621444556808c800f036c3fc8041026e001c29784f302ce072407b81968393001c29784f317721e720b3c7f90a72056407a804101b6122421184b10a2a1a543358b5282b304dc02080070ff214bc27985d10766164c5bf85a5045605640cb80850bd21d7a0acc0db0ff2010409b800709e60ecc2c98b7f010a32d43af4137826e13cc0038bb9039104de0e480db02b2124402080070ff20f9c298852b09e6059c042853909821b0c07a837115da04dc350875f0cba0dac20b81d5058e0a842508a7904d6202a0e4c7f9006a075c0ac80410ff2036c28883b682b314bc3fc803502b1059e04286ab1026053468540f782f62ee40428817155a0ae401786468083001c3fc84f301ee12040208167010a08dc3d74167800e13cc48d87f901b614bc0b385390ba203d436184c102f62bb409b86a10d4a0b1c32e85af09420dac1e483a5082e0c5454584e906c21a140ea8a7f137e0bd43de40f781ee001c3fc84f303921f1458381d7810a206a0e4c00709e605ec2d481670eba1efa0cbc085105103de07b8167800e1fe429784f30b5202143fb87b082b3021440e40f78a22036c24487f908462bb4351833507f20f9c07b84af057219d40ac846681ef001c27987f901ee1b0c35580db15da1a8428881670b420ecc2d487ba82cf19746468bb70c6207645a240f781b62bb4351866b0d421fe421184890362144469a808c818309a421383f6811b0df431b834f04d20d4456b8aed165a2be434d80bd0ca22c4c4ae839f00d6021c05085cd0c460c9421184588083154400340358fee001a017c3e7005d001e00380c101b62bb43fc853901b6124402085110d460cd41fb82690ff21a8432e866b0d3602342ac855b06d60e041a1803501ee19d426c806d160232f207bc03501ee1a8432e8166806b1fe4350865d0a2201042ac80f501ee19ec34d8b13006a001c429886d08822d920b3c7f9010a1444020855901ea19ec00384b102ce065c2208413173e1f1a0cbc75f173e1f420b3c4af0c9a2e7c40c40f782ce036c02085110d461fe4350865d0cf619a401a80070a6a04dc5a286c3173a065c25484ab096a214c42682bd07620cac07b8308832f144406d87f90d42197402086a30a6a2e745a2866903b2101a0b3c0db00821a8c350865d0cd2023401a80070ff2210c1ac88410a6a24bc5a281d91a4d04de29a8316806b0d7401a8041000e1fe406d851109f213cc57686a30d421a6c19a86690cba2c4c2ef867b06b220e44208aad0a6a2d145db8837062e1564361837507620da407bc27b03b21022060c52f0f4500d607b84830942010406d852f0a2203040b38337026e065c13382e7006a0baa09bc0070a5e04dc427419789222f7c5764167877e052e1d48a8e818303dc241847902960cb4250853109ee13d406084e705420c320a5c4a10a6214bc5518d29075104de06d849509420cdc23c84e70906052c67d83370942010400380db07ce14bc288833519ca0fdc3ea8267032e0aea07bc00709ee13d464c877b01b603dc5818aec81ef14bc00384f709ea32644278aad0c8e0ae428880db0ff2010407b813707ce34a401787d4826f1e8c07a849116c21a8c35083350c6e1974659855f020607a4692835081ef14bc00387a30a22036c3fc80410922085c3ed86a3066a0fdc07b81370d4219742ac8b9d0ab60d340e481d71a52088411e89dc826f14e43fc40f780821fe406d82170fb61a8432e84550d8500d623c84a1006a240c65540c189ee13d464c863b115600d4481408d86fe177a020c51101b61fe4003835d008202344c28358811b10a420d8427036221041358491153e0e8435186a1066a18a431b8555181e)) (q (ReplayFast.packedGroup 6 0x4841508135025e042c47042a182420fb41f88929024e046c48241c78a3a0d4a050c59d03090006000818500c60d744a9897f04e60a6c2ce4001830a0d744a9897f04e60a6c1f58917038e227418b892300020a844ac4001826a0614031895317de16fc2d585cb07d60fc41f78c4d04ee008c164804300020284085837e862f06144a9897f04e6245c03184ff09ee15c41ae850b07da0f1c4908557026a00ac0f0895717de16fc1bb8317189a222c011801518aa0dbc1f2885083c307844a9402b830a254c4bf827300c622fc01581e112ad00ae01583eb07de2fbc2df83510085071e0c2806306ba254c4bf827307d60fbc6268277054200841648be7117e00ac02185bf038e2fbc4ac83c712ad071e0e381351131071e09a812f1242071c475435d818a030c491435980d623421a8c2c904ed0cf61e88982864f138462f431787d60fbc13b896505920b8c6438880853f0fac1f684df0d3109ee1f583ef12e5087e4bc879b0403261c1ae896c83c30fac15041bd88e60fac23583ed089211742734185830a260a0dbc07f031f0354078418592a62364626801d00422b144bf417f804202920bcc24d076104e6157889a820f071454e40c180f60b7c0254089827205e433640058bba182c2ed85e10b9602fc09681bb014207d400280890a72145c19381070b72125432c80c082d70bcc13f41238062240a08fc187021a0612063c47308d60edc063837909c5031e063846b078619c409e8316818f13fc27b8409018e15b2016c123125a00b40ee83ed07e205ac016822b0246047c4c3847308fa0fac1f680c70302065404b844882d313fc27b856d0ade023e0688bfc805b00b404782411291025e27f83eb07da13dc04b856c821b0fb41f881390235023e0868169021a08d4047802d042e0fac3b18793034a124428d8584811f023c3d14169823e11cc23e8181018e251a08fc12309fe11ac27b8417078615b414f410d82d21b7a047c02d044e023c091892c811f252401682230ea607bc11e808f082e1bf41f584890f25031e1f683f1027a046a047c12309fe0fac23584f70ada0f0c4168867053e1222016c1690402087c49881230a1a13dc04788ad005a06e40e740af8bb20392016c02d0ea5028e28683eb07e213dc5ee81cc811f00b4091891d0a1a0fac1f683f109ee078405d88fd0236047c0bf817715a2048409e8889121e073449e805f0ffa0df420e85f4805b048c48e83ed07e206c40f5808f11fa046c08f817f02ee2b4400f813d1112243c0de893d005a028c45e402d87d600b40c784190f25023e091891d03de06c41f583f103c222b404780af003e031c08681b6811f06c4091891d09fe0fac1f884f7011e06dc629810d127a008c201893506ce15c43d0421f82d2143410f86fd16fa1b7a10fc21d09ee11ac54e873884030fb4397416982d20fb410081150e5d08061f683f102d7047c48441238246261c204812308e60fac23583ed043e08040b584e3053e21b40fd811512b60cf446e416b8402087c0b581e908fa14341f68189048a083413d886d1056150c25b822d0c0509ee1c080d708d6048c23984e1055e2cfa100c21f0702035c091847308d609ec0a2820103f60a7c270819b05a70abc01242018a1a05ac23e8245041a05140c484f708d62a741c080d703d20fac5ed82d304020d64432882b100a086c1a8435988d60e04091847309c2066c1578ac684f7087c27b846b02d62a74204812308e60fac1f884e3053e113c3e981fd03f60e9408688051056086c19e88e2843f05ac20484d306d607ec10f8413074a13dc2358a9d084e0d6210fc36b03f60df41f584f708d605ac54e835908fa14341f6821f048a0834220821b04f6209a220c16b1281109e2208940843f063410f890e82d7048c4c38409084e08fc125812308aa104c484816b1291113e1ac887288270fac1f687d10fa610643e54381824613fc27b856b0702104a213c47308fa092c11f8180874b11cc23e850d16fa08d4125818087030fc41f5812308d611cc27181990216143422a847d048a083427b858d09c213fc2b588f51282058c44383a5070207e4637818288270a7c4c343e58826255a14fc36b07d60fb43cd83e510d90a6e14d829f053a258a14dc29b12e909ce1f583ef04e5104e4b4840311fd0e861d0898688130fb41f88c36874b1cb443343a19212100c4af435987d60fb41d241c5838a311a0c1c98712a60fd447a41498a421022091c12303f6060c00d8149188a2c942b48c4707f10cf6432810510090bd669987e085a70fac40383a1105d060e091818303fe066c5fe4183830611cc235812309ce0cf40ff8bfc83070bd411583eb0306215c1698123082e07ec11a87f50912208217ac47305a611f41f683f10292046c0c0818307d6215c091841703d2143423584f703f6092c3fa8a9d041a0684291885b0882115a0c1c2d3024615a41f683f10292046c239847d07d607fc17a8245048e060c625807505622ff45a542f587da0fc40a4811b08e611f41f5818105ea0654346416b82d62462169c12303f6314c1ac812303f6314c1f683f10292046c1f5890911ea045416987ca86b30fac1f6886106b2200a03ec14909fe0fac1f684f7169601f421442f5824607ec629856908fa14341f5846b09ee312c1268a9d041a25041c088f485a704143d5412387da) (ReplayFast.packedGroup 6 0x26940b08a5082db28ac50389cf143a28944dc8299026602f40b685f4820315fc24f8c27098604045f28b428203127c0808509000a0e9c1ac410186b204041eb8157800a0e9a080c18b0afe127c6138005098631045ea84d9091a137c33884e7031209042fd83f3182e105c10b810113ba055c5138a5d03761b441be86ea82af0fcc60b8a2d14c2269c0dd82cb0de205bc375410189121b8a002c18b07e6123461382230afe127c269857705920014179884911560cb45908d170496093c1208b3f182e02d40ab8001123e239c4668945002a04b414a810082af130c64c8cbf0c7631ec006801302ad00460088013035d00162bf848d09b2062c002841709121ae2002cc910316123461382230afe127c1e1836f000a07b434f85730a960ee4202840b8046007c1c9440587e6044411e81ea83db0fcc0fe823f02220efc0f5ca7114ee0fd4514400586de0d64648818b07e60f9c2468c270afe0b6417184e90332092c1278241080a044434f8bd50a960ee44ed8a291422297c00289a28317309c26c814f091a085c570855309a6137c2bf8c27042e1364288849f08760f0c1b786170cd2062c30d86b5091a07ac58686d883d7154c26984df0afe309c10b84d90a22127c21d83c306de185c334818b0a7e186c35a8bca83171cbc36f86f10a8612dc08a80f706fa062c400840b03d607b4149842e8a231364246857f09be1444393871f0dd22b341b78cb10dae105c55b451189b212342bf84df0e3e1ba41f4853b034632c45bd861484bf13a427184c304bd13f650d8a09148a290c4e9812f07ea0a6405e842e86df309c1b782410bf50be60d087d682fb05f417c848489d71f642c08814891b123411784d9984e124e11186ba891b08ac2fd86ce889f27845ea8a8a87f706a4085434b8026003c1a5430d883216020fbc10b03ee22c207ac49701e904ee28b830c81eb03d45c8875281eb088c56480f4822f04ec08b40f5889e088c07a8527153a11c4243896f184e2e4424681b11806043c1fd80d90426140c5558709020a0f9c15b826b0c9e124c51087350d6e19640ae84b10b61123607a8223162a0364293858f12de12341d3413b827604f42b640f581ea113e5c8872681eb148c1f3844f09b203d40f7853909d513665c88736889f2e4426c8737020a0f9c22786590c9e1c22259c26b1576193a246cb9109b21c9c1fdc10507f61c22233c02117190ab625984ad0f990986156826104e90bd617a822f04661e92231c48d0cd63344233445f80ce25820cbcd05032d0e7629f81970c920e7422f84630b2e1a3c35644f98a9210cc294856c89eb1f742c0882289bf309c24f84de89cb089c37644df8a9210d4308824b0d3d136611188f689972abc63a44bf80f2067225ac56904b50bde2a0827d096a0ae431682f6859f266c52b82cf14a912e61578b32892f105424b441d81aa107204ac0c30129126e28e8b0484e7053c1394493892618aa07bc22d01ed0fee24983fa80570a3c01540b380b602ca0e6c0070399074e00381d2839f001c0e74091800e024224bc2270b21116629d8d1088af12ac2f644558a46115a227c5191825110615981471221083e1078ac90df21d2c0828a2d02220504213c13f04a5083e5338ac91866043c5168cb902be294c64e820f042213ec2388a9c83a3001c0e8441d96220e62002c0bf00c6001404a4413852a01ac06185aa880b129c293857304962a720c2c0d103090596247814d031a0592201c527082e10642b583e58a921d7a070c081118203842b643c7893a10ec65143b794e626841678a6e87632f3c6628256874b122c1c0c22d0a3d0dfe6588105157a17da1bec15101190de62918bb283e7189c0f9436f893e13042714231834608c21b5c31d1509075e25f81d686cf147424b8b0b162d0d4e135835286bb12b426d4359893e1a2a1a9caa7080a2a6a1a8caa70342334a191c53f0fe10aee55482ba85f722cc54d42a18a3a2dd214fc14f0ae90a6e1f385b10bc615d213fc52118a109ee249810507f509ce2c082190bc907861358a9a830b2f540038c6c81c717fc07240cd8a861d0a050c2fb01c5022606680f0802b00541ad80a100c6005402e8875011221ec43c800118c200c444283f502d621fc20183eb07da1e2a050c05d0142223a0b5c2ff01c70fb41f782868143048c00a403185620a7a015c25d04fd005603489188003254c5b6895307d60fbc63d800080070fac1f888f917ba16d2000c003024200041f583f1021610242da400392a625fc139829b030a000c4b18015190a06e44574015800607844ac8015030a254c4bf827312c601ac4ba889f17de0a8200ac95312fe09cc0c280e31895000e4a9897f04e6061401881850142254c4bf8273053609ec06283eb07de16ac00b89430c4a09dc4a9897f04e607840c283c712ae259c1e280c509fe142c16482e3110200ac0218c870006222c00a837706de05ac1dd40a192a625fc13981850062028218bc07315dd02864bf895304e60a6c0c280c501410a862ee80eb030900c602c835918c200c463c427b830a254c4bf827312d201ac48b80c505360fac1f7827b110a16ac00b89430c3a313413b801d0592010c6438323004e2234179805484f7254c13d897e8003254c4bf82a1000206141ae827305360fac1f7827705c6220c44083c700d60282150c3eb07e2)))) (q (q (q (ReplayFast.packedGroup 6 0x63455682b90c8e0a6c66f86c50d8e131c0ab4193806a085c0bfc7b90d9d05b609e8024821700d411386b881eb00441ff827102d903663dc87ea8083152434f4035806a2b243624035806a0414330817e806b05fc06c8041006a00140c980f5162a042c3d4853f1a25064e02080050dda05fc0208ac903261ba40a784d50c8e2c5a0c9c0410dc105fe293896f0d79057655c8c9a82b7068c10c837e823312c425784ab0f7903662938ac9008225bc06c8035000a154c06f80f5023211842568bbd0f1a0b443b74119873e19243598c2a821712b429f8b1881cf2ffc543404183f6149c54e846b1592163c002857701ce04640e7810b175215cc0208143089a003c0bf41198a0606a4020869e8217039c55f818501a2003c2a5810b03ee008c089c3d90725039e0fd8c0b039606145d140358a4e2a74235857703d600d40fd8c0b039606142b7403986f2197c54d4035807206240f5822b0a4e25bc1d88a9d08d232dc564858f000a044c1e28035144624fc4ce8ac313b205740ad8119141e039c39087270e060684292853f095a118c2dd415d84562b0c4ec8a230762267449f83c502b604140738a0f02330f4453640e78dda1bc437184ad01ce333201ac52712de2b2454e84710456001412b80350e421bec10880d90dda09ec38240358a4e2a744b78ac90072044c2c7822b04ae06240f583b1090e11c408c86f901ea083401a84ad0a062aac0c9856b082e0d7433b81e302c605744798a2f152a0b3438141e3935226b41a6898c83270f1411583d907ae0e141e6825518ee0b2c0c98997135226ac4ca898d025e0a5403581ad817a16720c9c163146d04662938a9d12de044c2c7822b04ae07ac1d8829902320f641c283cd04aa31dc54941198456149c4b783b103d6044c54e803904ae0a640c4848708e20b2c08c80f504220d7406c86550ced046601c8527000a163c4b78ac9153a11a42378471090e08ac1d881eb022606b42b781ff031232dc37e84ad03c61ac4594875f086e064c08c82f4835b0624281854b0a92158c106869904aa1d7c15882a707a212ac0d6830909b619e4319866709d619cc18c880a859728e40b189b28533149c2c7822b153a11c4564896f082e0a642b584030a06083214cccf5079a2ce44d48163145d095e234822b196e086411786f084a7046c0c341e3866a19ac26d84f4835b26ac518816314d104662c086330df619e41ae40dd803a008c0ce40398456094c0ff829903fa095c2938a9d08e211ac2c785770132037c619820d0a0606b408983d907a203bc06e856b0072009421b8c3f023229240f189f8853308ac2938a9d08e2084435d822b0a4e2a742348cb704bf08bc367420f93fe280426b8a048227149c4b7811283d708ac56481eb022207f421341eb959208ac0fd825304aa04fc085800f01f630040e741e581ea20aa0c5c22f0e9105960b2816f845e04020b2c0050a4e059410b8223101e0e54358844b066a05bc0c5880c82df123c08285f7061a0f920b2c52702270e9c2c7410182021ab40898aa11961044e0d081130eda04040b786b10bde0cd40d8830d0de6088c5648ce3041e08d43db411382021abc30086b1066a0014293854903d60594407883b01ea088c2c08a9d082e11a434f841103d2044c0f241eb8a92149c25184330cdd0596247854902021ac40d8852702ca203407a8223095a2a741078469046a1edc0c6814d174105962a481010d5e180435885ef066a112c29381650b02085c20b8a9d0d3e11a40f484110226196c0f581e58a7e07920f5c0f510222b343d6410182020e7407a81eb0eaa06c426481570a92001429381a3043232c455e8165107632c455e82190346149c2478b1f0ed507ae1ce825f034607aa12fc0f5000a2044407875f159a1eb40c6814d0316115c40641eb800a1dbc6588abd04320e7424781eb0e1107b620c848883d7149c2a38b1f0ed6062e1d38b5e82db03ec2004165892a2c7a0abc54902d904063b480050a4e04040d18219029e32c430b8abd0bae055c41a848f031620dc56685470f6a2c7c0c681651062040c5758433011a20ca0c5c0050f7220d20abc1010b36055c0b7c0050e09055e384831b095e2b340ab86d282db10cc3294157891e32c430b866b15cd0406080859b01ea1d52080c005106a202464d80f4800b0d640ab8101031613642468c27042e15fc24f84df000a053c0b6816f0c2e2b820b7c299066a177c20b85090dc90016080800503160f9c26c848d184e085c2bf84df029e05b43f281ed0a4206942a1861282db068c2448cb1082e185c30a8573066a17e40f482fa820305b40c5857f082e137c08084d902de07ac12f4299892a0f9c15a8c2319be00bc4018acd0f4d097e0c5849509b2053c08080050afe137c3f187e503da33c430b41ed984e1364246821715c107ae37286eb056a12540a78cdd0cb2177a0b7c16d082e062c246848909b105b6613857f06b212340c5800507e633d40b78199048204440b683cd03d505b624f8359000a04040b7818b07e615fc0cc811109be309c120848d02da1a7c2a5836f19ea0f040f5416f89be309c24f857f06b212340c5800502da0dbc1e18101044613a461d823d04b105b61f98cf517aa154c26981fd17ca093411f824b02220f0c2748b95194e0f5c12f805900ea13f40b6816f07ea293c0b0899e82df) (ReplayFast.packedGroup 6 0xb0c144411180d618e2085c06902150136026810a80bf02f4088404d80da017a014c029031a013209bc3f10a1d04ce13182848207040c3c24125817e02f405b89e6822f045c544829314f9045e14e82911505019e09f81450395017602e806300d6266202ec99100ce282a02dc05d136a016c4c84111818602e44e3410b97b217c44dd4103883e215202ec06300ba262a080c7db0a362f7a02fc05f136d02be02f80651311013e02785c1015d03fe03d834681f7172c20940f988d611ec17540f781ee03e40998125147d03e607b8a3b0252292a07bc127026a04c451e40f594820494526404d81ca2cd402640d9825a320a049c1a3043209cc62e8454811b2ab441a40838932053415c84bd0fde13b458240498092097c02480510456140c3f94051845a1ada024c1a70d75010603c816680730ed4638401381f20422008c2bb1a5d002600f8d1c800b012400484f9094600440208035045600e429385470ade0dd4566810b044e00142bb8013035601441338083069e18d455e8cb10d71020e10b85250dba139404686ea80a30fac2008ced001e03ec5f140138026012600880350012151c34f8acd044e001410b84170d6e1b2435c831f0d89010600480110a8e2d3c293856f159a042c0028cb70b4a11a434583cd129e0e4c00f80d50b9100e624980348027128c1f580090022151c5a7810b006a089c11185270aee03d42878b81069633b2008c04900a200d4111810b0012004401c80410026149429387190e4e123c041872f0a9215bc34f8b4f02b60e4c20b822b01aa09cc0c4825881070f9c0d18541198e0c32028c039006a088c08580090022010400981a30a4a085c29384a309f2012438c871d0e5e053c1bb83e90956150466c850709e216e430a86650bfa18d4102834f04ce10045798103082e06fc0ee84068093002401c80350446042c00881e300271bf437b853d15ea1ac4356833500261be427c875f07d21a3a020c039021600d411180410dfa1bdc024875f07d2068429e852716d61bcc2928680809300d411180410dfa042c37b853d0a4e2dac37980390a4a004400482270aee0fb42a484f90ade024c08886f919ea0f9c082801304d6274450f81b50cb101062938b6b0d7a042c0048011007214942938b6b0346123c0a7804100a20adc22c87130a9213e42b7869f00921c42028c10b0012004401c85250a4e2dac0d1848f029e010429e84ad045e2c62020c5270e121c6415b80410e5e152427c856f0d3e1c9c024c375082e09fa020c3e909561aa201cc005006a088c11381a880271604186841700821d7a008c0350446001437d8035000a1394002810b0e2a001439a8545000a00d410b80090446089c5cd8525045e11943568011161a1ca2008c5450a4a08bc22d854909f208bc293815b0e4100260858035044e085c00281e9047e00242c480110072012427285250e6a053c19183e707d21c84009872880932b3459d872901ee1b6a01cc011006a085c0bf8011006a092c11f81e90216089c10b8acd16761adc0d2818d045a03dc34b89130dd61c4c09b86148027149c219815716de2ac4264846c802300d411f810b044e088c0088acd196e2cec25484cd0ebe1b8429286f70d6e1bd42a081a1022a33ca008c035044e088c002874b0a4a1bf437d84ad0325002601a823f03d2042c1138223042e149c1c18b5f08d2121c2538cb70012140406c816500721bf437086f70df2149408281a10a7a0f9c2dc85f6801300d411f85270706089c5af84a708d607fc08582230aee004c67a85650a1e0024024801107260abc07f83b70201004601a85270706129c11182270aee11ac00985650a1e00440fe8b5f0ad208fc2348cb7090e11c4126824b03fe07a40858217000a0e34028816f030203fc35b8083032e1c0c0ad86e281070e3428780090092067c67a8553004a020c18982cf029a06345de873505a21c82041c08306660adc35d814f181206bc30b842d19be0f9c3c540ff806a149c1c184a7044608fc2348cb703160592004c00b001101462348411081e03fc56a8285022e014461f416f81fe046a06cc035047e29d2009c0350a4e0e0c5af80130aee088c11384a702de03620cbc7d70ebe203c17c880d083211520c5c035047e149c1c18469196e2d7c0f482270446085c01c818b0dc100e611781a50e4e00e4378418b8df2068401cc26b00710596384822f0de5004e293856b0a92004c06cc035038a340a009c035049a2d7c2938383094e09dc111823f08e211a412581fd0026046c0c0827905520f8c65b80d903161bf40cb816483cb1d343ad84890f01059601a82270446059411787d6832f00d411180050ebe079429f819683cb00d4111800503ca209c20c81ea832f0ab457d418b845a062a06cc0d9032e036401a82230dfa085c0d2814f040a341430c41eb806a089c1118217000a1f8441387b3063e07920d7c70d01ee1b520b7c56302dd036601a82270446085c00280d8820300d411381010dc506a610b81a909c9036608080d90fad05be1338c11000219fa0b2c035044e088c0b782f902c9002600481ae811b053c0c6808c81b303643f341e3842e1ee20d4c6f10f721b82088c035044e044460b81fd0d3d042e00286c9006a088c08586ba8327068429f8cce8217123c0858035044e085c0a78193159a05ec35b86bf0962)) (q (ReplayFast.packedGroup 6 0x1fc1a24067935e27844df89f709960ef2014c05b142a00a452c406180ea0c9202fc57b041500d62ea85c7031a02ca011ca6313ee077c53a401d950e2fc452d400f96be0aac0ff8cf4801b02dc01a84cd0d120034068839703b211bc1b88c3d15ca0a341e28ca509a62dfc0b2801d00461a1c27f84f318e202c42bc805f07b2018454e80a5199207140d5800f0326017408d80f680c300d405b868906e2017c00680d1099a30f457283ac80bf00d405b8689001a03441cb82ab09a62dfc0b2868709e613340ec846f156206ba02bc2b316b21122029c21d06f9011e0fd825a801b2e6402b800d00be134c01a8053008e0b9416b806f00f2008c0ce405f80a6003402b82e509a6011c01a82d700de2eb4120807300f208dc0ce806703c5015e0298cc5008d003602f800d006a015c0308053006a015c00684d300be027465383de813b1a1c27f8b7f02de2b3c084406f959605cc647405780be015a030c06106560dc2030c3df06e1011e0308053006a2dfc2698047016e301409f82df02cd015e01a809c808f01840068053006a2dfc02b80af055e01bc09282fd05fe0db4023886b06e101be05782af006a014c030800d00ae2dfc567806f016e133404f40b7806a018404e40af80c2003401a8b7f09a60f7c0e0409f858e0db4023409d96fe05fa039c5271539018601a8adb16fe1a2408c8bad000a08dc36386c10d7e1adc36686bb0a8209f428e81a5022a301a02fc03515b211a4344868b00bd003600680350492169c23b8469175a316c02980d5083a0f640308c6905cd0186127824907610036269800d006a2dfc0b28c5b03461072006c09d006a2b6423b846909a6014c344807300ee035407883d9071a0b9c0308045004a0034221889680c3027406a805300ee03c401a84d30d1201cc5d6824716fe0b240928acf00de018204ecbcf00a501861e281cb022e02dc54380610242034a039c2af07b62fd2030c2d5197a018403689bc80af2fe403d83de80a701cc057803516fe2b3c1b8801d013a015c02984cd03ba2b9204ec09f00e602bc1b883a307ae00d45bf837510d6049404e409f806a01cc0578371013e2dfc1ef832b02fd027e06a8c5b013d01ce01a8acf015e2dfc2bc84d302fa1a1c26684ff029a07540398c9500a611bc00686050612002465241d5806a05f4343850318e205341208245039e2dfc0578acf046e13cc269813f02ce163c0f1414d806a2dfc0578acf02fa0754638823709a605340b3816f17da096c10b86cb0d8e1adc1a086ba829b00d45bf80af159e05f434384ff099a15e409f801d029904265fc810883ab133462d813f00e2014c00682c50dfd02765bf82d5013905f601a8b7f015e05fa01dc17d007505be15781d4813b1de43bb809d0ee9059e15783d703a902be26980350d122b640b380af000a099c0b7410b800a08a2057c47708d2042c17583d7040d016e057805a840f253c1924029805227da05ec0bd01722722102c0bd0186275a0d1c3d9037d059e01a868916fe059a0b7c37502dd059e1ba8166822300042ce8111051e255a04fcc6905e1013e36580850d7500d60d18035009e0ed41e983cd0046134c0bf805f16d2129c5af8453013d068e01a804f1922068a0ffc2f1094e2d7c17682bf04e9068e1da805e82df1b3435f851d0d262ab202fc6cd05421afa027c04f09a6253c19284cd06e2001461786bb0d821b340d285450a3a2ebc3f6404f86e200142a3804f18ee07c41228d08809f0dc4566894f0816134c0ce8bd306e22b340b7806f08162e640028547129e15e40d1804d030a017c1dd82f3075228540228027009e26fa05bc0b7017e27ca0b7c37108162b344a784d3033a0dc40028acd02de00d20fec2bd194107de103809a82df253c1dd81f10752133415e82b305d205bc67f41f1875206fa0f5c3a917e507a62a1851d03e100fe27b850d0a1600fa0f1c6b90d761b341d286b6815f01a405741b593f627b426b89f4821711a4177404d821601320d5c239033900d60da81ab06e2078c01a83ae83c7134c4a781a90d7a0dac36141dd801a18120d7c157152106ae0d781ab079a0dc20e5c1cb13a9072618381c8835f134c0d581dd035e0dc20eec2af07a6075623383988397278c26b89de82cf1afc0b386c105ee1b1a0e0cb1b037d00a605c89af005226fa0dfca8514b2135c54841ab835606d61e683d3035f0ed40b38a848357151c1dd8d090456133410b8005185e1b0436684ef0d7506a615783468347134c1f683eb068608020cbc6b70d761b341c086b883272b4c506418b83822dc2084c4cd0af204fc01d805308de00340ec86050211053601d805308de003437f40f7829a03dc2ce417f8d8e1b0435f8aff0d9505be178800d05822e220b3c6bf06321af209bc46b08f60b9a08fc1cf07f6072a05dc47d023d027e0ea80bb08da027a011c023026d007600e8019072d05961598451026f007c1cb41338d761ae410d86cc80a3014435d4109899a158438b40bb96d2042202fc05f01750496152828a821315e466b81d502661032032c10917d604da02ec05d00c902ee09289c50176272a0a6c14d0172030c4f584d713e10176034805c80cb01740368065132504fe18582a5027d055e0ab878f083e1e2a0adc4250856108442e41578846312204fc471013d053605c80c313dd04fe266830f0616) (ReplayFast.packedGroup 6 0x79a014c0110712152c01a8023002600141108375005214943838725020a12ca008c0351156085c1ba8045009613a418a803d00221c2a025c023006a0e2c1c480af0ad210ec22384a10156001401b84e703d6330c012807704c207dc12c404994c62964523805d03ea182430785e101e6058404a89af04d23014012807b00ee01342d94045800a1b32011c54b006a02ac0c2800500460ebc08581fb0362154c1aa8a5913c2298c09880bf03ea181c2e7805b013900de19d8bfc804700d42a5810b000e07ec2b6843b006e128401180ab0716085c5fe833b09ce11dc25480450456012412c809b04c22e5a022c7df177500f64a58bba806f00d42a580050452001c0fd856d0876105c25086110046085c01b833b0ce200f4412885f0f922adc657403d89420cec27384770ce2152c2b6841706ea1254290823d04b22e5c1338ac0806f0e2c5fe40238a9600d40028389006e088439c803d0026008c3784013815614a424e8013129a01ca01ec035042e001439c88ab00221c3a01bc54b006a0e2c10b80370216001c0fd856d086a105c397803d17fa2eec384833b0d461284338866910021b7a01ec417087605243934037800a1e8a01ac03516f20014005879c806b002c39a402b97761a6c5898367011900a63f48ad70ff5008e3b983530f25004e1e38529007a062c5c140118932071a007c00104ce23c446a8969190a22da005c00b001e0d6c1f583ed09a6092c1278241012e09bc0ad801100020fac1f684d306aa23d449688d904de25b409780c3002a040c18e80b30056260a008c4d3012e0abc27f850b0736032c014806f02d601841b9400f8046002c269800f0a9e012a007c0110046004c00584d3000a00a463584d1008a2d7c01a8bc3010e15dc2538037001d0116268800518d615dc2c4804506c207240fe83a6808b0e9c15e817502b10046011801106c6011400584d3009700142d48028808b0efc008c023001600141208c2506ea004201dc77903d21dd2014c0dd00120e6a011c00b049609040a583650752008a00ec22301bd004e269800b055e310c5fd82bd05e60b240408013003a15dc5af81db00e2129c5e1839b001213440ba803700bd007610b800b0312134c1578c4302f60c541ba801d0d99004e269800b055e310c5fd82bd05e60b245fb82dd05b20ea42bb8587000a089c1cd801f001205d4268848502e2004c584840100d2017a00ec48b0b061a8c352866b0b5e13741e484ad0f11002e00580bb09a6007410082af00522fdc1f583f1044e043c1bd401d89a600a40058b6d09ee11ac1f680af00ad002e00e800b01aa02c4654400b801600740588ca901ae082412c400b807602c4635804b09a60074014803b0162336c63582e305ca02ec2c38227008a002c55940698892129402b403b80d200740588ca90566032c05a802911360d541d382c9007501a600e80b11952134c159801f08a2336c6358029066e06a458484a505b20ea42c382271791017609880f480770174034803b01ca17642ed85cf128601ac4e480ad131901ae1de89e508be263a034c05d13ea284c03f8a00807727344ca89fd00d627a200ec4d3003a0abc0148bf70162320463583370736035c01d834705b20b245e182f307522bcc02fc157016d00ee1578347060a0b741d485770076096200ec01d074e00a200ec09f0052007405280b118d61b0c17282e30752161c47280690d96190435f401d803a00a41b1835f016231ac0c7805d01160ea42c3805e81770ea401440b38b56005c3108625016502de4d985c3138502ce12e826d050102b62ec85db0b9e250c63280ac816300a4057c0050751022e0c98355041e06d403fc0b90116038c056406b877a2d5c4b0402992fe00a2015c36112bd00a6015807f00520acc63f4029951e00a4015806b18d62392035c4d300fe0acc01480af00560d5465480d101ae01aa057c36506aa01ec5fa80ff05c20184179830118ce00dc46288db117617144484029805201fc0158ca901a2035c12c820906aa01aa014ca8f09a6018401440a580ee063a030c30300c101fe0df802b055e0e6c06a80d704b2134c19b817b06ea08ac18a807e80e32d7c66d400f801e0bc201acbc1006a1122034c2f306aa2ac45e1815713f628645028c050b8a270a01ac13d161100ae01a802b0ace0e2c4c08098806b152c034802b0ad209641c580f100ee01c41aa8981030a02744d78a59006a26fa015c02b000a07c204fc365003902764f083bd13ed01a6121823f000a00ac1c5854b06aa07c42b38a151302298c0348a8514b2061461c80bd026227844fb83bd0baa173c2db85d9064203a2008c6c30d961b3c00886be812b12440804075817e0362037c4730175019e15780e0805725fc015805b86ca2a3a015c05b02f60c541c5838906ea25540158075158e0964115807e8057016c2a5838906aa0bcc269898113ee06144f08067077a01ec16d80ff05c2175453d80370c3e0bf40158a7e80b7134c19f82c900de0e245fa80610a96025401485a5047e016a014c3650051016e11b805a812b0efc547405f80be037a043c6bd0d9e1b1c256853b15f5016e06f805a80ff1b0c0ae86ce80d728544f08a03037e01a410280871952039406585d918b227da034c06900d6295a039c529088615b202dc05b1406285453189af12c216f404a406f855e))) (q (q (ReplayFast.packedGroup 6 0x2c1f583ed09ee11242c683eb00160fb4224805700160fb41f5844900ba15fc1158223082e1ae436284890d75005600183a88023002c239846b09c6317a001c003079e260a007c00b18bd000e045846b09ee000c00780111539003e001801700d606e400a810d08d613dc54e800b044e02a4010845d001d005e00183a308d613dc54e8017044e088c120806500160fac1f686bb0d8a008c0494003867a000a008c24d049e0052007c00b08e611ac27080670e62003a001c01100f600cc001850d07d60fc400f8bdd0052073400c4029800601ec019801f00f2033c64f401f88fa1434109800b08e60fac23583ed09ce11241008731005624f200dc47308d60c9a00bc00b000211cc1f5846b07da139c224873112ea0d3445240038006004601e83ac8007002c239847d0006071400a812300f2327c0868021003e004425f8241030d0056005847307d611ac1f684e70892087a001c00b09fe11cc1f5846b07da0eb40018c9d0412139c2d18449005a080400a400388fa1434001835b0496074404a4003859201fc04083c5001611cc1f5846b07da139c22482010f3625e4204800300160fb41f5847308d6139c224820100da005c30e832912d900561f583ed0f2a1e7439f878c8017002c00a806f07b606da005c97f0016005427f84f70052006c220856c8037002c00a83d90052035427f847308d613dc2b684e7003603c2014c01504a2021a005c4f709fe15bc4bf801504a200a400584f708d6017a014c01507a2005427f84f70ad601f45ae847315b20184222800b08fa14341f583ed03f6091c204820d0302032401483570d721c54388871303da1bda005c4ff09ee002c034856c801701c4159897f0016005406a811280e305e400a4069849a0052033c067026a04a447d40679252049c482406580020fac374826b0dc50056034801500ca028c4bf806909fe13dc00a856d0062025c235800104ce11ec5ed8067185a0bac0b48c9d00ed019e04f806909fe13dc00a856d00de0acc0528096802b01bc03a806907d60fc4032850d002a2f740e9401588d601bc034814501ae0004133847b002a019c61682d3026d019e0348bdb00ca3314020401580d201bc06b84ff09ee0054033806f00d20514000826708f611ac616856908e611f401e84e1033a10241228c05030d01064a0888702c623d200ac06508d613dc0378a9d002a0f5c1d7401580d22f6c032846b09ee01bc54e856908e6138420482450b6a010403883af002a01bc2b4800104ce23c41f683ef078a0e143028111011a02e45cc8892808311cc23e8bcd030e0102034c06504b607ec032806912b60272034c06504b601a403982df00de15a4053407380de02ac056850d00ca073427f847307d611ac1f684f709ce01cc2b640ab80de021e2b484290402021c05540ad80ca096c4ad806f0ad2080421480ab8002099c1f581830e41027649d891502be23ba034c97f013a01bc27f84f70ada01a4157846b08e6138c1eb80ff014f021c1bd409f89ee11ac0328a9d075d01a604e820108e611ac2738068813b019425a806e80cb01944bf408d802a06b2034c00107d61c84135870480cb01bc00584ff09ee019406881c5011a01a2005c385001501a61c982b30ad901960378065000a2d52032c06509fe13dc2b6806f00ca0acc04f809d00d2029c002800104ce11ec2358c9d05d60eaa053c09700de02961c78b3e80d301bc0328069013f11cc1f5846b07da0d6c0a184e7068502760328076812b08a4120821480ef000446c896d11ea22a4461892d025a03ec6314069856611cc23584e700d201b4622807700ca01bc1f683ef078a0e141e6860511a6249445180bf0221019604683ed07de01bc00586050ad20194000826707d610241d081830e3d0236037808b879a260a032c4ff0a1614141f584f70282070c03240878002099c23583f102822ec2036c015119e01b4464406f89ee13fc2b7806f00f501a603483f702562382040c001052a0a5c4b1407f913e225203dc00104ce0fe203bc00b072501d60fd8bd480e7050c1a14071918e232c0b1887680df07ec623406b88d613dc083406189ee13fc2b7856b0a1601841b4406987ee2432030cb5d00f9017e54e83a880af11cc235824f16222e4c02b405d88e611ac271825908ea139a02dc19104a500d60cd847908e22cfc01a84e10552341a02ccd2b04b1015e06d84e2809b0eec64b83be803302a4053801918f9012e1c58389004901265f48572808b0c2c153846f08ee138201ec00104ce03e201dc02100320d12009c0130e8900de0738a16806b10fc21e802480571bec10e873280531adc11986ce80471b14365841b0d8d004e042873a802311cc23581bd09c1002e002800b075225fa005c02300160e2c1c48b3e8017152c10b8005002215e40bd80130016130448d8bb918e60d7c1b081d70056085c11480070a1e067c014402b86ce1d943b58491038d00a63c3803b0ee207cc3c8400b82f60014005821700561e72009c0110716004c011c00b0d91004e26084a1086200dc2734011805200441c4854b006a008c0098221042e0dd402284e9062a00f4380871b06a61b9a022c02900220e242a580350046004c00283af04420e2c2a9800b042e0dd422384350ad2305c20b844f14b2298c51a8131017e06ec03a80490c1a05b408e85f300b2) (ReplayFast.packedGroup 5 0x1ae200bc221002e130407e88ab046e01344934017800213043318bc7124e30cc003819b002e07e401a8090802f069c0e7825501120f541e88b8519120c42009c3d1003d003e1978044801303bc07680248007151c260848101fa000611b804f0002009c12282410472092411580030012002c0164009800a0e3c006838d167e1df43ce821d09dd000e0008027048a090411c8237049208ac004840b129e000c0d54009800a151c00c856f0ae62e9c2948417026622d40f24003800a06940c4819b03320ff40158133181a185c30d85d70d4e000c595879080071f6c14f87508003009c1228241047208dc1248189045605ec000819b0332174400180050056012c0998c8b003222d400e4003802606940428777155a0ae4323864b005e186c3c78c0d1592087400b400182f6009c11c823704920624115800100420ecc5bf802900620e140098053010a1e5a000c02102f608e406e8c430012009c0d28241046e09242bc8189045600042cf80330006003c5958786801f22d4099821d174e005a001c39b06be0d846738003001d00ce0d28b2b00631e743a387790f32053c24782b90bd500760198030800308e406e8009048a090411b82490af22dfc4858177003a29b4099800700020e42019c21d0f0d0076361839b003900c63a0837d0f0500760bd854f0b3e131c260803700760072015c3fd0a8e00aa016c01907c500ae0038ba7023e023c2b6402980160f72013c2370d75008e1118d0e80432e4400d401f879a002a00ec34905460a1c34882648033012412d400b8016006c0058b910016006400dc005009d006600580190746089435e86b9162e191c19a81e114d61b1200cc00b07461b3c35e86c9095a00642998afa8033001436540178ec202143cf400b80160f3c1e283ad05920cac19c82df142e2a344d880c500c603ac2ed89430086321c0138055138100060008098802b000464a400f8002026a005c6cd002a002c00b804e80170f841da823702aa002c04186be8017002c35b8547001d005e00a83e1076a2e9c56686bf155a192c30d86bb0d721adc02887ce802b1b34008cb790d9d003e11b823b00222e7c0074011846e2cec267815300b62ba2007c31700b22bba005cb070d6d000e21c8ce6800325fc4c1801900220004060835b0081000600880030016005c007824b003204e41ad800b0002099c1f5897903061c8a007c015003a005c00c80a10022030427f8505001e092c0cc8195018e006c25c80cb0c8600fa00dc00b00020fb44bc872b11520d3448040198016006c00bc46b09ee005c54e8014802f004400580310906000c1278c4b0d85004600880150006)) (q (ReplayFast.packedGroup 4 0x1b2c00386c900061ae40278a6b0cae1b12003c49f000a1b2c00383a30d7a0adc00080130aee1b3c14186bf09860cc428487c10ce2051c00a86b7061e003c25d8b3f0012174c00583870d81001e00280010d9e1b2c29980070d92127c5af858b042e008c35d80030d721b1408280010d9e08c435b8d2d1a52305c60a84c50d79001e365800716be1b12003c0010d9e000c0d986b880072ad400380010d9e15fc00282270d92125c365847f082a12b424785170d7614cc35e86c5029e0adc41e83e71982080c60e400180021b24001800d0d82005c00c8b310d85006600186c116fe1b1c2a080010d9212ac01086cd0a3a2b3c35b811500320334603841f04fa1b2c60c86be803306840d286b911d21aea00bc0010d920084366848b002e1b0c1da849b0d7d005e00086c9000600343608021078a0ddc3a7400382f61afc01086cd00020a84364400180421b3428e80010d8205ec2be86be8003000436180210d9a14742a280030d96013c5dc82370a9a00e43638b3d0d7d000e26080210d9a30646178acd07fa000c35f86bb0d6e1b141e586bd056a12f40d281511a4500061aa84c100421b341e283770a8a005c6178cb7159a0ff435d822b00021b142778491042e065c0238bd3174d005e01086cd078a1b2c1b8804f151625dc1d7801706a2) (q (ReplayFast.packedGroup 1 0x1b3c00486b70976001c00186b9000a1b2c29985950d5e19740f7813a8013006c00186b9000a088c53582350d962c9c36284fb0cae16343644007800a) (ReplayFast.packedGroup 0 0x30d9a000400840038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17467 : (runProg 6 (evenMask 217) (s17467,get4 s17467 0) p17467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h45 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u22 := (R (R (R (R (R Z4733 u14 14) u15 15) u78 78) u79 79) u86 86)
  have u42 := (R (R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79) u106 106)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have good : Claims4 f s17467 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5410,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1444 u91 91),(R (R Z7387 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2611,Z3575⟩,⟨⟨(R u68 Z379 68),Z6006,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1789 u3 3),(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u117 Z2750 117),Z3835⟩,⟨⟨Z859,Z6430,Z859,Z859⟩,Z2011,(R u121 Z2937 121),(R (R Z4842 u14 14) u78 78)⟩,⟨⟨Z1177,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1177,Z1177⟩,(R u42 Z2258 42),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z5036 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5571,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1527 96),Z7523,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2672,Z3633⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R Z6153 u46 46),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,(R u68 Z1848 68),(R u117 Z2782 117),Z3876⟩,⟨⟨Z970,Z6510,Z970,Z970⟩,Z2047,(R u57 (R u42 Z2954 42) 57),(R (R Z4890 u14 14) u78 78)⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),(R Z6852 u46 46),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),(R Z3258 u128 128),(R (R Z5055 u15 15) u79 79)⟩⟩,⟨⟨⟨Z228,Z5701,Z228,Z228⟩,⟨(R u96 Z1634 96),(R (R Z7587 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2706,Z3733⟩,⟨⟨(R u4 Z561 4),Z6274,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u117 Z1907 117),(R u117 Z2834 117),(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R (R Z6566 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2078,(R u57 Z3013 57),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨Z1319,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1319,Z1319⟩,(R Z2452 u79 79),Z3382,Z5266⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5856,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u65 Z1694 65),(R (R Z7704 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2729 53),Z3782⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z6358,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,Z1966,(R Z2906 u128 128),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨(R u22 Z1088 22),(R (R Z6652 u64 64) u128 128),(R u22 Z1088 22),(R u22 Z1088 22)⟩,Z2220,Z3086,(R (R Z4977 u15 15) u79 79)⟩,⟨⟨(R u27 Z1349 27),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R Z2505 u128 128),Z3489,Z5339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5521,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1476,Z7414,Z1476,Z1476⟩,Z2637,Z3582⟩,⟨⟨(R u1 Z395 1),Z6062,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1815 u67 67),(R (R Z7842 u64 64) u128 128),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u53 Z2754 53),Z3841⟩,⟨⟨(R (R Z911 u66 66) u86 86),(R (R Z6446 u64 64) u128 128),(R (R Z911 u66 66) u86 86),(R (R Z911 u66 66) u86 86)⟩,Z2024,(R u121 Z2941 121),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨Z1182,Z6716,Z1182,Z1182⟩,Z2276,Z3204,(R (R Z5041 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5582,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z7536 u47 47),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2681,Z3675⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z6166 u64 64) u128 128),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,(R u68 Z1857 68),Z2806,Z3880⟩,⟨⟨(R u4 Z980 4),Z6526,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2056,(R u121 Z2974 121),(R (R Z4894 u14 14) u78 78)⟩,⟨⟨(R u121 Z1270 121),(R (R Z6862 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3263,Z5204⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),Z5741,(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R Z279 u66 66) u78 78) u86 86)⟩,⟨(R u96 Z1640 96),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2713,Z3739⟩,⟨⟨(R u68 Z580 68),Z6302,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1924,(R u117 Z2844 117),(R (R (R (R Z4747 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z1016 68),(R (R Z6598 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u121 Z2125 121),(R u121 Z3027 121),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨Z1333,(R (R Z7052 u64 64) u128 128),Z1333,Z1333⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3412,Z5301⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5862,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u42 Z1726 42),(R (R Z7758 u64 64) u128 128),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u117 Z2737 117),Z3789⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6368,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,Z1972,(R Z2910 u128 128),(R (R Z4793 u14 14) u78 78)⟩,⟨⟨Z1129,Z6666,Z1129,Z1129⟩,Z2236,Z3098,(R (R Z4995 u15 15) u79 79)⟩,⟨⟨Z1394,(R (R Z7201 u64 64) u128 128),Z1394,Z1394⟩,(R u57 (R u53 Z2518 53) 57),Z3536,Z5361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1497,(R Z7458 u47 47),Z1497,Z1497⟩,Z2661,Z3589⟩,⟨⟨(R u65 Z418 65),(R (R Z6100 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1825 4),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2758 53),Z3860⟩,⟨⟨(R (R Z916 u66 66) u86 86),Z6456,(R (R Z916 u66 66) u86 86),(R (R Z916 u66 66) u86 86)⟩,Z2028,Z2946,(R (R Z4870 u14 14) u78 78)⟩,⟨⟨(R u96 Z1213 96),Z6781,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R Z2289 u106 106),(R Z3208 u128 128),(R (R Z5045 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5657,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1568,(R (R Z7556 u64 64) u128 128),Z1568,Z1568⟩,Z2693,Z3692⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z6217 u46 46),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,(R u68 Z1863 68),(R u53 Z2810 53),Z3884⟩,⟨⟨(R u4 Z987 4),Z6534,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2064,(R u121 Z2981 121),(R (R Z4898 u14 14) u78 78)⟩,⟨⟨Z1288,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1288,Z1288⟩,Z2432,Z3341,Z5233⟩⟩,⟨⟨⟨Z317,Z5808,Z317,Z317⟩,⟨(R u96 Z1649 96),Z7658,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2717,Z3759⟩,⟨⟨(R u68 Z587 68),Z6330,(R u68 Z587 68),(R u68 Z587 68)⟩,(R Z1945 u46 46),(R u117 Z2848 117),(R (R Z4768 u14 14) u78 78)⟩,⟨⟨(R u53 Z1038 53),(R (R Z6625 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R u42 (R Z2159 u41 41) 42) u46 46),(R u121 Z3039 121),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨Z1338,Z7087,Z1338,Z1338⟩,Z2484,Z3424,Z5306⟩⟩,⟨⟨⟨(R u68 Z365 68),Z5868,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z7773 u47 47),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u117 Z2741 117),Z3806⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6394,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z1976,(R (R u57 (R Z2929 u41 41) 57) u61 61),(R (R Z4798 u14 14) u78 78)⟩,⟨⟨Z1156,(R Z6673 u46 46),Z1156,Z1156⟩,Z2240,Z3102,(R (R Z5000 u15 15) u79 79)⟩,⟨⟨(R u27 Z1403 27),Z7246,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 (R u117 Z2551 117) 121),Z3545,Z5386⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z5541,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u22 Z1505 22),(R (R Z7488 u64 64) u128 128),(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2667,Z3595⟩,⟨⟨(R u65 Z427 65),Z6126,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u4 Z1834 4),(R u53 (R u22 Z2762 22) 53),Z3868⟩,⟨⟨(R Z966 u67 67),(R (R Z6490 u64 64) u128 128),(R Z966 u67 67),(R Z966 u67 67)⟩,Z2033,(R u57 Z2950 57),(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R u96 Z1226 96),Z6823,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2293,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5049 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5679,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1588 96),(R (R Z7566 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2701,Z3713⟩,⟨⟨(R u4 Z551 4),(R (R Z6229 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u53 (R u45 Z1885 45) 53),(R u53 Z2820 53),(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z1002 68),Z6550,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2071,(R u57 (R u27 Z3003 27) 57),(R (R Z4903 u14 14) u78 78)⟩,⟨⟨Z1300,Z6950,Z1300,Z1300⟩,(R Z2448 u109 109),Z3357,Z5256⟩⟩,⟨⟨⟨Z334,Z5849,Z334,Z334⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u53 Z2724 53),Z3775⟩,⟨⟨Z599,(R (R Z6346 u64 64) u128 128),Z599,Z599⟩,Z1961,(R Z2880 u64 64),(R (R Z4779 u14 14) u78 78)⟩,⟨⟨(R u22 Z1077 22),Z6634,(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R (R Z2210 u41 41) u47 47),(R Z3073 u64 64),(R (R Z4970 u15 15) u79 79)⟩,⟨⟨(R u27 Z1343 27),(R (R Z7136 u64 64) u128 128),(R u27 Z1343 27),(R u27 Z1343 27)⟩,Z2493,Z3469,Z5329⟩⟩,⟨⟨⟨(R u68 Z372 68),Z5974,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7811 u64 64) u128 128),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u117 Z2745 117),Z3828⟩,⟨⟨(R u65 Z843 65),Z6402,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2007,(R u121 Z2933 121),(R (R Z4820 u14 14) u78 78)⟩,⟨⟨Z1161,(R (R Z6686 u64 64) u128 128),Z1161,Z1161⟩,(R u42 Z2245 42),(R u121 (R u117 Z3142 117) 121),(R (R Z5010 u15 15) u79 79)⟩,⟨⟨(R u96 Z1432 96),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2582,Z3566,Z5404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5411,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1459,(R (R (R Z7394 u46 46) u64 64) u128 128),Z1459,Z1459⟩,Z2623,Z3577⟩,⟨⟨Z384,Z6010,Z384,Z384⟩,⟨Z1808,(R (R Z7832 u64 64) u128 128),Z1808,Z1808⟩,(R u117 Z2751 117),Z3837⟩,⟨⟨Z864,(R Z6440 u47 47),Z864,Z864⟩,Z2012,(R u121 Z2938 121),(R (R Z4843 u14 14) u78 78)⟩,⟨⟨Z1178,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1178,Z1178⟩,Z2267,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z5037 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5573,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1530 96),(R (R Z7530 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2677,Z3647⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R Z6158 u47 47),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R u68 Z1851 68),(R u117 Z2784 117),Z3877⟩,⟨⟨(R u4 Z973 4),Z6514,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2052,(R u57 Z2955 57),(R (R Z4891 u14 14) u78 78)⟩,⟨⟨(R u57 Z1242 57),(R Z6853 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2388,(R Z3259 u128 128),(R (R Z5056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z5704,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u96 Z1635 96),Z7597,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2707,Z3735⟩,⟨⟨(R u4 Z563 4),(R (R Z6290 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u117 Z1909 117),(R u117 Z2835 117),(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R (R Z6568 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2080,(R u57 (R u27 Z3014 27) 57),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z1325,(R (R Z7036 u64 64) u128 128),Z1325,Z1325⟩,(R (R Z2453 u79 79) u109 109),Z3384,Z5267⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5858,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u65 Z1698 65),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2731 53),Z3784⟩,⟨⟨Z758,Z6362,Z758,Z758⟩,Z1968,(R Z2907 u128 128),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨(R u22 Z1093 22),Z6654,(R u22 Z1093 22),(R u22 Z1093 22)⟩,Z2221,Z3087,(R (R Z4978 u15 15) u79 79)⟩,⟨⟨(R u27 Z1358 27),(R (R Z7172 u64 64) u128 128),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R Z2506 u128 128),Z3527,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5523,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1479,Z7428,Z1479,Z1479⟩,Z2639,Z3583⟩,⟨⟨(R u1 Z398 1),Z6078,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1816 u67 67),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u53 Z2755 53),Z3854⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z6448 u64 64) u128 128),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,Z2025,(R u121 Z2942 121),(R (R Z4852 u14 14) u78 78)⟩,⟨⟨(R u22 Z1185 22),Z6719,(R u22 Z1185 22),(R u22 Z1185 22)⟩,Z2278,(R Z3205 u128 128),(R (R Z5042 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5583,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1553,Z7537,Z1553,Z1553⟩,Z2683,Z3677⟩,⟨⟨Z493,(R (R Z6168 u64 64) u128 128),Z493,Z493⟩,(R u68 Z1859 68),(R u53 Z2807 53),Z3881⟩,⟨⟨(R u4 Z982 4),(R (R Z6529 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2058,(R u121 Z2976 121),(R (R Z4895 u14 14) u78 78)⟩,⟨⟨(R u121 Z1279 121),(R (R Z6873 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2398 u78 78) u109 109),Z3321,Z5207⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),Z5746,(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R Z280 u66 66) u78 78) u86 86)⟩,⟨(R u96 Z1643 96),Z7641,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2714,Z3741⟩,⟨⟨(R u68 Z581 68),Z6310,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1928,(R u117 Z2845 117),(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1023,(R (R Z6600 u64 64) u128 128),Z1023,Z1023⟩,(R (R Z2131 u106 106) u109 109),(R u121 Z3028 121),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨Z1335,Z7071,Z1335,Z1335⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3413,Z5302⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5864,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u42 Z1729 42),(R (R Z7762 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u117 Z2738 117),Z3799⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6378,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z1973,(R Z2911 u128 128),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨Z1134,(R (R Z6669 u64 64) u128 128),Z1134,Z1134⟩,Z2237,(R Z3099 u128 128),(R (R Z4996 u15 15) u79 79)⟩,⟨⟨(R u27 Z1396 27),Z7227,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u121 (R u117 Z2538 117) 121),Z3538,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5533,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1498,(R (R Z7478 u64 64) u128 128),Z1498,Z1498⟩,Z2663,Z3591⟩,⟨⟨(R u65 Z421 65),Z6102,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u4 Z1828 4),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2759 53),Z3861⟩,⟨⟨Z917,Z6457,Z917,Z917⟩,Z2029,(R u57 Z2947 57),(R (R Z4871 u14 14) u78 78)⟩,⟨⟨(R u96 Z1216 96),Z6787,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R Z2290 u106 106),Z3209,(R (R Z5046 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5658,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u27 Z1571 27),(R (R Z7560 u64 64) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2694,Z3696⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),(R Z6222 u47 47),(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,(R u68 Z1864 68),(R u53 Z2817 53),Z3885⟩,⟨⟨(R u4 Z989 4),Z6538,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2065,(R u57 Z3000 57),(R (R Z4899 u14 14) u78 78)⟩,⟨⟨Z1290,(R (R Z6883 u64 64) u128 128),Z1290,Z1290⟩,Z2433,Z3352,Z5234⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z5813,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z7659 u64 64) u128 128),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2718,Z3760⟩,⟨⟨(R u68 Z589 68),(R Z6338 u47 47),(R u68 Z589 68),(R u68 Z589 68)⟩,(R Z1948 u46 46),Z2859,(R (R Z4772 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),(R (R Z6626 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R u42 (R Z2161 u41 41) 42) u46 46),Z3052,(R (R Z4951 u15 15) u79 79)⟩,⟨⟨Z1339,Z7098,Z1339,Z1339⟩,Z2485,Z3425,Z5309⟩⟩,⟨⟨⟨(R u68 Z366 68),Z5871,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1761 u66 66),(R Z7783 u46 46),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2742 117),Z3823⟩,⟨⟨(R u1 Z814 1),(R (R Z6397 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1977,(R u121 Z2930 121),(R (R Z4814 u14 14) u78 78)⟩,⟨⟨Z1157,(R Z6678 u47 47),Z1157,Z1157⟩,Z2241,(R Z3103 u128 128),(R (R Z5001 u15 15) u79 79)⟩,⟨⟨(R u27 Z1404 27),(R (R Z7247 u64 64) u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2560,Z3548,Z5388⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z5555,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1507,Z7492,Z1507,Z1507⟩,Z2668,Z3596⟩,⟨⟨(R u65 Z428 65),Z6130,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u4 Z1836 4),(R u53 (R u22 Z2763 22) 53),Z3873⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z6492 u64 64) u128 128),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z2038,(R u57 Z2951 57),(R (R Z4883 u14 14) u78 78)⟩,⟨⟨(R u96 Z1228 96),(R Z6825 u46 46),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2294 u106 106),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z5051 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5694,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1594,Z7567,Z1594,Z1594⟩,Z2703,Z3718⟩,⟨⟨(R u4 Z554 4),(R (R Z6232 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u53 (R u45 Z1888 45) 53),(R u53 Z2821 53),(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z1004 68),(R Z6554 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2072,(R u57 Z3010 57),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z1302,Z6976,Z1302,Z1302⟩,(R (R Z2449 u79 79) u109 109),Z3359,Z5259⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5852,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u53 Z2725 53),Z3776⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z6348 u64 64) u128 128),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,Z1963,(R Z2881 u64 64),(R (R Z4780 u14 14) u78 78)⟩,⟨⟨(R u22 Z1082 22),(R Z6642 u47 47),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R (R Z2212 u41 41) u47 47),(R Z3074 u64 64),(R (R Z4972 u15 15) u79 79)⟩,⟨⟨(R u27 Z1344 27),(R Z7142 u47 47),(R u27 Z1344 27),(R u27 Z1344 27)⟩,Z2498,Z3470,Z5334⟩⟩,⟨⟨⟨(R u68 Z373 68),Z5978,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1765,(R (R (R Z7814 u46 46) u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2747 117),Z3829⟩,⟨⟨(R u65 Z845 65),Z6406,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2008,(R u121 Z2934 121),(R (R Z4822 u14 14) u78 78)⟩,⟨⟨Z1165,(R (R Z6688 u64 64) u128 128),Z1165,Z1165⟩,Z2248,(R u121 (R u117 Z3149 117) 121),(R (R Z5011 u15 15) u79 79)⟩,⟨⟨(R u96 Z1433 96),(R (R Z7292 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2585,Z3568,Z5406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5414,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1469 u61 61),(R (R Z7397 u64 64) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2634,Z3579⟩,⟨⟨(R u1 Z389 1),Z6022,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1813 u67 67),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2752 117),Z3839⟩,⟨⟨(R u22 Z882 22),Z6442,(R u22 Z882 22),(R u22 Z882 22)⟩,Z2013,(R u121 Z2939 121),(R (R Z4845 u14 14) u78 78)⟩,⟨⟨Z1179,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1179,Z1179⟩,Z2274,(R (R Z3183 u46 46) u61 61),(R (R Z5039 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5575,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1533,Z7531,Z1533,Z1533⟩,Z2678,Z3651⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z6162,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,(R u68 Z1853 68),(R u117 Z2785 117),Z3878⟩,⟨⟨(R u4 Z976 4),(R Z6522 u47 47),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2053,(R u57 (R u42 Z2956 42) 57),(R (R Z4892 u14 14) u78 78)⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),Z6854,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R (R Z2395 u106 106) u109 109),(R Z3260 u128 128),Z5194⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),Z5707,(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,⟨(R u96 Z1637 96),Z7603,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2709,Z3737⟩,⟨⟨(R u4 Z564 4),(R (R Z6292 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u117 Z1913 117),(R u117 Z2836 117),(R (R (R (R Z4745 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z1013 68),Z6578,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2081,(R u57 (R u27 Z3015 27) 57),(R (R Z4934 u15 15) u79 79)⟩,⟨⟨Z1326,Z7038,Z1326,Z1326⟩,Z2454,Z3385,Z5281⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5859,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u65 Z1700 65),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2732 53),Z3786⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z6364,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,Z1970,Z2908,(R (R Z4788 u14 14) u78 78)⟩,⟨⟨(R u22 Z1098 22),(R Z6658 u46 46),(R u22 Z1098 22),(R u22 Z1098 22)⟩,Z2222,Z3088,(R (R Z4991 u15 15) u79 79)⟩,⟨⟨(R u27 Z1363 27),(R (R Z7187 u64 64) u128 128),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2507,Z3530,Z5358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5526,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1495,(R (R Z7433 u64 64) u128 128),Z1495,Z1495⟩,Z2658,Z3585⟩,⟨⟨(R u1 Z404 1),Z6094,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1818,(R (R (R Z7847 u47 47) u64 64) u128 128),Z1818,Z1818⟩,(R u53 Z2756 53),Z3858⟩,⟨⟨(R Z914 u66 66),Z6450,(R Z914 u66 66),(R Z914 u66 66)⟩,Z2026,(R u121 Z2943 121),(R (R Z4854 u14 14) u78 78)⟩,⟨⟨(R u22 Z1186 22),(R (R Z6747 u64 64) u128 128),(R u22 Z1186 22),(R u22 Z1186 22)⟩,Z2285,(R Z3206 u128 128),(R (R Z5043 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5585,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u27 Z1564 27),(R (R Z7538 u64 64) u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2691,Z3683⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6194,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R u68 Z1860 68),(R u53 Z2808 53),Z3882⟩,⟨⟨(R u4 Z984 4),(R (R Z6530 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2059,(R u121 Z2977 121),(R (R Z4896 u14 14) u78 78)⟩,⟨⟨(R u121 Z1280 121),(R (R Z6877 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3331,Z5223⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z5749,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R u96 Z1644 96),(R (R Z7642 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2715,Z3756⟩,⟨⟨(R u68 Z583 68),Z6314,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1931,(R u117 Z2846 117),(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),Z6606,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,(R u42 Z2151 42),(R u121 Z3036 121),(R (R Z4945 u15 15) u79 79)⟩,⟨⟨Z1336,(R (R Z7081 u64 64) u128 128),Z1336,Z1336⟩,Z2481,Z3417,Z5303⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5865,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1735 u2 2),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u117 Z2739 117),Z3801⟩,⟨⟨(R u96 Z803 96),Z6382,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1974,(R u57 Z2916 57),(R (R Z4795 u14 14) u78 78)⟩,⟨⟨Z1135,(R (R Z6670 u64 64) u128 128),Z1135,Z1135⟩,Z2238,(R Z3100 u128 128),(R (R Z4997 u15 15) u79 79)⟩,⟨⟨(R u27 Z1397 27),(R (R Z7237 u64 64) u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 (R u117 Z2544 117) 121),Z3539,Z5384⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5536,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1499,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1499,Z1499⟩,Z2665,Z3593⟩,⟨⟨(R u65 Z422 65),Z6110,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u4 Z1831 4),(R u53 (R u22 Z2760 22) 53),Z3862⟩,⟨⟨(R u27 Z935 27),(R Z6478 u46 46),(R u27 Z935 27),(R u27 Z935 27)⟩,Z2030,(R u57 Z2948 57),(R (R Z4872 u14 14) u78 78)⟩,⟨⟨(R u96 Z1217 96),(R (R Z6792 u64 64) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R Z2291 u106 106),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z5047 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5659,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1581 96),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2697,Z3707⟩,⟨⟨Z546,(R Z6224 u47 47),Z546,Z546⟩,(R u53 Z1874 53),(R u53 Z2818 53),Z3886⟩,⟨⟨(R u4 Z990 4),Z6542,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2066,(R u57 Z3001 57),(R (R Z4900 u14 14) u78 78)⟩,⟨⟨Z1291,Z6934,Z1291,Z1291⟩,Z2435,Z3353,Z5247⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z5838,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z7663 u46 46),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u53 Z2721 53),Z3762⟩,⟨⟨(R u68 Z590 68),Z6342,(R u68 Z590 68),(R u68 Z590 68)⟩,(R Z1949 u46 46),Z2865,(R (R Z4773 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),(R (R Z6628 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2189,Z3060,(R (R Z4967 u15 15) u79 79)⟩,⟨⟨Z1340,(R (R Z7117 u64 64) u128 128),Z1340,Z1340⟩,Z2489,Z3427,Z5312⟩⟩,⟨⟨⟨(R u68 Z367 68),Z5954,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u117 Z2743 117),Z3826⟩,⟨⟨(R u1 Z819 1),(R (R Z6398 u64 64) u128 128),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1984,(R u121 Z2931 121),(R (R Z4815 u14 14) u78 78)⟩,⟨⟨Z1158,Z6682,Z1158,Z1158⟩,Z2242,(R Z3104 u128 128),(R (R Z5007 u15 15) u79 79)⟩,⟨⟨(R Z1420 u32 32),(R (R Z7282 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2576,Z3550,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),Z5557,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u22 Z1509 22),Z7503,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2669,Z3613⟩,⟨⟨Z436,Z6146,Z436,Z436⟩,(R u4 Z1837 4),(R u117 Z2780 117),Z3874⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6494,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z2044,(R u57 (R u42 Z2952 42) 57),(R (R Z4888 u14 14) u78 78)⟩,⟨⟨(R Z1231 u86 86),(R (R Z6847 u64 64) u128 128),(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R (R Z3237 u47 47) u61 61),(R (R Z5052 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5696,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1605 u79 79) u91 91),Z7576,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,Z2704,Z3719⟩,⟨⟨(R u4 Z557 4),Z6254,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u117 Z1900 117),(R u53 Z2822 53),(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z1006 68),Z6562,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2076,(R u57 Z3011 57),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z1305,(R (R Z6981 u64 64) u128 128),Z1305,Z1305⟩,(R (R Z2450 u79 79) u109 109),Z3373,Z5263⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5854,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u1 Z1663 1),Z7699,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2726 53),Z3778⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z6350,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,Z1964,(R Z2883 u64 64),(R (R Z4782 u14 14) u78 78)⟩,⟨⟨(R u22 Z1084 22),(R Z6644 u47 47),(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R Z2213 u41 41),(R Z3075 u64 64),(R (R Z4973 u15 15) u79 79)⟩,⟨⟨(R u27 Z1346 27),(R (R Z7144 u64 64) u128 128),(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R Z2503 u128 128),Z3471,Z5336⟩⟩,⟨⟨⟨(R u68 Z377 68),Z5990,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1782,(R (R Z7822 u64 64) u128 128),Z1782,Z1782⟩,(R u117 Z2748 117),Z3830⟩,⟨⟨(R u65 Z849 65),Z6410,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2009,(R u121 Z2935 121),(R (R Z4825 u14 14) u78 78)⟩,⟨⟨Z1169,(R (R (R Z6697 u46 46) u64 64) u128 128),Z1169,Z1169⟩,(R u42 Z2254 42),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z5025 u15 15) u79 79)⟩,⟨⟨(R u96 Z1438 96),(R (R Z7306 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2607,Z3570,Z5407⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5417,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1474,Z7402,Z1474,Z1474⟩,Z2635,Z3581⟩,⟨⟨(R u1 Z392 1),(R (R Z6026 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1814 u67 67),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2753,Z3840⟩,⟨⟨(R Z888 u2 2),(R (R Z6445 u64 64) u128 128),(R Z888 u2 2),(R Z888 u2 2)⟩,Z2018,(R u121 Z2940 121),(R (R Z4847 u14 14) u78 78)⟩,⟨⟨Z1181,(R (R Z6710 u64 64) u128 128),Z1181,Z1181⟩,Z2275,Z3203,(R (R Z5040 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z5576,Z175,Z175⟩,⟨(R u96 Z1539 96),Z7533,(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2680,Z3671⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z6165 u64 64) u128 128),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,(R u68 Z1854 68),(R u117 Z2787 117),Z3879⟩,⟨⟨(R u4 Z978 4),(R Z6524 u47 47),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2055,(R u121 Z2973 121),(R (R Z4893 u14 14) u78 78)⟩,⟨⟨(R u121 Z1268 121),(R (R Z6855 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z3261 u128 128),Z5203⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),Z5719,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R u96 Z1638 96),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2710,Z3738⟩,⟨⟨(R u68 Z574 68),Z6294,(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z1919 u109 109),(R u117 Z2843 117),(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z1015 68),Z6594,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2082,(R u121 Z3026 121),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨Z1328,Z7042,Z1328,Z1328⟩,Z2472,Z3386,Z5284⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5861,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1712,(R (R Z7740 u64 64) u128 128),Z1712,Z1712⟩,(R (R u53 Z2736 53) u61 61),Z3787⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z6366,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,Z1971,(R Z2909 u128 128),(R (R Z4792 u14 14) u78 78)⟩,⟨⟨(R u22 Z1099 22),(R Z6662 u47 47),(R u22 Z1099 22),(R u22 Z1099 22)⟩,Z2224,Z3092,(R (R Z4993 u15 15) u79 79)⟩,⟨⟨(R u27 Z1364 27),Z7191,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u57 (R u53 Z2512 53) 57),Z3531,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1496,(R (R Z7452 u64 64) u128 128),Z1496,Z1496⟩,Z2660,Z3586⟩,⟨⟨(R u65 Z415 65),(R (R Z6098 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1822 4),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 (R u22 Z2757 22) 53),Z3859⟩,⟨⟨(R (R Z915 u66 66) u86 86),Z6454,(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,Z2027,(R u121 Z2945 121),(R (R Z4858 u14 14) u78 78)⟩,⟨⟨(R Z1207 u32 32),(R (R Z6763 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2287,(R Z3207 u128 128),(R (R Z5044 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z193 1),Z5586,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u27 Z1566 27),(R (R Z7545 u64 64) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2692,Z3691⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z6214,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,(R u68 Z1862 68),(R u53 Z2809 53),Z3883⟩,⟨⟨(R u4 Z986 4),(R (R Z6532 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2062,(R u121 Z2979 121),(R (R Z4897 u14 14) u78 78)⟩,⟨⟨(R Z1282 u91 91),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R Z2400 u78 78) u106 106),Z3337,Z5226⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z5752,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R u96 Z1646 96),Z7652,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2716,Z3758⟩,⟨⟨(R u68 Z586 68),Z6326,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1937,(R u117 Z2847 117),(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z6622,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,(R (R u42 (R Z2157 u41 41) 42) u46 46),(R u121 Z3037 121),(R (R Z4946 u15 15) u79 79)⟩,⟨⟨Z1337,Z7086,Z1337,Z1337⟩,Z2482,Z3422,Z5305⟩⟩,⟨⟨⟨(R u68 Z361 68),Z5867,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1744,(R Z7772 u46 46),Z1744,Z1744⟩,(R u117 Z2740 117),Z3803⟩,⟨⟨(R u96 Z804 96),(R Z6386 u46 46),(R u96 Z804 96),(R u96 Z804 96)⟩,Z1975,(R u57 Z2927 57),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨Z1151,(R (R Z6672 u64 64) u128 128),Z1151,Z1151⟩,Z2239,(R Z3101 u128 128),(R (R Z4998 u15 15) u79 79)⟩,⟨⟨(R u27 Z1398 27),Z7242,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 (R u117 Z2550 117) 121),Z3540,Z5385⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5540,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1500,(R (R (R Z7487 u47 47) u64 64) u128 128),Z1500,Z1500⟩,Z2666,Z3594⟩,⟨⟨(R u65 Z424 65),Z6114,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u4 Z1833 4),(R u53 Z2761 53),Z3866⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6486,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z2032,(R u57 (R u42 Z2949 42) 57),(R (R Z4874 u14 14) u78 78)⟩,⟨⟨Z1218,(R (R Z6805 u64 64) u128 128),Z1218,Z1218⟩,(R Z2292 u106 106),(R (R Z3233 u61 61) u64 64),(R (R Z5048 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5662,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1583 96),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2700,Z3710⟩,⟨⟨(R u4 Z548 4),Z6226,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u53 (R u45 Z1879 45) 53),(R u53 Z2819 53),(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z999 68),Z6546,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2070,(R u57 Z3002 57),(R (R Z4902 u14 14) u78 78)⟩,⟨⟨Z1299,Z6940,Z1299,Z1299⟩,Z2444,Z3355,Z5252⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z5842,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z7674 u46 46),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u53 Z2722 53),Z3763⟩,⟨⟨(R u68 Z592 68),(R (R Z6345 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1959,Z2878,(R (R Z4778 u14 14) u78 78)⟩,⟨⟨(R Z1070 u86 86),Z6630,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2198,Z3072,(R (R Z4968 u15 15) u79 79)⟩,⟨⟨(R u27 Z1342 27),(R (R Z7127 u64 64) u128 128),(R u27 Z1342 27),(R u27 Z1342 27)⟩,Z2491,Z3441,Z5328⟩⟩,⟨⟨⟨(R u68 Z371 68),Z5970,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z7794 u47 47),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u117 Z2744 117),Z3827⟩,⟨⟨(R u65 Z840 65),(R (R Z6400 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1998 u47 47),(R u121 Z2932 121),(R (R Z4817 u14 14) u78 78)⟩,⟨⟨Z1160,(R (R Z6685 u64 64) u128 128),Z1160,Z1160⟩,(R u42 Z2243 42),(R u121 (R u117 Z3136 117) 121),(R (R Z5009 u15 15) u79 79)⟩,⟨⟨(R u96 Z1431 96),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2581,Z3563,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u68 Z171 68),Z5558,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u22 Z1518 22),Z7514,(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2671,Z3620⟩,⟨⟨Z440,Z6150,Z440,Z440⟩,(R u4 Z1838 4),(R u117 Z2781 117),Z3875⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6498,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2046,(R u57 Z2953 57),(R (R Z4889 u14 14) u78 78)⟩,⟨⟨Z1235,Z6848,Z1235,Z1235⟩,(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),Z3257,(R (R Z5054 u15 15) u79 79)⟩⟩,⟨⟨⟨Z225,Z5700,Z225,Z225⟩,⟨(R u96 Z1633 96),Z7586,(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2705,Z3727⟩,⟨⟨(R u4 Z560 4),Z6270,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u117 Z1903 117),(R u117 Z2833 117),(R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z1008 68),(R (R Z6565 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2077,(R u57 (R u27 Z3012 27) 57),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨Z1310,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1310,Z1310⟩,(R (R Z2451 u79 79) u109 109),Z3375,Z5264⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5855,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u65 Z1689 65),(R Z7702 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2728 53),Z3780⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z6354,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,Z1965,Z2904,(R (R Z4783 u14 14) u78 78)⟩,⟨⟨(R u22 Z1087 22),(R (R Z6650 u64 64) u128 128),(R u22 Z1087 22),(R u22 Z1087 22)⟩,Z2216,(R Z3078 u64 64),(R (R Z4974 u15 15) u79 79)⟩,⟨⟨(R u27 Z1347 27),(R (R Z7162 u64 64) u128 128),(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R Z2504 u128 128),Z3472,Z5338⟩⟩,⟨⟨⟨(R u68 Z378 68),Z6002,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1787 u3 3),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u117 Z2749 117),Z3833⟩,⟨⟨(R u65 Z851 65),Z6426,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2010,(R u121 Z2936 121),(R (R Z4840 u14 14) u78 78)⟩,⟨⟨Z1172,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1172,Z1172⟩,(R u42 Z2256 42),(R (R Z3180 u61 61) u64 64),(R (R Z5027 u15 15) u79 79)⟩,⟨⟨(R u96 Z1439 96),(R (R Z7342 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2608,Z3574,Z5408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17467 ok17467)
