import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s15765 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 124809335472216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 101167016493206) (lf 1941707) (lf 1135030260326170720)) (node (node (lf 1171471) (lf 114359947362366) (lf 1171471) (lf 1171471)) (lf 7047094345) (lf 16980549861) (lf 8855446060660679245876)) (node (lf 1812127759) (lf 101553901283135817486237712) (lf 3359035) (lf 1008918474770874444)) (node (lf 97318390292645) (lf 1794263) (lf 3252619) (lf 9298194958719975735382))) (node (node (node (lf 565253) (lf 720660612304289806) (lf 565253) (lf 565253)) (lf 11585104749883086422042) (lf 7315497005) (lf 8043618180232095678508)) (node (node (lf 10134659219) (lf 118759872987198) (lf 10134659219) (lf 10134659219)) (lf 13758980235) (lf 1711436586065756268) (lf 963872580610719802)) (node (lf 8338730055520019054755) (lf 46734814781461) (lf 3490125) (lf 1008919574282502222)) (node (lf 8707709974640019669132) (lf 15101304993) (lf 3383707) (lf 8486529217773582450784))) (node (node (node (lf 1253511) (lf 8560226080294565445652) (lf 1253511) (lf 1253511)) (lf 138551150149804) (lf 13577312605488510992432) (lf 8486484153190006341676)) (node (lf 5838675991) (lf 121510062301381) (lf 3514795) (lf 8855419042361449857082)) (node (lf 7046766631) (lf 1777753) (lf 3473755) (lf 1026940568519524436)) (node (lf 3959857203) (lf 9003074085041039229092) (lf 1026932874152804428) (lf 124805308317708))) (node (node (node (lf 10403029131) (lf 972862187813453850) (lf 10403029131) (lf 10403029131)) (lf 125907840311491) (lf 2007219) (lf 8855355988668131672116)) (node (lf 1269787) (lf 12322920481182758551566) (lf 3162407) (lf 8265069198701746569292)) (node (lf 1417387) (lf 14832853203) (lf 3539301) (lf 1135033558256894036)) (node (lf 103916265447589) (lf 66528037642341) (lf 1008923973335646294) (lf 15235252384)))) (node (node (node (node (lf 1597573) (lf 87970325970956) (lf 1597573) (lf 1597573)) (lf 8120639541) (lf 1663147) (lf 125353252028516)) (node (node (lf 3288473613) (lf 120960239009872) (lf 3288473613) (lf 3288473613)) (lf 14027399365) (lf 8121147495) (lf 1080962874669400116)) (node (lf 157231907782670) (lf 8855446076609906966672) (lf 3506491) (lf 1135019264605880396)) (node (lf 95119232770189) (lf 1843297) (lf 3449251) (lf 8412724223781565628506))) (node (node (node (lf 1613957) (lf 120957017636878) (lf 1613957) (lf 1613957)) (lf 103366643826842) (lf 16980484325) (lf 927836089292013612)) (node (node (lf 10403111059) (lf 120960776110168) (lf 10403111059) (lf 10403111059)) (lf 14698504387) (lf 16980549853) (lf 1035930175722389562)) (node (lf 99517413499043) (lf 102762974708232082422267924) (lf 3391829) (lf 9298194954321929224270)) (node (lf 11879637135) (lf 843875) (lf 1135001673023848492) (lf 1035951067651424352))) (node (node (node (lf 1253509) (lf 720660612841160726) (lf 1253509) (lf 1253509)) (lf 21475344440) (lf 16175145169) (lf 8855446056262632734764)) (node (lf 5972893719) (lf 121509793800333) (lf 3227913) (lf 8486511182484352008250)) (node (lf 11342766245) (lf 66526963769431) (lf 3375457) (lf 1135026961187029076)) (node (lf 12148170915) (lf 57731273252903) (lf 1035941172919189582) (lf 1022399588717477908))) (node (node (node (lf 13624270987) (lf 120957286219812) (lf 13624270987) (lf 13624270987)) (lf 1026932878448541828) (lf 134155586912434) (lf 981883680853753908)) (node (lf 6107389979) (lf 14027448463) (lf 3440941) (lf 1008918473160163404)) (node (lf 1400995) (lf 14698569883) (lf 3457383) (lf 8265123247394833252438)) (node (lf 103915996881045) (lf 1080992019110461608) (lf 1008926172224684122) (lf 124808529707088)))) (node (node (node (node (lf 1335435) (lf 103363488759820) (lf 1335435) (lf 1335435)) (lf 12416622745) (lf 8389533805) (lf 1135033558861054054)) (node (node (lf 10805715087) (lf 990893084902883376) (lf 10805715087) (lf 10805715087)) (lf 5302231115) (lf 13872496543863466164312) (lf 8265060181606887161914)) (node (lf 123156108083344) (lf 6107603027) (lf 3408193) (lf 1026933971449708622)) (node (lf 103915728511117) (lf 193520556769360) (lf 3219847) (lf 1026940569861783642))) (node (node (node (lf 581639) (lf 936836693356052500) (lf 581639) (lf 581639)) (lf 103916399665325) (lf 16980484269) (lf 1026915279752036396)) (node (node (lf 14161240211) (lf 8560262135479863541828) (lf 14161240211) (lf 14161240211)) (lf 44535388872717) (lf 16980353213) (lf 8043744288718243676218)) (node (lf 8412490009117514285188) (lf 12618104419557713788998) (lf 3539285) (lf 981902372551442516)) (node (lf 11409866894) (lf 1859747) (lf 1008905281503756340) (lf 1135030259722158176))) (node (node (node (lf 1384593) (lf 103364831690778) (lf 1384593) (lf 1384593)) (lf 13624713411) (lf 958547) (lf 9298185928430976794668)) (node (lf 10268893333) (lf 8707800064226900869260) (lf 3244301) (lf 8486529196882861523002)) (node (lf 12416524453) (lf 123159866687640) (lf 3490145) (lf 123153356161108)) (node (lf 1466515) (lf 127558852821190) (lf 123154228576340) (lf 124809334915092))) (node (node (node (lf 5167751181) (lf 103366442352696) (lf 5167751181) (lf 5167751181)) (lf 7896134315035445444742) (lf 8121131093) (lf 8855401024664405458996)) (node (lf 119857170497674) (lf 936862535504150670) (lf 3211569) (lf 8265105227498765598796)) (node (lf 12550758539) (lf 1135030266232520908) (lf 3285391) (lf 9298140915524447191126)) (node (lf 9002857885867424759956) (lf 909421) (lf 1080983766262743130) (lf 1022435873675477028)))) (node (node (node (node (lf 1597603) (lf 990910674673270796) (lf 1597603) (lf 1597603)) (lf 32439015923739) (lf 7315693645) (lf 138547391594616)) (node (node (lf 11879456909) (lf 120958897029176) (lf 11879456909) (lf 11879456909)) (lf 5302214667) (lf 1024123) (lf 8265069188806141919290)) (node (lf 123156108083344) (lf 14430134419) (lf 3522881) (lf 963883578008715342)) (node (lf 130304812884109) (lf 1843417) (lf 3441021) (lf 9298194960918998990938))) (node (node (node (lf 1630343) (lf 828743699457835028) (lf 1630343) (lf 1630343)) (lf 103916332548268) (lf 7449927759) (lf 8265105209906579554348)) (node (lf 83572884127876) (lf 114912724082829) (lf 1974497) (lf 9298122885732774887482)) (node (lf 10847144904496058220550) (lf 14564384919) (lf 3490135) (lf 1080981565829988436)) (node (lf 11879686289) (lf 107598678076773038304280612) (lf 1080966174076698682) (lf 1080990362460094566))) (node (node (node (lf 1646761) (lf 846777895350632474) (lf 1646761) (lf 1646761)) (lf 14161633475) (lf 679987) (lf 8264979113515059462196)) (node (lf 12416393365) (lf 1695823) (lf 3522845) (lf 9298194943326812946490)) (node (lf 15637881001) (lf 1558312547387064394) (lf 3391845) (lf 125352379449428)) (node (lf 11363716797751741530148) (lf 62129454243941) (lf 131950321729620) (lf 124805576917028))) (node (node (node (lf 774698310208405636) (lf 114361827065936) (lf 774698310208405636) (lf 774698310208405636)) (lf 8486466157489704943750) (lf 8389566517) (lf 8855419039062914973748)) (node (lf 1812111373) (lf 53331750412361) (lf 3424565) (lf 981896877006602316)) (node (lf 11068262641749675245580) (lf 138553499295948) (lf 3482023) (lf 1008923972329013334)) (node (lf 12416606359) (lf 909355) (lf 1135026961791287386) (lf 15235252286))))) (node (node (node (node (node (lf 1138821) (lf 127558584336488) (lf 1138821) (lf 1138821)) (lf 12349390998) (lf 1941675) (lf 1135030260460388448)) (node (node (lf 927820697673220230) (lf 118757993939006) (lf 927820697673220230) (lf 927820697673220230)) (lf 13490512069) (lf 16980549813) (lf 1008905280631341108)) (node (lf 4228079639) (lf 132505178595533) (lf 3391803) (lf 9298167931624653324364)) (node (lf 103915728511147) (lf 1794255) (lf 3375481) (lf 1080981566367072342))) (node (node (node (lf 1155205) (lf 103364831592462) (lf 1155205) (lf 1155205)) (lf 103916399648923) (lf 16175177957) (lf 8264979109117012951084)) (node (node (lf 10403094675) (lf 14765490238) (lf 10403094675) (lf 10403094675)) (lf 13893198019) (lf 208915598884980) (lf 981886979388637242)) (node (lf 1351717) (lf 48933972254741) (lf 3457359) (lf 9298167932724164952142)) (node (lf 8707709976289488437388) (lf 15101272225) (lf 94566926155820) (lf 8855464099248444571744))) (node (node (node (lf 1384583) (lf 990910675210141716) (lf 1384583) (lf 1384583)) (lf 516155) (lf 13577312605488510795824) (lf 981879284820557868)) (node (lf 5838659603) (lf 114912724033677) (lf 3547567) (lf 981886981401952314)) (node (lf 3288670245) (lf 53332287348821) (lf 3490139) (lf 1035947767908483156)) (node (lf 3959840803) (lf 8707908163813707907236) (lf 1035940073407561804) (lf 124809334849548))) (node (node (node (lf 11476770955) (lf 120956614328346) (lf 11476770955) (lf 11476770955)) (lf 918844288368394372) (lf 1859795) (lf 8043708256622689763380)) (node (lf 483355) (lf 12322920481182758518798) (lf 3309863) (lf 927853681478058060)) (node (lf 11611234467) (lf 14832853195) (lf 3359079) (lf 131949449314388)) (node (lf 103916265447573) (lf 132506789404901) (lf 1035945570965700694) (lf 15235022910)))) (node (node (node (node (lf 1138823) (lf 120957017620492) (lf 1138823) (lf 1138823)) (lf 8120639529) (lf 129757540335786) (lf 1135032459349426276)) (node (node (lf 5435957261) (lf 120960775880792) (lf 5435957261) (lf 5435957261)) (lf 14564270277) (lf 8121147479) (lf 9298239976024551850036)) (node (lf 157234323734550) (lf 8855446076609906933904) (lf 3522875) (lf 963883575726997582)) (node (lf 103915460059277) (lf 193520556769360) (lf 3473785) (lf 8855446081551400173658))) (node (node (node (lf 122887) (lf 846761402273316884) (lf 122887) (lf 122887)) (lf 103366643761306) (lf 15906676941) (lf 963864884029325356)) (node (node (lf 12013723795) (lf 1044953867785797694) (lf 12013723795) (lf 12013723795)) (lf 14698504331) (lf 16980549821) (lf 1080966172667183162)) (node (lf 125906229436579) (lf 12544308434414017740820) (lf 3424597) (lf 1080977168320561230)) (node (lf 11812552870) (lf 1876195) (lf 98964972666932) (lf 9298194964217533874272))) (node (node (node (lf 1384581) (lf 103364831658006) (lf 1384581) (lf 1384581)) (lf 21475344432) (lf 16175145137) (lf 1008900882584829996)) (node (lf 3825410069) (lf 130306960629901) (lf 3260681) (lf 8855446063959214129210)) (node (lf 12416524455) (lf 66526963769429) (lf 3408225) (lf 1026943867054456916)) (node (lf 12148170899) (lf 108203214782563847118798918) (lf 1080977169192976462) (lf 124805308383252))) (node (node (node (lf 11476885643) (lf 103365905481776) (lf 11476885643) (lf 11476885643)) (lf 1630279) (lf 2007157) (lf 1008905279020630068)) (node (lf 120409073868947) (lf 13893198023) (lf 3457325) (lf 1026932871938080844)) (node (lf 1532075) (lf 14698504347) (lf 3506535) (lf 8486484176279750525014)) (node (lf 134702859460773) (lf 1049465172316979368) (lf 1008926172358901850) (lf 124809066578008)))) (node (node (node (node (lf 1597579) (lf 120958896668684) (lf 1597579) (lf 1597579)) (lf 101716906541208) (lf 7584194637) (lf 131950321795184)) (node (node (lf 11879456911) (lf 103365904678960) (lf 11879456911) (lf 11879456911)) (lf 6107537483) (lf 13872496543863466164280) (lf 8855355991966666555450)) (node (lf 15033704600) (lf 6107619411) (lf 3440961) (lf 113257751412814)) (node (lf 130304812916909) (lf 193520556769360) (lf 3375485) (lf 9298185953719744233562))) (node (node (node (lf 1171591) (lf 972865490375082004) (lf 1171591) (lf 1171591)) (lf 139100906021045) (lf 15906480301) (lf 94566053740588)) (node (node (lf 7748434236364146507923) (lf 990910679236673616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12249124497688531386436) (lf 1139544861982818492) (lf 8265105217603160948794)) (node (lf 8412526037914533249156) (lf 12618104419557713788950) (lf 3408215) (lf 1008923970718318676)) (node (lf 1450033) (lf 1876069) (lf 1008905281637974068) (lf 9298194966416557129828))) (node (node (node (lf 1646737) (lf 87971265495066) (lf 1646737) (lf 1646737)) (lf 14161584323) (lf 958515) (lf 8855473077860397006892)) (node (lf 12416393367) (lf 8707854109071898132620) (lf 3375389) (lf 9298185936127558189114)) (node (lf 15637749925) (lf 119311374549144) (lf 3514795) (lf 1135030259721961556)) (node (lf 12550824099) (lf 127558852821158) (lf 123154362794068) (lf 1044959918052671508))) (node (node (node (lf 81000834017446539126980612) (lf 972878685319921720) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8486430125394151096454) (lf 8121131061) (lf 8265123228703135580212)) (node (lf 119859250946194) (lf 1712209) (lf 3309873) (lf 963882478497087564)) (node (lf 1417261) (lf 123160135155916) (lf 3408241) (lf 8412724221582542372950)) (node (lf 9002839869819446395028) (lf 893003) (lf 119854821228549) (lf 124809335046180)))) (node (node (node (node (lf 7158066364012550996100) (lf 8560262104693537964044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11585104751532957909034) (lf 7315693613) (lf 8043591158634331406380)) (node (node (lf 14026940557) (lf 990906279579484216) (lf 14026940557) (lf 14026940557)) (lf 13893214411) (lf 1007707) (lf 8486430117691059191866)) (node (lf 2617548835) (lf 14698569923) (lf 3547567) (lf 9298122896727891165262)) (node (lf 8707709976289488486564) (lf 1843409) (lf 3473789) (lf 1080983765390327898))) (node (node (node (lf 79791760605869320014184452) (lf 990893083023835156) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1135011022429913260) (lf 1974385) (lf 963864886311043116)) (node (lf 98966046916740) (lf 121509793849541) (lf 16913400032) (lf 8265123232001670463546)) (node (lf 1368227) (lf 14430134423) (lf 3359067) (lf 117655797940308)) (node (lf 16174686381) (lf 107598678076771388835266596) (lf 102263507845178) (lf 9298240003512342544486))) (node (node (node (lf 7379454317793767374980) (lf 828746997992718362) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 8338874188302428700867) (lf 111830139851395718072385586) (lf 7600977391653600460852)) (node (lf 12416458905) (lf 44535523139655) (lf 3359007) (lf 1080966173204283450)) (node (lf 1400875) (lf 1558312547387064346) (lf 3424613) (lf 1135032458745249876)) (node (lf 11363716797751741530132) (lf 66527500755045) (lf 8926462036) (lf 124805711134758))) (node (node (node (lf 918813498284261508) (lf 118759873577048) (lf 918813498284261508) (lf 918813498284261508)) (lf 5973286983) (lf 7852564565) (lf 981883682867068980)) (node (lf 19059130388) (lf 62128917192783) (lf 3473717) (lf 8412724216084984234060)) (node (lf 11068532859376786292772) (lf 1843419) (lf 3506545) (lf 9298167937122211463254)) (node (lf 12416508055) (lf 614443) (lf 123153356161029) (lf 15235514556))))) (node (node (node (node (node (lf 1204357) (lf 990873291277369356) (lf 1204357) (lf 1204357)) (lf 11946737814) (lf 1859787) (lf 1035953267547095140)) (node (node (lf 1140973581) (lf 14765260862) (lf 1140973581) (lf 1140973581)) (lf 14027399367) (lf 16443547829) (lf 9298167918430513791028)) (node (lf 4228079631) (lf 8855446076609906966728) (lf 3440955) (lf 1026932873280389196)) (node (lf 97318390292621) (lf 1761487) (lf 3408249) (lf 9298239994716249522262))) (node (node (node (lf 1220741) (lf 87970460188686) (lf 1220741) (lf 1220741)) (lf 103916399583387) (lf 16175177933) (lf 8265060173910305767468)) (node (node (lf 12013707411) (lf 127555966140478) (lf 12013707411) (lf 12013707411)) (lf 14698537163) (lf 208915598884972) (lf 1008908577555513402)) (node (lf 55528894341157) (lf 12544308436063486623812) (lf 3490127) (lf 1026933972792016974)) (node (lf 11879669927) (lf 15101206689) (lf 1026915281966759980) (lf 1026943868396666976))) (node (node (node (lf 1646727) (lf 8560262109091584475156) (lf 1646727) (lf 1646727)) (lf 4228325425) (lf 13577312604388730732592) (lf 8412724198492798189612)) (node (lf 14429642899) (lf 121510062301325) (lf 3383707) (lf 9298140900131284402234)) (node (lf 7046766629) (lf 48934106603593) (lf 3539291) (lf 1080983764853276756)) (node (lf 1482931) (lf 9003056068993060733092) (lf 1080976069681348684) (lf 124805308334094))) (node (node (node (lf 13624254603) (lf 8560262112390119358490) (lf 13624254603) (lf 13624254603)) (lf 8412634141899923931268) (lf 1859763) (lf 8265069185507607035956)) (node (lf 745499) (lf 12322920480632667160590) (lf 3326247) (lf 963882476215369804)) (node (lf 12550774955) (lf 14832853147) (lf 3408231) (lf 1135039055815114836)) (node (lf 134702859493557) (lf 132506789388489) (lf 117656670634070) (lf 124807724400708)))) (node (node (node (node (lf 1204359) (lf 990888684440387596) (lf 1204359) (lf 1204359)) (lf 11511308765289616048152) (lf 1941613) (lf 1080990363332509798)) (node (node (lf 5436219409) (lf 1044953871544025176) (lf 5436219409) (lf 5436219409)) (lf 15638012101) (lf 7986798679) (lf 918836584202731578)) (node (lf 157234323734542) (lf 1728595) (lf 3350935) (lf 981897974504915022)) (node (lf 103915728511141) (lf 23623114840) (lf 3506553) (lf 1008926171352268890))) (node (node (node (lf 188423) (lf 103364831641620) (lf 188423) (lf 188423)) (lf 846779546229620890) (lf 15906676909) (lf 981879282807242796)) (node (node (lf 14161207443) (lf 127558113624126) (lf 14161207443) (lf 14161207443)) (lf 8043708269824413548682) (lf 16980484317) (lf 102262635135034)) (node (lf 125906229502117) (lf 1761367) (lf 3473749) (lf 9298239990318203011150)) (node (lf 11812552846) (lf 1892579) (lf 981883683739484212) (lf 1080987063925211232))) (node (node (node (lf 1646725) (lf 87970997059606) (lf 1646725) (lf 1646725)) (lf 21475295280) (lf 16174948529) (lf 9298167914032467279916)) (node (lf 5972893717) (lf 8707854109071898132676) (lf 3293449) (lf 1008908579166224442)) (node (lf 15637749927) (lf 53332287332377) (lf 3440993) (lf 1035951066443415636)) (node (lf 1532083) (lf 108203214782563847118798886) (lf 1080977169327194190) (lf 1022407285298987028))) (node (node (node (lf 13624369291) (lf 96767761170480) (lf 13624369291) (lf 13624369291)) (lf 56630687948871) (lf 8389599349) (lf 8043744285419708792884)) (node (lf 120409073868939) (lf 13893197967) (lf 3506477) (lf 1035940071327039564)) (node (lf 1400971) (lf 990912328639266970) (lf 3391851) (lf 8855419057754612645974)) (node (lf 6936804533563976614036) (lf 1080992019110232232) (lf 1026940570734198874) (lf 15235514528)))) (node (node (node (node (lf 1335443) (lf 120955674804236) (lf 1335443) (lf 1335443)) (lf 1531963) (lf 7584194605) (lf 131950456012912)) (node (node (lf 14026940559) (lf 120958896963632) (lf 14026940559) (lf 14026940559)) (lf 5302214723) (lf 13872496543863466033208) (lf 927843783457488954)) (node (lf 15033704592) (lf 14698602707) (lf 3473729) (lf 1135020364117213262)) (node (lf 103915460010125) (lf 1843421) (lf 3391869) (lf 8855473103149164445786))) (node (node (node (lf 1237127) (lf 120957017686036) (lf 1237127) (lf 1237127)) (lf 139100906021037) (lf 7584211047) (lf 1135001672419541036)) (node (node (lf 1220629) (lf 8560262142076933308496) (lf 1220629) (lf 1220629)) (lf 12249124497688531386380) (lf 2072817) (lf 8486466146488078221370)) (node (lf 1368103) (lf 12618104419007622332438) (lf 3424599) (lf 1026938369496236116)) (node (lf 7583703085) (lf 57731139018789) (lf 1135006071070359604) (lf 9298240002412830916708))) (node (node (node (lf 1384601) (lf 972865490777735194) (lf 1384601) (lf 1384601)) (lf 13624729795) (lf 974931) (lf 1080958476622889004)) (node (lf 14563877015) (lf 8707854107422429315212) (lf 3440925) (lf 8855473085556978401338)) (node (lf 12416589993) (lf 123159866572952) (lf 3539297) (lf 1035953265466703956)) (node (lf 12550824083) (lf 127008761233574) (lf 125353251864660) (lf 124805308399638))) (node (node (node (lf 112711552835723) (lf 120958628397112) (lf 112711552835723) (lf 112711552835723)) (lf 8486466154191170060422) (lf 8389566565) (lf 8412697181293080428596)) (node (lf 119859250946186) (lf 53331750412365) (lf 3375413) (lf 9298122895628379537484)) (node (lf 24741897609229) (lf 138553499295962) (lf 3441009) (lf 8486511197877514797142)) (node (lf 9002857884217955877012) (lf 892971) (lf 119855693889626) (lf 124809335144496)))) (node (node (node (node (lf 106501) (lf 720657313769357326) (lf 106501) (lf 106501)) (lf 11585104751532957909018) (lf 8389501005) (lf 8264952087519248678956)) (node (node (lf 11879587985) (lf 990910677626060856) (lf 11879587985) (lf 11879587985)) (lf 13758980291) (lf 1007675) (lf 8855364999165921312826)) (node (lf 11208532131) (lf 14698569875) (lf 3342663) (lf 8265123242996786741326)) (node (lf 8707655931444491223180) (lf 15101206689) (lf 3506557) (lf 9298239996915272777818))) (node (node (node (lf 1106053) (lf 120958896734228) (lf 1106053) (lf 1106053)) (lf 138551150198964) (lf 62129454063665) (lf 9298122878036193493036)) (node (lf 98966248267908) (lf 112713566560397) (lf 3162371) (lf 8412697184591615311930)) (node (lf 1892519) (lf 14430036119) (lf 3391835) (lf 1135024762163740756)) (node (lf 1080961228892078224) (lf 134705812644005) (lf 1135009369605242938) (lf 1135033558257041510))) (node (node (node (lf 1812045835) (lf 103364428283930) (lf 1812045835) (lf 1812045835)) (lf 1613893) (lf 2007267) (lf 8043699249423435006004)) (node (lf 14563942553) (lf 44535523106831) (lf 3490079) (lf 1135009369001230394)) (node (lf 3959791659) (lf 1558312547386998810) (lf 3457381) (lf 1080990361923141716)) (node (lf 11363716797751741415444) (lf 57731273498665) (lf 138547391594580) (lf 124806382223408))) (node (node (node (lf 918828891447050372) (lf 14765490336) (lf 918828891447050372) (lf 918828891447050372)) (lf 5973286981) (lf 7852564533) (lf 8412724202890844700724)) (node (lf 19059130380) (lf 53331750412305) (lf 3522869) (lf 8486511192379956658252)) (node (lf 11068532859376786292748) (lf 1843415) (lf 3391859) (lf 1026938370838528086)) (node (lf 12349489318) (lf 109412288176133264657432618) (lf 123154228772960) (lf 124809335308356))))) (node (node (node (node (node (lf 1335429) (lf 103364831576076) (lf 1335429) (lf 1335429)) (lf 1515577) (lf 1859755) (lf 1080989263820882020)) (node (node (lf 3288473615) (lf 936857584882286662) (lf 3288473615) (lf 3288473615)) (lf 15638012103) (lf 138554908639412) (lf 9298194940028278063156)) (node (lf 4228046863) (lf 8265082710607389065360) (lf 3473723) (lf 1080976068808933452)) (node (lf 103915460059301) (lf 123159933796558) (lf 3424633) (lf 1135024762164019286))) (node (node (node (lf 1351813) (lf 972865489972428814) (lf 1351813) (lf 1351813)) (lf 103366643826858) (lf 16175177901) (lf 8265069181109560524844)) (node (node (lf 14161191059) (lf 972891881338503248) (lf 14161191059) (lf 14161191059)) (lf 13893197963) (lf 1711436586065756268) (lf 1026922976333430842)) (node (lf 88253503491431971867082756) (lf 12544308436063486623764) (lf 3244369) (lf 1035941172046774350)) (node (lf 11879669903) (lf 827491) (lf 94566926450732) (lf 9298185957018279116896))) (node (node (node (lf 1187973) (lf 1044956069761974292) (lf 1187973) (lf 1187973)) (lf 175926021652528) (lf 16175177905) (lf 8486511174787770613804)) (node (lf 963853893275631750) (lf 130306155323533) (lf 3178761) (lf 8412724206189379584058)) (node (lf 3825606697) (lf 66526426882133) (lf 3318163) (lf 119854821228628)) (node (lf 12550840499) (lf 9003074083391570215076) (lf 1135019265209892940) (lf 124809334865934))) (node (node (node (lf 10403045515) (lf 972867690203643940) (lf 10403045515) (lf 10403045515)) (lf 1026930679425286276) (lf 1728691) (lf 8855364995867386429492)) (node (lf 6107389979) (lf 14027448519) (lf 3375405) (lf 981896874993287244)) (node (lf 11611234443) (lf 14698569931) (lf 3424615) (lf 138546787582036)) (node (lf 134702591025301) (lf 1080992019110461640) (lf 1135024762768031830) (lf 124807858618438)))) (node (node (node (node (lf 1204363) (lf 828739301411323916) (lf 1204363) (lf 1204363)) (lf 12416622761) (lf 7584194661) (lf 126452763656294)) (node (node (lf 9731956877) (lf 127558114082920) (lf 9731956877) (lf 9731956877)) (lf 1663051) (lf 66527500640313) (lf 8043699252721969889338)) (node (lf 10805772432) (lf 5839167571) (lf 3375425) (lf 1008919572671791182)) (node (lf 130304007577765) (lf 23623114832) (lf 3187075) (lf 9298167939321234718810))) (node (node (node (lf 319495) (lf 891800697082265620) (lf 319495) (lf 319495)) (lf 102816283967642) (lf 16980484301) (lf 1008900880974118956)) (node (node (lf 12013756563) (lf 8560226106682844512324) (lf 12013756563) (lf 12013756563)) (lf 1679437) (lf 16980484285) (lf 1135009369000935482)) (node (lf 6641602578041397330052) (lf 48934106488855) (lf 3490133) (lf 1135020364117508174)) (node (lf 11812520078) (lf 1859779) (lf 981883683873701940) (lf 9298240000213807661152))) (node (node (node (lf 1253521) (lf 120957017702422) (lf 1253521) (lf 1253521)) (lf 13356277955) (lf 1085497268139327664) (lf 8855464070661142249516)) (node (lf 5973155865) (lf 8117504253868195217548) (lf 3195149) (lf 9298167921729048674362)) (node (lf 11879653541) (lf 123159866687688) (lf 3473761) (lf 1080987063388209236)) (node (lf 1466531) (lf 108203214782563297027211302) (lf 113258624122958) (lf 1022425976996937748))) (node (node (node (lf 1155085) (lf 120958091526192) (lf 1155085) (lf 1155085)) (lf 98531217821735768226848774) (lf 8121131109) (lf 8265105214304626065460)) (node (lf 102264984453258) (lf 13893165199) (lf 3522861) (lf 112158239785036)) (node (lf 12550758563) (lf 139103053766861) (lf 3457387) (lf 981902374564741206)) (node (lf 9002857885867424759972) (lf 1080992018976014504) (lf 1035947769988956250) (lf 127558583844968)))) (node (node (node (node (lf 1597587) (lf 990906276626694156) (lf 1597587) (lf 1597587)) (lf 34638576115739) (lf 8389501029) (lf 1135039056419192944)) (node (node (lf 10805715085) (lf 972880885953790008) (lf 10805715085) (lf 10805715085)) (lf 6107553867) (lf 13872496542763149099064) (lf 8043708259921224646714)) (node (lf 123156108083344) (lf 14430134467) (lf 3506497) (lf 8265105228598277226574)) (node (lf 130303739076749) (lf 15101304993) (lf 3416479) (lf 1035947769116541018))) (node (node (node (lf 1368199) (lf 990888684977258516) (lf 1368199) (lf 1368199)) (lf 139100905971885) (lf 7584211023) (lf 8043744281021662281772)) (node (node (lf 5704687637) (lf 1044956074325377112) (lf 5704687637) (lf 5704687637)) (lf 12249124496039062568972) (lf 2072801) (lf 963872582892437562)) (node (lf 1324080283297005574) (lf 14564384979) (lf 3473751) (lf 1035945568885194836)) (node (lf 11216124826914660876304) (lf 107598678076773038304280644) (lf 102263507550266) (lf 1135032458745413732))) (node (node (node (lf 1646745) (lf 120957017735194) (lf 1646745) (lf 1646745)) (lf 14161600707) (lf 974899) (lf 8043618184630142189620)) (node (lf 10805780629) (lf 8707854109071898083468) (lf 3490077) (lf 1035930176930496570)) (node (lf 15637815465) (lf 1794139) (lf 3375461) (lf 1080989262411497556)) (node (lf 1482805) (lf 1908841) (lf 126452763508820) (lf 124805308432410))) (node (node (node (lf 112711552868493) (lf 12617777214) (lf 112711552868493) (lf 112711552868493)) (lf 8486466157489772093574) (lf 8389566549) (lf 8486484157588052852788)) (node (lf 981886983751221386) (lf 62127843434573) (lf 3391797) (lf 8265123241897275113548)) (node (lf 26941055082509) (lf 1135030266232520908) (lf 3457393) (lf 8855446079352376918102)) (node (lf 9002857885867424645268) (lf 909387) (lf 119854821228551) (lf 124809335210040)))) (node (node (node (node (lf 303109) (lf 720658413281001486) (lf 303109) (lf 303109)) (lf 11585104751532957843482) (lf 8389500973) (lf 837764094328520748)) (node (node (lf 14027202705) (lf 114361826410558) (lf 14027202705) (lf 14027202705)) (lf 14698520779) (lf 2072701) (lf 927843785873408058)) (node (lf 12013887651) (lf 981902380672499858) (lf 3457357) (lf 981897976518230094)) (node (lf 8707709976289488486540) (lf 1843361) (lf 3539325) (lf 1135026961187274842))) (node (node (node (lf 1187975) (lf 990906277163565076) (lf 1187975) (lf 1187975)) (lf 138551150198956) (lf 13577312605488510992464) (lf 8265123224305089069100)) (node (lf 1237015) (lf 121509793849485) (lf 3416479) (lf 8486484160886587736122)) (node (lf 2751782949) (lf 972895731106496662) (lf 3440987) (lf 1008926169741606996)) (node (lf 1466419) (lf 9003074085041039229124) (lf 963882479369502796) (lf 1135039055815180400))) (node (node (node (lf 9597722763) (lf 936833390257618970) (lf 9597722763) (lf 9597722763)) (lf 55531042086981) (lf 2007251) (lf 8265060178308352278580)) (node (lf 14564139161) (lf 12322920481182758551622) (lf 3227941) (lf 927853679062138956)) (node (lf 3959775243) (lf 12765696388194831515674) (lf 3506533) (lf 126451891093588)) (node (lf 103915996995733) (lf 66528037642343) (lf 1008923973201428566) (lf 124806919094328))) (node (node (node (lf 918828891648401540) (lf 127555966599272) (lf 918828891648401540) (lf 918828891648401540)) (lf 5973352521) (lf 7852433461) (lf 8486511179185817124916)) (node (lf 156132396138508) (lf 62128917192781) (lf 3277113) (lf 8855446073854818779212)) (node (lf 11068532859376786243596) (lf 1843407) (lf 3424627) (lf 9298185951520720978006)) (node (lf 12349489302) (lf 1941731) (lf 123154362990688) (lf 124809335406672))))))
set_option maxRecDepth 524288 in
private def p15765 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25162be83b692870f5c13583d09283236c17a858f0b3924fe2508917043914b620c834308f60c3c12f83250566147c296458384ea124428dc51b0b0514ce25f8532926710a4499493d897e161249dc0df06a9246623783db092515ae0ac83ec894f0d0c25389188acb1254295853e85cb0a5c18985650ad614f4292853906be0b94080833492730f6c061c419018515e62bc855a926f04b40f74935883e1282497c0e5125d129e29e84bf094d24ce24083be9263019c041492f86b6244e184838c92170c942afc52f0abd236e20e84a0917715c42514589883a16242d0c5710941165e48b821e8b1f0d441c5458986260a4c1ac4587852e0d622bcc3250a3a14fa2bbc47106961242061c25f076d03061a48490800303040618001098d158e1a384908ab70a4c45f42ab82d60aaa25ec15d097914de1d485368a77164429d44a78932129a142c027050909d6246890a807300e413a4519893a146224dc49b1225156624c88ba8797026446d421f893a087a1dbc3a7076d09be1d483ca824f007c0934073803a01ca09cc02f027104de0178136806300c413743cd87520f32294c5970a51154e2cb85588a3716842b144db8b42136a27ec51b09f913be28d84ee89b3146c26c45398aa614e2297c5530a5d14862a9852089bb154c26e44d78aa6135a1fec57907f9151e2bc85768a5716242c344f98b1213e228ec5890a5514362c4855a89e7143428e44e38a8e13ca270c54709c500062c78000899b163c270403b899a00ea263c4c70075086e24e821a843b127410e4221893a0882252c49909490d7624d835c86b3126c1ac435b89360d6a1afc49b06bd0ee61d383b887770e9c1dd4069806601a212bc03904ad24760b0891c80f3026403c4279807209e212ac03904a909de0a4827684e700e41394271807209c2098c027026101f6011807c80f7008c03d41218762048212dc3af04b502ee01280ba8173009405c48d3804a234a063c035018d020e019808280ff008c03f40bd804a02f21e0c3ab07810f161d583c487a70eb41e943d1875a0f42097c027025d04ce013813284cb00a413242638052098a134c02904d1099e014826687870eac1e143c787560f1a490c427124112f607484511179000625e8000925b0d940794831880e05c40b78469105f0c5c18c801a855b005c00782ac80d301a404141a5834a07f240ec831103a0b74417492b90ae213c080882891f3002c00680f08b2b23e42ca492988ea105c250482b900e20aa27dc4fb09d715e42754927852e22fa492c7cb0f82248e07c87d68947126425141838306102a291c5790a45201e40380f910a107660e081d88abb07642ae857909f524860118027037605840ce491f82d606c22c0c8d10a1d15f62bc855c89931604264803a89bf137c01d445b8b2e15f422d4591806a00dc102457f8b1215fc22d44f78b2e13da29bc48d066214dc1e544cf8b22133a293c25d0649137e26485810a4d03d62c084de80b7037c02d40f381ea003c079491d837606b2253c8bf08ee129a12bc31504ae09c229dc20503fa02a406980c683ab07540e982a08a17142c28d854486130c2429d45358b1214d2292c5530a49246e28d850a8ad315e42b449198a960e3248bc8d10b25245622088d5836606aa280c59307f71684280853b093a090c074890f043a0fec46a491386260d62488c49d01d20d72487c243117923e62cb854a898313042ca42ab88160dac15582a911f208ba474c3a911d123e60e988f8921b1014231836c921709b41e5490987d2241e0aa8212920b0cf410244cb899600ea1eac40902de05c41ea456f86260cca1fec56f07f9240e18d801a897f12fc2ca490185ee110a47fc16b081523f6150840a8aa3168429d44c1897e152c1c74351898215421a7c34f00ae0d42153c2a70546006a1e7c3a9079d23ee14d88ee8a8713042a1453d8b2e14f2150c2a1053a006a12cc06d04b202c400d48f983aa006a47bc1b5088123d61d783b10035147e2bc851e856b105417b829100e20ad2479c44111e316542cb857291df10cc47248ed82d606b2475c3ab085a23922b3c5890acd15b62b683fc91d309b41e745378ad215e429b48e7861e0cc2443c4110943126425045718a7616842c944cb8ae2132a0fbc1d108d202b40ff41ed83da11840fb40a7813a046203cc023032201e2052c0a7014a11a219bc1c7044d0196032816d08150bae0e281fe84ff0cdc234427b84f609fc44342e7804a036402d4285823a04c4097848503e109de08e813084ab0bac12a827084eb09e4142827704ea0b9c12782cc850b0a0c14282cc84f30bac13c48e582ca102a0a5c0370296016a471c1610866238614f840a91bf036c08748dd850a0b9c18548db832206f246cc3ad08d1235e0118078898b036c08b44518932140428484c50982164c2a1835b06ba1144253c3f3094d235622c835e91a7028405d48d18b421402184c5a10a910c1618280530611233e17a838e919b071c0fa43bf87560efa28cc15d043d130e26185189197073423448c9839a089a281c5970a05231e0e688c582d6089a461c2090491230614683ec8adb165c2b648bf89360c441ac48bd893603a410f48bb883e129245cc07101f90f561b6831b063a006a08ac3ad027a0f52089c113009e045213cc25504f10fa6027805503790f9e1f3805907d1) (q (ReplayFast.packedGroup 6 0x104c37484110ea6114424083ab07e605844d983f105960aec258853f034225543a884f9024619ac0ecc47303b11146100874f081e1d2c20a862f08221d4c4ef82350d4a090c100874f08221d4c20a862f058e19ac207874b0ea211cc10489df046a1a940e084810756104c374840d07ea086c28288d109f2143c0ec8247024606cc1e38161057b26cc15e819c8403286423c86a5040219ac0e084b50ea6105c3a583ab083a1ba41fa80e30442238c228873e87e30dbc488873e8403241450c84170e961214200812d07ae0f8c3a6875108da128c24483f10b3616642b4852b079a124c09a8207038a07cc08c820088f328640b284b50ea6105c20e874b0dd223ac4af8479046204b44aa82bd13ad11e625a8a190ea619ac23c895f082e1d2c475841d0dd20a7c39f83ab07e6128c2c9855111960c341ac495f882e1d2c475841d0dd20a7c39f85d10ba607540b283f3090a19ac4b185930aa2257c1174a198c5e107c482c4b50ea5079e08a813d1209016e0aa805a81b303640f344c9813601fa0f3c1e706710ba601680c90991025604a82e91261285e213844e942b0264507406b80da01ac20541c98392006a509c29b084a102a159c2910565277e21489de941b28341664a118026005c18d80ef06d9283e03088d68b0712341a38582941b10cc46b82ce8a6f0f6c29b49ad815a11a2018c08305b200c2058c0b1135906260c4840a94170ae403d4a0986ca0dd2133c28d04cd25e60e28978940f093c1418262940b02ac063408f80be023c03d4a038142031a19cc0a50171035619c80d4823b052408e40d581aa25f2500c08f11ad27fe23684a0858f08dc16341a7834e102a0bfc17700e505e60bc83f502fd0e5e1cb8110826f00bc09b40ad867602b406349fd85da01a2183c15902a20f0216ac30b060e109416a41e783ce279206bc19b0342026403d409d813a035c0f849fb887a1fa24fcc1190fa927de1ef87549363009c01181a089ff02e40f844cb83e207fc08cc0d11361035e08c80d7014e067a160c43108ba0b0425989b50fc1083626584ff041904661d080d7012e046206dc3ab075e1f3a04ec0db0742046404e8097033d1f3e16482688f931f3c19787c880b3015c02c8212858312dc16049f581ae02f23afc75907b21d7a4f9c6ef0dda0f6c37549f1814602ea4f7c28913cd04ce1d583b1026527b6007807a8fef200424787f693d712c43f649e787560ebc13342c18962279a132c2c1051209920a6c14d03f927a607186c293cf044c3f649e581b202f24f1c3ab075e0a2c133413382a204ca4f0c29706b9277e24084b28b0316041254401890a10024eec4030359276e1278266823b0474097416f83a605bc11349d9878e054c1df49d7886606824b2c46f12c909d61d4827493ab119c1b0836907aa08ba4e9c4a10ae2161a478c93511e223da260c4c10941274647a88ca939f272421f4583886e0ea41ef8582939b0f8424845338a660cca278c3d9086a23da267c4cf09e109be248851b04dd272e24989c98a5615d24e3c1b502f5076610481d8863f02c418f48f7882a23da4e2c57d0a81270e2b8835a9383160412349bf82ba086a4dec3d7036611024ddc1c7119a07bc06c80b88ae704b4216819a8aa7154c2b949b987c20ee44a2849292cb0f841db49458aa61612279c9450b15068e0d1819f0252059c00d44e58a8e1102263c0bf05d510062168964815702b405584688793017c04788d700f6269c16bc29b13650246048810e826f04dc26342cf85ae100416742cb85960afc205413981ae02e2018c3c9027200c427984e4936f12141e349b58742044a271c03b09c606da315c9b506960d2431549b58c660d0c31d49b3886625d2266c8d10a1e092209bc4cd026d26c605080b887a704f41e949af880210240cd42c78862120c25942b985720b1c20549ad815e11a24d5c1c508d10ef61de813283f307e423449a980c201ea0e8c1d10035269e02f808f010523ce47984a0934b054409849a386260c3c3a449a1823604e24cfc7ef0fb60f243f3405180a2013c109499d88ee1282093c11b024d266e014802305a1201e403882c932f07344c54993812e01fa412c06701e105c64cb899302e10406080882482e305c44cb4999816e076a4c9c3651325265e1ca84ba8e7307340ff46718e7202dc3384995826a12344744993896208a24c8c46d0945263e23b893484530734114441986860e321ddc419077526360e0821c931705ac117498985260ada269c55109a51e8e34087a3024a19224c3c0b1130b0c7c00980f082e3073425884a9044e08a4203817108d202c4078498393021ce41a5878293030d241a18762906320c4113497f827a08124aec0e912b925f605480c692bb090c4ae447d824a11f41dc497b88ee128a4bcc48508d125de05481fe92eb0584205497386220d6a1ddc25f0775199e09681f48cc3198417a866692e3090443b496f844611a249bc485126d25b62158485077d25ae072835a92d311e42504967868e0cca4b2c12d0781258e23c84a292c323ac0ea822692bf03841ae495d88a208724adc29b070d037606e835500a6045a4acc57106b9255e1a8858c92ab04b421683c692a711dc4a8c8db0ae2156a4a7c165044d25360e384689297128c26fc59507190c0626f83009293059419b406380c6235a4a3c3490719) (ReplayFast.packedGroup 6 0x18de21a83df11ee139c31b490186f610444ff859b0a8e08244e5865d072a0e7c1bf8663143a240246ac165082210d41ef8489079a110409a88d4943f20340348a2106f610441be86b1143e1a2a511c41113fd2886208837f06fa0dec50f84770d1626943b581cd018d287e2c284bf13fd28761228884937311dc20884a10b261544188835b136703844cb49a587be1224249480d80d2039423b8411094216062c9855112e5142e0718243131902ee0da80e304861602052c0a5017505b64dd850b131905a60b6816900350ede05880ee80df106c2be84eb076e05f412e806f059d0ede20d83b68ac708242b1455d8aba20320a4c14903d90c5618a84688173090c071824b0a2a14442a38503043e0fd405c4261803209844d2456b92120c1c109856b11d6034c0b6816903a225fa273c47109cd13ee0ae817b09f607624ccc9b311ed02f61f480bc8a27144c12648c180e2204a44ac243048d1a2e238868a900b13bc2a884f48f0b0a9420545638382266223cc25f08f1158609e81fc850f090c143455d932621ba286c16d00350a1e10381e30f0905e61f0817882b30f4c0ac8287022913be07389ba89cf122c2b141db88ae076a0abc3c1078e055c50381151181015602b805507dd05e620a83b90ac21434277857502f602e61fc8440802f094c0bc84d303d2098c009801700fa02e41f4880c89a720dc03f880482f301c40da80b503e6048c0bc8a1909cd094e0f08263136e094c2e94125882a04941f089b90772115c2ae40ff9376134c07f4813912a01fc40948df80a2279446f8834865711c412f84790abe0caa50dc2f7087d154e21b83e1081e097c17b84790aa610fa50cc5510ab520f644c89e5107927064e085788b03160428c49158a3206d42c04785836a057412385150a2213ac2818785043e03e441b46c584862172172c0f906550af621a83e1081e054c28d858b026a151c48a428d826a081c0fe42518486070417241cb83960af2096c161025a0942034c06914320a3412182bd873e038c429412d886605841d582bb025a0af2146c4b7072a0e7c1bd87b30d8909461d5842d057609441464a1980d2072a1f8c1b50495072e1bd80f281ef072c058840b02da03da149c31101d20a4c1f888bc84c726dc13183c094230aec20085d304a6098a4b3c48b12cd0a3615d840104c70a341314a03802e03da333c4850ccd01a625c806891c310944704a0180e226ec26980fc93ef0a3c1af49db89ae03ea210c071084205f223fc12903410b9623f80b705c92766054805103fd275e0b281c7046208b24e5c2311291240621b8900938b0e541cf8884937f071c4c549bb862226ea4dcc40f137126ee149835e916f08d4463484780ca01ea06bc0d700c20682128c251081501fe04c807e82a3054411647bf88f6103c1f0831104be0a4c1db89c506bd1ef62c284f703b51ed6095801a8f67039442b479f80ae043a345c48b068e1252172c1db049213dc2884069918e01a425b82e5046207344cb89f1072a0e7c1cc837f06fa0dec063853b07ce04d43cf87bb0f7e1ed434580b707b6211a3cfc7b30f7a10d43cf47b38f660f7c44747b38f661e041f0834711190b960e68997072a0e641bf837d06f6031c17283e70f661ef43dd878107c20d1c45b49858136283a481c347111511f620783d909e2154c23e48eb827a06aa40ec0b101e101a625b80688f3b04641754687845e11a405880ed1205074e0e98015045d09e600a88f904f11596205806d01e202a40d5890904050e6e04181ae84f310a424089a500520eac2348259081501a64638565046205941d581cd045e23ac1cf839b06fe0df41bd806d018e14ec0788279026a02a405180b103fe11ac103805100d21a1c3ce84350a361e7a3cec68b0f3a1cb228dc489086a0f7c1e6851b09251a1e34387290f3b02dc40e4785882a05f2172c53b026a0b922b2c1cd132e0dfc1be837b01c2031c29d8135130a0b943de87990e521a1c3c0847106220a5c1048347091615941af42e593761e743df872d0f0a122421c82e4937710d43cf847107be12241e685670ad215d42c588f709220d1c31e479f8f3e1cbc3c3848d05cb09b417283ce930b0eac24285d3016226120a6c3c1078e0a34460856b029926ce4e484908b0711c42c149a5878e27640974151802a0542466c06100f913fe1f0840f0afa13ac2a3847902fa0ac42224151838e054405188cd134a07c20a8c1c7137604c402a815109fd04860e281290241031e09e8911040a07f400b80d3018d25e609e83d303fa0f5c1038492866f05ac19b412182d204ec090425787a60454143825704aa0db24b2c41708ea0ee2477c29f11dd25861498959125105660ac83ee92bf05744e3495587a604f41eb891492330584213840a922304541e9828704e10056008801501e11ba64e584408af307044df402d87c227da000c02d00010a16188857882930524142417f811205fa2e9c3ab12f10ef61cf811285530aa450841538912246209fc153077903460688a02824f04fc0934479881e259213ac43904e90f2e0aa83ca88a3017c50043f38506276a15dc48512a909de0138276839702c403680f68393072c0e442018ba61744100874f081e105420984110e9618bc374875305761a9411a816512c10fc6284854306bd0aee20682010e9e103c3a584150c5e))) (q (ReplayFast.packedGroup 6 0x7142c88483085e0b0411b82c702c204842af89ab099626c4165809d04b20364415430983de03640fa42b582420a842af42938cce036449b40ff80d212ec07f86bb04a308cc19b40ff80d212ec07f84b104a2044c07980e510a1094625d84b1066d04ae035881c81ff04ac25d40bd8a2611c429583bf092e0f84363401780d212ec1b98017017a06e407f8251050b085415340ff86960dcc07f867884a30d2c1b9825101fe1972128c34b08e20bfc23c83930a9a13e42958251041202dc0edc1db0929094632b8675039a277c0b5898b046a09e20dcc31102db0d2c49740ff841202dc06e89e5120e210a06ec89d01ba21d205ec4bb08e202f40a8831101fe197c07381578ac613d42a8835a82a319cc104825081ff11c407f8681100a158a07fc21506e603fc11c89df078206d446040ff88e210c416080e709de1efc29f84f90a56158c33e848102da0d1c2738399050902f61b984bb017a1a0437f878b0d96082405b883d046a192403889b301fd02f61b984bb02a2197c3488209016e20f411a8625036a02f44f28909106d02f644880bd107505461b984bb02ae19cc05b81510c7e06d4038855d017a134a0abc4bb06e605440ab85270472277a0abc31106e612ec0e68157068e06e40da807110261574255807f12120fa43e189ad03fd06e630e8639041202dc1c2832b060a189c32282f70756226c06c883e82af073418884bb0aae055c0da807110261574255807f0f8609fc40c41578c3a191410480b7090210a41df84d50c85054621882c1116e06e200bc06906e612ec1638151002e055c1a582a70d260c2436041578dfe1e2c32482930d95005e03484bb06e6054400b8157054f044c079825381c6215a0d2c91312e5055e1a584bb06e6054416381570d1e188420982ff036a163c221415789760dcc095c1510173044c07987b2802f07141b982c70906005c05c83b3075610a44ef85d30f6a094c1868403036a057427485eb0dee01c4210855d09da055c0d285210256102c15a81f7054e1c72274c0b9038a0a4c07384e903fa25cc37e81350a8215a42d744038c4a18fc277853f10be07fc29a8347091602fc19940b9878202e437b85530f1102e60da82930df60f8405c43c18c4a18fc32280e70f7d005e0e2837302a20b1c24186910d76188c2938071036a10a400b89de82a308cc4ef82c7090608cc0e384b308060542183c8a9120e2262097c307025e0104109412f8f6a0c1c02c856b04260f04069811d025e073c1024125841204922c5c41512bd157e21882c112e913ee23883e1081e13ec24b820703de157c0f844fb8b1616142be852907720c9c09180b503e913a60ae81b5082a0f4c08a83d7140e0f1c09184fb138e197c27481c50a56079c27386f08b1f163c2bd490b886a0f7c244899890bf085431c8645070a0eac240842901ee0c14313824301d2217a149c15d04860a4a23cc34b08e211e41f085570afa11542c58490914f0bdc1a388a68aa711e41f085530afa1c742c584e7070a1da20b6c215048603a40b6866f01ee0e14182866510bf0bdc42f427f84fe0d3a221c443088a10d41eb83d30d7d1ed60148027078d157e05a8123064e157c1dc42638f6a098a2abc47104be242c23c4309871a0c242ad41b988e21aec36586590412155c29589a50d92058409e840b11d606c40dc89fc8aaf14fc2ad45278d761b2c36384791432155a1dfc4710a3a14ac24b849507ae115429383be920f016449d4069897201a2480c0e3117123561878966902b034c483480d81c203f203ec06500f90b962c9855113760c442cc851d0b36147c1728988901701c440a45718ae224a23cbc0e301f91db605b86428ed70594120469d8366067234bc335079e19ee05f8135040908ae117822b038e0902338c42b05a116b64bb80f08a7703e4405453381d60da44e8439987ae09741df41cb8a021282034c069048601a410a81ca80d301a423b853307321b6c1bf872b0a76195449a85930aa2249c1bd879a8a7707340b289cb045e1a2407085ad12c50e66299806907320dec23b86c10946164c2a8837f124e1a721ccc53300d214ec1bd849f073209044634399838e25ec2c9855106fa262c0708395073e0e644b989030ed9161e104868a8a7714cc034837b1396059423b84a30b32164c2ce852b0aa2135c2c389cb0d1614ea2c3c209039a08bc07089730cf114ee1be86710c861db2299c0690a660dec29d841108ee1b0c18884a10b2615441bf85870d3d190e07280fa8c6f10444ce453b86f611dc4dc86370c8624d42cd85690a8e07341bf871f086e23dc1eb837d0ede265c1e9853b132a1e5a31bc41108ee05940e6822f1396038433d84a10b5b02dc4ed859c8a6701a44068a1f041214cc1bd8657038a0dfc1be86970d62031c2c186be8a671044513863706f615a410382090b5a0dfc1be81cd03fe07f405f81350b5e031c23b86410ed624d4187848b068e14ca2d7c43507be12241e645ad8b5a166c51145ad86f6151c2b48165086623544e585af0b5a19dc0e683ad0e72102c11780a903a60a8231bc37b082224041038209144a26742cc852b0b36151c32b81c506fa07f431b813d0d7d28961bd8a24944f166c4ff4a25882211dc3478657094228442cd86bd0afa11e2480c901040e0dfc1be81cd03fe05ac4cb897d009e0fa4510c9310359) (q (ReplayFast.packedGroup 6 0x9fe33782090486157c31c81b51381077603980890d02082413f877703ba161434541dd811201cc13f8777068e12ec217830f0d020824238852909ee0a1c36588b7016e077419481230f460974149c481078d0a1e27b808900e61a04238856284ff0e0400b420f86de12ea08cc6b30d32160c3644073838a01cc00b808908e212ec1b7842f09060e0416384b304661b2c3598623068e242c36488d90636027e1c1891080e7022425d81c5085e005c1b7848309660b1c14f838100e608540448383018e055c1548119041e027c14386390c4e160c323409f837a0f2c04f82d2823307142c881fd05d604ec08c81f304ee0eac20581f70a1901ce04482af04fe01cc3d7427f8112005c1b78381058e1ddc0e9c64902ba122c18781510a0a06e607181b8802f022400b418786ea0a4a039c47100e6128a044c4b50112044c0c38685041202dc0e98381069e1dec1a3887313ca20ca0e9c11306ea074a0c3c113096a02240c3834f0ef60d1c3f581b70d9e09fc153c16b11c109fe1ba888a836f044c1218882830f12d404481870d9e0e0408984b50c06180421283750f1e1ecc3f6801500d620bc078894d0152071c43e81e503fd061e1c0827e80e7038c12185930b3a167c46884d7098601ca05cc375054d02260c380b9096a11c40898089056a128c2cc852b03b607341c18591036e0d9415dc2290ed608ba15ac34f022611c410a823d094621ec2cc834709f20ad20c3c089017212d421d82af08e2044c25185990b2616742cf851d0a56234426b84c302be061c0e381130b220e0c0db8365132d082e2458150836f0a7c212887d0fda055c470822507a9061e1a784710d660c3c1a384e70fd621ec19288e1047e097415d81870d8e0ed4433415f8486038c039c7970492092c105807281130e0405c4073811206e428c815f036e133c03940c5861e0d1c09740b9818a12d41ba842508e2044c149831101ca128c43e87ed0172164c12088e505bf15444fb4293822619cc10480b703a7237c43a40c5818a12d41ba842502260a4c18881d30b261544072835f10ae21f43f680b9051e0b56112840a8527044c1a789030ed1031614984b506ea031418881d30b2615444b541d388e2128a062c1130d7621f408987ed038e17a42f5842502d6262c0e9840b00da20bc150894d018a079417542b58ac619ba149c4b504ff0dd4142427987c6113a130c2430435093631c85870c3908861a7857911420d1c33741db8d66161c32c41d5868e22820a8c52b0a6a0d1c0a841b98486087a0b4c31b063a05a42054157809a00a4011804705aa266a0a8c68b040e131c19940dd84d609b408a87aa81b30c0c14d82d0817b02fc126409d8d9e24a4363401788e201a400b809d01760d2c06e81b9017a19e410480b701b204ba05ec34b08e202f430d8415036a242c33b83d307ae0e342a7854d0a8e14ac22284e705f619b41c28662825f11c410480b7064e14c429784fd0b1a076a06ec34b097606e409786790412037445b84b1044104be160834b017a0b5c0b0855f0cc60a3c17d84370726153c291856905be0b841358081022a06c433b81350b5d02f61a58471041202dc05e80d988aa11643de8494817b0d2c2388209016e0c9c298851d0a5e130c2a6858d01b20e4a05dc09d00d212ec00b842f08e202ec2f485eb0f1619cc0a886bb116e18fc0928789075605ac20581d504f2262a05dc09d00d212ec05d8681016e02f4365816b119212c44cb89f1022620d205dc069097602ec073827f042a03cc36240bd81ce0c44238815681770c4404e801700d212ec05d8347017a04bc258823902d607344cb80e113e2044c1ad85410a8e098405b883484c3187433781e704f219fc278867c825f11c425d842f118e19643118209016e049441e86c701e612a4130812f01ca216205ec069002e027425d82c105ae22dc34c89270cb2151405b84d90c8502ee18884bb085e11c405d80bd0472265c0b580e106b614fc28e8327016e1874485867f075a04f42b240bd918e19643118209036a02f206ec0dd00a2241c262888a81770c4425d84710abe0a3c1ac853f0a3a0c9c05b85b10cb208d405d40bd860e12a405e40bb8b6619640ea88c4813b01a425d8017017606e404e80ff0d82088413fc4b10509093610382ea84431b040bdc11301e60566071885081ff094425d409d83720d2c25d8483085e03fc0e2809d071a153c2a6855509d615a42618159082a06d40ae817b049a048c103879d03e505662958471044207f410389a5077e05643204221826a04f42d78640813b071425d8483058208dc163816104fe027443d40ff83720d2c25d8471038a03fc1288621071a242c2a686bf0a5625e40f3848b0d6103fe0e28483058208dc4a4829313561af418684fa81b3093421e8496817701a425d801701fe03643c582210c7e02ec3c54221838a17ac2f48483058208dc14989ab0f120c3427d83470ed20c6415a40d989760c4411080e701b219240ae835b0a8a246c48740d981ce0362110c3110976120c110820701ce071419582eb03fa0d6c08c8135027a15040f984eb0ad2048c2d7858b0c8d0cae07380d90975088618884bb090610bc23881c501ce0d6c2a0853f0a8a13ac295891b0d16269406c832b082a06d40ae817b0442048c22b849312f20f840a687a08657191c0f3863881b3) (ReplayFast.packedGroup 6 0x124a199c48509061d5c25d83e7005a0e541cf888e8657107420f86eb11c618c2194c35b06ba0c4c14b8735070a1c42193c0e101d2262c35343258b32128218ec4610ac10b96172831b80d2005a183c42511fd0b961a584df034b043423584a2821b121424187b70eb60b9400b834b09760694369838d090a120c3db875b05ca005c1a5854d021a03a43c983810efe0c3c24580bc821b152426d854b0a06090c28c810d0ca2020448e41a5890612143db875b05ca005c1a58461132e2314070811303ca06940ff879301aa0d9444540bd88d614d42958333017a1252172c483090a01a43ad42e18eae1d8c1ed875c805b00b43af42b58eca1d9c1f0875a85170bd4148852c83bb0b8436c86a9056a1ad4187828b0d920d0c25a86d50dae122c1c681dd0a990ad617086d9096e1b2417283850d361aa449385510a920ad4354430386960e32084c081017e0422172c3810d7d0b86354828b0d9211dc251859d06a20ad61c6834b0dad0ace23a84c085530bec208838b0b2a12820eec4710a3a14ac19281b7092209740ee86d0851701a4354427f8322285202dc28b005200cc049805a84f3054c1ed84f2837b02640de426381ce278204fc381013d095e211827884a711ec1dd40d9884a0362018c141006104b60dd812c83eb07d4494424d88521ed2110c25f044105261ed8149128a15da0fac3db03e9088617a82b28417103c1f081b71392082a0edc43507be076a105c43705f610fa0fac93d0aed07761eb893283b7273c2bb41d38e7e0d2439841d1880226f42b941b788de27320cfc2ff0cb5063e0b081bb035506060c0818f0815061e25180e30b2d0546211848502a1057e4c780e50b0105262388938823310240d640dd83ba263a05dc5a1124d02762458347061e14d429583311286139a044c1d30cbd005e05d8089116e02ec0448165013a005c0e6822f06f20dac25d81650226109c3f6840a811302ec06e80890d9e0b04218820b013a05843c2840b096a0d8c1b586cb04ae0462044c01701ba1a44105808908e2236c49e81da81bb037405d809d0abe0d8c1b581f481bb022405d809d097608f406e412f839e0742044c0bb013a022416383610189022605d89cb002e04bc1bc820b013a02ec50881c50552027c1c18088825f12ec21d801706f2082c1a780bb08e21bc43818347094622a42c9859d0b3e08c446884d70986057c34840dd884e05840dd891d0706269c0cf40c58582061a05dc0dd041602ec30e80c50c7102ee00b80bb01ba090411c84b5013a12c41c18305095e082c1a78215029206dc1878347025e22cc0e9c68105ee19920dbc5df036d052605d80dd048208e425a820b039a005c23886f1068e031c0a440dd802e02ec0e9823306f2082c06e834f0226088206ec1d3017608cc06e820b870202720e9c0bb047e02740e98381096a12c4121827f0d95074e10580bb047e12c4089809d07020d3c0e98221920618e20e9c0bb047e12d404e8381069e005c46680e103a61a44359807105c9074e00b851903a6142426b822083a724540e9422192021bc2105c0bb047e12c404e8381069e044c0fa89030d6507d6089825283bb245c28c41518f6a098a0a4c6ff12161bf206ec09d0706071406384bb0b22054404484230ba612143da836906ce0d840ab408988e2037446d859b0b3215a429a852b0112081c34581490ee902260ff81fd017e04d446a87170eea02243b940dd8ef61c8c3d587a7061e0d1c06e84390a6d054600b84710e061bc449a830f091605442cc41d586ca21f205dc8c70175030e013802503e902ee06180bb096a090c36580170d2202741c08383069e1acc18288a70d3102ee05d80c2830f120c4d540bb813a005c1c084b507060c1405d834f1142227c1a3877705ee1c5a068c3791151030e05d84710186034446d85990a56061c04e83810486076a0c3c1c5013a0e0c1c080c704861b243598489061e0542068c2430d9d030e05d809d08e2061c46d85990b2614ac46880c3013a0e040ed82210499030e23880bb013a061c46d85990a56166c2be80d10d16077406181d5114a12ec1f183810ee507761eb83d303ab228c1c083610eea174c0a4c1530ee5034604e8207038a07f4175838101a205220c3c381069e07543bd40bb802e1a4404e801707020d3c37883470486228204ec0bb03ba0274170816504160ad423881cd045e03840c389bb0a8a150c26c859d09461db4342418783ba082c15a818685c307741058241056b027411881c705c20ad2172c34710310b8623882e112a21932170c98b01c2280215ac09d038e11c43c7863f11b601c42ce84d7101a262a105c0bb002e0774105865f04121bdc2388703094616642c9852b0aa21a2c3788385124e1b82105c0170dee027423882310466189438189350b32164c2a88311124e1b841c2820b0de10a16089888483bb231c04ec09d017712d405d409d83ba08f400b8471047e284414286cf0d761a4404e86c7083a097c1724285802e0dc414241dd802e0dc40b4c11310f9055e486816906d90226244843907b60f32039c4b110a1005e03980170112077425d829f06de0e04217838302ae09fc0e68997118e164407684ab0a6509fe1c182a9013e04620dbc6b30bc2265c15580ed01d623d2039c017053e022403981dd09760e041a7827f068e06da143c06b076d)))) (q (q (ReplayFast.packedGroup 6 0x23ac3a141cb81ae05d40f5810d082e01bc23581cb13fe164c2a88297048603a412f41cb839612e435541cb882e27fc1f0843711e2187c0b082d9082e166c2be854712ca072c22081230d1a06cc219819d134e06b20f5c1eb06fe0dec38641eb821a05d420b80d703d60c4c11080e9138627fa110c06f06fe1a520f5c37f06fa1c2a0f2c519122e24a20bac48302ea01bc3578243090a11840f284b906fa0e5415a80c707ce22b20f2c37f02eb120c03786af01ae043423081750e9207941c28715048603a40f384bb0ec212241ed843904c615042a2856912360f3428c8135031e18d20f2c48302ea1d2406b87530e7a268c1a4892e82eb035c2418753021a11ac1c183810e2a1cf41a480fd0ec2118406340fd891609b421c820c80df01bc241846108ba0e0c1c08333118a262c0b581e506d607fc47f897d088e013c51040e1925216741a8894680df120c14884b906ea035c153810d08d6118422e88c51316272c0f281eb01c2044c494859b0b2616742a8835109ae088439f862d11720e341c7888510ea21a407e86e705e60914247817500dd08864b0835d04420a3c1834291854e0a4408682b70e890a9e24182910eca118422e88c51316079425c83750226221443a824510de111c1b34291854e035c08683e1081e10ec24187490976272c1bf863505661c540da82910a810a9e06b810d07c210ec24182a7056f24a42c985510567120c230898b097603841be837f06ba0d6c14b83130e150a9e207843b0976272c1bf89290c5a1c342cd81b5052310dc27240c1891603020e5c43703950a2e2738957083107d624481f484df03941ae425f86be116449f425389be051a110c35b06ba0c4c14b86e5070a1b7a106c3db04dd072e1f08a1a82fb0234045817c837304f40c7415f8696005a0a3c4171339035e086828b06e2035c0af878d0ea21184494859b0b3215a429a838307021c843bc830f018e1ea421c826d091a1a5a084c67b0669035e0af81090e8e0a2c08680d7125216741a8859311a20ca422e814711c2056c0dc41478dde233c1c1871282130a2c08680d7125216741a8841902be04243b785f30bee075c2358147070a1c7a0a3c2431252167c26182490496051c2ce8351039504261c0810883970e3c4a582f905fa0d34106410981ae090c145810d1252167c2618249040e16741a884190b260ca4071824309b6234423085190c7607fc084891c81af035c0e5828b02be043420b82210e8e1c7c4ce859d06a210641c2876e84430434145841707061c4c4ce859d06a210641c087188397057c1b8878d07061c8206bc15f06e204341458417065211ac0e582210f1a1b34153870104be0a440b584a10b3615f428f8253056e048c06b80710c95035e21389d70462035a153c45d054d08860e5815f021a0a2c494859d06a20884361841907021ada110c10d0516105c494859b0a3e0884145810d125216741a8815f05661be41c084190de50ace194842508c2117415988c5131607941b3c06b0b590ace22e829f11fd072e0af837106520434145841708ba1d1c3a886ad05660bd415386ee82bf072c0af810d0516105c235846101760a5c356898b125203844ac41cb8516043420b846b0395057e145810d06ce057a1b6c35b08b225721b3c5011251057e0af8367070a1c4a1b3c15f05160e1434f89cb0725057e14583670732057c1b6439986220a2c1cc810c86db0d9c1b8828b06da192c253863a86db0d9c14583710652043422e84271252164c2a888bf051e239436684a70d6d0d9e145810d08d6117439d871306260db431983990d5a23ec1b3439981d215c41ad436d8e260a2c194846b08ba0e64121836c87330a2c25e828b065211ac22e83990e260db6356836d084a0a6c47f439982be0a2a1c9c15f0c510dc625c832886db1cec1b3c5890ddd0a2e241836705161d9c194836d06f60e043d88787069e0d0c089888286db1b7407180f309720dd443143678516120c1948461131612e40898a0911090a2e19484830ece0434230845d09721ec412186dd131605ac46281e505d602a41b388e107060e04384872f05161e1a1b3c45d01e220940358341888e23b2194c48306820ca4172871286530ca41bf83670ea10d062418327021a0d0420b848308d60d9c3a8833306fa1d1c39d831313a50d9e24182e4834b06943b1434189060b943b3433386f612ea195c37f09750ca62418327871212ea0d2c0690f59043608684850eb206942c9859d0aa20d4403487a508321df41c083850e4a249c3c842e580d212ea086c2e5021a1214235845d064e107420f832b0dd618c43a089cb05ae1a9c38888bb04c50c9e1728485021a11ac230832703ce1cd424589ff127a25e2193c2e5090a0434235875509420ca42c983f708721544388832707061cd424d874086530b94242810d066612e43a58755091211ac23084a10b3616642c985690a6a14ac2a88367026a0f3c135834103fe02fc1938735069209b42b7871107061d02193c48508c20e043a0832706510d061728485066612e43a58755091211ac22f820703f612541a08349067e1cd21b3c5990a56166c1728485021a0ccc25c874b0eaa12241d4849908d611840fe818f040e07943188495118a0d24353873502ba0e041c283fd0e820a5c388428d8b3214ac2cd8569091211ac23083cd051a) (q (ReplayFast.packedGroup 6 0x146412480b5037e1a2432a820700de08dc0f840d792e61d8a05bc0b704861b6a05bc1a50712185430988c70976044c25884ab095e1fb405b40c7839a04f44cb897f03ce07f4062c0d312f902de4cb816b0556051c058813b104a06c2000c0ed016e234428780c70f5a00043d880d70f1a092c0da864b058210c40b088e30f0a1c04182872105ee044c44040b780021ec405b86cd01c6087c062821c818f03fc000c0d70f1a0e043bc80b70d9a038c06e864b083e03f429c85250bf60e0c39080c70f5200043a840c781ae1e341c080dd0c96107c05b86cd02ba12942c988d104c206fc06340e9891a03aa06ec0b70d9a127c06b878d01ba12942cd85930ad223440718243043e08741c083f908ae03a43bc8383026a04f439088e90f5103a60c784ba81bb0fd405b86cd01da03a40c3400182ba09b421c848d0752127423b830f11ce0cd41a2898f01ba166c2cc810709d615a41fe857f05c609d44748299052a070c0be81410001035e05b86cd01ce03f42a180d6821b0eb41d583ea81fb043407e87b0821b04343418509016e142c366410d823a142405b86cd021a192c0ae8260821b02dc3668243023a142405b86cd021a04861fa821a821b08dc08e810d0f5a15ec28480b70d9a086c0ad83f903a225543d287a907ce0f64452411d816e1b341218453021a1eb42ce88870f620474062c0b70d9a070434185ff0bfa057410c864b018a08dc2af812104b2217208ec59d021a1eb422988870f6202dc36681c10d06142408e864b018a0b1c1b088bd0f19047608687ad0a2e0fc2086c0fd01ff12d43d840fd8b3a25ec3a840ed816e090c366407980ca01e2074c4770ea102de4cb80ff01d21e3407680fd016e17fc2fe84b5022614cc037897081ff03fc074878d016e192c3d680fd022606d443b886d048228544048071110a0dbc38040e981fa043414280e90f6210bc07e85ff0bfa04740b787f9095202c415088fe823b03a425887b0821b02dc32580e90f6203f438088cd021a01c4258881081d302dc32585590b261544074410d81fa02dc3258701119a202a07ec0fd04a212ec0378997039a05ac2ff85fd021a04ec08e80b10d0e051c4128340823b17f42ff80fd04a204343d88997022602dc32583ab0f4a09dc494811d0b2602a42a888f501d203b43c64147932e232c12c88fe823b1f543ec81070f8a06a422887dd02ee1f02086c06f132e07340fe8205123e0844054806711ea26b207ec1cd118e05ac05b8241096a12ac25780fd03fa081440a81aa81fb1eb4341864b023a04f40a687a908fa1e92075c43911d102de05b88b70f6102de0e6849f016e1e9421683ab139605942ff85fd045e23fc15584bb00d6247407889d913f902de05b82350f6224a42c985510976109c0b285ff0bfa073411780e90f1a0dac07580ed11ea2392074c0e501ad02de0e689cb0d061d4405b8165045a27c4089882c81c3018400d40d792e61d4205ec2ef035d02e60378027004a07ca04ec30900df027424182e500dd027606b80b900de027425c8017068e0c3c497409d817a038406b806f01720dec00b809d01ae01bc1bd801701720d1c08682530172035c037837b002e120c086838301d21ca2070c0e101ae01bc05c8069013a005a070c0d700de02e41a3810d0906038400b80fd04a61e6207ec0b901c2035c0378017021a03a61ed828a817b035c03780b9068e0c3c245810d08d602f4074801701fa051c29a852b066212440db826b07ae0f441bd84b90f29051e08680bd08d6105c19240e9868e094a05ec0e90172035c0378017068e0c3c24580bd0a9a0e32074c4b901ae01bc18d846b021a035c03780b9068e0b642458483041603a404ec09d0a9a1062074c7bb01fa1cb2070c06900dd02e606b806f06360e2424184bb01ae01bc1a5810d04a602e407080d700de0d2c08683a7090611ac230845d0ee20e0c063871b0f0212241ed8439029208342bb86f50b0a163414f88e3084a23841a888ff0c7a056c1c886b908360b6c24e856c81c3035c037834b021a120c07080e907021e6424483db0aee16341a8838c81d311840f340e1821a035c03781470b3a0d4418140b980de0c440b680d680df02e40f581cb021a05d420b806f08d6117407086a50e9e03a4121893f03ca24a422c862f0b260b7c48c40e182ea043406b80b91252164c2a8806f04be038435083850d2a0a5c137425f81d20db205cc10d02ea0a9c05c89290b3a0d44131825f0e1a233c373425f81ae0a9c131859d06a20a344a3825e851b16741a880b901ae0a9c131810d08d611841c080c7119e1b94376834901f902e615981cb00de120c05c838101ae05d41538263021a11ac230845d11c60ad41a4862b0e1624d4063873707b610e414642b5854e05d4235894a8567035c153826300de043423584610d461a541c086a1069203f406381dc854f098c0e5873f01ae05d40e5870f021a24a42cd856908c20e0406387330e9a0f6c13a42638396098c148c3830e7d098e14880d702ea0e0c086846b048624a42cc859f0a56130c1248207070a0c7439882630e850a4603783830d45098e1ed80c084bf1c341c0870a844310dc47841eb8876072c24184ba8397035c0ba81cb021a105c4ff81eb06f612e43a241eb86f6035c0ba859b0a8e04341f0841703d610dc22081b311ee072c3168161051a) (ReplayFast.packedGroup 6 0x342011c0470972057c49080230006009c014842501b2002401e83c30106015a01ec023005200f44ce85930b3a15441a8838b05e60b44167828f06c622fc2f781f50bd9015e212802300521124225811905a10026023800307a604f4225839a800f007c04384710092011c01180290096013402b85b900d20d5405f815f011a017430b80070b8a020421581150f6a237423082d103ce0952003c0050006001c0048953128217c41c180b6811b127423880250052012c02683ef0c0e0f4c1d3860d09120f6c2bb88451162022e43288ab0b0a0c8410b845a80af007c043831b003e021c0238023001200a4025804d0712022c29f85990c6e015c1f683ef00ba045404f88dd0bf20c442ad83590b8e0a3c3384057803e021c04585990c6e15d4024804d07120d541a5805707c22194011881b004a03e442240578712011c0118027005201341e9808d081a104c20a83c30b82169430582c100ae0b5c258830b059d02361a58023004e023402e860501ae0f7c21a816108621a74220408d80960134308860b0912076c04082ff0b8d022e024804d07120d54043852b011612241ef857681170d2c238808b011a0f5c1f083d30c0a0174308408d809601340608497040e02341f681dd048622aa046c04b009a0f4c08a813d07de080c02e833d0bcd022e025804d069611c4208899d055216741a8838b05fe022c0608497040e02341e98115027a0c741f782030f6a0cf421585be811b17241c285e28117012c02683d707c20f4c30280810b85021e2ed804b009a022c04384b500ba17642ea83ef08de0f8420783d30bae122421a82bd0dd205840da85a2810f176c2db808b0486021a045c2070412022c2d540878b6e17742ed804900960234109806f038a021c2d18921138a12ea043c46d004e00a40ae89350b32164c29588d10436115c4bc84930bae0f5c1ed8086811b0094011880f107203e442d408b838a02e2043c3c50ba900f620b841f0b49007e4cb8087003e176c06385d709120734024803d000a000c0048029009607fc1028207042604d44e582510b46177420f846d0942146c2cc85d90a56054c24985d507ae25b40a8401f839a265c0248047004a000c00480270096013404381ff042601bc128808b07060e041bd83690666020c1388353098a2534476844b003e1faa045c997000a000c078408780920014001808592fa0e040784081804e00a421583ed0785017e03781c506290176240824c80b701bc0e280c280af058421889b080a70614031403b8fea021c3e3401f803a0eac098832302be1f4c3e483b50ef900760a3801f00ae0072018c44d097500be25884ba803b051c00e801f00a61f1a00fc01d028e0eac1d787c504ce27bc3f780810fb2051400f803300521fa4140805b13c61fac01787dd010a023401880f505d21f5405088f500be042c0fd87db0292049a018c0a30fae13443f683ab075e1f3c13487c1055e01740bf402f80b61fa4019802907620ebc017808b0f82017c00d80a101fa016c01983af076200a43f4802f01161f0402f801b01421f544f187eb01021f640d487db0236024c3f7828102aa0b9c14187e7065e00c2017c0810352016c3ed802f0fde1fa414087d9028a007c048803b09c21f6c3f7814507560fcc4cf89a08123278c3f580c913f1016e3f787e905021f2c04887c10116033c06d80cb019a1f7c02d87ea81b702043ec81a90fb6046c3f78145003e06a409b87da819f02443f78081080e0eac1ff83ad01da113c085819d0c9e05043294091811e0b243f640858fbe1fbc247808481031fbc04087df13de278c3f5848f010a03ec3f0408587fe03b42278070810304cc0f087e080af05bc048401d828e053402b801d01b61fb200ec02b010210141d583af0f82007407f808513c61fb43f087eb0276037408e827b0fd20bc43f3826904ce1f7c16e82af0fde033c247816a80af05b402b40dd87560fca02bc14701ba014e4f3805300ae0e5a0b6c16d028d05be02b89e682db025c3cf89e681bb03744f340e1806a02a4070414d877a1f843f68365029905ae1d583ad0e4e1c941ec83dd060105361ca84b106e9051e3fe81470299056e1628378829b044c3f2414983ae234a051c0330145051e1d087e481c30ec41d7802301c105061ed83d900e1028e01283b1075e019c051801a82770eac1d7826482631fc419187cc823b078c4f2410b8f821f740bb87d881ff248c3e540fd88ca07fa07dc3ab076206340a7813081db1fbc4fd87dc81d71fcc1da87fc81bb10141d583ff075e0a24169826881af169430486050baa11c448540bf802e174205bc5cd0b96006a05ac29b0586093c1784071816a1e6c03881a50712044c1c08783069e26044454071834a0e2405a879b00e2083c3834071816e1b6c05a879b02e20e0c05f865500e2069415783890e560c1417a88171326222205fc0b70db606941c488b7097502de07180b50f3606941c480b707021e0c1a789810486218205bc0b50f3602dc1c0878306d61cac06b855f0caa090c28c85070a1223442b484dd0a1e042c12480bf040e080c09a813d01d21ee206bc327034902de05a83830f3502d605b80b50db60374288853d01ca035a06ec16b06ae092c12481b3040e06b40e6899703fe02a441240b5834a0e2425d80b701ce035c2a284d91236130c07d821d131a))) (q (q (ReplayFast.packedGroup 6 0x7412e840500c21ce4028891d012a01ea011c003004608a401e8003046a00bc25584af00ca235c0278051039a26b439c403d8006046c011c02f0046011c01e84a90161011e01780230226000c43e8235119a10bc02940238976008c017806100060154507804f00a2011c39c4055884e23944a780af0091008e25d802f0482015c03b819904fe000c111822500c2284c0118055089e0b54477810300920a7447c8015016e11a4054808d067e095c1f282728047000c06a802280af00bc4d4804f00a2000c1118061008e07fa02ac2b90139011e0548084805f000c4cb80030226011c20387ed00aa00bc46440558226011c3f08055022627ac02340558006044c02387ed06ca23e400e825d08ca117407c80d9070e02e408980470fda03e406b8095123a0902023c04706ca015425484ad025501565048047822621f40018047095e014e25580b100920b52023c04709750126036836b01e1011e25a8003044608940898241084e0b54035836b11f2005407880ad01520124156846900a6011c07f4053802a109c089819d0116285c04a80fe80930904213800300d60b541b580f101520894089805701fd000e089800304721f840018239022601540318071085e21f403280530092235a038c06300aa000c11c811310fa12b403e40638976000c02a8239022621f41ba837911c2014c024806280ab000c11c81130242201c469887701a2212a001c11300061f8404f80550006044c052887c80ab000c08987e100060484089887d100e027c218810b095212d404d809900ca21e4435808905920afc16580ed052602cc02a80070156030a02ac113000e0304502807100aa10f443f40b3813e10c40018121022621f44038099120e03ea044c1130242201c43e80990111027e001811310fa0dd400181130fc2027c001811310fa02cc052c4a9014902ce001811310fa0d8c48c84ba813f000c08987e10242000c08981190792044c4118877020a2142044c8470093014407d4003847a0b0425580a5000608f425584b108620b040908113000a062c08584b5070a031c444809f006a0cec025846910ea0124044409f8226001a001c23d09560b04052823d058210c408981210962001403280b3013e12ac1c381030546013c0288a050005027e11e84ab09620b04090811301a60e041c180a5000a027c081888900ee0144044887481a712d411e409b858a026a044c08901a504860908239125a05a2090c113024224b443e4121847a0b0421884ab050d04660ea88068137026c423407180e2260c08c409f813e02cc06f411f86ea1fb2081c1990166041c42340898412022204cc09900a6211a063c09b018d030e01a833b067a030c08184688167062c0cc840a811302241c480b30cc1014e04c8053059503a6233830d04da123429a856701d104261e98742804b009418f40e9821203a208dc1cd0575046600b874e819f001425888068007033c00140d7803a097406b41178fae04143e240c1910621540828826806f06bc4ee8037018103ee43b80fb10e103fe07f888481bf026c26480630571027e14f82a50609027604d89a880bb04a404e405980ba21d2013c243004d008e0e681ff01be014402c809f0045040e08f801a8007000c0ff4097812e040a08ac96f01e5042e4d3808f08a20a6c2af410393da04e2026c23f047a065402640a180ea02840814107853e256a081c4330316102a03fc19100fd0406115823e81ff213c083882881fb0ffc20282cc81f7091443540f986ca0dda050c46508c6028207ac193030501ee506807a8093073c02440ed832e0622069c0d3000102ce21d808905f6067a050c0b3014103460818850800f001c0688821020e212206ec14f02aa07b206dc41108da23ca06bc3ff080a0b42069c07105fe0bec37140d1800e0414081881e819f00d401b82028197039431040c98382086a063c065141502460e2809080e701cc42b40c3853a096a001c003025d03060018156817f000c0e440bd8006275205dc003034502e60018830816f000c41740ad80060962051c0030541028600188f4813f000c0a5401b8006006a049c06f1299024603781ee811b01bc243408b80de04fa043c46f02f1020e0af81d2810311cc092405d943a21ba02dc4bf0a060704090896880af0bb4205404d80de07ca025c0d3015a07e2024c00303ee23f2023c09301060a6c0d3403d80c20d94078402988da11dc3a340278af2082426640258026280a011c1cd0409007e258886e801301bc4d5400790a604044264005906a14ec42b4003803e001c002800301dd001e00f8087000e007c2dd800900e2012402380250052012c02680230c32017425b83ef0c120d542fe83d30c1e0f64013830b0b9e0bec45788b506462102013c5fd0092011c1c281170bca0d0c44640238012127c1724009924212d425c85a70c3217f420f898f08ee16642c985350012183c01185cf017617d41c085e5091a0d0c13688e680470e0c1fd85f4800f007c00380870972057c05f8049009a0d5425a892108e2009401380290096002401e8425004616f42d48611093a0ea42448057038a26dc05c860b07d6081c1ed841b04f21254045884480af01240258056807b012402683550079015e109823b0b6a082444b400987a6045409e8009089602f201ec15f007a08fc02d403d8476) (ReplayFast.packedGroup 6 0x2a44128049118a23b4022824080630e7c018839510e900c601884b9096e01440e6832b006a24c44c54035806212e401a890911d900d6018837d097212dc19581cd02ca08bc062805112620e5407f4031937e00be19b837d00de0dec0234029805206d4017401b81ca27a2003c035000e013c00d402f81ca038c360402981c6032a013c251005900860b1847e802b006c004400b8016001400a400b804e0054005823f09720084013c015003b12dc0024015802a1d2400e80270c5a1d1c16386690412002c35189df0e8212dc25a80370e8a103c1f080310486092428a85110a8e140c21f83f90191009e00a87490e8e009c25a8744804f00543a48027085e1b9c0da800b0d46057400e89df0e82021c04084ff024619a428a8091040e2252013c01d002a1d244ef874109661d1c03780810cd100860b0803e802b00543a3803906fa1cc200ac49f097600842cf84c30e8e002c35180290c5a00540138668802b002c35180390e62090c1248207002900a60178741082e109c010859b0afa00a43a381bb02c2066c09183b907b606e43a1402f8042166427c874700161a8c017812d037619a44d7812303b1007600586a3072a05ea005c00b003a00b625b8002803b231c005803d0481002e0378251038e1d244c5804106fa002c0168113104a007407f40418e621d1c01cc03909720cb423680370106252a01cc46d093e1d1401c84bb007e0dfc0b0870d044218b201ec161139600f2018c2ff05f61b9c018870c807b00fc25c803c807f1d243a284bb06fa0dfc398870d086e1d1c01c8029110e036c2cd81b30ad223ac13a874280730f5c1ef8108804326443a34007800e008201ac007017d00ce00380ba8037001c05b4017800e028a006c0070035002e037803906e9001e025800d001603bc020803f002e04440198035000d005e00b8033006a014c00b8033006a23e41b280fe80a70e54495404b839a1642010c06f017e008200bc041007e043a000c001002e00de00180370d4a071c00288c4806f014c33580570012012c037821509760b1c2188361006e015202bc62f00961d3c0da8243000a224c1f480a710ed0156089800502b1012e00080570e66122c4828055040212842cc852b00a619ac0e2800912f21d34074804b0e1d015e4828055040212842c980530cd60714037803907f61cfa02ac46d0001014e12180530ea6016c28888c30001014e12184b50e9e000423982090a161414468852b0a1e2694123874d036606d4317816111d5012e100800113fe164c1fd8290808f261c023401d803a012a00ac01d0029013600e804c807b007401e4023803a008a027c01d00b9011e00e8114808b007407a4043803a0a1a01dc01d030100e600e8314806f007407b4031803a0b5a017c01d123100b600e80b08057007419c4009803a0022010c469003b00740898030803b00c4017801d04ba00ac401803900420e7407e4021803a00c401780210f8600dc016802f006227d400e825d07561fec08e81e90fee03ac3824037805e2004018801d0fa20c8c01b802d85620e943ff40218062025c010802c80730e8c018402b875a0eac25c83e6804300bc04787c70056200401880970fa2033400e899302e609f421d80210ff601fc0ca87f500761fcc0a184e2806f0eac1d689f2806300bc3f6402d875a0eac1f3802f003a200440187d1064600b2017c9b50fc20e54002402d87560eb401683ab075a0b82011c00510fa000c25a8022800b044c002802f13d612ea017c00513d60014203802f008a0014017801d04ba101420383ff0fda06ec01882d101f20402017c037000a00bc070811f0706269c08b87e2805f00142038003007200bc0804039808e001201bc037097612c43f68004806f12d4001803903c6001420380370fda00c40218045832209fc0804043803a097420283ff05a203e44924037800600e40f181e1000a101c1ff8043089e00dc0d680450202011e50487ec808b007412e8405080e0ffc0ce808f01fa28240504043800a101c2328043045e02540d64043800a00e400181e1080e0ffc11f819d02b61fb201cc2eb000500de0228043021900be20383ff033a07a449240058226001200ac00906760baa002c037006600bc0018005096208fc04980bd06e900160018015005e00dc228800503be011c25a8038808f262c11f40378006071400a8003006e01bc234833b000d00e6258806f0072033a01bc015000626fc017823f0962000c03784b5006e00e60f1833907d2016201bc02f047e12bc2588015000601bc00280df00fa019403c88d7020e00fc02782cd140a00dc1c380b505e202fc4bf8038802b000c02980570066019c023823300aa0e0400a80b6808f014c023800280af000c02b8233008e014a02bc053005e000c11f8a09009603fa02ac02f000601bc4b7823e80a7000c0378053046612bc1434053805e08fc001809306d2261a026c05f06e5012e19d8092808f017c079402f822600bc0018237004500be0018047000608dc25d842700de08c4143804d079200bc0258006809b000c11b806f0976109c1188287000a011e0f1879c805f0714026402380120d841ba40038006008c2328407044e008c2038465005e000c02382c1096208bc00e825d119a261407e40478482008c232800309760aec5048023005e000c23282bb01c2)) (q (ReplayFast.packedGroup 3 0xb425a8001100e03740de40038006007c4358003800212d401a802900e500060058005077a002c0008007006a000c018800d0692057c04180270d42039c428802500110036003800b069e21ea001c00b006a10c4001806f1396010c00d8850800f00c40068431046e001c01082c70016004c00781670066068401d80170099003611b80070862008400a4007801208dc163803500160c6418b8007001a01d41b94007803200440034035806a002c00240358016044c018887d06c20022018c00b000500be25d800b80d200bc1ca839f06f603cc3d9800a805f0dec25b8031040e1ce40e68035005e262a01ac1cd0576) (ReplayFast.packedGroup 1 0xb0226008c0178027077a00d40798003003a001425a800107d200b4037802a800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15765 : (runProg 6 (evenMask 217) (s15765,get4 s15765 0) p15765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u127 (R u91 (R u87 Z1597 87) 91) 127)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u127 (R u117 (R u87 Z2847 87) 117) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u111 := (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s15765 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6674 u46 46),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u91 Z1391 91) u123 123),(R u117 Z2740 117),Z4666⟩,⟨⟨Z281,(R (R Z7455 u16 16) u95 95),Z281,Z281⟩,(R u4 Z1837 4),(R u121 Z2977 121),Z5399⟩,⟨(R u15 Z716 15),Z2053,Z3589,(R Z5690 u124 124)⟩,⟨Z1103,(R u127 (R u111 Z2439 111) 127),Z3854,Z5809⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6917 u16 16),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R Z1472 u30 30),(R u53 Z2763 53),Z5107⟩,⟨⟨(R u65 Z415 65),(R (R Z7736 u30 30) u95 95),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u117 Z1907 117),(R (R Z3179 u46 46) u64 64),(R Z5542 u106 106)⟩,⟨Z859,Z2145,Z3677,(R Z5735 u124 124)⟩,⟨Z1127,(R u128 Z2496 128),Z3881,Z5838⟩⟩,⟨⟨⟨(R u68 Z161 68),Z7161,(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R Z1552 u78 78) u96 96),(R Z2881 u64 64),Z5167⟩,⟨(R u15 Z500 15),Z1961,Z3337,Z5562⟩,⟨(R u4 Z980 4),Z2242,Z3738,(R Z5762 u106 106)⟩,⟨(R u57 Z1242 57),Z2608,Z4490,(R Z5970 u16 16)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z7365 u95 95),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1744,(R u121 Z2934 121),Z5359⟩,⟨Z599,(R Z2001 u47 47),Z3498,Z5656⟩,⟨(R u117 (R u87 Z1053 87) 117),(R u111 Z2322 111),Z3783,(R Z5781 u106 106)⟩,⟨Z1325,Z2677,Z4596,(R (R Z6310 u16 16) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6784 u16 16) u95 95),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1407 32),(R u117 Z2751 117),(R Z4682 u124 124)⟩,⟨⟨(R u4 Z346 4),(R (R Z7475 u16 16) u46 46),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u68 Z1857 68),(R u57 Z3001 57),(R Z5412 u124 124)⟩,⟨(R (R (R u15 Z727 15) u16 16) u47 47),Z2080,Z3595,(R Z5705 u124 124)⟩,⟨Z1108,Z2454,Z3861,Z5817⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z6942 u16 16) u46 46),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R Z1496 u95 95) u125 125),(R u117 Z2784 117),(R Z5145 u124 124)⟩,⟨⟨(R u65 Z424 65),(R (R Z7759 u30 30) u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u117 Z1914 117),(R u128 Z3196 128),(R Z5546 u106 106)⟩,⟨Z895,Z2160,Z3708,Z5745⟩,⟨(R u87 Z1161 87),(R u57 (R u53 Z2518 53) 57),Z4182,(R Z5844 u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z7173 u16 16),(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R u128 Z2902 128),Z5174⟩,⟨(R u4 Z555 4),Z1968,Z3353,Z5567⟩,⟨(R u68 Z999 68),Z2248,Z3758,(R Z5766 u106 106)⟩,⟨(R u121 Z1270 121),Z2623,Z4534,Z6102⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7407 u16 16) u46 46),(R u65 Z214 65),(R u65 Z214 65)⟩,(R Z1763 u106 106),(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z5374 u106 106)⟩,⟨(R u15 Z615 15),(R u111 Z2012 111),Z3530,(R Z5665 u106 106)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R u111 Z2334 111),Z3789,Z5789⟩,⟨Z1331,(R Z2714 u124 124),Z4622,(R Z6326 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6839 u30 30) u95 95),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1423 91),(R u53 Z2755 53),Z4702⟩,⟨⟨(R u68 Z365 68),(R Z7639 u46 46),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u53 Z1874 53),(R Z3073 u64 64),Z5525⟩,⟨(R (R Z806 u78 78) u79 79),(R u57 Z2089 57),Z3615,(R Z5711 u106 106)⟩,⟨Z1116,(R (R (R Z2479 u16 16) u47 47) u64 64),Z3868,(R Z5825 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7076 u16 16),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1531,(R u117 Z2788 117),(R Z5151 u106 106)⟩,⟨⟨(R u65 Z431 65),Z7810,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1937,(R u128 Z3200 128),Z5551⟩,⟨Z913,(R Z2210 u47 47),Z3715,(R Z5753 u106 106)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u121 (R u117 Z2551 117) 121),Z4286,(R Z5850 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7297 u16 16) u30 30),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u65 Z1692 65),(R u57 Z2917 57),Z5181⟩,⟨(R u68 Z574 68),Z1973,Z3375,Z5572⟩,⟨(R u68 Z1010 68),(R (R Z2291 u106 106) u124 124),Z3762,(R (R Z5771 u106 106) u124 124)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2660 u119 119) u123 123),(R Z4562 u106 106),(R Z6154 u46 46)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z7434 u16 16) u30 30),(R u14 Z248 14),(R u14 Z248 14)⟩,Z1813,(R u57 Z2949 57),Z5386⟩,⟨(R (R Z647 u78 78) u79 79),(R Z2026 u119 119),Z3546,Z5673⟩,⟨(R u117 Z1069 117),(R Z2395 u106 106),Z3823,Z5794⟩,⟨Z1337,(R u53 Z2721 53),Z4634,Z6382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6874 u46 46),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1464,(R u53 Z2759 53),(R Z4722 u124 124)⟩,⟨⟨(R u68 Z372 68),(R (R Z7693 u30 30) u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u53 Z1887 53),(R u57 (R u53 Z3110 53) 57),Z5535⟩,⟨(R (R Z810 u78 78) u96 96),(R u121 Z2125 121),Z3619,(R Z5722 u124 124)⟩,⟨Z1122,(R u128 (R u111 Z2486 111) 128),Z3876,Z5830⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7119 u95 95),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1547 u78 78) u96 96),(R u53 Z2818 53),Z5158⟩,⟨(R (R Z488 u78 78) u106 106),Z1954,(R u128 (R u127 Z3298 127) 128),Z5557⟩,⟨(R Z941 u27 27),(R u111 Z2222 111),Z3722,(R Z5757 u106 106)⟩,⟨(R u87 Z1211 87),Z2582,Z4406,(R Z5863 u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7343 u30 30),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u65 Z1703 65),(R u57 Z2928 57),Z5333⟩,⟨(R u68 Z586 68),Z1977,Z3458,Z5579⟩,⟨(R u68 Z1016 68),(R (R Z2316 u46 46) u47 47),Z3776,(R (R Z5776 u106 106) u124 124)⟩,⟨(R Z1310 u30 30),Z2667,(R Z4574 u106 106),(R Z6294 u16 16)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R (R Z7447 u16 16) u30 30),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1817,(R u57 Z2953 57),Z5393⟩,⟨(R u14 Z657 14),Z2035,Z3566,(R Z5684 u124 124)⟩,⟨(R Z1097 u30 30),(R (R Z2400 u78 78) u106 106),Z3830,(R Z5799 u124 124)⟩,⟨(R u91 Z1370 91),(R u53 Z2729 53),Z4642,(R (R Z6534 u30 30) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6694 u46 46),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R u117 Z2741 117),Z4668⟩,⟨⟨(R Z329 u79 79),(R (R Z7456 u16 16) u95 95),(R Z329 u79 79),(R Z329 u79 79)⟩,(R u68 Z1848 68),(R u121 Z2979 121),(R Z5400 u124 124)⟩,⟨(R u15 Z717 15),Z2059,Z3591,Z5691⟩,⟨Z1104,(R u127 (R u111 Z2441 111) 127),Z3858,(R Z5811 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z6936 u16 16) u30 30),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1479,(R u117 Z2780 117),Z5108⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7737 u30 30) u46 46) u95 95),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u117 Z1909 117),(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z5543 u106 106)⟩,⟨Z864,Z2151,Z3684,Z5736⟩,⟨Z1128,(R u128 Z2499 128),(R Z4150 u106 106),Z5839⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z7163 u46 46),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u32 (R u15 Z1556 15) 32),(R Z2883 u64 64),(R Z5169 u124 124)⟩,⟨(R u15 Z506 15),Z1963,Z3339,(R Z5563 u124 124)⟩,⟨(R u4 Z982 4),Z2243,Z3739,(R Z5763 u106 106)⟩,⟨(R u57 Z1253 57),Z2609,Z4494,(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7366 u46 46) u95 95),(R u65 Z207 65),(R u65 Z207 65)⟩,(R Z1760 u106 106),(R u121 Z2942 121),Z5365⟩,⟨(R u15 (R u14 Z602 14) 15),(R Z2002 u47 47),Z3505,(R Z5660 u124 124)⟩,⟨(R u117 Z1056 117),(R u111 Z2323 111),Z3784,(R (R Z5783 u106 106) u124 124)⟩,⟨Z1326,Z2693,Z4602,(R (R Z6314 u16 16) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6789 u16 16) u46 46),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1412 32),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4686⟩,⟨⟨(R u4 Z347 4),(R (R Z7479 u16 16) u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u68 Z1859 68),(R u57 Z3002 57),Z5413⟩,⟨(R (R (R u15 Z728 15) u16 16) u47 47),Z2081,Z3596,(R Z5708 u106 106)⟩,⟨Z1110,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3862,Z5819⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7058 u30 30),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R Z1497 u95 95) u125 125),(R u117 Z2785 117),(R Z5148 u106 106)⟩,⟨⟨(R u65 Z427 65),(R Z7789 u95 95),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u117 Z1917 117),(R u128 Z3197 128),(R Z5547 u106 106)⟩,⟨Z899,(R Z2161 u46 46),Z3710,(R Z5747 u124 124)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u121 (R u117 Z2538 117) 121),(R Z4274 u106 106),Z5845⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7192 u16 16) u30 30),(R u68 Z166 68),(R u68 Z166 68)⟩,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R u128 Z2903 128),(R Z5175 u124 124)⟩,⟨(R u4 Z560 4),Z1970,Z3355,Z5568⟩,⟨(R u68 Z1004 68),Z2254,Z3759,(R Z5768 u106 106)⟩,⟨(R u121 Z1271 121),Z2634,Z4538,(R Z6110 u16 16)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7424 u16 16) u30 30),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1765,Z2946,(R Z5375 u106 106)⟩,⟨Z644,(R u111 Z2014 111),Z3531,(R Z5666 u106 106)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R u111 Z2336 111),Z3791,Z5791⟩,⟨Z1332,(R Z2716 u124 124),Z4624,(R Z6330 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6844 u30 30) u46 46),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1446 u96 96) u124 124),(R u53 Z2756 53),(R Z4710 u124 124)⟩,⟨⟨(R u68 Z366 68),(R (R Z7643 u30 30) u95 95),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u53 Z1879 53),(R Z3074 u64 64),Z5528⟩,⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R u57 Z2095 57),Z3616,(R (R Z5714 u106 106) u124 124)⟩,⟨Z1117,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3873,Z5826⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7077 u16 16),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1533,(R u117 Z2789 117),(R (R Z5154 u106 106) u124 124)⟩,⟨⟨Z436,(R Z7833 u46 46),Z436,Z436⟩,(R Z1945 u46 46),(R Z3209 u125 125),Z5552⟩,⟨Z914,(R Z2212 u47 47),Z3718,(R Z5754 u106 106)⟩,⟨Z1182,Z2560,Z4288,Z5855⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7298 u16 16) u95 95),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u65 Z1694 65),(R u57 Z2918 57),Z5183⟩,⟨(R u68 Z580 68),Z1974,Z3451,Z5575⟩,⟨(R u68 Z1012 68),(R (R Z2292 u106 106) u124 124),Z3763,(R Z5772 u106 106)⟩,⟨(R u121 Z1279 121),(R (R Z2661 u119 119) u123 123),(R Z4564 u106 106),Z6162⟩⟩,⟨⟨⟨Z251,(R Z7439 u16 16),Z251,Z251⟩,Z1814,(R u57 Z2950 57),Z5390⟩,⟨(R (R Z648 u78 78) u79 79),Z2030,Z3550,(R Z5677 u124 124)⟩,⟨Z1076,(R (R Z2396 u78 78) u106 106),Z3827,Z5796⟩,⟨Z1338,(R u53 Z2724 53),(R Z4637 u124 124),(R Z6386 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6876,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1469 u30 30),(R u53 Z2760 53),Z5080⟩,⟨⟨(R u68 Z373 68),(R Z7719 u46 46),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u117 Z1900 117),(R u57 (R u53 Z3122 53) 57),Z5537⟩,⟨(R u1 Z814 1),(R u121 Z2126 121),Z3620,Z5723⟩,⟨Z1124,(R u128 (R u111 Z2488 111) 128),Z3877,(R Z5832 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7124 u46 46),(R u4 Z158 4),(R u4 Z158 4)⟩,(R Z1548 u96 96),Z2859,(R Z5162 u124 124)⟩,⟨(R (R Z491 u78 78) u106 106),Z1955,(R u128 (R (R Z3316 u96 96) u124 124) 128),Z5559⟩,⟨(R u91 (R u87 Z954 87) 91),(R u111 Z2228 111),Z3733,(R (R Z5758 u106 106) u124 124)⟩,⟨(R u87 Z1212 87),Z2585,(R Z4410 u124 124),Z5864⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7344 u95 95),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1706,(R u57 Z2929 57),Z5352⟩,⟨(R u68 Z589 68),Z1978,Z3460,(R Z5581 u124 124)⟩,⟨Z1023,(R (R Z2318 u46 46) u47 47),Z3778,(R Z5777 u106 106)⟩,⟨(R Z1311 u30 30),Z2668,(R (R Z4578 u106 106) u124 124),(R Z6298 u16 16)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R Z7448 u16 16) u30 30),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u4 Z1827 4),(R u57 Z2954 57),(R Z5394 u124 124)⟩,⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),Z2038,Z3568,Z5687⟩,⟨(R Z1098 u30 30),(R u127 (R u111 Z2430 111) 127),Z3831,Z5800⟩,⟨(R u91 Z1375 91),(R u53 Z2735 53),(R Z4661 u124 124),(R (R Z6554 u30 30) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6744 u46 46),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u117 Z2747 117),Z4674⟩,⟨⟨(R u4 Z335 4),(R (R (R Z7457 u16 16) u46 46) u95 95),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u68 Z1851 68),(R u121 Z2981 121),Z5401⟩,⟨(R u15 Z719 15),Z2077,Z3593,(R Z5695 u124 124)⟩,⟨Z1105,(R u127 (R u111 Z2444 111) 127),Z3859,Z5812⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z6937 u16 16) u95 95),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1481,(R u117 Z2782 117),Z5131⟩,⟨⟨(R u65 Z421 65),(R (R Z7739 u30 30) u95 95),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u117 Z1911 117),(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z5544 u106 106)⟩,⟨Z882,(R Z2157 u46 46),Z3686,(R Z5740 u124 124)⟩,⟨(R u87 Z1156 87),(R u128 Z2500 128),Z4166,(R Z5840 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z7165,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u32 Z1611 32),(R Z2885 u64 64),Z5172⟩,⟨(R u91 Z535 91),Z1965,Z3341,Z5564⟩,⟨(R u4 Z986 4),Z2244,Z3741,(R Z5764 u106 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2610,Z4498,(R Z6042 u16 16)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7390,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1761,(R u121 Z2943 121),Z5366⟩,⟨(R u15 (R u14 Z603 14) 15),(R Z2003 u47 47),Z3506,(R Z5663 u106 106)⟩,⟨(R u117 Z1058 117),(R u111 Z2325 111),Z3786,(R Z5784 u106 106)⟩,⟨Z1327,Z2704,(R Z4610 u124 124),(R Z6318 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6825 u46 46),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1418 u27 27),Z2753,Z4694⟩,⟨⟨(R u4 Z353 4),(R Z7481 u16 16),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u68 Z1860 68),(R u57 Z3013 57),(R Z5522 u106 106)⟩,⟨(R (R (R u15 Z729 15) u16 16) u47 47),Z2083,Z3613,(R Z5709 u106 106)⟩,⟨Z1113,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z3863,(R Z5820 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7072 u16 16) u30 30),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1498 u125 125),(R u117 Z2786 117),(R Z5149 u106 106)⟩,⟨⟨(R u65 Z428 65),(R (R Z7792 u46 46) u95 95),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1919,(R u128 Z3198 128),(R (R Z5548 u106 106) u124 124)⟩,⟨Z908,Z2189,Z3712,Z5748⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u121 (R u117 Z2544 117) 121),Z4282,(R Z5847 u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7193 u16 16) u95 95),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R u128 Z2905 128),Z5176⟩,⟨(R u4 Z561 4),Z1971,Z3357,(R Z5569 u124 124)⟩,⟨(R u68 Z1006 68),Z2255,Z3760,(R Z5769 u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2635,Z4540,Z6114⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z7425 u16 16) u95 95),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1782,(R u57 Z2947 57),Z5382⟩,⟨Z645,(R u111 Z2018 111),Z3533,(R Z5667 u106 106)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z2346 u125 125),Z3803,Z5792⟩,⟨Z1335,(R Z2717 u124 124),Z4626,(R (R Z6334 u16 16) u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6852 u46 46) u95 95),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1447,(R u53 Z2757 53),(R Z4712 u124 124)⟩,⟨⟨(R u68 Z367 68),(R (R Z7648 u30 30) u46 46),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u53 Z1883 53),(R Z3075 u64 64),(R Z5532 u106 106)⟩,⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R u121 Z2121 121),Z3617,(R Z5715 u106 106)⟩,⟨Z1119,(R u128 (R u111 Z2483 111) 128),Z3874,Z5828⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7078 u16 16) u46 46),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1535,(R u53 Z2807 53),(R Z5155 u106 106)⟩,⟨⟨Z440,Z7835,Z440,Z440⟩,(R Z1948 u46 46),(R u128 (R u127 Z3292 127) 128),Z5554⟩,⟨Z917,(R Z2215 u47 47),Z3719,(R Z5755 u106 106)⟩,⟨(R u32 Z1197 32),Z2576,Z4306,Z5858⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7302 u16 16),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u65 Z1698 65),(R u57 Z2921 57),(R Z5187 u124 124)⟩,⟨(R u68 Z581 68),Z1975,Z3454,Z5577⟩,⟨(R u68 Z1013 68),(R (R Z2294 u106 106) u124 124),Z3764,(R Z5774 u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z2665 u119 119) u123 123),(R Z4566 u106 106),(R Z6174 u16 16)⟩⟩,⟨⟨⟨Z264,(R (R Z7440 u16 16) u46 46),Z264,Z264⟩,Z1815,(R u57 Z2951 57),Z5391⟩,⟨(R (R Z649 u78 78) u79 79),Z2032,Z3563,Z5678⟩,⟨Z1082,(R (R Z2397 u78 78) u106 106),Z3828,Z5797⟩,⟨Z1339,(R u53 Z2725 53),(R Z4638 u124 124),(R Z6478 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6886 u16 16),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1470 u30 30),(R u53 Z2761 53),Z5081⟩,⟨⟨(R u68 Z377 68),(R Z7723 u46 46),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u117 Z1903 117),(R u57 (R u53 Z3123 53) 57),Z5538⟩,⟨(R u65 Z840 65),(R u121 Z2128 121),Z3651,Z5725⟩,⟨Z1125,(R u111 Z2489 111),Z3878,Z5833⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z7133 u30 30) u46 46),(R u68 Z159 68),(R u68 Z159 68)⟩,(R (R Z1549 u78 78) u96 96),Z2878,Z5163⟩,⟨(R (R Z492 u78 78) u106 106),Z1957,Z3317,Z5560⟩,⟨(R u91 (R u87 Z961 87) 91),(R u111 Z2233 111),Z3735,(R Z5759 u106 106)⟩,⟨(R Z1234 u96 96),Z2601,Z4414,(R Z5866 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7353 u30 30) u95 95),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1712,(R u121 Z2932 121),Z5355⟩,⟨(R u68 Z590 68),Z1984,Z3465,(R Z5584 u124 124)⟩,⟨(R u53 Z1032 53),(R (R Z2319 u46 46) u47 47),Z3780,(R Z5779 u106 106)⟩,⟨(R Z1314 u30 30),Z2670,(R Z4582 u106 106),(R Z6302 u16 16)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R (R (R Z7449 u16 16) u30 30) u46 46),(R Z279 u78 78),(R Z279 u78 78)⟩,(R u4 Z1833 4),(R u57 Z2955 57),Z5397⟩,⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z2039,Z3570,Z5688⟩,⟨(R Z1100 u30 30),(R u127 (R u111 Z2433 111) 127),Z3835,(R Z5804 u124 124)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R u53 Z2736 53),(R Z4662 u124 124),(R Z6614 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6783 u16 16) u30 30),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1394,(R u117 Z2748 117),Z4678⟩,⟨⟨(R u4 Z340 4),(R Z7468 u16 16),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u68 Z1854 68),(R (R Z2998 u106 106) u124 124),Z5410⟩,⟨(R u15 Z722 15),Z2078,Z3594,(R Z5702 u124 124)⟩,⟨Z1107,(R u111 (R Z2449 u79 79) 111),Z3860,(R Z5814 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6941 u16 16),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R Z1495 u95 95) u125 125),(R u117 Z2783 117),Z5141⟩,⟨⟨(R u65 Z422 65),(R Z7754 u30 30),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u117 Z1913 117),(R (R Z3183 u30 30) u46 46),(R Z5545 u106 106)⟩,⟨Z885,(R Z2159 u46 46),Z3691,(R Z5744 u124 124)⟩,⟨(R u87 Z1158 87),(R u57 (R u53 Z2512 53) 57),(R Z4178 u124 124),Z5841⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z7168 u46 46),(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R u128 Z2900 128),Z5173⟩,⟨(R Z541 u79 79),Z1966,Z3351,Z5566⟩,⟨(R u4 Z987 4),Z2245,Z3756,(R (R Z5765 u106 106) u124 124)⟩,⟨(R u121 Z1268 121),Z2611,Z4506,(R Z6086 u46 46)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7406 u16 16),(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1762 u106 106),(R u121 Z2944 121),Z5369⟩,⟨(R u14 Z609 14),(R u111 Z2008 111),Z3527,(R Z5664 u106 106)⟩,⟨(R u117 Z1059 117),(R u111 Z2332 111),Z3787,(R (R Z5786 u106 106) u124 124)⟩,⟨Z1330,(R Z2713 u124 124),Z4614,(R Z6322 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6830 u95 95),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z1422 91),(R u53 Z2754 53),(R Z4698 u124 124)⟩,⟨⟨(R u68 Z361 68),(R (R Z7484 u16 16) u46 46),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1871,Z3072,Z5524⟩,⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R u57 Z2086 57),Z3614,(R Z5710 u106 106)⟩,⟨Z1115,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z3866,Z5821⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7075 u16 16),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R (R Z1499 u95 95) u125 125),(R u117 Z2787 117),(R Z5150 u106 106)⟩,⟨⟨(R u65 Z430 65),Z7806,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1924,(R u128 Z3199 128),(R Z5549 u106 106)⟩,⟨Z911,Z2198,Z3713,(R Z5750 u124 124)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u121 (R u117 Z2550 117) 121),Z4284,Z5848⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7198 u16 16) u46 46),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u65 Z1689 65),(R Z2908 u119 119),Z5179⟩,⟨(R u4 Z566 4),Z1972,Z3373,Z5570⟩,⟨(R u68 Z1008 68),(R (R Z2289 u106 106) u124 124),Z3761,(R Z5770 u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2639,(R Z4542 u124 124),Z6142⟩⟩,⟨⟨⟨Z228,(R (R Z7430 u16 16) u46 46),Z228,Z228⟩,Z1790,(R u57 Z2948 57),Z5383⟩,⟨(R (R Z646 u78 78) u79 79),(R u111 Z2021 111),Z3534,(R (R Z5669 u106 106) u124 124)⟩,⟨(R u117 Z1067 117),Z2382,Z3806,(R Z5793 u124 124)⟩,⟨Z1336,(R Z2718 u124 124),Z4630,(R Z6342 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6870 u46 46),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1459,(R u53 Z2758 53),Z4714⟩,⟨⟨(R u68 Z371 68),(R Z7692 u30 30),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u53 Z1885 53),(R Z3078 u64 64),Z5534⟩,⟨(R (R Z809 u79 79) u96 96),(R u121 Z2123 121),Z3618,Z5718⟩,⟨Z1121,(R u111 Z2484 111),Z3875,(R Z5829 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7114 u46 46),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1544,(R u53 Z2809 53),Z5157⟩,⟨⟨(R u14 Z459 14),(R Z7844 u46 46),(R u14 Z459 14),(R u14 Z459 14)⟩,(R Z1949 u46 46),(R u128 (R u127 Z3293 127) 128),(R Z5556 u124 124)⟩,⟨(R (R Z938 u23 23) u27 27),(R u111 Z2216 111),Z3721,(R Z5756 u106 106)⟩,⟨(R Z1205 u23 23),Z2581,(R Z4382 u106 106),(R Z5860 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7303 u16 16) u46 46),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u65 Z1700 65),(R u57 Z2922 57),Z5332⟩,⟨(R u68 Z583 68),Z1976,Z3456,(R Z5578 u124 124)⟩,⟨(R u68 Z1015 68),Z2295,Z3775,(R Z5775 u106 106)⟩,⟨Z1288,Z2666,(R Z4570 u106 106),(R Z6234 u16 16)⟩⟩,⟨⟨⟨Z270,(R (R (R Z7444 u16 16) u30 30) u95 95),Z270,Z270⟩,Z1816,(R u57 Z2952 57),Z5392⟩,⟨(R Z651 u79 79),Z2033,Z3564,Z5680⟩,⟨Z1088,(R Z2398 u78 78),Z3829,Z5798⟩,⟨Z1340,(R u53 Z2728 53),(R Z4639 u124 124),(R Z6518 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6902 u16 16),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R Z1471 u30 30),(R u53 Z2762 53),(R Z5105 u106 106)⟩,⟨⟨(R u68 Z379 68),(R (R Z7735 u30 30) u95 95),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u117 Z1905 117),Z3158,(R Z5539 u124 124)⟩,⟨(R u65 Z854 65),(R Z2131 u106 106),Z3675,(R Z5729 u124 124)⟩,⟨Z1126,(R u128 (R u111 Z2490 111) 128),Z3879,(R Z5835 u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7159 u46 46),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1550 u78 78) u96 96),(R Z2880 u64 64),Z5165⟩,⟨Z493,Z1959,Z3331,Z5561⟩,⟨(R u4 Z973 4),(R Z2239 u123 123),Z3737,(R Z5761 u106 106)⟩,⟨Z1235,Z2607,Z4478,(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7364 u95 95),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1729,(R u121 Z2933 121),Z5356⟩,⟨(R u68 Z592 68),(R Z1998 u47 47),Z3491,(R Z5653 u106 106)⟩,⟨(R u53 Z1043 53),(R Z2320 u46 46),Z3782,(R (R Z5780 u106 106) u124 124)⟩,⟨Z1320,Z2671,Z4594,(R Z6306 u16 16)⟩⟩,⟨⟨⟨(R Z280 u78 78),(R (R Z7451 u16 16) u30 30),(R Z280 u78 78),(R Z280 u78 78)⟩,(R u4 Z1836 4),(R u57 Z2956 57),Z5398⟩,⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z2044,Z3585,Z5689⟩,⟨(R Z1102 u30 30),(R u127 (R u111 Z2435 111) 127),Z3837,Z5805⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R u117 Z2738 117),(R Z4664 u124 124),(R Z6658 u46 46)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15765 ok15765)
