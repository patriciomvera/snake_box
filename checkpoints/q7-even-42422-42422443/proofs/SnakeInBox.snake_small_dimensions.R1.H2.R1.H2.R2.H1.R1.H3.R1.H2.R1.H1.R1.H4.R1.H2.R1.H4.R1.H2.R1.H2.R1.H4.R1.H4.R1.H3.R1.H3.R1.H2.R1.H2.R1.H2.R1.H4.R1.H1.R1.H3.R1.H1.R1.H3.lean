import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s21387 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043618184630142189620) (lf 90117) (lf 90117)) (node (lf 15637881001) (lf 1022413882771505178) (lf 15637881001) (lf 15637881001)) (node (lf 101553310987325458780586000) (lf 891817190561988640) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3408175)) (node (node (lf 10403029131) (lf 8412697182392592056374) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 124809066823768) (lf 12148170915) (lf 12148170915)) (node (lf 121510733439131) (lf 120959567183932) (lf 121510733439131) (lf 121510733439131)) (lf 3490145)) (node (node (lf 12147957909) (lf 8412679180088710447180) (lf 12147957909) (lf 12147957909)) (node (lf 11585104749883086422042) (lf 7305658328797149446158) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 811051) (lf 102263507550266)) (node (node (lf 1812127759) (lf 126452159529056) (lf 1812127759) (lf 1812127759)) (node (lf 5436416069) (lf 104463671459862) (lf 5436416069) (lf 5436416069)) (lf 7986667575) (lf 9060712544))) (node (node (node (lf 1335435) (lf 1035926877187457076) (lf 1335435) (lf 1335435)) (node (lf 11879669901) (lf 1022425977802244128) (lf 11879669901) (lf 11879669901)) (node (lf 14698569923) (lf 999917875270189088) (lf 14698569923) (lf 14698569923)) (lf 3506491)) (node (node (lf 1171471) (lf 918836586887086138) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 124809469624400) (lf 101716973740181) (lf 101716973740181)) (node (lf 193520556769312) (lf 990906280384790596) (lf 193520556769312) (lf 193520556769312)) (lf 3391851)) (node (node (lf 2214797335) (lf 117654187327566) (lf 2214797335) (lf 2214797335)) (node (lf 4094107697) (lf 7969930266636251168782) (lf 4094107697) (lf 4094107697)) (lf 8389533805) (lf 8926167118)) (node (node (lf 12013887651) (lf 1022425976460066828) (lf 12013887651) (lf 12013887651)) (node (lf 8560262142083443769540) (lf 1044957169407819798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 14020088513050675347516) (lf 7527091332868290822190))) (node (node (node (lf 188423) (lf 1026919679409291316) (lf 188423) (lf 188423)) (node (lf 11142328842871013457934) (lf 1022418281623388198) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 122610110881991) (lf 8560118009296671146032) (lf 122610110881991) (lf 122610110881991)) (lf 3342663)) (node (node (lf 3288604689) (lf 8486466146488078221370) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695334) (lf 720652910220017676) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 9003074085041039229124) (lf 3449251)) (node (node (lf 12416458905) (lf 117655261069396) (lf 12416458905) (lf 12416458905)) (node (lf 8338874188302428700867) (lf 7674566191972782178324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958063) (lf 9060483156)) (node (node (lf 88859811084653856798556166) (lf 1022431474152505358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531337228) (lf 999913476820959258) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3326217) (lf 918829987132964910))) (node (node (node (lf 1646727) (lf 963870381587415094) (lf 1646727) (lf 1646727)) (node (lf 8781505959233624260750) (lf 124807321944120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691760790363645214744) (lf 936853188446388280) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3490135)) (node (node (lf 1812127763) (lf 112155823816780) (lf 1812127763) (lf 1812127763)) (node (lf 3825655861) (lf 855765302590472206) (lf 3825655861) (lf 3825655861)) (lf 62129454243941) (lf 98964972666932)) (node (node (lf 10403094669) (lf 981902374833176662) (lf 10403094669) (lf 10403094669)) (node (lf 56630687883331) (lf 990876590483390486) (lf 56630687883331) (lf 56630687883331)) (lf 1859795) (lf 119853210615815)) (node (node (lf 3825541159) (lf 1022401787874983958) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 990888685782564896) (lf 44535523106831) (lf 44535523106831)) (lf 3326231) (lf 95665028595758)))) (node (node (node (node (lf 548871) (lf 837768494254080052) (lf 548871) (lf 548871)) (node (lf 3959775267) (lf 1022425977399590938) (lf 3959775267) (lf 3959775267)) (node (lf 114912656949392) (lf 122058542678048) (lf 114912656949392) (lf 114912656949392)) (lf 3522863)) (node (node (lf 11476885643) (lf 100063075106870) (lf 11476885643) (lf 11476885643)) (node (lf 12282388627) (lf 1022431477776384068) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 1044949469739221052) (lf 122610245001371) (lf 122610245001371)) (lf 3424613)) (node (node (lf 5838675991) (lf 981896876469731404) (lf 5838675991) (lf 5838675991)) (node (lf 104466155389082) (lf 7674638246268285353998) (lf 104466155389082) (lf 104466155389082)) (lf 1941731) (lf 1035930177802911802)) (node (node (lf 1318945) (lf 1022395190134030348) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 936853186164686870) (lf 7047094345) (lf 7047094345)) (lf 1908953) (lf 126452897808486))) (node (node (node (lf 1597603) (lf 98962489638964) (lf 1597603) (lf 1597603)) (node (lf 15906250893) (lf 124809469231136) (lf 15906250893) (lf 15906250893)) (node (lf 48933972254741) (lf 855780697229885476) (lf 48933972254741) (lf 48933972254741)) (lf 3408193)) (node (node (lf 783705509597364358) (lf 102261024473146) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 124809469689944) (lf 134702591025301) (lf 134702591025301)) (node (lf 827491) (lf 999917877820325958) (lf 827491) (lf 827491)) (lf 3408241)) (node (node (lf 3825410069) (lf 119854284357710) (lf 3825410069) (lf 3825410069)) (node (lf 175925887434800) (lf 1044957168870948878) (lf 175925887434800) (lf 175925887434800)) (lf 8389501005) (lf 119855693643854)) (node (node (lf 10773132748219717271556) (lf 1044959917515800588) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107553867) (lf 855774099488931866) (lf 6107553867) (lf 6107553867)) (lf 16040845503) (lf 8412535048407959912494))) (node (node (node (lf 1237127) (lf 837769592691966006) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 1022431475763118118) (lf 105015240155303) (lf 105015240155303)) (node (lf 118211661586583) (lf 122057602334768) (lf 118211661586583) (lf 118211661586583)) (lf 3408207)) (node (node (lf 10805715087) (lf 8486484160886587736122) (lf 10805715087) (lf 10805715087)) (node (lf 101717107957911) (lf 999887087601975308) (lf 101717107957911) (lf 101717107957911)) (lf 1892455) (lf 3391869)) (node (node (lf 3959644179) (lf 1035947767908483156) (lf 3959644179) (lf 3959644179)) (node (lf 55531042086981) (lf 8560009907512451268628) (lf 55531042086981) (lf 55531042086981)) (lf 13577312605488510795824) (lf 8926396500)) (node (node (lf 127005338443943) (lf 1022405086275698708) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713566560397) (lf 738678303845810208) (lf 112713566560397) (lf 112713566560397)) (lf 3260685) (lf 981880382318821422))) (node (node (node (lf 1646725) (lf 1035927976699084854) (lf 1646725) (lf 1646725)) (node (lf 7583703057) (lf 124809335210040) (lf 7583703057) (lf 7583703057)) (node (lf 14564384921) (lf 1044939579503476792) (lf 14564384921) (lf 14564384921)) (lf 3342681)) (node (node (lf 14161191059) (lf 1026932871938031692) (lf 14161191059) (lf 14161191059)) (node (lf 11511025036863824265240) (lf 675618013457858574) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15638257893) (lf 1026919680147488820)) (node (node (lf 14832378005) (lf 1026938371106963542) (lf 14832378005) (lf 14832378005)) (node (lf 98531217821732469624815622) (lf 7969714098252183502870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007157) (lf 119854284357639)) (node (node (lf 3825606697) (lf 1022418280549646358) (lf 3825606697) (lf 3825606697)) (node (lf 12322920480632667160590) (lf 855785095008026656) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3473695) (lf 95665834033198)))) (node (node (node (node (lf 548883) (lf 7896125296833490157620) (lf 548883) (lf 548883)) (node (lf 1532075) (lf 1044959918455324698) (lf 1532075) (lf 1532075)) (node (lf 114912656949392) (lf 8560172043696106668064) (lf 114912656949392) (lf 114912656949392)) (lf 3408183)) (node (node (lf 9887797105876965343236) (lf 1035927978175676470) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 1044959921273897028) (lf 1482805) (lf 1482805)) (node (lf 990912328639266970) (lf 127558113624124) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408231)) (node (node (lf 84023517546404981246148614) (lf 112157703012428) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107771) (lf 104463134588942) (lf 8389107771) (lf 8389107771)) (lf 1958091) (lf 102263642095674)) (node (node (lf 6509830161) (lf 1022405085738827788) (lf 6509830161) (lf 6509830161)) (node (lf 14564270279) (lf 1044939577221775382) (lf 14564270279) (lf 14564270279)) (lf 134155989614776) (lf 9060712560))) (node (node (node (lf 303109) (lf 963869284625989684) (lf 303109) (lf 303109)) (node (lf 1062946280492531852) (lf 124805576097828) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1761367) (lf 882809991709884454) (lf 1761367) (lf 1761367)) (lf 3522881)) (node (node (lf 1187857) (lf 102262903521338) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 127558584352872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1859779) (lf 990910679236673616) (lf 1859779) (lf 1859779)) (lf 3506545)) (node (node (lf 5973155865) (lf 8322285646) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 7969669061156398088212) (lf 4765294659) (lf 4765294659)) (lf 7584211047) (lf 126452897726542)) (node (node (lf 12148088997) (lf 1022405085873045518) (lf 12148088997) (lf 12148088997)) (node (lf 14698504387) (lf 104463939895322) (lf 14698504387) (lf 14698504387)) (lf 3514795) (lf 837765193840148526))) (node (node (node (lf 335889) (lf 918834384776822838) (lf 335889) (lf 335889)) (node (lf 131403519221903) (lf 1044959919260631078) (lf 131403519221903) (lf 131403519221903)) (node (lf 972895731106496662) (lf 999913478297354288) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244369)) (node (node (lf 11879456909) (lf 1035930175722487866) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 104463000371212) (lf 105015642841255) (lf 105015642841255)) (lf 108203214782563297027211302) (lf 3506557)) (node (node (lf 14698111123) (lf 126450683084884) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 104463537242132) (lf 125907840344261) (lf 125907840344261)) (lf 958515) (lf 117656670437462)) (node (node (lf 6715398561535624495238) (lf 124804502355988) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510062301325) (lf 6789149504627947126816) (lf 121510062301325) (lf 121510062301325)) (lf 3211535) (lf 981880382318870574))) (node (node (node (lf 1384601) (lf 100062001266742) (lf 1384601) (lf 1384601)) (node (lf 97318457376912) (lf 124808529051708) (lf 97318457376912) (lf 97318457376912)) (node (lf 1558312547387064346) (lf 114361960628284) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3473755)) (node (node (lf 12013756563) (lf 981896874993287244) (lf 12013756563) (lf 12013756563)) (node (lf 12416622761) (lf 855768601125404686) (lf 12416622761) (lf 12416622761)) (lf 15638241449) (lf 100064618463286)) (node (node (lf 990879889287708812) (lf 119854284406874) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8486466154191170060422) (lf 999889287296352278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852564565) (lf 126452763508832)) (node (node (lf 11879653543) (lf 972859989528608790) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434573) (lf 8560118000500578123808) (lf 62127843434573) (lf 62127843434573)) (lf 3195173) (lf 819754094670823476)))) (node (node (node (node (lf 1597573) (lf 98961684283444) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 1022418281220735008) (lf 11745452171) (lf 11745452171)) (node (lf 6107619411) (lf 990906277968871456) (lf 6107619411) (lf 6107619411)) (lf 3359035)) (node (node (lf 13758472331) (lf 7896125300132025040954) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 1044959921408114758) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070935) (lf 122059750883408) (lf 14967070935) (lf 14967070935)) (lf 3539303)) (node (node (lf 7896026202252887867526) (lf 119852807913550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325111) (lf 120959030902798) (lf 12819325111) (lf 12819325111)) (lf 1663147) (lf 963882476215304199)) (node (node (lf 11476967587) (lf 1022418279878557708) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 990906277297782806) (lf 15638012101) (lf 15638012101)) (lf 1711436586065756268) (lf 810743595673223214))) (node (node (node (lf 1351813) (lf 1026919677798645812) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 1022435873675477028) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 999913477626265638) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3342661)) (node (node (lf 5435957263) (lf 1035930175722389562) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796951) (lf 666609714691473420) (lf 31339772796951) (lf 31339772796951)) (node (lf 107598678076773038304280644) (lf 122060556402776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424627)) (node (node (lf 14563877015) (lf 126452159529038) (lf 14563877015) (lf 14563877015)) (node (lf 14161584323) (lf 6493974571253223391252) (lf 14161584323) (lf 14161584323)) (lf 7449927727) (lf 9060712526)) (node (node (lf 56628003282983) (lf 124807321600014) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124497688531386436) (lf 972881983452151834) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3211529) (lf 8412553062806469427246))) (node (node (node (lf 79791760605869320014184452) (lf 8412634131997808754742) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 1022431476434206768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 936849882932019256) (lf 53332287348821) (lf 53332287348821)) (lf 3359063)) (node (node (lf 14027202705) (lf 1026922977138868282) (lf 14027202705) (lf 14027202705)) (node (lf 828762948696850582) (lf 882809989965053964) (lf 828762948696850582) (lf 828762948696850582)) (lf 1071984270166999238) (lf 95666571952174)) (node (node (lf 981886983751221386) (lf 125352647884884) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878448541828) (lf 999907978860085268) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 111830139851395718072385586) (lf 117656670666838)) (node (node (lf 8486322024707295297670) (lf 1022431474555158548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 8560036935707285307424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3277077) (lf 95665833803822))) (node (node (node (lf 1138699) (lf 8412679167994082541622) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 127558583386172) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350227) (lf 127556100358204) (lf 122610379350227) (lf 122610379350227)) (lf 3375457)) (node (node (lf 10182836929063844724740) (lf 112157702914124) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064422427) (lf 7674566188674247294990) (lf 33539064422427) (lf 33539064422427)) (lf 893003) (lf 100064484622390)) (node (node (lf 120957017686156) (lf 119855089844314) (lf 120957017686156) (lf 120957017686156)) (node (lf 4899528773) (lf 855780696290361366) (lf 4899528773) (lf 4899528773)) (lf 2007221) (lf 9060614240)) (node (node (lf 12416524453) (lf 1044959918186889238) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192781) (lf 120957016965152) (lf 62128917192781) (lf 62128917192781)) (lf 3162407) (lf 819754096549871668))))) (node (node (node (node (node (lf 90119) (lf 837768493180338228) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 124804905009178) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 936853186835775520) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3440943)) (node (node (lf 10403045515) (lf 981884781841825846) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 15235514558) (lf 12148170899) (lf 12148170899)) (node (lf 121510733373595) (lf 122059078811708) (lf 121510733373595) (lf 121510733373595)) (lf 3514795)) (node (node (lf 810731505810817156) (lf 963882477960216652) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276699) (lf 999890386271125518) (lf 105015911276699) (lf 105015911276699)) (lf 614443) (lf 963872583764852794)) (node (node (lf 157232310468630) (lf 8322416736) (lf 157232310468630) (lf 157232310468630)) (node (lf 5973286981) (lf 936831191234347030) (lf 5973286981) (lf 5973286981)) (lf 2007273) (lf 125353251962980))) (node (node (node (lf 1597579) (lf 98963563331636) (lf 1597579) (lf 1597579)) (node (lf 11476967565) (lf 1022431475360464928) (lf 11476967565) (lf 11476967565)) (node (lf 14698569875) (lf 122060555943968) (lf 14698569875) (lf 14698569875)) (lf 3522875)) (node (node (lf 3154239499) (lf 102260219166778) (lf 3154239499) (lf 3154239499)) (node (lf 99517816152213) (lf 1044959922079203408) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556703776) (lf 999913479639531588) (lf 193520556703776) (lf 193520556703776)) (lf 3457387)) (node (node (lf 3825410071) (lf 117655261069390) (lf 3825410071) (lf 3825410071)) (node (lf 4094107681) (lf 999913476015652878) (lf 4094107681) (lf 4094107681)) (lf 7584194637) (lf 9060384846)) (node (node (lf 8338730055520019054755) (lf 1022431474018287628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 855771900465643546) (lf 1663051) (lf 1663051)) (lf 1958111) (lf 819750794927980590))) (node (node (node (lf 319495) (lf 98964368916532) (lf 319495) (lf 319495)) (node (lf 11142328842871013425166) (lf 124807321796646) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 122610110881943) (lf 104465416290352) (lf 122610110881943) (lf 122610110881943)) (lf 3457357)) (node (node (lf 5436088337) (lf 963872582355566650) (lf 5436088337) (lf 5436088337)) (node (lf 11437512781245968695318) (lf 855771899526119436) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 9003074085041039229092) (lf 3187075)) (node (node (lf 14563942553) (lf 117656066375764) (lf 14563942553) (lf 14563942553)) (node (lf 1613893) (lf 7969714097152671875092) (lf 1613893) (lf 1613893)) (lf 62129454063665) (lf 125353251864660)) (node (node (lf 88859811120682653817520134) (lf 124809334865934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 122060555894810) (lf 114912724082885) (lf 114912724082885)) (lf 3178765) (lf 7896125293534955274286))) (node (node (node (lf 1187973) (lf 981884780365332534) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 1022424879901212728) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438467608) (lf 972881985465417784) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211609)) (node (node (lf 10134659219) (lf 963882476215320652) (lf 10134659219) (lf 10134659219)) (node (lf 3825655849) (lf 999880490666328078) (lf 3825655849) (lf 3825655849)) (lf 62129454243913) (lf 98961684070407)) (node (node (lf 14832328853) (lf 117655261151318) (lf 14832328853) (lf 14832328853)) (node (lf 56630687948871) (lf 999883789738131478) (lf 56630687948871) (lf 56630687948871)) (lf 1859763) (lf 119855827910746)) (node (node (lf 7046766631) (lf 1022405086409916438) (lf 7046766631) (lf 7046766631)) (node (lf 12322920481182758551622) (lf 999895885037305888) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3162395) (lf 95665833902126)))) (node (node (node (node (lf 155659) (lf 837768495059386420) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 1022431474957811738) (lf 3959775243) (lf 3959775243)) (node (lf 114912656949392) (lf 1044939577892864032) (lf 114912656949392) (lf 114912656949392)) (lf 3309873)) (node (node (lf 13624369291) (lf 100063880413238) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 1022435875822960708) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253867210) (lf 120960775290940) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457381)) (node (node (lf 3691175955) (lf 981896877275037772) (lf 3691175955) (lf 3691175955)) (node (lf 102816283967642) (lf 999895883829346318) (lf 102816283967642) (lf 102816283967642)) (lf 1941707) (lf 1035930177937129530)) (node (node (lf 270361) (lf 1022398488668962828) (lf 270361) (lf 270361)) (node (lf 7047159881) (lf 972881983183716374) (lf 7047159881) (lf 7047159881)) (lf 1908921) (lf 8322416645))) (node (node (node (lf 7158066364012550996100) (lf 98963563380788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906152589) (lf 1044959918857977888) (lf 15906152589) (lf 15906152589)) (node (lf 64327135043605) (lf 104464610983972) (lf 64327135043605) (lf 64327135043605)) (lf 3440961)) (node (node (lf 79174434898054) (lf 1026922976333381690) (lf 79174434898054) (lf 79174434898054)) (node (lf 828761849185206420) (lf 1044959922616074328) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 843875) (lf 8560262136579375169606) (lf 843875) (lf 843875)) (lf 3441009)) (node (node (lf 5972893717) (lf 119855089664078) (lf 5972893717) (lf 5972893717)) (node (lf 175925887434784) (lf 5903633724897170210836) (lf 175925887434784) (lf 175925887434784)) (lf 15906676941) (lf 119855827861582)) (node (node (lf 10773348921001831055364) (lf 1022398488803180558) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980291) (lf 792718200839471130) (lf 13758980291) (lf 13758980291)) (lf 15973728446) (lf 819750798014988334))) (node (node (node (lf 1368199) (lf 8412553067204515938358) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 1022435873809694758) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976533143) (lf 1044931877553012784) (lf 122609976533143) (lf 122609976533143)) (lf 3440975)) (node (node (lf 11879456911) (lf 981886980865081402) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091751) (lf 855780695619272716) (lf 105015777091751) (lf 105015777091751)) (lf 57731273252903) (lf 3416479)) (node (node (lf 6107389979) (lf 119854284357716) (lf 6107389979) (lf 6107389979)) (node (lf 97926090784102505085681668) (lf 855780696156143636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13577312605488242360368) (lf 7516880903)) (node (node (lf 100617059360931) (lf 1022407285298987028) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301381) (lf 855774099891585056) (lf 121510062301381) (lf 121510062301381)) (lf 3293453) (lf 95663954706478))) (node (node (node (lf 1253521) (lf 100063074959414) (lf 1253521) (lf 1253521)) (node (lf 11216124826914795094032) (lf 1044959920468590648) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311374549144) (lf 990906279579484216) (lf 119311374549144) (lf 119311374549144)) (lf 3359067)) (node (node (lf 10403111059) (lf 112157702864972) (lf 10403111059) (lf 10403111059)) (node (lf 101717107974297) (lf 855766402102116366) (lf 101717107974297) (lf 101717107974297)) (lf 15638257865) (lf 1035926879402246196)) (node (node (lf 14832377997) (lf 1035945570361720918) (lf 14832377997) (lf 14832377997)) (node (lf 127008023044291) (lf 990879889018322966) (lf 127008023044291) (lf 127008023044291)) (lf 8389566565) (lf 119855828041818)) (node (node (lf 7046832169) (lf 1022424877619511318) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 7674674284960909033504) (lf 1712209) (lf 1712209)) (lf 3490079) (lf 819754093462863924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918833286473154612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 1022407286104293408) (lf 1400971) (lf 1400971)) (node (lf 1728595) (lf 7674737335355692335136) (lf 1728595) (lf 1728595)) (lf 3424567)) (node (node (lf 1207006482449645572) (lf 100063880544310) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 33538930286629) (lf 1022431477910601798) (lf 33538930286629) (lf 33538930286629)) (node (lf 999919527894007962) (lf 120959433949252) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424615)) (node (node (lf 118209782145171) (lf 112158508318796) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723570860085) (lf 936826793187835918) (lf 68723570860085) (lf 68723570860085)) (lf 1958059) (lf 112159112200268)) (node (node (lf 10805772432) (lf 1022407284762116108) (lf 10805772432) (lf 10805772432)) (node (lf 15638012103) (lf 7969876227838769135638) (lf 15638012103) (lf 15638012103)) (lf 1024123) (lf 6715425586424339398702))) (node (node (node (lf 565253) (lf 981883681256456244) (lf 565253) (lf 565253)) (node (lf 129754184630412) (lf 124807321780260) (lf 129754184630412) (lf 129754184630412)) (node (lf 48934106587207) (lf 936853187238428710) (lf 48934106587207) (lf 48934106587207)) (lf 3547567)) (node (node (lf 1140973581) (lf 981886979388637242) (lf 1140973581) (lf 1140973581)) (node (lf 1098977826827436180) (lf 5903597691702104670220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1859747) (lf 999917878491414608) (lf 1859747) (lf 1859747)) (lf 3539313)) (node (node (lf 10268893333) (lf 125351842578510) (lf 10268893333) (lf 10268893333)) (node (lf 97322144410151951708749891) (lf 999881590580625428) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 7584211023) (lf 7516831749)) (node (node (lf 15369412773) (lf 1022407284896333838) (lf 15369412773) (lf 15369412773)) (node (lf 14698504331) (lf 936833390257602586) (lf 14698504331) (lf 14698504331)) (lf 3547567) (lf 7896044228741662457902))) (node (node (node (lf 598033) (lf 918834385179476022) (lf 598033) (lf 598033)) (node (lf 105015105904783) (lf 1022418282294476848) (lf 105015105904783) (lf 105015105904783)) (node (lf 999917878962077846) (lf 999917876343930928) (lf 999917878962077846) (lf 999917878962077846)) (lf 3342673)) (node (node (lf 14026940557) (lf 102262098362426) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 120955674787852) (lf 105015642841239) (lf 105015642841239)) (lf 131407277777095) (lf 3539325)) (node (node (lf 12550627467) (lf 7516979284) (lf 12550627467) (lf 12550627467)) (node (lf 918844288368394372) (lf 120956211658772) (lf 918844288368394372) (lf 918844288368394372)) (lf 811091) (lf 117656804655190)) (node (node (lf 8486285992611741450374) (lf 124807321649172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 855775199403229216) (lf 121509793800333) (lf 121509793800333)) (lf 3178773) (lf 95663954755630))) (node (node (node (lf 1646745) (lf 1026920777310175286) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 124809065988156) (lf 1466419) (lf 1466419)) (node (lf 1558312547386998810) (lf 118760007204924) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3490139)) (node (node (lf 14161240211) (lf 112156629172300) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 990876589946519566) (lf 12416622745) (lf 12416622745)) (lf 1049465172316979368) (lf 100064484294710)) (node (node (lf 120957017735316) (lf 119855089713242) (lf 120957017735316) (lf 120957017735316)) (node (lf 1035945575462789254) (lf 7305658333195195957270) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7852564533) (lf 126452897726560)) (node (node (lf 12416524455) (lf 1022435872735952918) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192783) (lf 104464342548512) (lf 62128917192783) (lf 62128917192783)) (lf 3227941) (lf 8412535051706494795828)))) (node (node (node (node (lf 1138823) (lf 981883680853704756) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 124805307662368) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 999913477223612448) (lf 14698602707) (lf 14698602707)) (lf 3391803)) (node (node (lf 1187981) (lf 918836585008037946) (lf 1187981) (lf 1187981)) (node (lf 93091568025198314593337380) (lf 1022435876628267088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967062742) (lf 120960776126552) (lf 14967062742) (lf 14967062742)) (lf 3211625)) (node (node (lf 963870386017198214) (lf 6443139150) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819325103) (lf 122058542530574) (lf 12819325103) (lf 12819325103)) (lf 1071986468854513834) (lf 963882479503720524)) (node (node (lf 12013838499) (lf 124803965485068) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 999913476552523798) (lf 14564335817) (lf 14564335817)) (lf 14020088513050675347516) (lf 8043591159733843034158))) (node (node (node (lf 1613957) (lf 1035926877187604532) (lf 1613957) (lf 1613957)) (node (lf 26941189316623) (lf 124809335046180) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104419007622332438) (lf 855785096081768496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162439)) (node (node (lf 2214731789) (lf 102262098264122) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 7231790286609372577804) (lf 31339772698647) (lf 31339772698647)) (lf 107598678076773038304280612) (lf 3473779)) (node (node (lf 10805780629) (lf 8322416718) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 6789122476433113088020) (lf 13624729795) (lf 13624729795)) (lf 7449731119) (lf 117656670355540)) (node (node (lf 56628003266595) (lf 1022424877082640398) (lf 56628003266595) (lf 56628003266595)) (node (lf 12248998395249496195084) (lf 122058542628890) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3227913) (lf 837765195719196718))) (node (node (node (lf 1187975) (lf 918834387058524214) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 124809335144496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106603545) (lf 120958627577912) (lf 48934106603545) (lf 48934106603545)) (lf 3408215)) (node (node (lf 1204243) (lf 1026922977944174650) (lf 1204243) (lf 1204243)) (node (lf 855785096552431766) (lf 120959030886412) (lf 855785096552431766) (lf 855785096552431766)) (lf 1071984270166999206) (lf 95666572099630)) (node (node (lf 10805797013) (lf 126452159529044) (lf 10805797013) (lf 10805797013)) (node (lf 1026932878649892996) (lf 990906277163565076) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2007267) (lf 117656804884566)) (node (node (lf 1384489) (lf 1022435872601735188) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 6789194540624220913696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3326229) (lf 963865986091106350))) (node (node (node (lf 1006739467) (lf 963870383332311094) (lf 1006739467) (lf 1006739467)) (node (lf 3959840803) (lf 124807724646468) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350219) (lf 120959432949820) (lf 122610379350219) (lf 122610379350219)) (lf 3408225)) (node (node (lf 10182981044251920580612) (lf 112158508220492) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104750433446281258) (lf 990879888481452046) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 892971) (lf 918836587491065914)) (node (node (lf 2214813719) (lf 125351842578528) (lf 2214813719) (lf 2214813719)) (node (lf 5436416071) (lf 999895884366217238) (lf 5436416071) (lf 5436416071)) (lf 16443547829) (lf 8322285573)) (node (node (lf 15637749925) (lf 1022405086678351898) (lf 15637749925) (lf 15637749925)) (node (lf 53331750395921) (lf 122056528592928) (lf 53331750395921) (lf 53331750395921)) (lf 3211559) (lf 7527109350565335220276))))) (node (node (node (node (node (lf 155655) (lf 8412553066105004310580) (lf 155655) (lf 155655)) (node (lf 3154468899) (lf 124807321698330) (lf 3154468899) (lf 3154468899)) (node (lf 101553901350691461164236816) (lf 972881983854805024) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3457327)) (node (node (lf 11476787339) (lf 981884782647132214) (lf 11476787339) (lf 11476787339)) (node (lf 12550856883) (lf 127558584090728) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 120960238354492) (lf 122610245066955) (lf 122610245066955)) (lf 3539297)) (node (node (lf 1237015) (lf 963882478765523020) (lf 1237015) (lf 1237015)) (node (lf 104466155454634) (lf 792711603769704462) (lf 104466155454634) (lf 104466155454634)) (lf 109412288176133264657432618) (lf 102261024309253)) (node (node (lf 157232310468622) (lf 125352647983204) (lf 157232310468622) (lf 157232310468622)) (node (lf 7047028805) (lf 120956345876502) (lf 7047028805) (lf 7047028805)) (lf 2007257) (lf 125353386180708))) (node (node (node (lf 1335443) (lf 98964368638004) (lf 1335443) (lf 1335443)) (node (lf 11879620749) (lf 1022435873407041568) (lf 11879620749) (lf 11879620749)) (node (lf 981902380672499858) (lf 1044956070567280672) (lf 981902380672499858) (lf 981902380672499858)) (lf 3350935)) (node (node (lf 5301985295) (lf 963872580610670650) (lf 5301985295) (lf 5301985295)) (node (lf 101716973625493) (lf 120960775381080) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585320401054597152) (lf 990906280519008326) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3285391)) (node (node (lf 5972893719) (lf 117656066375758) (lf 5972893719) (lf 5972893719)) (node (lf 4094042145) (lf 999917874062229518) (lf 4094042145) (lf 4094042145)) (lf 8389501029) (lf 117656670355534)) (node (node (lf 1351717) (lf 1022435872064864268) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 990879889286758426) (lf 5302231115) (lf 5302231115)) (lf 1958079) (lf 8043600166933097791534))) (node (node (node (lf 581639) (lf 837769591484006454) (lf 581639) (lf 581639)) (node (lf 11142328842320922066958) (lf 1022424878693253158) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311441649815) (lf 936845484885508144) (lf 119311441649815) (lf 119311441649815)) (lf 3490125)) (node (node (lf 5436219409) (lf 963872583160873018) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 7674566187574735667212) (lf 105015777091763) (lf 105015777091763)) (lf 9003056068993060733092) (lf 3219847)) (node (node (lf 14564139161) (lf 119853210615892) (lf 14564139161) (lf 14564139161)) (node (lf 55531042021443) (lf 990879888884105236) (lf 55531042021443) (lf 55531042021443)) (lf 13577312605488510992464) (lf 126452897726548)) (node (node (lf 88859811120685952419553286) (lf 1044959917650018318) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301387) (lf 1044957169676255258) (lf 121510062301387) (lf 121510062301387)) (lf 3195149) (lf 918829987938271278))) (node (node (node (lf 1253509) (lf 100062001217590) (lf 1253509) (lf 1253509)) (node (lf 7583703087) (lf 1022431476971077688) (lf 7583703087) (lf 7583703087)) (node (lf 12691792317210304249880) (lf 120959031246904) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227993)) (node (node (lf 10403094675) (lf 981896874993238092) (lf 10403094675) (lf 10403094675)) (node (lf 3825655833) (lf 5903633721598635327502) (lf 3825655833) (lf 3825655833)) (lf 62129454227529) (lf 98964972765236)) (node (node (lf 14832328845) (lf 117656066457686) (lf 14832328845) (lf 14832328845)) (node (lf 98530627489893313900199942) (lf 6789122477532624715798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 119854284357637)) (node (node (lf 3825541157) (lf 1022407285433204758) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551566) (lf 8560081971703559094304) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3359007) (lf 1026916380874407982)))) (node (node (node (node (lf 548875) (lf 918833285265195060) (lf 548875) (lf 548875)) (node (lf 1433771) (lf 1022435873004388378) (lf 1433771) (lf 1433771)) (node (lf 14027423888) (lf 7674728328156437577760) (lf 14027423888) (lf 14027423888)) (lf 3424565)) (node (node (lf 7453250302387237781643) (lf 1026920778115612726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 124809335308356) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867162) (lf 122060286918716) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506533)) (node (node (lf 5838659603) (lf 1026932871938179148) (lf 5838659603) (lf 5838659603)) (node (lf 855786745484361882) (lf 855785093800067086) (lf 855786745484361882) (lf 855786745484361882)) (lf 1941675) (lf 102263507779642)) (node (node (lf 270353) (lf 1022399588180606988) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 120959030968342) (lf 13490512069) (lf 13490512069)) (lf 1777849) (lf 8926494832))) (node (node (node (lf 106501) (lf 98964368687156) (lf 106501) (lf 106501)) (node (lf 96768433094796) (lf 1022408385884373028) (lf 96768433094796) (lf 96768433094796)) (node (lf 12544308436063486623812) (lf 120957285400612) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3473729)) (node (node (lf 95667176464518) (lf 1035930175722340410) (lf 95667176464518) (lf 95667176464518)) (node (lf 1098979476296319140) (lf 15235530972) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1876195) (lf 122060556255302) (lf 1876195) (lf 1876195)) (lf 3457393)) (node (node (lf 3825475609) (lf 125351037239374) (lf 3825475609) (lf 3825475609)) (node (lf 175925887369248) (lf 6789077440436839301140) (lf 175925887369248) (lf 175925887369248)) (lf 1941733) (lf 8926265422)) (node (node (lf 12148056227) (lf 1022399588314824718) (lf 12148056227) (lf 12148056227)) (node (lf 14698520779) (lf 855780696558796826) (lf 14698520779) (lf 14698520779)) (lf 3162371) (lf 7527109347266800336942))) (node (node (node (lf 1630343) (lf 837769593765707830) (lf 1630343) (lf 1630343)) (node (lf 105015240155279) (lf 124809335062566) (lf 105015240155279) (lf 105015240155279)) (node (lf 999917878962176198) (lf 972881984928546864) (lf 999917878962176198) (lf 999917878962176198)) (lf 3457359)) (node (node (lf 14026940559) (lf 981886981670387770) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091735) (lf 855785093665849356) (lf 105015777091735) (lf 105015777091735)) (lf 108203214782563847118798918) (lf 3441021)) (node (node (lf 10404369013426299748362) (lf 119855089664084) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 97926681079912863791333380) (lf 855785094202720276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13577312604388730732592) (lf 9060614228)) (node (node (lf 127005338427555) (lf 1022413882368851988) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323589) (lf 7674584212968361459744) (lf 130306155323589) (lf 130306155323589)) (lf 3326221) (lf 95665028448302))) (node (node (node (lf 1384593) (lf 100063880265782) (lf 1384593) (lf 1384593)) (node (lf 11879702697) (lf 15235268668) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 999913478834225208) (lf 1794139) (lf 1794139)) (lf 3391835)) (node (node (lf 12013723795) (lf 112158508171340) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 990874390923231246) (lf 12416639157) (lf 12416639157)) (lf 15638257833) (lf 98964972896308)) (node (node (lf 14832279693) (lf 117656066588758) (lf 14832279693) (lf 14832279693)) (node (lf 963880284776317062) (lf 999887088273063958) (lf 963880284776317062) (lf 963880284776317062)) (lf 8389566549) (lf 119855693922394)) (node (node (lf 7046897705) (lf 1022425977131155478) (lf 7046897705) (lf 7046897705)) (node (lf 44535523156041) (lf 990893083829141536) (lf 44535523156041) (lf 44535523156041)) (lf 3522847) (lf 819754093865517108)))) (node (node (node (node (lf 1138821) (lf 918833287546896436) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 1022408385615937568) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 999907979665391648) (lf 5839167571) (lf 5839167571)) (lf 3473719)) (node (node (lf 1207006482650996740) (lf 918836583800078394) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538930286613) (lf 1022435875957178438) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832853197) (lf 972891881472720976) (lf 14832853197) (lf 14832853197)) (lf 3457383)) (node (node (lf 819738705199775878) (lf 1026932873548824652) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8389107765) (lf 122055320633358) (lf 8389107765) (lf 8389107765)) (lf 1859787) (lf 963882476215304197)) (node (node (lf 2617548835) (lf 1022408384273760268) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 999907978994302998) (lf 14027399365) (lf 14027399365)) (lf 1007707) (lf 6862999539014284247086))) (node (node (node (lf 1155205) (lf 981883682330198068) (lf 1155205) (lf 1155205)) (node (lf 129753781928076) (lf 1022424878559035428) (lf 129753781928076) (lf 129753781928076)) (node (lf 48934106488855) (lf 122058542727206) (lf 48934106488855) (lf 48934106488855)) (lf 3424579)) (node (node (lf 2214731791) (lf 102261024522298) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296204436) (lf 7674485122781442850828) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1876069) (lf 122060556337232) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 10805780631) (lf 125352647884878) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 855768601528057876) (lf 13356277955) (lf 13356277955)) (lf 7584210991) (lf 8926396494)) (node (node (lf 8412526037914533249156) (lf 1022408384407977998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 122056125939738) (lf 1679437) (lf 1679437)) (lf 3383707) (lf 8043618181331607306286))) (node (node (node (lf 335897) (lf 7896125297933001785398) (lf 335897) (lf 335897)) (node (lf 131404458745999) (lf 124806381404208) (lf 131404458745999) (lf 131404458745999)) (node (lf 999917328870719638) (lf 122060556075056) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375445)) (node (node (lf 11879587985) (lf 102262903668794) (lf 11879587985) (lf 11879587985)) (node (lf 855785096552530086) (lf 122055186415628) (lf 855785096552530086) (lf 855785096552530086)) (lf 128108608413863) (lf 3383707)) (node (node (lf 14698111115) (lf 8322285652) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 122055723286548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811059) (lf 1035945571099918422)) (node (node (lf 8486322021408760414342) (lf 1022424877485293588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898132676) (lf 7674593220167616217120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195157) (lf 1026916379263664174))) (node (node (node (lf 1646761) (lf 100063075008566) (lf 1646761) (lf 1646761)) (node (lf 3691421747) (lf 15235514428) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 14765506620) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3539291)) (node (node (lf 7748434236364146507923) (lf 1026932871938080844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 833265998702641304) (lf 999883789201260558) (lf 833265998702641304) (lf 833265998702641304)) (lf 909421) (lf 100064484393014)) (node (node (lf 120957017735308) (lf 1026940570130219098) (lf 120957017735308) (lf 120957017735308)) (node (lf 1035945575395639430) (lf 999890386807996438) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7852433461) (lf 8926396512)) (node (node (lf 15637749927) (lf 124809334931478) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434513) (lf 882793492458733600) (lf 62127843434513) (lf 62127843434513)) (lf 3260709) (lf 8486322028001467220020)))) (node (node (node (node (lf 1204359) (lf 98962489589812) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 124807321747488) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 8560226086891635212320) (lf 14430134467) (lf 14430134467)) (lf 3440955)) (node (node (lf 13758505101) (lf 8486421110491804434490) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337364) (lf 124809335406672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287299617) (lf 122060287754328) (lf 53332287299617) (lf 53332287299617)) (lf 3309929)) (node (node (lf 963870385950048390) (lf 7516880974) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 7674737325460087685134) (lf 12819292335) (lf 12819292335)) (lf 1941613) (lf 112159246516300)) (node (node (lf 11476983971) (lf 124807321583628) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 999917874599100438) (lf 15638077641) (lf 15638077641)) (lf 1711436586065756220) (lf 810743596881182766))) (node (node (node (lf 1105927) (lf 98963563479092) (lf 1105927) (lf 1105927)) (node (lf 11142049619144025096206) (lf 1044959919126413348) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 119311441748167) (lf 7674674293757002055728) (lf 119311441748167) (lf 119311441748167)) (lf 3227975)) (node (node (lf 3288473613) (lf 102262903570490) (lf 3288473613) (lf 3288473613)) (node (lf 65424767508503) (lf 999881590043754508) (lf 65424767508503) (lf 65424767508503)) (lf 107598678076771388835266596) (lf 3506547)) (node (node (lf 12416393365) (lf 981902372551442516) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 720657308266528788) (lf 14161600707) (lf 14161600707)) (lf 1958119) (lf 119855693643860)) (node (node (lf 56628540203047) (lf 1022425976594284558) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531386380) (lf 1044939577490210842) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3260681) (lf 837765196524503086))) (node (node (node (lf 1253511) (lf 918834387863830582) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651726) (lf 1044959919931719728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287332425) (lf 122058139205688) (lf 53332287332425) (lf 53332287332425)) (lf 3424599)) (node (node (lf 1543675923) (lf 1035930177198932026) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 1044939576550686732) (lf 855784546461073558) (lf 855784546461073558)) (lf 1071983720075411622) (lf 819754097288069172)) (node (node (lf 10805797005) (lf 8322416724) (lf 10805797005) (lf 10805797005)) (node (lf 1630279) (lf 999913476418306068) (lf 1630279) (lf 1630279)) (lf 2007251) (lf 119853210615813)) (node (node (lf 2751782949) (lf 124809334915092) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 855780696961450016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3162391) (lf 981880382721572910))) (node (node (node (lf 1812045835) (lf 963870384137617462) (lf 1812045835) (lf 1812045835)) (node (lf 12282405043) (lf 114361960783952) (lf 12282405043) (lf 12282405043)) (node (lf 122610379350171) (lf 122058944577596) (lf 122610379350171) (lf 122610379350171)) (lf 3440993)) (node (node (lf 10182981059645083369476) (lf 8043744298613848326220) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104750433446281242) (lf 999887087736193038) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 909387) (lf 102263507501114)) (node (node (lf 2214813711) (lf 125352647884896) (lf 2214813711) (lf 2214813711)) (node (lf 5973286983) (lf 855785094336938006) (lf 5973286983) (lf 5973286983)) (lf 7986798679) (lf 8926494816)) (node (node (lf 12416589993) (lf 1022407285701640218) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418129) (lf 1044923081459990560) (lf 62127843418129) (lf 62127843418129)) (lf 3309863) (lf 837768491972378676))))) (node (node (node (node (node (lf 286727) (lf 8486340042399976734772) (lf 286727) (lf 286727)) (node (lf 3959808043) (lf 1022424877887946778) (lf 3959808043) (lf 3959808043)) (node (lf 14027423944) (lf 120959031050272) (lf 14027423944) (lf 14027423944)) (lf 3506479)) (node (node (lf 13624270987) (lf 1026920777310273590) (lf 13624270987) (lf 13624270987)) (node (lf 12282388643) (lf 1022425980218163268) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 122059749982268) (lf 122610245066907) (lf 122610245066907)) (lf 3391845)) (node (node (lf 3691192343) (lf 981896875395989580) (lf 3691192343) (lf 3691192343)) (node (lf 104466155454618) (lf 855780695753490446) (lf 104466155454618) (lf 104466155454618)) (lf 1958125) (lf 102263507648570)) (node (node (lf 157232310435854) (lf 126452159610982) (lf 157232310435854) (lf 157232310435854)) (node (lf 5973352521) (lf 122055857504278) (lf 5973352521) (lf 5973352521)) (lf 2007225) (lf 125353252061284))) (node (node (node (lf 1597587) (lf 981883680853753908) (lf 1597587) (lf 1597587)) (node (lf 15906250917) (lf 124809335013408) (lf 15906250917) (lf 15906250917)) (node (lf 64327403610181) (lf 1044957170078908448) (lf 64327403610181) (lf 64327403610181)) (lf 3375425)) (node (node (lf 81605370723237347941498886) (lf 981886979388588090) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 124809335472216) (lf 134702591025317) (lf 134702591025317)) (node (lf 1585320401054597152) (lf 999913479773749318) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375473)) (node (node (lf 2214797333) (lf 119853210615886) (lf 2214797333) (lf 2214797333)) (node (lf 3825606689) (lf 122060555796494) (lf 3825606689) (lf 3825606689)) (lf 7315693645) (lf 117656804573262)) (node (node (lf 55528894308389) (lf 124809334849548) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107537483) (lf 999887088541499418) (lf 6107537483) (lf 6107537483)) (lf 1827007) (lf 819750796135940142))) (node (node (node (lf 1171591) (lf 837769591886659638) (lf 1171591) (lf 1171591)) (node (lf 105015240155307) (lf 1022425978204897318) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609976631447) (lf 120958090706992) (lf 122609976631447) (lf 122609976631447)) (lf 3359055)) (node (node (lf 9731956877) (lf 981886979791339578) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 990879888347234316) (lf 101717107957927) (lf 101717107957927)) (lf 9003074083391570215076) (lf 3375485)) (node (node (lf 1269787) (lf 1026940568519524436) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 999887088138846228) (lf 55531042054213) (lf 55531042054213)) (lf 13577312605488510992432) (lf 7516880901)) (node (node (lf 100617059377319) (lf 1022401787740766228) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849541) (lf 6789140497428692369440) (lf 121509793849541) (lf 121509793849541)) (lf 3244301) (lf 918829989817319470))) (node (node (node (lf 1384581) (lf 1026920777310126134) (lf 1384581) (lf 1384581)) (node (lf 7583703081) (lf 1022435875017654328) (lf 7583703081) (lf 7583703081)) (node (lf 14564384969) (lf 122058542874680) (lf 14564384969) (lf 14564384969)) (lf 3277145)) (node (node (lf 12013707411) (lf 112156629123148) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 6124994650483552600078) (lf 3825639465) (lf 3825639465)) (lf 13282128667113555558440) (lf 1026919677798285319)) (node (node (lf 10805747853) (lf 8486529212276024311894) (lf 10805747853) (lf 10805747853)) (node (lf 98531217785703672605851654) (lf 855771900197208086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 134155586912434) (lf 119855693824090)) (node (node (lf 7046766629) (lf 1022408384944848918) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758518798) (lf 828750296393383968) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3408159) (lf 1035923580129165358)))) (node (node (node (node (lf 286739) (lf 918833285667848244) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 124809334964250) (lf 1400995) (lf 1400995)) (node (lf 14027391120) (lf 990899680899006496) (lf 14027391120) (lf 14027391120)) (lf 3359031)) (node (node (lf 1206973497100812292) (lf 1026920778920919094) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6863008549520194945170) (lf 124809469526084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999920078253801626) (lf 14899970108) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359079)) (node (node (lf 5838921751) (lf 1035940071327137868) (lf 5838921751) (lf 5838921751)) (node (lf 4094124085) (lf 999900281875922958) (lf 4094124085) (lf 4094124085)) (lf 1958115) (lf 102263507877946)) (node (node (lf 794657) (lf 1022401787203895308) (lf 794657) (lf 794657)) (node (lf 14027399367) (lf 122058542596118) (lf 14027399367) (lf 14027399367)) (lf 15638143161) (lf 8322416647))) (node (node (node (lf 172037) (lf 963869282746941492) (lf 172037) (lf 172037)) (node (lf 129754184630436) (lf 1022418281489170468) (lf 129754184630436) (lf 129754184630436)) (node (lf 12544308434414017740820) (lf 104464745201702) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3506497)) (node (node (lf 95667109314694) (lf 102262098214970) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098979476296319124) (lf 127558584336488) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1892579) (lf 1044957172629045318) (lf 1892579) (lf 1892579)) (lf 3482023)) (node (node (lf 5972959257) (lf 7516979278) (lf 5972959257) (lf 5972959257)) (node (lf 175925618933792) (lf 855766402504769556) (lf 175925618933792) (lf 175925618933792)) (lf 1941709) (lf 9060483150)) (node (node (lf 15369281699) (lf 1022401787338113038) (lf 15369281699) (lf 15369281699)) (node (lf 13758980235) (lf 999895884634652698) (lf 13758980235) (lf 13758980235)) (lf 3416479) (lf 837765193437495342))) (node (node (node (lf 204817) (lf 837769594571014198) (lf 204817) (lf 204817)) (node (lf 131404458762415) (lf 124809469280294) (lf 131404458762415) (lf 131404458762415)) (node (lf 999917878962176150) (lf 120959031181360) (lf 999917878962176150) (lf 999917878962176150)) (lf 3490127)) (node (node (lf 10805715085) (lf 1026922976333529146) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 990893082486964236) (lf 101717107859607) (lf 101717107859607)) (lf 108203214782563847118798886) (lf 3473789)) (node (node (lf 12550627475) (lf 125351037239380) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311491) (lf 990893083023835156) (lf 125907840311491) (lf 125907840311491)) (lf 958547) (lf 8926494804)) (node (node (lf 127005875364007) (lf 1022418280415428628) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 999889287967440928) (lf 114912724033677) (lf 114912724033677)) (lf 3162383) (lf 95665833754670))) (node (node (node (lf 1646737) (lf 981884780365381686) (lf 1646737) (lf 1646737)) (node (lf 11879702673) (lf 124807723647036) (lf 11879702673) (lf 11879702673)) (node (lf 1558312547387064394) (lf 122060556140600) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3440987)) (node (node (lf 14161207443) (lf 963882476215369804) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 999881590177972238) (lf 12416639129) (lf 12416639129)) (lf 15638241481) (lf 98965107212340)) (node (node (lf 87971266199692) (lf 1026940568519573594) (lf 87971266199692) (lf 87971266199692)) (node (lf 1035937878814244998) (lf 855774099220496406) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8389566517) (lf 125353386082400)) (node (node (lf 11342766245) (lf 1022431474689376278) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 999900283083882528) (lf 53331750412365) (lf 53331750412365)) (lf 3178789) (lf 7896026217641687826484)))) (node (node (node (node (lf 1204357) (lf 918833288352202804) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 1022413883174158368) (lf 12550791339) (lf 12550791339)) (node (lf 6107603027) (lf 7969930276531855818784) (lf 6107603027) (lf 6107603027)) (lf 3309881)) (node (node (lf 1155211) (lf 918836584202731578) (lf 1155211) (lf 1155211)) (node (lf 31339638464533) (lf 124809469542470) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832845004) (lf 120960239255632) (lf 14832845004) (lf 14832845004)) (lf 3506535)) (node (node (lf 963853893275631750) (lf 112158508449868) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911309487) (lf 936853185627815950) (lf 105015911309487) (lf 105015911309487)) (lf 1859755) (lf 963882479369502796)) (node (node (lf 11208532131) (lf 1022413881831981068) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 7969930271034297679894) (lf 14564270277) (lf 14564270277)) (lf 1007675) (lf 7527082325669036064814))) (node (node (node (lf 1220741) (lf 981883683135504436) (lf 1220741) (lf 1220741)) (node (lf 129754184581260) (lf 1022431475628900388) (lf 129754184581260) (lf 129754184581260)) (node (lf 12618104419557713788998) (lf 1044939578295517222) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3227973)) (node (node (lf 3288473615) (lf 1026922976333430842) (lf 3288473615) (lf 3288473615)) (node (lf 1499191) (lf 999877191997177868) (lf 1499191) (lf 1499191)) (node (lf 57731139018789) (lf 1044957173300133968) (lf 57731139018789) (lf 57731139018789)) (lf 3391859)) (node (node (lf 12416393367) (lf 126451354222670) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 6051252713483388846100) (lf 13624713411) (lf 13624713411)) (lf 7449927759) (lf 8926494798)) (node (node (lf 1368103) (lf 1022413881966198798) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 936853186433122330) (lf 44535388872717) (lf 44535388872717)) (lf 3178761) (lf 837765194645454894))) (node (node (node (lf 598057) (lf 918834385984782390) (lf 598057) (lf 598057)) (node (lf 7010555477762724118670) (lf 1022424879364341808) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777753) (lf 104465953161272) (lf 1777753) (lf 1777753)) (lf 3424597)) (node (node (lf 14027071633) (lf 8486529196882861523002) (lf 14027071633) (lf 14027071633)) (node (lf 855785096552530070) (lf 1044912086343712780) (lf 855785096552530070) (lf 855785096552530070)) (lf 131407143297191) (lf 9060335621)) (node (node (lf 14698373275) (lf 125351842578516) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 120959030951956) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 679987) (lf 117656804786262)) (node (node (lf 8486322024707362447494) (lf 1022425976996937748) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8117504253868195217548) (lf 999890387479085088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227925) (lf 95665028497454))) (node (node (node (lf 7379454317793767374980) (lf 100063880314934) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 15235530812) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 14899724348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3318163)) (node (node (lf 1220629) (lf 1035940071327039564) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 855771899660337166) (lf 1531963) (lf 1531963)) (lf 893027) (lf 100064618610742)) (node (node (lf 120956615032972) (lf 1035947769384976474) (lf 120956615032972) (lf 120956615032972)) (node (lf 1646665) (lf 792716001816215574) (lf 1646665) (lf 1646665)) (lf 2007269) (lf 7516979207)) (node (node (lf 11879653541) (lf 124809469149206) (lf 11879653541) (lf 11879653541)) (node (lf 62127843418185) (lf 936836688792485920) (lf 62127843418185) (lf 62127843418185)) (lf 3309861) (lf 819754095744565300)))) (node (node (node (node (lf 1204363) (lf 1026919677798498356) (lf 1204363) (lf 1204363)) (node (lf 11879669925) (lf 1022424878290599968) (lf 11879669925) (lf 11879669925)) (node (lf 14430134419) (lf 990910676015448096) (lf 14430134419) (lf 14430134419)) (lf 3473723)) (node (node (lf 1679501) (lf 918836586081779770) (lf 1679501) (lf 1679501)) (node (lf 101716973740197) (lf 122059750137936) (lf 101716973740197) (lf 101716973740197)) (node (lf 193520556769360) (lf 14899970238) (lf 193520556769360) (lf 193520556769360)) (lf 3342697)) (node (node (lf 1677910037) (lf 8322187342) (lf 1677910037) (lf 1677910037)) (node (lf 105015844192430) (lf 999907978457432078) (lf 105015844192430) (lf 105015844192430)) (lf 7584194661) (lf 112159112527948)) (node (node (lf 12013854883) (lf 1022424876948422668) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 122060555862038) (lf 15638143177) (lf 15638143177)) (lf 1711436586065690684) (lf 810743598760230958))) (node (node (node (lf 122887) (lf 98964368785460) (lf 122887) (lf 122887)) (node (lf 11142328842871013457958) (lf 1022413883576811558) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 119311441748119) (lf 999900284157624368) (lf 119311441748119) (lf 119311441748119)) (lf 3293511)) (node (node (lf 5435957261) (lf 8412679170193105797178) (lf 5435957261) (lf 5435957261)) (node (lf 11437233557518980268054) (lf 6493974566855176880140) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 128108474179749) (lf 3252619)) (node (node (lf 14563877013) (lf 117654187327572) (lf 14563877013) (lf 14563877013)) (node (lf 14161633475) (lf 855771900062990356) (lf 14161633475) (lf 14161633475)) (lf 16040911023) (lf 8926265428)) (node (node (lf 88858040197222780681601030) (lf 936826794463068174) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124496039062568972) (lf 7969930273233320935450) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3293449) (lf 918829986730311726))) (node (node (node (lf 1384583) (lf 100061195911222) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715618958) (lf 124806918275128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287332377) (lf 1044936275599523896) (lf 53332287332377) (lf 53332287332377)) (lf 3473751)) (node (node (lf 1812111379) (lf 102262903799866) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 999913475881435148) (lf 1515577) (lf 1515577)) (lf 1908841) (lf 837768495797583924)) (node (node (lf 14832378011) (lf 981902374027870294) (lf 14832378011) (lf 14832378011)) (node (lf 56630687899719) (lf 855768601662275606) (lf 56630687899719) (lf 56630687899719)) (lf 2007219) (lf 119855693693018)) (node (node (lf 3288670247) (lf 1044959918052671508) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898083468) (lf 7674638256163890004000) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3211543) (lf 981880384600621102))) (node (node (node (lf 9597722763) (lf 981884780768084022) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 124808529952848) (lf 12550840499) (lf 12550840499)) (node (lf 121510733439179) (lf 1044942872669356092) (lf 121510733439179) (lf 121510733439179)) (lf 3473761)) (node (node (lf 12147925139) (lf 963882476886474828) (lf 12147925139) (lf 12147925139)) (node (lf 11585104750433446215706) (lf 999889286759481358) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 909355) (lf 102263641718842)) (node (node (lf 2214780943) (lf 126451354222688) (lf 2214780943) (lf 2214780943)) (node (lf 7047028807) (lf 999900282412793878) (lf 7047028807) (lf 7047028807)) (lf 7986798647) (lf 8322285575)) (node (node (lf 15637815465) (lf 1022408385213284378) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192721) (lf 882809991307231264) (lf 62128917192721) (lf 62128917192721)) (lf 3359023) (lf 837768492375031860))))))
set_option maxRecDepth 524288 in
private def p21387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ba238c59508e111d62ca8474897712a425d44bd895212f26b4c0471b8134860248d209aab011c6b44d4d8a5e355268ac0371a2934460268d109a8f01246a641d1809607420e9c04b03a5075602581d483b3012c0ec4371809a0dc21bac04d06e90dbe026836e86db01341b64373809a0dca0ebc04b03ad068e25981a2868312c41a040af808e02ba26ec4af09b9045e02481168233012408c411d8092047208dc049023502b602380ac8153011c05440ab808e02aa081c037020504560248114898712b426144c5895a131226dc4af09b5136625784d8836b00e40da435580760d521a9c03b06a50d6601d835886af00ec1ab435b80760d6a263c4ad098d1a860238dc28b5b012c6a345058d421412009c5ad002537360548085010e146a6e5c37109620cf42b34dc98a2e087410d85671b8f107420f802a9b8b145c6e24465825600cc2324dc58a2a023469f4dc3819a370604380aa9b7f011c025825a9b7736ec02684529b7b0e941f783e49b77114c227833d06dd2d665ae8ae307c22d625d2cc0115ee0f846014b6b8092012c16e4afb974a2dac0c08afa9ad712ac29c857f1b751b266b586c89b7706f42674db98c0608fa6dbc56b0a4a166e2c9859a9b6b0ea46634db3840e349a2cec5930b39333e1038cce8c9b1abc3264db1831e0caa6d7c037006a005c00a817902de11f40ac4dad8da618c41944465885211926d5c43d0acd36a614785669b4b15e46d24d739ae609d417082c09b4f181430f4da5806e00e413e8da48bff1b542ff4da585da0ac26d1c1dd14a136666cc80589b4301646cc80949b3f337c313466b8cd61b5433c849e8d271a4c360864a8d171abc34545bb8d7e16ec02c4d8b80b2362c0d446898d121b043664d9d826e01da6c8c24903a5177636185dc8d8b05046c846b78d961adc2ac446588ca03ec33185d58d8a1752232c38308c9366e02c808f1b3317142dc4d9784ee09e43fc46138d82184a35cc6c10d721562332c6bf0cc9173e36185ce9b2b15f421b8d2d0999171636285c49b27050c6c8c0d500ed363e06b8076900b0c5418888049b1b01640d58d8b8be216e22f9c6bf0be536260a280769b0f331c2b684f90b3111de17f862308ed361624785110b55360e6b384910a36108c21082131b03083c0154d7f81ae064c039840e9afb0a341458d409af7165413c814b19ae11c4311c6230c6619d26bcc4a3081b10343354d7781aa064a32ec6c10cb9193e341864e9aeb18cc3114d738c2a1a5635786949ae319ec2504d6f99be1b1a693c5971a4d338e2cb814b198a0bf42818ce29adb165c0a584728b6b19ac0c785b50cf2128a6b5c6cb0cf516be36485af0cf6353a323c6d50c8d34be2558d2e9ad3032c0554d678a2a15842484d6586c613326b1c4e10a8d35861cc8076998733041858cc305160a346a245e38d86178a2dec5bd00b1330628c821b043a3302350c6a10d96192230bc6770c2d1a8e35185049a871594145828d1a86124a6afc48d0aca0c326aec5af0d91356e1f885489ab3350428d4d57863615042d54d538a5e354a6aac2111aa7027c1194d518daa19aa6a7c18f09451a0636486cb0c5116c62d886809a9b03ac08e4d4b88b210e26a4c66b0b6a1a9c2a444d1895613426a3c4af0966074a339c5b10ce519b6365866c9a8b0ecc6a1c3b1005535061d783ab005534a62978d289a7f12c4259802a9a7b1b3c321c6af0c8534ee2a38d398d921b2c3544d378a5e33ea69ac21704b934ce256852d19f5182604f82308b6716cc30446038c0634c63608692999333242824d2f86c61342696c6950d5e197a695c0d104e134a604f82349a4f09e417d4d258a060f92691c20704f20c02690c1390229347e20a84369a3b2f745bc817b1759346e1038265047d346633586d50d8d181635786049a2f02bc056801f00d6045a68ac0e3020516f635285bc9a270a242b380ef05ad344619a836e9a1f00e40f7819703690ad616682f485570aac2af82b49a1b012c0f8824903a1342e20d848c9a1303a407385669a0f09fc1824d0584fa0b5a681c56508992f966818bdb03da2f92681c1e903d62fc226bc4af09ae146a680c579055d0cee026833a99ff30041bf8c0a99fb07c40f7822e982333f4608838118390cee19d836c99fb0e241c28c0c99f7084428d4cf98596092418f4cf7809607cc03b4cf58a820c7a679c20d0a5e0eb428d4cf1809a0e4c03b4cef895e159a676c2f519d715e41594ce982b60aca2f8c6c50be118ee0f7863a99cf05040c9463b8096065c0ea4001801a000c000805906ca16dc361863a8c37186c36585e68b43164c30c847305fa19ac2a885b50d8e168230cc5930c3218842da85b10d8e19cc23884730a9e13e42d04ce5814a0612671c55708e91ad667185a10d8e16d430c86b505f614042ac4ce389ee13ec2ac82fb0d721b0430e4ce180d611aa66fc6d50c31103636a8678880f101c037840c997f32fc2494cdd87de128a66dc2e1065519563358417069216d432a842c99b3116424f44c1895a1302318c5b30c61335e0a5830099ab043c0c14cd384220c2a666c2fd0aa23332668c6cb0c35333e13b82fa999b0bfc27d859a999708441844cc98d961a82663c595082e11ba662c59502960bfa661c4910aca0c2a660c491197f1084211802a997b12bc29f81cf09b932ee1d2836307c5) (ReplayFast.packedGroup 6 0x39b446c4e339c96234c45d818f1ae238ca725c14b1cb138ce0c784a10946336c1c38e33029622ec45788090ada166427d85251c96236413181b31c8e34a410687ba9c67396459a88091c6615b4297809f041a166411a85250366236215cc46d0b4e3a2c15c4e7985da39e2745c2851c493a260a58e809d0f043c1614e37862238da742c8af07de227a741c51306193a0618886ae9c67105c2b68e3311a624bc3f083110752081c23b4e33831e167418888af1c661eea72cc3111cb1396e23682b9130624ec72d87e89cff140c1804e7d82963992728ce51127539ee189869e9cf309f46804e778aee131a73ac5a704c139ce14381d29ce3081c3524e6f89f6166a736c57b036639ae13e82ed055939a6106825c9ccf02ec04a44f789ee052c45d8db5115d399620b84709cc70d2425e4e6183660aca15cc7f70b46169c15c4815902a0fbc4114b358306041c08584610cc6175407e8e5f174605a459a4e5f82c6057c59f42b9892e0ae40c78953125e15b46da86730da2167418a82111a0e20f215cc2b90ddb051c66542b989ee0ae433a82170bda18c40c28cdb014209840258deb1a0e158c146828b0dda39766a08d3699b70c5466d473383ee09c22acc3a90a760fa215cc4f70572397227bc47108e6105c1d4891c8573164c33a86731aa217b431886d10cf2060c0c284a309420104083838701721ccc71987d71a9a15b420b82630b320cbc27b82bd05721562399c3b50e66100c6a6865104c616ec171832e9cbb24bc71987e09cb7063c7194de58af6379272cc2791c6d395e6e4830a9cab14a44884e5380fe00aa725c51d0a4a392c46c809f036608da728cdb512b9393e09981149c9b06cc2614e4b89f213ec13c814b0602188c6b64e498ade1672723c0a50a760902722c14b04f235ea721c17b171539061318d4c9c0f029429d8dbc8873381c21c4df9821e16046a5c4151a9535ee6bd84710a0237e271fc7e911be25741038e3d882e35ea71dc519046538e613c82fc9c6f186417e4e358272046a719c3a9014a11cc0c285ed0ce938c60f981d69c5f01ac2084e2b84fe0aba441c3eb094521ee5ce817f1649216e09a81148fef216c441889310f61fdc647485b9106224c43a8889092a216c2b687f70b3a1b442d8818f09460fbc4354def836614b4263488390ea220c715889311121aec33d8e2d10b6063c25183eb1bdd38b62b68e2c9bdf105c2b68def0d8e354423783a31c2538b629485990d8e35443624e2b90ea224c441856d092e37bc3638d511b6a21aa714c1571985389e2b6859c9b2b0eb4709487b912621ec6ca4e2584220c12711c3ad092a1242710c27f0acd21ee24c887b1112063c3fb88751c3f15b422c8e1d8b3a386e36484a09c3314942b585989b2b36544494e17810a02ba6cac8831112365443a4dd78422341a6cac18f1ae221ec6ca8dd710d5385619c83529c2714bc04f83da9c23137c1ae84d89c1f09dc1898e0a9c1b0cd41b6449f9ba20fbc24f86d09c17166c704cd6f05f9381e33085589c0b14f41c8839f09b1380e0fa81d09c0304f417a4dff8af20bd26fec56d1ba137ee1a5862500b10d462958351098137e633985589bef020c0544df581d6213609b81148fef0c5418887f7109a37ce0ab8df184fe334a6b8c4590d7635c26ebc6731aa21b4433c84a307de216c6eb8def8a5e16742cc8311062a149442687f7111a027c10881b3046937b60fe82f49bd7085c1824de99bc611ca6f3c083015d32ee2938cba9bcb06cc1564de39a32166a35dc66d1aba1aea6f0c34908b210542b8842c9bbf17742db4ddd841a146a6edc0831aa9376604180aa9baf15b443a4dd5895a08346e9c52d0a35374629485989b9f34642ce46a387de1a8a6e6c0cd0159370e0be84a2893f16c424f4dc1883236861d3846e9b2b12644358db5110536460c784a09b0f07fc2794d65875211ba68bc42d0c7219ba66bc0eb0229333e1d38472999b106c2454cbb869212a236ac2070601043606580ac8213042408686cb802616da362c3a7198d1b0e0168da088ef165c23b46c18b261ad235fc0471b991af62558d948d77164c6c346af8b263332356c57d1ac91a962cb8cd68d4714dc65d469f8b2e333a347c04b1b211a1e0fe86c4856b04dc15a44b98092345a17fc59705fd12a625484b881f300bc07c44cd895613320d5c031035506a601881a8869b00cc1a6434b80660d2a049c02d0125023e016808e812300b40484095805a0252088c0410221029e01f80a68383010c0e041c38086070a0dfc043037d071602181c481fb00bc07e40fb805e03ea1b3c04506cd0da6022836886cb01141b244cf8956133a341c6cb0d0d196636a868e8c7b1b5432c460f8daa183a2f2c6d50bc917d635285f48b931a942e446378d7e18da2ebc6bf0bad18ce35f863c8bdb18cc2f646618d061982322c6830c8917ae34185ea8d3b1abc35146578d5e1ab2199c6c106651836360860c8c731b0432b46258c4a18e233bc6250d3d19a631286688ca7189432946418c4a190231ac6770d39182e33b860a8bfb19dc2fe45f78cee17da009c6c3002517e636185f88ab31af42ac45c18d761562199c635066501662e080588b7f16fc02c45b98b7201622dbc5b700b10bee2cb82fa8603165c18042fd8b2e0bf22ccc5930b31167e2c9859e88e71654239446f8b2a)) (q (ReplayFast.packedGroup 6 0x11402089ec9e7f04dc79ec561095e12c41b784509e77289c54e849d154d3ce625684b303f606d279bca1f0852289279ac41908e13cce25684b106ad18d631a85be9e6308ec1354d738afe35ac0de8d729e5f0f2c1ca835480bf12b4257806100be13ca796ca2f096e298a75ac0d31d693ca60a2807703fa3ca2795cd0f04b13ca60fc82309e4f074c16c4f2583f206d24fbca97155210d44fb4f2383e2074a790c4ad095e3c7e039807109e53c7633a8d7505f93c6e1ce8f1981b2103a78bc15502a200aa726c57b1c993c5629684c08813035c2044f13866a0d5a788cec302293c3e0f981d49a2b04cc68a4f0d836a343c0fd84da9e170a2c10d83049e13137470184d88f7f0fe41f987be9e0f14ac1a784c69e0b14bc11a4f0381a203641ec4f018b0e159a661c157092a330a77fc0c91bed350e2b28d429dfb146410d821d197d3bee20c84749df30c642d54ef7875a122a356c4ab0d593bd609a81169de7159423c848719820c32778c5991a323592335c66b1ac9370e1f983a90a6614842cc86cf0d8e1b443268d510b620f946e1847289c7079c2714eef893216aa776c10f16d93bae09b811a9dd31b3c32b85449a87124c1d98d429dcf106c2264ee58a5a08ca771c28506091a3634586708c8b19143464ee189d2164276fc14b1c6d3b761b186bc9db7367c1944ed984fa159a76bc4df04c6151a76ac19703a13b4e0d9852d045d3b4634186a89d9f035c0c94ecd850603fc1574ecb846e08cc0d6821300553b261768d049d8f15bc189859a9c9b14b47264ec58ada166208cc1191d8703bc07685669d8314fc12c4ebb9d7616da75fc5070a220f621efc4dd09e50f5e1ef850b07ad3af6140828705e9176e145821b061503ee1bc833101f6176c1a54ebb8bf206fc11c80a88c170a9408145e18c821782272c53d0b5509ae2df860b04d5138e0218031032a138c0e085f90bde16dc27281aa9d730d2c312c6250b993ade06c84109d6b0f442084eb381a6103a758c07500e211aa719c0711c653abe0a181929b2b12546ca4ead87260dca6eec52f1bb93aae03981928bb718942ed4d8d99be189c19544e38062138c2708d8c9d5301d4036840e9d4b03541388071032534ee2908d3a9d430dfc2dd4e9b81b2103c74cc07504e11a0666d86811ac314842b78cff862a166a5ffc27d05a92bde29f81cf09b5172e32b862c8b83142c28c822e89a704ac06e84350221132629783dc87871a542e0408586ee0f0c6058cff070a2ffc19a808506d912fe0788566810b02146028441181112d60cd81b4881703e4005808e879f15dc26142c98592159a1e6c5f70b950f0e0428589180902161c38c03010a033457b8ea5081502167548b6707062ffc1be8c01066a01341c38c030716302c74d8377143a35840fa81fb040207fc5e98bcb17d22f740ca82bb1d320ed41e783c3079a2b0c25a8af706de134c042851a896b014c02b823b00f63aac0df440b8716302c1c18bff06fa300419a837706aa12fc5e584b5070e300c02b836f0816132426a80d917a62f740ca823b03823a840d54eab812217142fd4ea986fa30041bb838317fe0cd4604844b06d93a9e2ea80fa9d373a6c602838317fe0df4600833506ee0d4c74d8c051d4b0e0c5ff838718060f2c6034085810a02aa751c1c31d4317e42f74e9f8a5a146c11184c29d3711a41bb8e9b18063a76035840e9d370ddc1bd8381180238345ff4e99866a0d4a74bc07b014d3a5603f80c701553a4e2b182d89d2307dc0da4d3b9a76166213ac27505c20a6a747c0d519cd358601d8d609d1b106c22748c191820c444b54e898d1212a20e2c1df038939c61c38aa29cdb0b3408d4e63840e090272ec07f0151396e0ca81a88c37081c672861b05fd39662c0810f030e0f8421d4dc9850a37226a5c1350235257e06480ac9213060457b429d8c1a0a72009c01308fa20d62d38cca8d0b0fbc4814013802625c40c786850b4e3a2c4af87f7021e332c0af8d4716cd0af622c82bd1a951a1600989790b4e1a1474587f68d0b004c4b885a70b46063c4848ccb1c4a1a140af855f0aca18c441a4e51842e341a41accdb143a388441a4909802612643b3876b12e224a40c784a3199638941f7814f0ac60a2c72e89089c8b11642504e3f8a4e398a71bc277061e0bf2719c06b04e1372618b821706192cd61d383be8ddb16f4376478b821e160472546ed8cce118231ecdc9060913de14283171bd5109e0a58e36866714a42cf432f81d6045a15cc28506323892009c2b90026394215ec4a10c7a19e215cc2b9002613da12ec14719a5004e33a85ed1aea18c42d185a71c66260c0c786ed11be052c0c281830142041400987f704ba098c73487e91ce209cc13b82d705da210a12ec32d065e0c3c16f8d051085004e6a886791c66260c0c784a10cea17b437688df0296060c09284a3030a02e40508d750b4e0e1c3c5878f0b4618c433785951c7e09e4085810f041a097417e830104c60c3c28085030416082449d832f166a0f8417182bd082e16dc7228013084e0cca725c2e104ea0b0a376c5a71d16169c37687f71c66260c0c785a70b4619d431885ed030a396c050821704ba341c131884305c20cba719c6751aea19cc368846d1d120ae42d38d510cf218c42f686710c0a125c7258e330fed392e45d856d0b3a166418a85251012) (q (ReplayFast.packedGroup 6 0xfc42a246038afa1ae2267c23f0c06133a76dc20704ca3b6c17d4fdb85023f6a80dc53d09b540660728102a02f008c7f2501585660cda7edc20f1fb5404e285851904690d4e19c83528793083419b852f041a12b46f781b307910cde256852d1bde0cdc1a950119d2a05d230ac61502b1403e01c8035045940360418e9502b203940bc500b8a820c742d543539bde39341cc8352922b148c28f89149cc3009c0ac457b8af63982804c1610469401e0d68234a00b0584152822ca00703ac7d65001912609943d54fff86462c565c3817f16292dfe5f78b0f961e2dfa7fec417075211d26adc5331ab53fee583817f16f13bf618d82170611350e77e8d4306153fe620b83a708e93fde62b8c3b064a2fa27facfad022a04041574337866e146a7f9c5350a8d3fc619b83528987130c262838d066a14ac1a94635871218d27f7c13f02053fb6026836b0055196632c86a69fd704e408b4ec1839e3b027f4c41708e93f9e19f84249abf357c28c848e9fcb09646aa82609dc73b8c28985aa8c2b008c21244d18d2a1342160c20704f206f4160823f0c0a18526dcc4df0a8d351629c82651b7112ee292856b09750a0e2b282831a8a124a7dfc5351f7d3f8e7ef8f17091a123c2118fe1876600aa7efc4210762122a264c3ad013e13227eec029067a3c227edc1ad03453f667ec856509153f66247848b0aba108415681ad1e2d3f567ea859a9b7306f46dc8fd29faf0c441038db71fab35bc6934cbd997a2bdc782c39306d9358e1328d629d2314bc7828e91046537a61d38de88d07147c27086831fa539ee7638d6f1cf53f4e2708d6a821301040844eb58a123ad2230c12b08c1024e0ee80929eff078c7bf42a1827a0a8274fc4ad1d3d372e0268dca9e0f0c3c7834fbf8a423efa784c53d1e11038609280e09b1f01246c74f8382523e0a7e8c0bd01213e2e05c8f8a9ecb07747b24637872618da154c1f905513e4e0998f929cb7077472d4f6b8a123daa305c13d0c152ffe1768bfe8d5b14dc3564e9781663a5a736c1371cd91a3e0f8868e9a47165c6914ed583de3b52789c38d1e253f3e1cb8f329bdf15ec6f74d11871a34427e6c30f04ca3c1a587c17f161d36b618a82651b5a35827e3c2831f8d35f66a08d7d029e0c2a7e5c9530a4225521e4cddd079208c27e4c6051c8d360604f84ad075a360c1ee851b02a205541a78d809e0f3b6c7c242b38af606cc6948f070426083c015828301fe0aca7d2c3ad092a123a6c4c1fd1b1118961a98fa506ad038621a80e102210d3602081250b7506ae0f184b7032a06aa02bc05700a20254312834c8c6f13541b7434b819a3762004c0330c6e16ec004834a8117032c6fb40898116022428d4fc7850200aa7e2c529074e0ee26c7c1351b1d33ee6698cfb02a6053c69f46bf81961afa7e1c3a507713f0669c85489f7f09942a3425f871e0dba12bc25f0a26095a120c53504813ef62748af69f7706bc0d144bd8d9e1a2c25e4fb9819237627dbc41b0932122a7dac55f05ad3ece2908ec69f63084c0464ca9964a32cc1f08ca88d7b0d8c27086bc8bc7178c2e94faf8896045a7d6c137059a04527d5c5c51f2d18d631a84e6897f03cc25f4fa780f63e9a7d4c07100da064a7d3c0b301213e9629584c29f470e4403b46678b7a199c2314fa1876a0242753c5851d8508de00f80aa845b08b428682368447088c28d45e1822217841b4446188c23a9c3314f9f87320d5a7cecf1503693e6e19a838d06a53e661cb846a9f1302fc7c44f9780fa02421b2c37b06c93e56761811685a70b4c2b34f9381c6045a162c2c50acd3a860228ea09f23005c00e8076854f066c147429f854e0a7c2b3440b8b8a102a7c0cec31f0110261cd84089f1f0e7420842a9853e06d2150c10305420aa42b34f8d88860cba7c5c07b1f130edc048432f82720cba7c3c39b08213e16187869e879b0ce41ac409381260f3472d4f8381be0a5c07c4f818272110c08b4f7f80860dfc26585bf038717f40e14f7d805200941ab807302053dee037806d06ae3de601481b481df111c07781169eef03ac6904ce180de3382706c38d1c19297e5308a6c8d0712ec341869094ab33f434782d703a9294e5298a55064e297a558c9a3093a2692529c323064a294a530c32314c1293e55884cb149d3dd60418d3e9ee7283424e8a0a9ed7145c7b54f7185da3c927b7c04900963a4a517c0cb04e2093412582d48cd7105c33549cf94ca127453349cb939628bc52f8299139d3db605a89c09ed708d47ad82329ed3150c5114f67876e02fc04a4f59852a04a407c4f5781ea34fa6d1cf5715220e045514a3d9eb2368c51e4f658532396a7b1c12f024e276a7b0c2cf03a9031e0638e5c9ebf02ec7aec07d011d3d6e25684b31d2128c606280b71381274615d87ec939728c44e88293139528c614a8297146129ce538849d14e53d660f381e314593d5e1c4838515113d560ca8d8a9ea70edc3614f518176030c4d14f4f8b7616e42e3840b8baa102a7a6c3d306b13d2e0658f3f849a09c2798c2a51e493ca6551849d15553ad60268517095e12c41c783711d6a08d4119803903f203647948f3f00ed2aa62a18f30947f28fc52e81df14a128fe0f581e3147d28a65148aa1954212745544f4993b612744ec4f4781be11927a2c37b0b713c9625684b31e493d0e25b8a1e9e83) (ReplayFast.packedGroup 6 0x153c6e850e780c2017423550e586c61c22731c53d1cc5172e13285cb20b1438e024804d08a9130e2bb84e90985393e0718e4e9f4701347d150e182ae332a846c1b721193f2663d8b530852322a121c18f19b508f612184ff047911de36a83a9040e052c23b8475064a3f24338504f858635d419182fc847f14e411f4b1b82fa2c6a826c38f06e134be2be8d2e8c0715e428a83b30c053e3e82684929b4f15e420d8499209e41da1e0c0d31f1d0eee1e084f907751a266fe86891c7d0a2e290859a847f36cc0de8da7047d086e145821b0619437e5888bf302fe2e02697c5371a5d43761d4847299fb020401544c38a7a130c83145cb8b960cb2261c4c309b5075e67e81d6800f001c0d44ea3832a3a8c72d4f5580863d52868c14b21a1166629283ef0b3118262978608a1b7063c36ac14b075233942f3866d19a211d42ab86d4a1b3169c61150d787260dba322c5270c8a32ea86ac5251c3942de85b8cbaa1a7128c3648e18a16f1a246fe46458c8a42da868c4710aae109a755c06f1d5510be20b8349085d134608281b709a210ea69ec51f069234f46fe50cb8d92391221cc41508b210e246ec45911b933661f98ec50d92336221cc59704f2043c2c08438a177432c6e84d3d9a7a40aa840d0811d89407e65d86890b353bc627090b09c3b105c7784e1b8a423b1246ec18f0622387246bcff91a3237f2468c55f203d23260c78e44917341747df48ad8622063c70d8e26913b42ec33f48838d9e195c7df48078832052c23a47098e122372385c6c50d1a38fa384c8d111721c2471386d10b62063c868889d0e1623244418d948e1722e471386c71aa222b2384c8d1031e22e4868889d0e121c2c18a88070566235c70c86c71aa2434c46488ad9b6a22b2869c5251b2a0fac2cc50d1917237f436885b1115a234466ec18f19b9356e1328d5aa19f0fac6ca50cd8ade370a2ccc56b0b321b2425150cb9a724162864c08302b1431e132832c9b5b0b846d64f5583ba3d526c4c3970076011c0658d88a18b040c0b74d658832359225dc4bb0d123862861cd991ebd430632b861e9cdf0c446688d5d1cde349a85fd079197938fe2b88e3e997715c465d49158a422452154c19b05513aee0218ebaa17b1f6c3f383630f9d42ee3268e0689873b5426150b7869242da842d00f092a421285cc6cf0c8642de1f78fc2a16b148470550b38a660fcc2a250b18a621512857c64f0c0d42b604f822ca157159c22a8d0302723c42854c20705f5356e2918d5a9c130c44704859ca14f0c3c14d4355866a0d5273fccd10cda39fa2a9c5531b4142961f985489daf0fcc48b4ed39c9a3b5c7694e7f9cfe11d2474c3f307f223a2851c3f9101942860878960844f14fc26d421f843e089c28d509f81ca3fba772c2111dc942761d684951fb115660528558a13714fc26c5093803a424a6bdc2790b2a052c6bd4d6f85f635bc2cd509987e2249a84bc16d045942168428d8097eb04746a38bf4a12b14842cc509380ba040a14ec29d0d9942461d285451c220f8a32fcec302391346268865ea11f33446ae8e6f05f53b9e24c8ee6a11b02841304cc5829633143108d750ce61b4c2cd84f91fd13bde289823285ab125477b41cb83960b52845c56520460ec42494fe1869e0d02245cfdf1fc2122a844c1550766124a843c1cb1fc942162898d528aab09dc2aa5083875a3eda264c4950991420668c8e64a0ff05cc0bc808102b141f606480aaa0f7244c49883f11305207640e8812a0f312648055023850e408a40ec83d07e2207283bc41b0932124a490c3f1124141d67fd8bdca0e741cc401831511a941ce188830f107d41c61cc8f329df30eb424a8fb69d3301bc74c46b78a8233ca280ccd10b2e0c3c13b85010d6d2dae1428ef906322dac779506f84fe419258ccb19171a05fc603506d841a354a23bc3a9029611da835c27f042233ec69481ad1af9183e3078626a0d3063c1964089897e02240ac5067841a34a2832c31b1bd50bae13e810105d60aba831c53d09b139f66c8867b0cda39f27f9c2651fe541861cb835aa0bf195c33f505d8d521a9c3598cd10bfe0bfe31882fea0b3099482c505b82963fe282cc5350a91352613285351a912fd62118e2295832b045fb83b717e9415e0cb8230a0ab04f4081505382ae05d2828c113083e03d235ac3110b2609e42c086b4a09f0a0c826c5150acd1b0613c856d0d81199e1c5866685070a0414146039f8e159a2aac56d0b26105430145018a02155417d46c1882a1b02825c52f013e09d419481a504c608c2824c57905da1642823c55d0b2141160878b84a0870d247e14e878b023a1a820c3830ccd40fe0d28274a07b157c2c8503b85c20ca281cc181164d1b062c086c090d314cc434503799be35441888ce29cc7012c02684dc8d97146411842ff84ca14d417f86cb1cc5074e0cb81d2a06b0c9c6035033805e00cc2174e83850a0c647418ef89dc70c6477150319dbe18843398ffd82963ff2817c5330a8d180e2558602a05b188c71b4da9804e00a46d4502b87e23f0a814c3b307623f1c01581ad055939ae2bc8e6a85ff081c17f4c1f8852307a34ec4ab0a6e1a72813c41b0acd40966a88cdf19c5408e144802a8d9705f4196434788ea140c17f4345868e0d14365501d8a664072810c35707ad407e0e782d497fb0c841938bfca03b)))) (q (q (ReplayFast.packedGroup 6 0x3e42ec85f501ee3d6c51a84af096629ec3478e5b14890d7e0698a6301ae0d7c2f78a45223a43e41b7c13503250d7e52b80d32256298a11bc0d314c6076e14a8a6e838b034c07b85630ab607140ed82b11ed5076e0e280d301ee145c2848f5b046507160e2815d143d0716069912f14c5051625684af03b607b4548839d09e5034e11b80d3143e440c52b40d3846e295c06981c5028a17140ae899f017a023c03d834b137508de06981450baa08dc4cf80350102089451a8a6f0532057450f812701f2036c06e8d3f009227aa11bc35f046e05147478a1f024e102a1afc1c501b2034c0598dd91375077e1268df681a7077c50f81450b8a281c069899f06be3a3c52b435f817a3d7211bc2911e4a28d414c8a6e83bf281c069899f028a17147af40d3940e077c0698a6f01be05142ea80f905220a647928a3481a705040e280d3006a05142f8812b023e2a2c4f5839b19ee363c52281f9046d077e50f8a071d2a163a0e2c1450be200bc0e28a4500860b741b78a5703be134c50f81270ba208e411d89bb018e177c26981c5148a0dbc52b81df00860d7c01790c28bbf0dbc52b81c5148a00bc02181450be20b740ef84d3143e049c2e8823b137608e46f345d19512177c1af826a8b1f05f44dd44d3828a17c40e28a4505ba1714269899f02d62a32269cf5d140e057c546436f828a17c40e28a4505ba171426989bb06de267c03d808e86df08941b744d3838a29140a285f105ba08dc02381450b8a00e479282250522267c2058f5d023e281c7ba89ea86df05142f881c5046e291216eca89018a02fc52b899f044a08de5378f65146905160a281c5a2160b2c53d4145828a267c01a8a45038a27ac08f82dd005e010c11b85b901ee15842b18a7b226a295c06080b7143e26ec023807f02ba3d5a11bc4af09620ddc11b858f15220dfc883423786ee158c257855b09a62a2a0a2ca45038a27ac08f82dd008600bc2b184af0ab60dbc11b8073028a05045458a1f017616e4269c37d1e7a448a1b7c0b10b720d7c06680d722710d7e8868a88846f071489b89ea838b07142e8813714f617ec11b8a5706de134c4cf835f13760934054801f0229134e11b8a5703fa04dc0e280f70ac60894676435f8ba229ec2fd823714ae134c1bb8137038a2914021802f0166046c2338a8b02560d7a269c36f03fa3e421b7c4af096201bc06580d901a226ec544899f1d2e0f848834237826e07145228043005e143c28b84af0962098c0ef84d304b6045400f8e5d046e01bc06480cd06de287c5448a87024e3d1211bc137038a145c287826309a6096c11b81149cbb02c405544d389a602c405e80b7133e39744dd44d3948a00bc2c58a911f06134c89945fb826e07145228043005e08e42fd8a5703be08ec4dd8115003e02a405880c9019a287c54481270b7244361c38da30b1e2a2a2fdc23903fa2914017858b221a16341388a91151602c409591328bbf150c89844d382561634545435f85ba16e20e2c1c5059a29ea16ec1e32261071615b8a45008617ec2ef802f0ac612bc2ad89eb05ba047c06e8111086244d452b81df09a644dc03780b12236372c2dc89bb150e08ec1af81c4a26f44dc0c99139937605fc50f44d3823e037408884310ac612bc2ad8073028a372c54584d3150d446e2b184af0ab601bc05880cd1b96446c2dc51378326287c0bd8dd9140d44d689a89bb049a043289ac17f1d1e287a899c04303c616e2898c58b152117be2f78d7705be156c894c1430b2117be06a85ef047207fc138511b95120dec543510d895a12bc1bb8f831b0e2a427c1c377221a0dfc222c445150d3d6e2b1855b055e3d6a2f7c1e1225228d40ca912f0bde287c2fc911b037e27ac170913101c603ac4ea8a071f0617642fa8e5aa2630adc15d885b13d517be2f79129146a396c1498a6ea25f0c8c537512d849a3972894d12914ae44ae1908a6ea2530b7c2b1855b1eb629bc1578323143e449e09d8d76a24b0c9c52b51239b962a1a88dc1e1057606fa4dbc0b5018226da87fc5170a1243fa4d6d11b02f605f44d651218a6234ea88fc39106dd447625784b303e2075288dc9e3030226c288cc037096612c404180e5005507d625784b303ea07524f6c9e713f2132c4f642c18afe14e4160511780e601d417a5113a2262a4a888d111144139c6738838b07122a6a738ce711555445628b8d289e5f12b42588f2ea2272a8c2658a48a22328542658a2aa21f0ed41ac44bd8a4a15ac25e8e18a21b0e141c58a8aa21712bc2598f0ea21312bc258836ea20f0dbc5435105933e2694214898a9e6f3cdc4e4501f8a2e142411a4fad8ae2407a7c8c1371f223eb2881c32514dd407e292901e942327e40bd8a10a203145c284823093c327844d7817f13f543fe04b8234888b12bc258844506e128b651684b7148943f62848517045d3d0e1ca8f3294e73d0c5094a1b94e6286a6b3c4b30962359a14dc27706260a6a87dc06f00da13ca6b3cf171acd43e628b85630a1212bc25990f894a7294c50d8a190642285a7b4ca2b1ed2285a67dc50f0a2a158c2848cfaa1f3295474950f7947612dc54650f587b60d62861ca1f133e281c05d812721853dd60758f74a1e70e6c20750f19a32389a877c52d09d20f3a876c3110b3d43ae35186930d5932b665a8b2707c232b2871c41b21c543a63368d5d1b42) (q (ReplayFast.packedGroup 6 0x2aac0f38a38800316f400281f300f600ec00080591e62058c506817b13e643fc0e2405980020b7454a807b000a07cc7978a9b01862aac25684b11ec6276c0178ea10b8e0d641da83d308022692000c07b0002064403d80010b7a00140f98f2f1ce20b742e184d3025e12b42588059005e16e42e28359000a07cc79782dd00f61274550812f007615841da83d313460d7c7d3847d1382011c7ba837188a2126a02cc07b000212742de800503e63cbc73882dd0b8604bc16f84ad09623d341ac8371088a268c1da8fab0b71000600284ad0962443c00281f31e5e01ec25684b10b1e07cc0028f2f1ce216f426982dd0002170c03d812f05be1724225844508c616e402c85c50ca63e5c20289d702c62822202cf2f0b9e3cc4799837102c601bc03a840507c227f44d78543140213cc13889ff0472138a2e7c9d9138e10141f085431356376c4e644638b8601ec09782df088a016432986690cee118a225c44b000917260f980051e5e39c42de84d305ba00042e1807b025e12b4258802f0b7201642e286530cd219dc2008f4d08c701ec09780051e5e12bc4d189a1080a0f842a18989132e032c0fe84f304e2118c4ca823906c6138c27384bd13011006733807a8003170c03d812f05be0014797803b095a12c4799835900c20f4c7a884450b7201642e2865308022a4c4d18f97141602447d38001138210d47ba89ee888b00bc018802d088a262a2e1c37f014e3d022c7cf4d1ea1134e00284ad1e2601ec00281f31e5e2a8c061812f1ce212b42588a99008a134c4d4802d0b721714799835900de0ed40488fa700f202ac4e244d3800a07cc225c4ad09623d321b8c9d902c6282a16ec2dd00090d7e03d800503e63cbc05d8f7306e201f401684ad09623a842e3835e888b264c7988998838b01240e241f3800a3d0c0f940c1818202ec4cb437f808a010c52341f386fe0012088c12d14cd024e0618f6c80f7112c03d8005095a12c44d88f9f1e8628ac2228a1303ce00c425784b314460e242c78fcf144a024c50b84d3018a04442f9834d13c6170c0f98f608b87285472d82911a29044608889fb0b8e289c25684b11e9a0d644c883b500fa3f42049ca23012602fc4c8807f1aa9024e2228a1309e628540ca80cb0b1e3f3c51281111456288c1c481e70062011c01d84b30962024c4c8807f0056038c4f181251d760aec50e8a19049a07f41384093942a010c4fd8a2b14460e2450981e7006212b4258807d012616e42e2835f9f420d62049c9fb00fa28547e78a25024a278c1af83b51a2a0a44049458f9456288c1c489c90b1e264405f85c30b9204a40958a191b1228922e4c445142613cc50a80431456079c01884ad096216e42e285c913f6443c7cb45c98196077c50e45c38b1e1114880458f896212b41ac83d3144d134e2ad84570b2111162e18a2b1e86288c25684b103f23c94798829113923f3c512812b06fe3d3401783890a2e14244c88233017e102c89984d314290dfe28a844480f7001403d844b095e344451083e10b1d01ee00284ad00f6112c7898a2086e312b47898a9286bb17247d3407b800a01ec2c78f4306ba059c0b4837086bb41c47a18aa306fe0d7453f89d90ac612bc259855b0b9e1a3c8898e8f14ca3d6c51b82b1052e20822e7c02f154600fc0508a59146207ac7e78a9b025616ec2e384ad09620d6454e83b507a63e9c4d145c39f9e16f62ad85908b5b12b42578d868b1f3d0c51140a7859e442a03dc00506f6112c513907107d602e425684b11e660d641da83d3132201ec04885c30b9a173c32980a7080608e474c8f68889700147558f32888b384c1af43718a2a12b428484b121e90d7e25684b106b10b762568f128497012407582ae83b710c423141459216052c4504005800a2754547824b08620b7454581db0266038c2258a87008a0df4546816302d205b45038a1f133e04bc01680bb1ebe04542e386650b76118c24e8a89028a298c79882cf0b1628f216ec24b151e110c0ed424b800a27547c981db93d62a3400289d502d2076c50f4237808e394a0fac3750741076e00289d502f605fc5038111137507160718d3e8223011c88c40f7895e12c482640d38b8a3d72002c00501a6298c07b81e903ca295c7ad8a34800b071454480d314c604a400289eb01ba08dc07c85d9022217d406282dd14ae291487c911c822303740208a8901a6298c094802f095e12c42e985d90bba16f41bb8da306f62a1c1b8843102220adc15d81f5148900160e28a8901a6298c094802f06be11142ec824b000a26ec01f85b90be2076c51a829701f2003c0d442af896612c401a8cfc83b70714544824b06be034c00289bb01ee158c2ad82af01a603dc7ad8a57007e298c094802f095a343c79c8a4515522a42002c4450bb201240698a630252001451a80391eea281c06f81db01f1001622285d9038a2a24125835f01a6298c094802f052e03e4002800f1b15092e0698a630162031405c80bf0186295c4dd899f143e17bc03f8a45049602a2222c1c5151217d422280c501720b7452b89bb148a13ce0f884d3849616b2222c1c515120d7c0698a63025200bc2ad85bd008a2a1c222839107261642222c02f038a2a241af80d314c604a42de804522122a1a1afc377070e0dec2228a8a838b034c531835f143e44940e28a0701be034c5318129046e) (ReplayFast.packedGroup 6 0x7fc6c94003876e00242e38091000600340d545af86723e7a1aac3b706a9163e6ae8cd104ee3b1c27d82fa8aab0c742a08e6889cf05f457644d386923282266cac718320edc60744c5886a32a2238cb9507c22e6a231c05d00b6064a225c18f009a011c222cc1b15fa0f8460a44398d8a1a3465d42b18af20ac2215c0c919cd03be09b80ef05923c42205c64f0d61102600a8d131ab1101628f8521111d100601680bf0b7d0e36266869307c50da616d8e7305ad0d7e1cd8eb686ab02ec7cb42dd8a66195c32683f121210b3e1d2853307c50ab62bc82ac813314bc109809904610b3609b8dff1e210a6616682b50af23c4212fc3f907e222a20ccc22d046606640da423f802a01246ce42358ada378c7f441ab80660edc1c08dfa81f7141c289823481ef220c6b040638a320f6200ac01500c501a61d38d6c80cf081c11f406380c6019c138900e80cb2b6425b8adc807714842cf40398a5237a201bc18116d900d65e3829917cd005e5d1890916cd005601a80150e7a1d2439f874f0a42063c00b87010033434468c90ec802f41bc370868109ee1bca00ac0350e9e1d2403280630e7e063c0c98017007200ec00a900b0de6045434086e10af23bb439d841b1d1a0b542c48f870e2613141fc8743179a307425b8c0c802b018c00c8069002a12642d3836d0e42103c5d24035835603dc0328063032600dc38380350e1d00de18d90e0806b019400b80352016355c08a870d031e386c36885b11c8a1c0c20d8e8d05aa115c37d83f9094d00d601b80351b5e055c0b740f780ca018c0d5819300d2097c16e80f701f6005424c85a7081e0b3a07dc0f700ca018c0c98035007601a41aa846b0622389c36885b1031e391407d849508222b0438b435580ca005c08a8e8d08ae22b207bc065002e04540318193007200ec3c6818f01ee126420d8e8d05aa16242c28f870e3e13141fc87870692303207bc06500d211ac07b42dd80ca018c0c9801900d20c7483c801506da103c16782dd0e6d0b3e034801906da0b3c39282dd831e2e92167c56d11b9097e00c87750efa14842b683110b361b343638cdf04be369483c90bf0dca1d442aa877084bf0c440328063032600dc01a86f51c72051c0b740f78df203dc3ac42379e3a11c20edc56d0d6906ae0d5875f0eea1df42b690950d8e35446da872c835706ac39487370e6a386c29086c7210240dc0a38efd0df906ae01c803b03560fcc0ed876d03e716d46da41db87e616bc70d41c38ada148470e41ab8ece1e342b690d51c3a1e0c28e8e768323148466c40fb806e00ec6078c1f168903de0878037007611644f88b31172610ac21c40bd86c6347a00ac063002a02aa05bc57904fa409a054ccdf05f9024e02580470a3214441304053871a0d52028c18f1c3d003e02a800f00a2278c0b589f480a3003c028805502ce05b45134051801e0154028815d02ca289a028c00f00aa15842b180f5009e01442b0856301ea003c0b580530302283a029c16b009e270a028c9ad13f5013e01a84b3096208da007c5170a1208cc05b80a9014e03dc04980b300aa02c40008343095a12bc02c80bd001e0adc88e8ce713c626c45128a2b2222288421a8a1d12ce09345398df71e6205ba007c0bd012602cc02a80b1001e13cc67389b0801f02f405b80590152029c07b8055009e014c02880b1000203ec6738a25142a44445108331086a0da42f0863f001e070a07dc0bd00aa02c467389e2817b02dc02c80a90b79029e2b080a708a102de0548093017a02cc05f8055016200042b1855b144627bc4e08a59153613cc5248ce714ca43e415d8193027627647ad82b1085228dc14b87ec815302dc04980bf00aa288c0a180a8818300041a184b7145a3cb415d89e4816f0e6c058840e814f0e3c79e4093812626844c680551322029c4c7815f134d029e0588181133a262405389a3015a031412689968127024c02a8991016e262406089a3018a265c279899501f6262c4c680010686158c2ad814102863d6c4cc90f9220a264c158829713a103ee02a80a91321030602a89910126013c02980b101820ed4757898d131603740008343220a03ea060c98d131603740008343081244144d2843508c102de02a8991016202e405b89a3132e064c02c855b028244a2054c0b10325024e02a899102d2269a02ac0930176015405a89891ea226741268dcc8127030c0548055012602c48968a7e815312cc02a80b5095e02a4060868f1371030605a80a9014e26f4000805500b2271411289b3096e014c02889b50996139c34d85f1035502a603f8d5500a9029e25784b104bd01ee12680a880b30e742d64055936e3a54060400594ca0c8c5384001800a3f3c00290710b7a000402a8aab00b2078c5258f7122150156000805503c616f403d80a7000201540f385bd22160b2c7b88a32814f029c51f89e702f627fc0bf89b503be290a053c0a7147e029c52185170ac612bc259868f20060b3418589ff063e05f412689b480ab0644000805500a216f400281f31e5e39c403d85170a123ca44ef82cf1e4a0a4416e89a90466102c3318a8506be076c736435f93f228440bf89c503bf032c0ef42dd80f616f400082cf14f208941928a5c859f28f488582cb1509064600085bd03e601ec7988a3d02c6442c1678a111e6228f488582cf03ce27940bd89fc80b3))) (q (ReplayFast.packedGroup 6 0x29be0558016818738140614091812229bc6354a2d945a3062503c2ab1eb6087a4f3ca0713cd2a8e0f881d4925b39e425a8d0f05b1243611082290a3523a6474892d11d20fc44864a019402317c1928c409543142428b8232937326e44f34a958a1638ea2a6c5071ded047e2a6811e95270e441b949b182723e521b3c001222226c45118a2106ce2642548c52f07b5021e04380ae888311048314a8f8a82096a546c81707f220fa545c5431921110622084e49513222c1f9886c84570fcc1fc8850844708ac11146cb8a161b2a543c2650f7d2a16132869e931b29244ce898d0f7d29fe52b8c0294f709941878c4294e7417c2a44a5794ae3182537cc4f0a8627e2533c17d178100d601a8b3716760a4c59e4a1f943e2d2a532c5211dd2298a002c9cb149200145114a638ade0a2a4c6c265131907765ea8c1d179a304c26581dc94bb0114021803f16012636783830f131a30aa51ec021147929660178033005a2aea509cf9d096a284a52bc32318e1292e0bf8b16823f047c59581231675292640e83f3214527e61938c688d7f27e4594424d849a1afc87c831e948f008c7304a45a03633bc168c19f05a20a3a521cbc502f62e8251fcc6117120aec6194a3d804a056251ac4b11b5128ce80580c694632f040bd8b9a945b2f842a18c24938701044e14a098a862ff45044a07940e31641928c3c93cf2f7c4f38bea942328445a04a2b82f62eea50fc3271699285e2728a168a9b049c2a64a179a2211524ffc9ff16f5284e259856694232ce42a18b4894132f6c2a18bf0940f0c8c1938c4494032ff41918c4a93930c7416d49c782a600aa4e1c043007e2b9a487c90f12191af629886bc87ff01041ff4035806a0a5414b8bc887bf3ffc587436f81920dba1ccc49d18a5014e1cc805307bd0ffe01f8ae4823f04a4093811f16c90cee4e489c681870cec8314017802e270a05dc3ff07fa0fd447340b3817602cc05f80b9156502ce56280b315f102ee05d80c3016a2ad24ffc17f161527ce5a389f315c5153609681211659152e32b854d09ea152a4f7cdb70ad63a223e5c12713dd1efe3df87cb0f8927f61bd8caa93f305fc5d049f382fe2cca4f8c17f157927be095811f16d127ae090812f1661279e1908bf693cb3a9c08b4335866a00aa4edc52d098315dc26049d982ca08ca4ebc167046527565f78be306422fea4e0cd150af227024e8c579139b0a8c2b349c983c607b45e849c797b207845f849c582721cda4e1cb5f174605fc5784017802e05f40bd8aea938310fc1694037802200dc0bd8aee80232e9c01b8afc80171194214800b00221e0a4ddc3410df9000e1c0800293730c941938c58936f1aac85949b58a6e3b724d9c68d1a6d16562568dd28aa716541fc83a70a921aa4336855319910ce624b84251fce05b419c83d88c8300bc7a745cd873a103a1b3c37906620f847c583670c821732230cec31de9037621a80dd08c126be0a1846a8107372410b831d0a82020a4d5cd6d029640b234fc30f0d3d00de0be803683ab067c0ea49a9820a2bec0bd817f15e5268e3f887eb0fea43ac3f749a18092012c16d490f89c2243a32ac5710caa3fe23e5c7e107e21f2a4cfcc7d16aa10a4646499d912a3a14469489584be226c1f98894932f2f2c5b7817b175126565f48bcb052e2cfa4c9c02700520a3a350cb6302fe2bd2129c2530d42146a4c7c4f90a9e11ba4c6c29716a1262e6c68e3688ef106423b498984ee0c3c17d46038762180a4b3c4a30d92167a484c41708ed237603582f4862f14fc10b8317039e3724041cfe501060982456c0731c5d220e29183f9216120861078fba8fdb0ce41ab40e9892203a4081478d83fa07e4116478781ba3d62070c04101c20df46ef458f8626163a3c1cf89076e3ae23bec04b032e1c1a3bac4ad0aee159a1e7c52d079d1dc613e82ac8edb04fc7cc47678aae0bf23afc053079a418422647598aa20a2a0f7c3110eb1074e0f781d28d3f0cb46cf869e8af737c4108827f0af614b40d990088eb314842cf82ff8d9e1b1c369860519be0bfa3a8c0d91e360d4420743bb805a00cc1dd474f83f20bd23a4cd091fdd0eee1fc83ba8e87105c8194299862a0c443fd41c5826e0a6200ac01503891cfe00a8cfa8e7b00546b3473b802a369a301c0150c051cde00a8fa28e6b0054714472d802a350a394c01521391c9600a9022891700542454721802a422a38fc01516d51c5e00a906a8e270054814470f802a3fb2386c01520291c1e00a8fe2850700541414703802a3f62380c0151af90ace00a82b28dfb00547e346fb802a360237cc01519851bd600a8f168de7005477946e5802a3b2a370c0151cad18f600a863c8d6300546e3469b802a3712343c0150d0d1a4e00a8cc08d1f00546c1468d802a350233bc0151a7d19a600a8cbe8ccb0054678402b802a00aa03bc01500ed197e2b0855d0cbd198e210841b06e9194e29490ba806300c47aa463f8a4e410a2fdc57121a917c62b68e1c873f147c1cf42cf87e20b3a14dc56f053507760ee8ea2885f15c421740cb8af233a203dc0cb00f517be24c8e8c85130a2482842eb8af20baa2f0c5791c55177e2bc8e208bbb15e476645d38af23b622e8c49921c5173e2bc8ff48b9314ac84245c38ada33121cfc5311ac506ae13b90a6812340d4627400d8a4640aa004c015073e) (q (ReplayFast.packedGroup 6 0x2ee24f5cac913e22ada141c2831a01120e4ce881d062641ea1acc52d090501d61ad835900ea3de24f0caff16e205fc5e749cd872a0f724e2c3ad080d1d463a884069377160c2b342db839e0b6a43ec87d08b221da1a0c395071e0d024d8cc9b192e127460349af831e2fca4d6c56d05151fee17987fa9353322c5fc849d1909263e4c78c22932f083c015498f996a127465c493785921642435cff706422f7216bd03d05ad19ce7198dec88eb19cc23a476f91620fbc450406580020d0c04f8064819b03342074385973e40e45e1437980020e141bc8a988e83163c3148cda8e3b1d043b783490e391f363e6886b104635cc49b498d863a3b22496c52907de259a434c59f131e16723ffc56f10511fee17880768edb105c68b8db48e6f43c46da43db8e6e0f6a39ecb1b17750946128810c8e7714c4434473787564082123c247049e146a350cc23173e05fc59340378a423f0401d4011806e1a840084237829608da390d0890e41019e13280668e2f1c9416b4003817e000a0f8cb1517f5076671881d8817707c405d4037828e00da389c52513dd1c0e29090b2824f049c4f5470187563f8237dc1351aed1afe2e8873a88132684204463b8a5a1bea1c6c5370719185629787168be71464380450d96f22eb40c08b0688ab38547cd845481af035c20744e7819a43ca042cac3010a1b0a26bcb951742132c5ba44c784de09b403b41d99daa076414082ac896f049c5a741d583aa308a244c8b1061e2092241c1af098d11ae35f8c26884b31fc1db8ad6846f105c11b43ff8a423f0414543d593fe2f8a11ac3a704690f3e5338b22878f2acc5f1439b8dfa33aa1cbc4870c290e467ee8424865f01b417a42d1875a126a151c9ad13c10a3e2978232846314bc107823084b72c145d5818116ed0686168828f0342096a124cb83162606045d9424184ca0902114cac11352139c57d422189da01da0eacbc302f62e7a0b3c495011104fe5de817b1721018e2868062823f11f424b40919ad2124a047c5090a2a0f52032c5090a2a0f72002c065013e0012040c3110ffd0016032858d000a05840b380811d2a3e4c0ea408180ca00140b085a702ce3e4c562400580ca33840488165028e16347c380810b12161404785a5023e276c55590e71d623a5409f824904c6089411082291a5602ec1558d572016001455a80890dea0a8c0d1424987be28b2061c7fb07f2200a048c0650b1a02042c28aab1d623a540488d2b201638d40ea409194a626c40ea408fa1ce3ac42d585110a8234ac5558a7f14861efc047816502ae1c0c4ce8a7b1491023e6658493133a159453d8d01149102066708f871d6216142c6858900ca169c2d18081095e3814831901b0186088c4d789c5011e024453f8e95149239a401a87bf04ca3fea048c2210452135a040c11f13b602440ae81650102047c8738eb11526126c0ab8489090e1cf40478a130682159c37a820f033e3f944c68a7e8123332c08f89db1d622aac0488e9502e611ec23c808f142600147c080168123125c0488ad9044a0aac474899d14920c3c63d8c91096e30b209fc139022e26c401285dd1f3a001208fd061072e3a7a047cd010556158c111406580ca3384758808f0b56047c09f858d065e09c479f900b1c6a064c1c8816304910e4608f813f19c20194758832f04e2064c8058e35011e16ac79f858d03a90cbe0328ce1023e04fc235839b0b1216142c68aa11362064c1978163145a279c500854318a90cbe4f38a3114122f8a08fcce121e6047a124c3df184507765f08bf906422fb208fc06519c23ac42c2858d023e2aac0b781dd04e2355c8338f5b157907766708eb1011e047c555816f1b2a14bc2c28aa11a9a022208fc58903ba01942c68aab02de05e424b832f0902120c0aa815102ae051c6708eb1011e16ac2c28dd904920e441b9901b148a02ec14883df13ce02cc08f8c1107fe2f945088a090c822afa124c9db011e16ac1a0824904e2402c50382631ed6159c151c27305460ce66438c1b064631b2151c99d14920c3c55d424993b62a841168567142624b437e831f041a36fa0eec0650b121634555816f02f2125c197848302ae3384758808f1f9e41841e78e4d0b2a376410f820d13ce267452487bf1f9a3ffc54241d587be004205dc24904e1023e2a082710a9901962d38ce10b1a01942b18f6b1a0204fc0c9807994da298450e406599c243cc2c28ce1078e1d243b68d0900ca14bc5548d9507b20ce44e6901280cb0f1c09f846b00c216247588ce10e6e418c2c287491c9a169c1488d090eda16342d181930c761c4c7c08d05137605d423c856706820a8c0ea86fd00f2019451f8a5703b9019605d88e9132e019404785c70be6396c61b84b7186126ee0aa84871376159a31dcdd7092e05d47c690c91a0a290c138820d04c218ec55182ac878f16142c685891d6233842d185a715ba2b8c24b852f155605bc7c683c713b60f6428c8a952026030c138892d1bb62b921e3c4970a5e0f1c69b808895cb18ec1304ae395ba11f4757816e95bb3abc0bc4ad994ae3062563d00b1e4d0e5e1cb8ff0958b3a5400b4ac193522d8255ec5410a5e1adc0444abb922a267452488e905fa15cc66f8e0b0c4e40ec5444ab59fbe291a521c497012302445164a319462290c2a18ab396f605ec5d74aab99c23aba554d0f307ad) (ReplayFast.packedGroup 6 0x19603281ed03c62902032ca6b03c2294202fc055001601e202cc03102da3daa02bc00114e2266c1aa8a028063001c00580550a2e3d6c0188d2906bd00c600580551eb6272c2b180070b1200041a185170a1212bc2598da300ae05cc0bc824b14aa28ec2488a4d001e00c202bc057001601547ad911480af125c02a85630ab6158425984b10dea3e3c0058f5b13960ac42d3881514fd0156003858d14a5013e0c7895280171634003c00b008a013c0b18006809f002c2de804f00aa3cec02c8a5280ab002c2de85631a023ce40038165203d013e00585bd0002145c2b184ad1a023ce44e5883910520d246948812800f001c0058045944e0056534832314e9001e00585bd0a2e14240038059025e08ca003c007001616f426f804f03fe16b402f839300aa005402282a300020d0c28a850907b20e04088901f034a01945128a2313f6288405f83b71ece01f419886c30b8e015c3c18633097611642fb836480cb3dac07f80650d35011602284f306fd01560058007009e05b42de805f03fe3dac07f869b09e6015409180659e96297a02ac00b0b7a013c2d6839300be001c0b68f6b01fe1a6c279837f0702044400080551446264405f8f5280ab002c2de855b009e017c00385170ac60c2c0b68f6b01fe1a6c279856100020d0c28a850907b2125c7c78f210a1e01540718a5f1c9e0932027c00b14a500560b68007801616f4003812f02dd001e0058a53001616f413185631a023ce44e585170616137c08880151436001c4f180811059001e1c08001006601547a48f73009e037c07c85d90baa17d400381e5139d001e00385b8802b12b42578839107620a441e883f0ae24482005c00b1e6203d4032817500ca002c5138a0f012e00541e04065801605b4232404f9472127451b400b8016013c0328406809f162c027800b02ca158c25784b3011e03640fe8271203e3dac75a90651ee20bcc7878cd7014e036c4fb8a771182293c54b40db8a1e145c1a58e74811f07d4027c173001605bc1e88407001700041a18381009e023c79d813700160004256871d055e036c1c18aa6826f08c4027c04f00020d0c28a8509026e28a40b283d9023d07d628b850913b104de0278001068614542568509096612c40b283d90e3a1bd424b404f83ea07f40b7822501a2158c0b7858b00020d0c25784b121fe013c0248137047e19dc67683a105120dd24d2c0011eba3d9c50542a3956226420fac58b00020d0c28b84af09620a8c514816f134a43f40fc809b1aa6125c11f849903e926960b7804f8ac6158402742a38a2a158428b82a30926354c24b42a38b4e274a07ac161203d013e07a804f054501e67a5807888cb3cc480f438388ca2772091ca1503c22862071c111070200040198e9301c63e4c7d7843106fe0e0a088c12302222892022c045007e26f21c1d041134a28921c0c00107020e0c54d49a5800200cc2dc90410b8a2a6c50683551349002e0008aa7153a277400589a693d30e0400549e380020d0c79b49d380022a044e98f4714090f060bd89f4825f0f441e04123826204bc50c41218242286409189e28243048409689e8888f174c2238d04958315341168a951a6606d2043c0870a350aee5f482bb17a52afe5f98b8102f62ec2559c7cb188d2a2e5888b8103022ec24fec389070e27f23e5ca8b19091b2e62b8b81057630ba25bcb4b18760a5c614419d833a415a248c491025a12da248cbed02522d1211dcc2f188608ec58841a395663232093c12703450cd66588b5b08523282118c00113ba283c7a38aa683471f2c248812516550266365852f013208c419a83d88177089405d81a283d707ac33344eb88d2119c03b4041808200fc574422189d6088240ec20f0d61205640a881c957b114c6dd844f0726411a55dcc8d086a2e1a40aca4910292ae61ca80d691bb01b446e41998a5e066255bca89112529ce1fc89b6817b15f405e49b794e6128a491cd3109f226da342c68511c60fe4491468587e61a12559cc87093a2fea357d0630e1118fe26f8f148bef0fbc76b43518aee13bc1a844ed8a6e0fa61b1864d0d2a0fa48468d2e88b7430482c43ed817607fc80d41c9839213b426d4241840e090208cc13702310d1e3578d19068d06a62b685290b361b3431c86cf0c861a2c20a83a506923eb431f8e3f085a0efc1f681e70352116c2fb84008793098c1e44aa986862a8626f89da9533073c5ff4a93836643ba3b3c56d0ad622da268c57d17fe134476446ab8d563fca1a3c767068d29ee033895094db0d0c2604a678ade00e2049c3b30762024c01542dd8a460b721c6c363071929860db8d2e8877041421d43c3882a0f0a3ffc56d0ffd295e2bb8ee0942315d428046b98b0209e435c49d594222752521ca091cf528fe6338b8f057630d2212c425191127c64f88c089423284462e83271891268651f84068e2f268438b4491824e1f2c5a140d381a616e2208c6f309210e5e4568ece81e703cc1cb402d805e00b455c432fa22e22b41978410947f1adc74d4a3180e63a724ffc9ff180528b65ad8c6b052a32124f7c9ef180928ae6ea820d1e552876092812b165d284e6318c05064e3132508c325064630fa4f8c9f114562d8a504c5211ca9281e4168459106121ae4358bf29403161c09b8f9493ff2edc0bd8b8881cf0a840738f0093e305ec5c749ef9c86))))) (q (q (q (ReplayFast.packedGroup 6 0x19e7e588290ffe33fa01cc955000222d4033815700722512033c0011dfa22d201cc06710520c543ff825710e20b8400088b51f96051c01c88f30b361b4c3188e410651095e00084f71169019e000906f116900060008871068a24fc0878581070209e44a98fcb12aa246c29980670c3e18743108d75066e195c309865d0bd61b4c26f82c305161514817854f064e3962033c91b04ae052c4a2800110e20d1449f810f0702254c12e88291b661f4c0f088f3080e019c1f88b8284af2554000887112a60e0413c8fcb05fa382c2b58256868b0e04000887104f2254c1a282fd1aea1b4c4aa820b04af253c12b85411236254c6ba86d30416253c30f865704ba20a47e5833709be0f248174381862225521a2c25d1052051c0a586bf12890cde12e88291aea1b4c6db8e4d129d000612e8829066e0bb42d38ec900023e4c73c433792aa402c3e9895304ca14d412e8829024209f47e5831120ba151c26f82ed2092001421e843f1cd60b640e9d06303a509767e589551d8e1b1c73d87d3066e337c0f088f31312140c4a9891b07e2097219bc94502963f2c71b8d750da63b1c4aa42e7863a3b0212ec91b0a660c3c13b82911f961ffc6b083ff0d9e1b4c13182650c9a18c43e98e0b07ca02840be855519b621c212bc7d310e2130c53d420b8ad60a2a100c3111359052629f81cf09b6137416d820107261a1c0a086650192095a076c2ed000102d63c5880e80cf04740768380801f241405a8899001e019c2a083110e360834105870d063a240442a81491b6d02d6007906f016a1f0a007c8ff120a003c4088315057221541708db10c523574223400f9022241418a87151132019c0c787410b1e21542f386290c9219ec195832d05ce098c47185550142240c3428185030e14cc13484a5001e0f9a05ac23911fe240c4828067066e204405a825c866f240c13283151ac21b4c318906884bb09fc48285210e361cd447788fd04ba420205acdf3092d019e44c89050622019c48080b51b6e1b4c318832d031e23fa05ac3370f85019e482806711321f0c05a833784ca240a05ac337016a0b7c1768f0710210cde18884df1172240a096ccd11aba1d6485440b58aee1644002890280cf226418887c3040e1c6438a885504f2349c30f8cdf0c0a195c31383371206099429a85211db6019c86382411f7e1524171812d016a18d219bc8550f863f5c44c420b866e2044105831512090cde1058dd711320c44482420b91fe063c5f983970d0a31c2043ce17010d052647f86c719be36cc3e18e391a4e082c10484fb02921b4c3188db105c220442bc82e505be41a40f4820d0a821b3c34587190e2a23bc2b683371202240c00282690b22137c1a284a8888f389c4774411835a0d9a1e1c4ab0afa0f0c35644098622373c237437f87f20fcc472431385020dfa14ec2770ade0c4c14e8fb287db2b34565832715850f461098996817b34b405e43c18ada15ac4ab43b797fe074c73543a18af20a7c76443839c2a1dd2040c31501010e067278eeb1a010dfe0d682ac86fb0c4418a880886f3137c85b43678d6207221b2c3110d810d7e55d8c8286ab1f7c1328978869724ec13287ce84ab15f41c6424d9b9a0954126433182961682000c001088d021e000808685a700046d5411980020462166c00105a50b2600089a0858b000450042b180022742157c00113750a8e000890c8543000478040e78002039a123c001048d0a7e0008f9482cf00040b342238002088a149c00113810a2600089b284a700044f2424d8002094a125c00108c1071600081c4847f00043a4423180020b32077c00101dd08960008408843f000410f41ff80020b2205bc001016d07f6000902683eb00047884089800202220f6c001215507960008cf283c3000435b41c98002177a0b6c001097d050e000829e826f0004162412f80020a82092c0011d85048e0008ddc824300042e941118002342207fc0011a2503d6000851a81c700042b340ab823a046c00f806b0155038672681b30b160aaa06ec02300520ec433440db8e423e3a060c00110da02dc41240a7856e043c6a38b6c811f0284734407990f63082036c001126d019669c901c80bf1cf4604405980da0fb202bc4111abd01562b28720808b14d468d40338a7e0722018c5230aa5003e09280e08017125431d400984c626e2003c37d01b900060008463000d00060038031001e00048938f5a8003001c01980310012003c005873f0ac60ab40008343095a29d45348aaf147643dc1498805108100c6005800f0061002e00380330286002a019c007001e16f401985ad007b01cc6bb40338a1216f400385170ac600cc6808f39045d00ce28b850913ad00c653a8a690642296a00ac82d102e0d24420400f801e2a0c2d38aac801f001c0a0800b9aee1424003851702d608ca003c0070062016c87980550016158c02c82ad044a001c2c48031009601940268379000200cc01e8049001e04842dc85d5008a011c1b3805702c6005202bc0010066003c09085b90b8a269402b83231331016602a800b000e1624018804b00ca01341bc8001006600f4024800f024216e42ea9093008b3dbc026804b0092158c25684af1eb60ac44e586dd0dd21bac06089ed14d629e43c389de806300c40058044806300c400580550ac6058c0b68059055a17740fb805f0d35) (q (ReplayFast.packedGroup 6 0x6c10941498036052201ec01b00790f4600d83d086cf006c1b344118036104206dc01b01b5037600d80dc8507006c14142218036088223ac01b09d5026600d809880af006c02b447380361fea238c01b098d015600d80548737006c1cd428980360a22231c01b0c05112e00d8734886f006c39643e180361ca21ccc01b0e490dee00d848a86c3006c30a434580361c3219cc01b0e0d0ace00d82b28017006c00542bb80361be20e1c01b0de906ee00d86f28373006c372415980361b82084c01b0c7902e600d86b0814f006c349409580361a3a03bc01b0d19018600d86688057006c015405d803601da02dc2bb16cd01361cc8c508097327424e8c9880933cd423983a7001d011e1f98966803b147c778401b80b6006c030840e8037012c2d3801b00ba016c0c980470092005c23e8b188037012c2d3804d00ba016c0c9801b003a017402d81930a42011c0248017028e1cac8408722803b017402d81930036025429080a707e6028a00dc01d0036011c02480171632004c0ac40a78ec60fcc3b540a38be20002026c04b0f221e042d3804d012b017402d80470092064c1e2404d87e61ce2025ce63008e012c02480950e62118c02686ff1dc61bc46ab86d9037a2c0c1a28b74809b0124023804d00221cbc73187310096007400d82f702b2174439380a30de2043c05384d7173612742c480788147011c0268e630e621b5c025804920161b640c78c1b16da2f5c60a8afd037606e41bd83610172028c08440958386025402e805b0326112a04ace63009a011c02487630ee617443a98363012a2c7c08780a50dee402c36d41c39cc6013402381c3067232a421b83f3194e19ac2c4874507c211d221bc7910b121d342b685f10bf61db428e8a6d0f090ce621b81c3009a012422b84530eae0134023804908ae114c3ad8cad1cc61d5404a83f30a42329c2f883e1000e11d45ac858b02d20ce221bc1c3008e01340248095086210dc1f98005098a329a21bc1c3083210c47318d650cde19743c483630afa11c421b41c38f0200040e1877887c3012c02384cb16060f8461c4475809a011c6578b2907c232da238c75708b21d32237c52921723b1222dc533214910261d485510aae10221cfc41b0ee90e560ec86ca86a70d4c6f742e99c6e1e4a138c9891a4e0ba202cc05904e10e062bc86fd01c5084e29780f504262072180c57f04ca35ac1c08d3109f61aaa17ccfd30cb20e7a0d0c3f908b63e120ccd05d20b102868398015831e119414c830f0dde11bc23a829908ca0c3c377846f033211c414c846508de0be40a88147061e205c291818f105a128c1ca867f0cfa19ec33c879f0c86197466885e5201615040c28d970ff216ac05083011bf213fc2818831136e0ee420d8263002a06843ba42f988ca0a642488fa508de0c3c40b852308e2165c24484070a660e9466e8bc1153e19ec17c8cc88923063c2328299061e1bbc23784758932066440a8005140e169c1e44471861e2a32237c30f1085119614c907308ca063c237841b09320b54844840705eb1264458880b18363ea483e8b23014a1ef483c884f05c231b40a082f488df11c414c88c508de228483984651162063c46f800508ea1294659867f0b46193416e86a30e1111d64628459117911c6203846f85321c440cc446587d636543b7429986220c543fe8465053241cc66e867b1aba37f4040446586220c5436f8198881702946ad840b088d118644e8cdc888f14cc1d283f107c90f9e14c881687bf301c0ae8ada872b148c1ef41999b2a13241ca809f1d523c642e4819887bf14d41328a7287af052c1a3428b87520a2a1a3c619068d0f266028d7f19290a2e188814b204a1b1c740828b0c42153c23a429385263e4a1e2cc0314962e221cec5a718050e4e0b98177019f033c0c9438f97ba2c1c0be8bac869f2e1c0bd8bfa849f049442d42478932001211ac16b152907de18e8a98835f14a411a413d81d6216a098c387026216fa06ac13d0e9d02562388aee807b0354785803d1a9a053c15c831b1c66045201ec0d51e16353401e831b1c6500f606a82111a5206bc78585db0a5e00846a68d5503ee03d4123834f013e00f40af80b3049e0ed41c785a715922dfc0f88b47012a171c2eb878716d90e3e06a8f0b1a9a0c646f6434f813e0f146bf8178807b05e401e83da849f0354785824f1a9a0ae418d8672849f03540108d4d1aaa3c2c2d383de848f176c6a682111a5206bc04f814f02c6040c7be80731e320f5a0fbc0d51a9a3c2c1088d29035e07dc04f82471d7e3dec1278270848f353412782111a5207dc06c827081ab03540a7c28d029e334a06ac09f04223a442f98d291a9a07dc297834f1996091c06a434f813e084474885f31a5235340fb852f02a60e3c0158247069e37ac1ec855f0ea10e3e0a780d58be638cc138810301aa3c0c0b7834f138d000e2148002870314e40de84ce868b05fc5eb4337872a132420342ff824a3482161ceb7073a0e3c831425d86220bfc145406da07a01b442642579f361154233845280cf049408e400180721f4c00088b512aa019c6eb882912a636b4745887080cf00e43e9806704ca254a033c0670d9e254c32b86950c0a000445a831910e2255401c87d31b5a3efc41484df0af6253c7e98951203606dc11e80a51235019e4aa8001116a019c2bd8e19129d) (ReplayFast.packedGroup 6 0xd2c48e90811251000e2a68211045a3b9414782b90b5601c41858d571daa00a426d858903f6014c157807513aa0e5c0ad8c5500062b4c1908ace800731bc0f4832116a6322c0018c8480eb120424b40298a9a08441168ee5051e0ae42d58071061600a42f08e4f032a17846ab815b1bce1a82014c54d042208b4772828f057216ac038830b1aae3b540d281e3027a056c77f83971f52055c0af89c3158200a403a8a5905a62af41ba8cad000e0c2403e830311d10b4e1cb8aab0b1216141698cad00fa2acc181881f11d228b2181c303102a2064269880c860728b418a85730f7e2adc341893880fb2474475893b104624cc494807d0f99078e2a68211045a3b9414785ab00e208441858d57057206540bc8e4f203201ac6fb86a0832b055c24b407186060a3413f84b500e23ea4862404b80963022003ccb1066a2e64652800716b505360f1819502990c265a98c8b170a32047e48006860f102421342f5980a2d9c21a8c00859f137478284da859b11e40304003800631ea11fc3a50b2e081c703853b0a0908be29483a70661069e04f81a68257165c35c40038256000a07ec57101f903461b0803c8177034405d421d843e28aa102c585047d06fe0b7811f02f106c649889730daa23520d7c97911be1b5449d41a78a5e01dc4e68e1281a704f4183828d10b501fe13380d280f701fc03d409d859a0c7a02ec471041a14bc147822f013a06c402e40658a4601946fe415389c20e3205fc0a504ca14cc1f9845b0d4e17fc3238d251c8d01f61a48527074e15cc18a859b035e1b3c366868b0c8618e471f83bf1f8a03f40d3807d071202fc6cd414d837e17f420040fd882e0d24217812b0859037e05c8142811f08740a983088073113c2b282d8801b0034047900b109e037c46285810072043c0c782bd1179037e00688b1076a00e43b7854111be101c07e88cd01be353c102870881fb023c0068039031e0ed43b78c1b0836422417a86bf02be32d206fc3f90a460e9c6a7867f0c86195c1dc8ef111060d0c55088da811f003446f803907f2148c2d3800d0a8222c40c78d4f0a6619fc4db864d04c6023c6de403991aa003606f88d3115200e42948dfd1a7a1b3c46786430cae15dc006901d068618fa06fc3b5133a101c167818f196a14a44b384a318360c5433d815f02d205ac6ae90e917822d7456f8dfd00fa037c0a685e301f90b3e1da899d059e12641b38d4f079e229a167c2cf114a0b3c2a0818f06ce24b4869833c87d30fe46a783cfa1d219ea1cdc41b2112006a167c2cf07360d9c0c78cdd0b3224b433f867b08ca19346ae86a31bfa1c2454988b687370e6c6fe88a287370b3c36885b10736232445d439b8da216c416783f91a9d0b3e45488d30a8200046fe86cf0c9a0b3a114d01104510e4683f816d02e50d9e2948cdd0cf635748748ec500b10cf605080cb117d0bee29b869d04060fa2167c2dd21ca0b3a17cc3f31a9d06463d787b703220be43da41918f760bec3d987af0f6206443db4317a196386a17dc7af0f6e1eec1f987b10a66106c24c82d50f5a101c17d86bf20ee1e5428580150f7a299469e846f09be29b43dc42fb87e632d40b187bd16ba15b424f842908dd0be63dd83f303e61ec20c8c1910f790b6e28189888373083c80340238046007c04b81b885970fcc42842ad85961dc214fc3cf183508f62da8da0840b0b7433f41d987f2353c206806882ef04440b6816e827705d40bb813b1d9d06f657b858b05b506ee2bc829e8207044408140b58a26169468340839c8e156405283f5040a3dfc11e404991f60004024889711f207bc3e0820d0a820c440c781bd11de020c4078d610b1e09dc3a086cf0d8e18a44298cdf065a0c7417d826309fe140c17388e107d223da041c57911f2012444b81ef0f821504188818f037a001406588f504161b3c36986570c620cac16f859109be1c0c47040498092020c18a8df3101d020e024818f11f21484041880f039202d43e085cb07e6238205acd57063606ea041c8f9037a23bc6b086cf0d9a1b4c34a86130c621e2c86388530f820c5c04188f7036e34bc4704049831e06f447788f90a4201640ec859f0d9a1b1c36986131aa218c402490c7028e1f046e4906f016a214a0ecc8f9037a0c5440782b9029e15ec0e4906f10a60e4447a87c105f223da0dec00111c223e41f98407037a1f0447d852103b2016424b8dc3003232d42b788970b4e394440741d991c223e41f98407037a1f042a08eef09320c6c44b8311190d06f60de80a511c106f647c82650472063c47083f3080e06f45ef895f161106f67198d77021a2be2096cb8b0b4e2e7206cc3110259016602c88b3000225341888490819708341a2405980b20ae44374059856e122c47884ab04fe12a46f881530af6375c0a781c9079a06f41c88fdd08220e6c15680cb200a058c0b0805901b213340c78000837b12ac13f84a9056e07240a78dd70b9e37c40a987d1129207640de8fdb06ce00ac49e833d021e2dcc1b189188957209c15c886f129a12a43e88dad129512a64a684a9062a41bc41344a989ee21bc18d906f104e0b8462b88dd19ce26bc000449192961484248818f12cd12461f98918891721bc01e8dd70af60c6c4a3894b0fa20be44a4853d06c1094e314832a827304e4129448980ee048a1c0c11120a9006e00d83808427))) (q (ReplayFast.packedGroup 6 0x425413185210d9e1b1c32b8d510a9214cc66388a682830c4409b80970a420504367865720b206448368263114614cc2a4414181020c4409b80970566386445b41378102148418883b5001a41643548d5d1bfa3744053c767152639341a9870909be0484180884681030c4418a837d0ffa148405385f10101049e0bc816702dd04665c085a7170d044e2be815281e7051c35f40ef97e62c4486f817d19ae2ec2031c09f1aa642b403181a5068612f2073c66d1aba21a206ac33d0a9902ee29e858b09b502ce2c380ee80db01b46f3830c814f0a64400409b8ada012204bc8a1113e148444d80491d8a1b442d8899d1a9d02360038590803f009c00f81130e2d01b610b8e1680c30dac228401b91be09e44494007800e161c02b801b0932023474a85a701de2c6200dc00708f2039c02b8495037e025c04d858701de11f42d38a6e800f015c00382f105da161c2c6858b014e0e140128df300da046400d8565090227c42d2806101660a94111816e8167425c67540618b4a3d2c151806119f23f6a00dc587000e0bb42c5858d00ae029c1c2802500da04646f982f305220a840a180e7092642241408165003603ec11685ab1a1a077c18f847106ee0d0405989c3024e27cc23589eb13c2079c320406d83fa17bc20d806c814f0bc41798df30672029c75e820f035a3f6c67580d502ea02ec6c240d582c233e407d85aa819f0d3c5da40a786723af40d685c119d64014247408da0a603ca02bc00700ae118c1178485076641f41c285110a32142c17982ed019e35dc22585ab063e06745474057800e015c17980cf1aee06b41164057800e0bcc02b80cf1aee10ac0af822d1f620b340a14061863e169c03082190119015e00382f3019e35dc11682a500ae050a043c48508c501be64d8c9308522d5a02bc42108460f440e1822f0056025c0b8842b01190106053821b00ae0c341d883b3051a00aa003c087000e0f6c0508c8e800f161c07784990b4e021c1c0800707b602842c6858b01aa121c1508137028205747dc8d7719ce35fc03788dd056e0b1c80d83730476010463889fd029904de0bc8e9521bd021e2c383db0142021c23e85a701de2afc2158a8a810f0f6c0508587010e402c09b81ff01b6057c6f381f0826f021c1778007026e05ac6bb822c826f120420d80870b0e0e040b78a33058a0042043c58707b6021c2c688dd19ce12541978381022302840d1899f000103762108a34810f125400383db0b0e162c04391170c4a264c0384087a016162c2c38007010e163424a8f9b1dce0e041ed80a1058a07c40638de702dd021e0af80dd0c4a01bc67340078b0e001c0b683db010e120423e82a1054e07fc805847d014205540af80af03e1021e2c3800702da182c1ed80a1010e169c63a40878b0e163400383db01423f7c19c877d033607f41628821010e339c0378f7b06da0c22043c179013637640f840078b0e001c04380d582e605041c940878222182a003c08707b6161c2c6858b043a02840fc82b50b4a0aa40fc800708563d2c54a80250c1605ba003c1f9056a17bc06e80a101aa0094249821f1f620f44015828f0b2a065c20383cd2036198c1af800f084a096c1248543000d035623f8a95026e3a3c06a42a982d63a540f8421d810e0f6c0508c76810f0f6c05085a708f611e424c85a305420b14154821d0a5a021c54540d581aa05ba1edc157106a10da0a6cc7118f231cc5688c2b185e28740a643cf935211f40d1405f80be16ac128ce9504a2153219fc5a7005108be19f8423045d04be221813881e705d40bc80f3025d0f1e0c784a30d9237f21e1c41d0aba114c31b859083e70fcc0f940b98172006a183c86b1fee0c1c1938c42877f003444d438d91ba339a1c4ccb50b4e325a1c2c47f08c502f605e8d2e8127146428883b30762421c1cc80930846038a18bc499062d0e0e0c7834686f72fe41938c5a803b138465d8ed10039089e17f82271fd505fe0bf8be886eb0c3c0a5898a86cf13841e1422781e207f20e6c227213607343874025804a007c0b6806086c325e446f895d0fd2242449d435b878e379c1ea422580fa03fc112821900550a1e69186231df503c62b2828701e20dea1a3c2790832052c73f85e719a90cf62a0873301f502460648fb901210cd6591849d16490cc662e85a718ad00360068190862f3f7c1cd430b85160162183c2df064621aa181c5411a6905fe586817f16f90b4e063808b00050abe21f8120850b057c55a42338b161362026c04d17c504be072812e837702dc0dd422f876600aa0fdc14b06220d1a0e2c1c51119078e188822e838b07142d185a7110e223c202818f03c621e418b887283c73bbc4338881017e0c1c86687a9109641bc3f941c5910e223c0e288668397055c21b41c5838a22042908019017e212c6ab87a8838b14840c780bf0f52355c4258311125a078442c410185e604042f0407d850e072a03ac52f07b501c61c1835a80a73c2c560402980520844185828d000605ac142885b1aae031c1c2402982ba000a003c68512c5000e2a682b9045a355c76a80030b16136c2c38ee504220a3c2d5807105421e340e2858d061608cc28e8007042208b4772854d051e0ae42d580710616000c3c68029032a05e2014c2a51c01001e0ab814719ce10ac1cb815f02b601bc62a8dbb1b960f340038cad150e) (q (ReplayFast.packedGroup 6 0x25e402d88df029601f44c1804112ba399433a85ed1aea063c76f8183108604146f781b30566095c73585a901960c7a00dc05712f2016c46f814b13061e3c4c2801b122e0e9c03485270ce219bc32186391356257420b865508721c2c1a4842f01fa117411e81e7166a0fec320401b80b6237c4c1805712f2006c3f490db1275006e020807d00b6237c02b8979063a150400d895d046e0c3c05c884280fb016c46f805712f201f4044814b1761022602d88df061e210c03e80411306015c4bc893b0296063c0d78ba317761fa46bf85a3176e02e42fb407d828e01f4449805b11be015c4bc804112ba399433a8d7506c23b7c80580ed108501f64c1818f00b6237c02b807d18122fcc18788431276168c2bc80890a5e101c2fb8c0280fb016c46f8279056e260c0c7814700ae25e40af815b027a257420b8c75171a0f7c5ab8e7f061e042c08380f90bce19ec49d85d9030a33741ae405b80b6024442182b911260b84058815f00fa0e3463240b1816201f618d87e900b6051c4c1818f00ae01f44bc40b18122210c15c889305c2260c0c78c0917d2004c88b88dd081e16344d8409180b6051c4c1818f00ae25e483787e900fb257473286750bda0614052893a80b7010402d88430af209fc0ac405b852200f449d8ccb06361fa44c18461122d015e4c1893b0082126420d805705aa245a02bc18f0082126420d83b507de101c60d8091164602943f490790fee015c6368cb505c2057c35f88428083016c44982b911be24ec4b6804100b6224c03e87e9016225e452383a9197a201c4c386710a820c7410684ec816301f43f489831276237c0c7896d0082051c02d8893063a402c00384870242210c71b861f0c421a542f58183020a06f44e48a61130d01f646f893b12da01040a3805b1126029429d820708ee25e44c1818f19ca186c2f480150c0a048403e8245084214f40d14041930601044c380b1108624ec4ae896d06c615f402d8893082a11642ba8d1f0cb60ae428088de81630104058897900fb25b402d88930242257422c841304fa15e44c3893b017a26d40db84df05da023409c82d880830354421896d12ba1164058897900b6224c29e804111be063c49d800701f61fa418e807d037a3ef446880ff1e1a3e4c77a899480830c647418013008103ee0c78f850c3e188432685b11c0e1294867891681ab02c44bc805b112614f40c7812105da07dc38f84210fd2237c103893b059e029429d81b7048a181c2f5864f030e381c08289171a0a169c7d240b180b6224c4b682b911be2574042c4591cf901be13e812105da104c21d82d880b725b44c1818f021e160415e895c809731dc02585890b1a16ac128805f00de016c839803d1dc606547bb815480df1504289850700be13941db8e4d03ae3ddc2358a3f038a1fdc27080631121016e02585890b1a16ac12884e500be15042898507040a01bc771830503ae3ddc2b2846b0426285c260818f00b607143fb84e10fe901be02584e500be16ac10285850b1216341288541014228f45238391223e059424b854d01aa0ed479180b1031e29740b2833b17d202140948e5e809716ac272805f0a8201bc0b181650a9a38cc74c8e9b03be03ec688844d1a061fb471280e1009641cc63b40fb82ca058c75f8195092e335c1db811080df139402f85ab0a8214442898147199a085c203898f0002086410d8d1101f6058403740fb80be16ac2a085130a22085c2038ccd028e263c00082190436153407d81791c663a6480c81df08920ac210dcde71959086649388e711ae24c210bcd531d36384a109c1f116fe0a544f9420f8526393a0ffcf1314ae34420fcc3f304aa248c35641df89ca36ea0eac3f907e623b20dfc063127106ee1f3830f012d01460318050835b169c65940b98246027c29783af075606e405c41a3836e0b3a0cec8d512e624243f1403f81ce19ec2518387033a17b42b68e271c5a1cdc36684030c7219443a185bb069a00fc0c3419d8cea1b4c434414d80c605320b3cefd06360c0c7dc8dd911ba0c1a0a6ce490da618c41214143a0ee051c705856d0001018e031814d02ce050c83781c9033708446f8857b02ca058c24b828f0bc203442978e9908e614443f68f0282cf0534031814302a700f424b414d862a018c0a6803d080e054a0aacd570d420b4c0ea40299d4a00a20a9c815071105360318df10af2018c15c810103ea41bc6eb85a7029a35dc04586a0829b169c19f8003018e1a820a1c3db00c504de17583a081030bac0dd406380c6020418888d3031e04dc0a1814d012e0acc86988d8829b0f1c45d414391a6230c1f58143012e22ec8658dfc8287230c6ca88cb1ae222ea09bc0630622234c04081370286232c0a682b311b2149445785f11175053604b8e2d1175050e1f58d95133904de09b88cb062e125445d83c7012d04de0c784a30cf61aec45d40f582d20a0a053c41f00ee084a031c0f50622018c00083f31145018e1888137012e020405380f507d6050c1f98e1b0d8e35446ca809f0a5e0acc45588a700c6331c13183a309fa0f6469d8f1309be138435741439b2a14840a0c8c70be222a209bc0f50622097a053c081062215b43b382b3014e003404b40f581020c4409b809705661d9c1888137012e14840a080f5032241643548d5d212903d629781e1041a41b42a080f50746) (ReplayFast.packedGroup 6 0x25a00fc1230036126c1d783ab00ee029c1cc82a1003d00d605b81368057027c093401190ba0b8440b4003807a00ac74c8e33006a000c009801106323a9475b814f022a043402987e3031e013a029c0630b4e07c2027c7c707f20e7460d403d87b600ac01a8497002201f401e8011000600d400990d9072e1efc1c4403d864a00442d38c54806b00d42a080d0806b0aec01e809f1a9a07241598e991d36066c03a402b8636004600180131e16332c0a382111bae0ae4712828d21c2016c2d5801100d201ec01a849b1492059c6ed826d04de09840478475154600ac0e68221009e162c09a8a7e806b01ec00980031996051c6eb82b921c2016c00885ab00d201b40c78053006a23740598ce702ce376c11583c4806b16ac71285650abe0ae46eb82111e16126c0b38ddb04da09bc13084751546164452b84d5044206d41b88135026600d203dc0031bae0ae4870805b0022101a029c06d031e000c6658dd70572438402d80110b56004c170868100f6014c0ea839c80a73ea40ae815f00a63a3c632407b872e0cbc5f4406d85724384009806d12e621fc3ae876100c6298c17083310d9a1b4c340858b0b1a184c318818b031a31e4639878b03d60ca2036c0130006332c0a38dd70572438402d80110b5601a4712828d04223c2c036888b05c2023c7f2849b080e059c83d8aa318c21c3c119406d80c6298c53386d310ae18c4170832904c6059a034c06900da1f8c3ee87c500c6299a036c06d0f4a05343ef406d831e01b43e383f91af2333a036c3e9029a1e82034c79d0f3e1e6c1f4879680b7004c2a08069031e016c3cf87990a42018c02340698a821f8c03185a318ed016e2a08013031e016c3d286810fbd016e2a0801300b61f3c0f987d880b743340a687a280233c2c712828d0511000e00182391d3201a46eb803d1d6e0ae43398011011638cc0a781151d4a05fc1e2805b01dd01a611c80030022169c7528e330572053c08a85a501a206540aa4011800608e471982b9029e04547528df119a6332c2d380110abe01ec081816e8007004c13280028053161417f4003847201b42d3802900da169c11c806907aa031c00140698572393c03685a700d2022421b815302e5022603681570b4e01a40a98c5480db0ae4044806d20ea0e3c6fa830680db022411c82b900da379c68e406d80da02b42af806b03e9022611c895f05720224069850c8113057c62740698af209fc6f980b500d2042424d85aa80d315e415c82390b4e04040fa8b7b06b604040c980c9161606045d7815f18a901861f983e480b7004c40a806305c22a22029cdd700a5006e10a801a80af018c1ff404f883a018201fc0f100a900b6031820a80370084843401380b600b4236801300361d2c3a3803f0572000402787f701ce0534314867b065a20ac6d88d91094609fc83781c905be0b8c1728387018a34043768e4f0336411201fc01300b600b400d83d7117500b60098069007e00b402b89410026006c0008df310561e2c307824280d3004c45d802d056e015c009801b1282018c087804f0e8220ac2bc80670231015e0098059005a006c009800100ae053441540578932004c15b804f0036018c20d85790d7e118c0e481ed01c605b40a38fb7117609cc71c8d7519be3824369862707820ccc19688f904c637bc0d983d307960262016c02d007f004c02c402d802621d415c80130036018c45d8001009e00b43eb81e111f224b448e402d8036018c009891d125a186c47c8147075a14bc24a8fa50b460252009c057031e006c031856d0b3a1b4c318801306560b7c36885b109460cb406281e904c600fc250845d08be115c03480890036018c02b85a713aa05a40af816b133e2ed40168ad50122125c7cd8ee70d0902461da8fa51f2e1da46cc40898026006c031807d8b4e323a009c03f0036015c2b680630b3a1b442d8818f0942128c0348c770036015c2b680630b3a1b4c318818f065a031419581e908ba117c3638cdf00fa1da43b281310c2e0224465801318e902260f48271040e09aa03ec0570b460fac777868505a21254709403f8036015c2b680630b3a1b442d8818f0942117c25186d30c620cb419581e9018a00fa034c05700a2006a02dc0630035015e497801b0112015c469805b0fc201a4058856d00fa258c03182070eee14ec052809104e609ec13b883d05da0f846f280b881630224034805711a6016c3f082070eee006c2b6849912c624bc29d80a500c60244139827b04ee20f409082ed08f2121c6f280b1017325ec0d489108163365404f813a8123006c8478d6f0c9213e450490cf07c90226034805b00ae234c00d856d1112022424c836512c5022646987e1111224bc0528089092a36542978c9f049a2c9a044c279040e006c50480631add01f600d80b7083620f416a8a4280d325c402b88d300b61f84103801b00c6170a02dc05711a6006c0318e270d8e016c66f806912c641e400388891c72051c35f883d05c20cc2034c05711a6006c0318e270d8e016c36785410b261b04444831d125e07844888a09074a0bec4bf8fbd15ee0de44bd405b8036018c02b88d3204a25c202bc01b00ae24446fe86c71aa21b34309805b0d8a25c202dc2b9111237cc41e81cb09321e2c4b1405780360aec4b880631c4e1b1c6a88db5125d01062978a9115720f7200dc01b00ae)))) (q (q (ReplayFast.packedGroup 6 0x45c4f7818f13d2287a019c003007a262427f854507d6365401f87be805b004c01a800b00c6014c0028033005a07142bb808d09be13a439d8045009e2992022c7eb0fe21fbc0fc87f4805b00b4022804f87d636541658856808b000c3638cdf009e1b3c32b852120b2151426f808d007a15740228e2303c2051c174404f89fe14cc42289890fd500ce002800300c614840198055038a00b4367865720b20034028804e80ab00cc2bb808d09be13a439d8a651345014e0098003006a002c20d8499000e0b540128ee703fe0114019804f0ada194c0068051038a15dc52b89db01ba435a028cdfd0d8e337c36786430a4234f402582db0fd5013e03180010072217a025c34907710116031885710a200e60c7804680670fc41fc8864804b000c24c841b05aa119c2c282ff0b12115406e81fd03da447c220901b063e29140cf8d0d006600947ce85c0806b002c0318013000615e401a800500da16342c48045009a1afc0fe8039028e09cc0c7803b008e1b1c0548844808b048413e82d91cd6263421e81d28073002c0098035000a00042b68579000602dc35f81fd1092051c1398e08806b15e400580630026000c0258035009e023426f8045109200e445c81e10f4d0116027804b0016018c0288565008a126435f82d5080e0f3a022c18f0026013c005804b006a15e40318067008a0cdc066805317e501460c78013009e002c02580350af2038c0fe865f08420114203833705660d5c264404f8026002c02580350006013603185210112063c02388450032218a01ad04909be013402785a70069013e031808104fa0bb416c8e6b1cf2033c0b1877c809715e4005801300960bb4090827d2092137c02680b70842092c76482d90b4e0ab40cb877d038603d2026c06300060244805804d0d52357401d404d8a423efc0c880190f921c0c3ee404b802635fc0c4800b00c61484001824f008a02240258e270d8e354466f8047108a338c43140478a42011a025c85f0616211a022c063011a17bc6ca84df0072011442f892d00910116028886100ca003a01cc8650002019442b400b8072004c001800b00432354458805f0079002e01c8013009e002c000802112fa147c0229079009a20fc025807a809b41e44b2831d0a8215c4498859704ee0d9c4c0820d217e073c80b404b863a07dc78f83a0808b24c429987e30096099412086010b6633443598f85107e36e403d4021926214cc0018577011600144b2808d082a137c274898106c615f435686910d2e1a6450886610b6620fc03784d1036e0c7402287e28017004c01c804f001601d42bb8021007f150418e80931ba900862bb80030116001404684e91d5a13c4203818f0042169c01f80070972049408b824b1c662e940428a12807f001c1b440218aee000c0458005011a13a475684f1080e063c003804d004201e4038803f02be0152038c0070aee001404684ef09e213a40388359158d00866f380af00aa008203cc445010a01e2026c4b9024a045c1258e33088a0d2c026408b8aee106c24c9079016e0e7c06d80a1007e379c0af8c77013a07c203ac0130072013c0058407122a01d424c90790ebe022c47680c103421f3a045c3f300be328c3e387d906921f9203ac407031e01d404283f300be022c4a187db12d2003c322801d09be2bdc4b5408b80be0fcc0c784590fb22564024831d074a300c089820d12b60b9c37d8148810b247c22c892480eb00142038075123e24d447689251bc20fe431c867d094901d61f981ad0791002e0f0800b1df2063c04283f300be1f643ed87e508b2105428f86bd094a1f9c33f867b0a7a195c03a8cd12166140c4c484df00f61e7a02fc05f017d0216005818f0f9e2a14412812100f616bc264400b9df2002c0458085017e1f642bb80050fb6023422c841509be13a44da87e6811714ac2bb83510a820c7483c8fbd000e0dcc11284210e01002e0f0808507e6002a042c18f0f9e2a1415988248017078427c84f509f6017c04283e3092a002c841853d217902163248cd113120acc3cf405f89f213d427d8265014a391c8578060809f21b4544888b031e013c0f087ab017e2a1420282b30ff1013e42e852308161eac66e85410cfe190c32b82dd1f8642cc554804e8073004c001808b007224c4000897311aa06747fe900b0cea02446ba8edf107d00e6001818f00be24ac48f88b1010a39f40a5892508ae399433a85ed1aea060c76f8105104a0bb409080910071017e0c7800307e6017c4668095011e402c03e87df05da09f405f851f1bca25d2047c003119a063c048808f00f9025624b84070711024624d85a701d9023e2a0831d003d017e00181f300be22f2045c88b110a21b40f9887681132194051887e80fb0d543ef869f106d00860108ac680f702dc002904880eb0fcc299864d0cae0f8c70890b280bf0fcc0a585b521b900e61e1803880971f8c0528930802f01a400b81630b0a00140258003023e168c0b2852f024d005e2c4805f025e005c68e84e713fe150c09f8c0a80d300140018069062e1264685909f02a205e474a80750b0a089a03ac0a103e101a600280690b4e110c0018229201a2c62036c579055e0bfa034c00300d201b43508e9502f205d407290c880db083c0b980eb20fd01a6025800480b70c5c050404f838a224442e801d10ed00f6006819103c2) (q (ReplayFast.packedGroup 6 0x2ac14f4031880e00c200ec01d001e003402f88b080632e5c6a38d4b01562efc60b817d164100762038015002e0044007801d000a148c64a8a7d000e21f40428c61047e32642d1818f05c2300c5038d4b0af2021c027808d0fb6250c26f8dd50c8a25a200ec015002e0044002800f0016169c0038031021e2e6c6a38d4b01560072018c523124a14cc0c78c6d136e0c846434015802200544b9888512c2428401a88ad023600c4002812c806b25cc00783f9000a00d465985a7192900d64b0803188b2016200ecbc1183605f419a401580220054462800f03b2259200ac00b001e005400682790b02106400783a7021e052c40383471cfe19d4308904e802b003c00a83a7003a23540a58286803b148c1fc8d491b81005629a8239109e222c1039001006100460088499006a0252008c0350022101c63680070129004600582df0862003c15b82e1002220fc46a8579000200544b980170932106c35f8317073607b40af836b080e260453f801d063e33d4065897c802b0b8441f800104f21dfc3bd82e505c6148c0a5905b0ce219d432b8d751c721a94190820309fe3b4c2a4854712fa0ff433386548023004400a8499001e0fe42038c86803f1afc18b815f080e2fda00ac41b001e0fe416f801500b61afc231815f02c60aac2038a7f13ce169410f4011831e003c1fc82e105be148c0088321003e003429a89b6803f063c00783f90a46076441b801f152625dc29889b6803f125c02c818f001e0fe44ba801d12ee007c2698c970b4e1d7a00fc39705860772008c18f001e0fe424b8bf9072e3212007c01f00160adc0018013001e0124008400f803e244c00180970016004c028818f0072003c6d8862d0c52195c6688e391a4e051c0a284fb09fe41dc00b8007093215244e28d0b04c608d45f5405180a2000c04b405185ee06ec0098049803e244c0c78039001e00d4203809509320e6c35f8285183500e600f8003012e10c4489800b031e043c15b83831216005c01c804916da306c456811a809300e400f8003012e244c00583831216005c15b810f08620e5c6a58b9a8073007c00180971226002c1c1890b002e0adc0c78431080e0e742d38d4b009d007e0098003012e002c13c852100c6007c0a38052803f015400b80510a66000c04b800b056e018c01c80490ada080402b86cd04c6183400f800f20ee1afc409903f0b81007e20a801e80730144031803880ab000c04b80510516241c1f9809480a7026c70540518006025c00582790a42018c20388e7031e07ec34088e5101a005c04d800718e20c4c5fb8e0b0b4e0ce40b481470505013e0878b88809b011c0be8060808b1504091403583aa41ea00bd0cf002d00b615b800a803f244c0ed8856802f004c00b83f907e623b400580630026005c1fc83f311da14842cf80490ada1b3432e8003112a09e46fc814d1c121a140798a48802f004c83d852100062254000856d002e2924241859b0d9a1b1c369860d19be18c40058e3706ca0b8413a8147003e0ca40d2907704c6170200bc001002e004c83d8521000622541c28063001609e41b28143003d006e00083f90091005e0098003112a006c20d8317093229242468575028e005c1fc83f311da1484707401b8026000c44a801b20f615b400f84150d6a002a00fc921001d006e0098003112a00141fc83f30d0a01244768459082a386c2b68aa50d9a04ac0054017949209dc000907b090615d485a400b8026000c0058017009a005c01a800b00c6004c29080030036298c36786d30c0a193432b8631003e099473d80f720b2431c0c7818b11521c1404188c6803f000c0168191001a150418e900b003e025a016c0630036298c3638cdf1dbe00b40228541063a402c00f837f2132241a022c7dd07e61f22016c01b00c6298c3638cdf131213fc101856f00ae098c6a980948037000c031801b0066150418e900b003e292401d86d10b62353c41983bf03c6204a00dc26500360364103825d0c02391c2b68818803701144014017806a002c0098003005a005c00d8803007a011602f87fc8037006c0318521033200cc18e81e1007f101c638403380c61e7401c879880370fac6ca8a48802f004c0058035005a00cc26f806314c61b4c31886c719be1b3c32b856f0006148401f804507d6365444a8e7b1c1e262419683290f7e080c0c7817d02f6150418e900b20f2005c16f8af7048e09b4046903d000215dc7da8a2f11d2243c7c98ae1052e1a2200bc01b0312001c5bc8259002e071c04685771f2606d425b4045800641642a4803d09fe262201fc03309be15bc001852104ca150c01e8e0f028e00fc20389c5066e28c46bf8eb3092a03a40b8403f8006099401e85210ade383c0318a630d9a18346388045000a091c20d803e808b02342ae85a7007f051c131848d092617040d2829b064e08d460d403380c6298c3638cdf0d9e195c001852101ee00cc01e898909fe15142a383eb04c636543df831d2016155400389f91816091c1b782d6806703dc0318a630d8e337c36786570a4200cc001803d1312080c27f85450a8e0fac1318d9505ce1efa019c0f700c6298c3638cdf0d9e195c2b780030a4200f47078989028e080c27f85450a8e0fac1318d950f7e150418e8555000e160c07f82591d2a00cc68788e91e3e43ec3898103032626541f690790b12) (ReplayFast.packedGroup 5 0x8c40048011003618ac314861319a23a1c71c814b0029006e1948db104c641b43f1401592c21f7c00a854100333a3c00e400985be002c29080090296016408c856d02f639bc129400984f238e47058cdf0ada189c6d88000800b008c2bc80050b22137c00582b70006006412781f51c9e01ac15581a501c23c7c29e85cd0036004425d803b11d21b3c004854a803714bc0154019804615e400285910046177426f800b00060c4c00f8541041a0d142448915001e004400c803b0d9e1b1c32b8cdf1a4e13fc2a283f9002e006c7d6896e803f0adc701831f0d950016011800b056e000c00285890052119c2348025003e004402e82b7063e11041ca401f80463934013856d0ad607bc1eb87d500b2017400b801e804f008c290800b04f23f547378e0b040618a40a3832d0d7e098c6a9849706f60e5c3e54025801609e40c4818f00d20004012856d1c1205ec08c40258002002c13c80030022125411b89728047002c0118279004e148403180250ade358473d858f05c21a047078fd50d9a1844314829d031606340bd820309fe08243068329005e0afc72581ab04c6099c021857f034a138c0e0860914ca17e400783f70b6d00960318521001609e415b802d001e167c00c86cf0d8e190c32b8cdf1a4e0bf427f8503006200044198365002e20bc2a2804b004a106c26f8839000e40f43ba403180c614842cf86d30c621b442d886cf0cae190c0c783f9077636c483484a70a8a0ef41dc82e504d2137c1c5834300fe276c373804b0dc500b60318521001600b400b819903c200ca016c0630a4209e40168e6f1faa382c32484ff0a06052c419804d103500b62b683d700b1009e01180030022009c41f882d005a20dc0f98824805b027c41f818f00160adc24a83ad03c2420c5fa84c900820c7c00288311c1a0bd2013c00b05c20c3c7e6802d0fc6063c6d8837500fa18ac24a90830c26009a016c00b061e0b842a0802d031e0dd41708db10c5e16c40f282f9125500b62a08001005a07944b9402da06224c2013c2e11f9a1e2c3ed40238006008c46a88bd1162017c0f9803d1199008e00580630046003c0138803031e011c3fe402780c615bc6b08dad05c21b3436981910c1a18c4106904a8047018c00583b5001a14d41328dad018600da00ec09f0a5e15e40dc817709110056297809f0af2008c85681b901be1642008c02d003a2354445801112ca005400b810f080e00d401385a7009d009e4458965021e101c01a80050062003c6a5839d023a009c08d807306da02ac6a3888b12ca043c49880350072169c5db403982fa111c4df8b1d00ce192c2198569025500d65cd8d471a96))) (q (ReplayFast.packedGroup 3 0xc46a801111790026002800300c6235445e8009002323340f988b08013000c00280630041001600582b70006008c0028063002200242ee83130a5e027c1598077008a006c00e83d91e263c2400c80150646081c0d8805f126a35140df401d8046000c2ee831300160adc03b8045063e35fc74d83068037002c15b800300ee011418f84951b2a069c16480d7060d002601182f105be000c00280630022002c15b852f013e0acc0dc800903a202ec0038019802a099410382c112ee38f44ad40158fca1f7c3ec87e70ae2105c2bf8d7a8013150400c906c800b002c13c82b70006008c00282df0b16163400382f11db6) (q (ReplayFast.packedGroup 1 0x1c11c83130bba0c7c00d803e80030014001800900220034290814100010036001818f00761b4c31890c720d206440068263041a354c0074011800a) (ReplayFast.packedGroup 0 0x1300160adc0018023000a00240008017007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21387 : (runProg 6 (evenMask 217) (s21387,get4 s21387 0) p21387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h47 h64 h78 h86 h94 h96 h103 h106 h124 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have good : Claims4 f s21387 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5332,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),Z6246,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2052,(R Z7454 u31 31),Z2052,Z2052⟩,Z3538⟩,⟨⟨(R u65 Z206 65),Z5482,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),(R Z6582 u31 31),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2328,(R (R Z7750 u46 46) u94 94),Z2328,Z2328⟩,Z3762⟩,⟨⟨(R u78 Z478 78),Z5674,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1473 u31 31),Z6964,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u53 Z2732 53),(R Z4382 u106 106)⟩,⟨⟨(R u15 Z716 15),(R (R Z5845 u112 112) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1831 4),(R (R Z7248 u31 31) u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z3015 57),(R (R Z4668 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5368 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1105 86),Z6322,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2126 121),(R Z7480 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3595⟩,⟨⟨Z281,(R Z5530 u126 126),Z281,Z281⟩,⟨Z1317,(R Z6662 u47 47),Z1317,Z1317⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7804 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3803⟩,⟨⟨(R u4 Z551 4),(R (R Z5718 u103 103) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1617 32),Z7022,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2755 53),(R (R Z4514 u103 103) u106 106)⟩,⟨⟨(R u65 Z854 65),Z6002,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1865,(R Z7290 u47 47),Z1865,Z1865⟩,(R Z3183 u46 46),Z5210⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5406 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1153 u31 31),Z6406,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2220,Z7641,Z2220,Z2220⟩,Z3651⟩,⟨⟨(R u4 Z351 4),Z5554,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1363 u31 31),(R Z6783 u94 94),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2607,Z3861⟩,⟨⟨(R u68 Z589 68),(R (R Z5757 u106 106) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1706,Z7076,Z1706,Z1706⟩,(R u127 (R u117 Z2847 117) 127),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨Z940,Z6078,Z940,Z940⟩,⟨(R Z1950 u46 46),(R Z7385 u47 47),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3359,(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5455 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1181,(R Z6498 u31 31),Z1181,Z1181⟩,⟨(R Z2266 u60 60),(R Z7699 u31 31),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3722⟩,⟨⟨(R u1 Z398 1),(R (R Z5653 u103 103) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1395 32),(R Z6892 u31 31),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2667,(R Z4274 u106 106)⟩,⟨⟨(R u78 Z683 78),(R Z5794 u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1779,(R Z7184 u46 46),Z1779,Z1779⟩,(R u121 Z2942 121),(R Z4623 u112 112)⟩,⟨⟨(R u4 Z978 4),Z6170,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,(R Z7430 u46 46),Z1984,Z1984⟩,Z3430,(R (R Z5294 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5336 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1041 53),Z6266,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z7458 u31 31) u47 47),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3543⟩,⟨⟨(R u65 Z218 65),(R (R Z5490 u112 112) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1277 121),Z6606,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R Z7757 u94 94),Z2336,Z2336⟩,Z3778⟩,⟨⟨(R u15 Z500 15),(R Z5683 u120 120),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6976,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u117 Z2738 117),Z4402⟩,⟨⟨Z758,Z5954,Z758,Z758⟩,⟨(R u4 Z1837 4),(R Z7259 u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u128 (R u124 Z3095 124) 128),(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5375 u106 106) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1118 86),(R Z6338 u47 47),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2151,(R Z7503 u31 31),Z2151,Z2151⟩,Z3615⟩,⟨⟨(R Z328 u79 79),(R (R Z5535 u103 103) u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1330,(R Z6678 u47 47),Z1330,Z1330⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7824 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3827⟩,⟨⟨(R u4 Z560 4),(R (R Z5728 u103 103) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z7034 u47 47),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u53 Z2761 53),(R Z4522 u103 103)⟩,⟨⟨(R Z885 u22 22),Z6022,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1885 53),(R Z7311 u31 31),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u127 Z3257 127),Z5216⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5424 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,Z6426,Z1160,Z1160⟩,⟨Z2230,(R (R Z7649 u47 47) u94 94),Z2230,Z2230⟩,Z3682⟩,⟨⟨(R u68 Z365 68),Z5561,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1370,(R Z6790 u47 47),Z1370,Z1370⟩,Z2613,Z3874⟩,⟨⟨(R u15 Z611 15),(R Z5763 u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1729,Z7080,Z1729,Z1729⟩,(R Z2883 u64 64),(R (R Z4574 u106 106) u120 120)⟩,⟨⟨Z950,Z6110,Z950,Z950⟩,⟨Z1957,(R Z7401 u94 94),Z1957,Z1957⟩,Z3376,(R Z5260 u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5459 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1202 32),(R Z6518 u46 46),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 Z2278 124),(R Z7703 u31 31),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3732⟩,⟨⟨(R u65 Z422 65),(R Z5657 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1418 u60 60),(R Z6907 u94 94),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u124 Z2694 124),Z4292⟩,⟨⟨(R u78 Z691 78),(R Z5805 u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1789,Z7197,Z1789,Z1789⟩,Z2946,(R Z4635 u120 120)⟩,⟨⟨(R u4 Z987 4),Z6190,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2003 u47 47),(R Z7435 u31 31),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3464,(R (R Z5308 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5354,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z6286,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7466,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3574⟩,⟨⟨(R Z250 u14 14),(R Z5501 u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1288,Z6622,Z1288,Z1288⟩,⟨(R Z2346 u125 125),(R (R Z7764 u46 46) u94 94),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3786⟩,⟨⟨Z517,(R (R Z5689 u112 112) u120 120),Z517,Z517⟩,⟨(R u32 Z1504 32),(R (R Z6992 u31 31) u94 94),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u117 Z2744 117),(R Z4416 u126 126)⟩,⟨⟨(R u32 Z778 32),Z5970,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1853 68),(R Z7263 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u124 (R Z3102 u123 123) 124),(R (R Z4716 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5388 u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1125 86),(R Z6362 u94 94),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2189,(R Z7597 u31 31),Z2189,Z2189⟩,Z3619⟩,⟨⟨Z334,(R (R Z5540 u103 103) u126 126),Z334,Z334⟩,⟨Z1338,(R Z6702 u47 47),Z1338,Z1338⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7833 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3831⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),Z7048,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2807 53),(R Z4536 u103 103)⟩,⟨⟨(R u86 Z901 86),Z6042,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1914 117),(R (R Z7353 u31 31) u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3337,(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5443 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1165,Z6442,Z1165,Z1165⟩,⟨(R Z2239 u123 123),(R Z7675 u47 47),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3691⟩,⟨⟨(R u68 Z372 68),(R Z5567 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1378,(R (R Z6839 u31 31) u94 94),Z1378,Z1378⟩,Z2639,Z3878⟩,⟨⟨(R u78 Z632 78),(R (R Z5769 u106 106) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1750,(R (R Z7128 u31 31) u94 94),Z1750,Z1750⟩,(R u57 Z2918 57),(R Z4594 u112 112)⟩,⟨⟨Z964,(R Z6130 u94 94),Z964,Z964⟩,⟨Z1965,Z7412,Z1965,Z1965⟩,Z3384,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5466 u106 106) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6546 u94 94),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7735 u31 31) u94 94),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3738⟩,⟨⟨(R u65 Z430 65),(R Z5664 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 Z1435 124),(R Z6923 u31 31),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u124 Z2707 124),(R Z4328 u103 103)⟩,⟨⟨(R u78 Z700 78),(R (R Z5819 u112 112) u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1815,(R Z7212 u47 47),Z1815,Z1815⟩,(R u57 Z2954 57),(R Z4654 u112 112)⟩,⟨⟨(R u68 Z1002 68),Z6213,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2033,Z7442,Z2033,Z2033⟩,Z3489,(R Z5320 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5363 u103 103) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1065 117),Z6306,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2095 57),(R Z7475 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3589⟩,⟨⟨(R u86 Z264 86),Z5523,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1305,Z6646,Z1305,Z1305⟩,⟨(R u127 Z2439 127),(R (R Z7784 u31 31) u47 47),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3792⟩,⟨⟨Z543,(R (R Z5709 u103 103) u106 106),Z543,Z543⟩,⟨(R u127 Z1592 127),(R (R Z7005 u31 31) u46 46),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u117 Z2751 117),Z4479⟩,⟨⟨(R u65 Z843 65),Z5986,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),(R Z7279 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z3179 u46 46) u64 64),(R Z5197 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5397 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,Z6382,Z1129,Z1129⟩,⟨(R Z2212 u47 47),(R Z7620 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3641⟩,⟨⟨(R u4 Z341 4),(R Z5546 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1344,(R Z6738 u94 94),Z1344,Z1344⟩,⟨Z2581,(R (R Z7843 u46 46) u47 47),Z2581,Z2581⟩,Z3837⟩,⟨⟨(R u68 Z581 68),(R (R Z5745 u103 103) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1694 65),Z7070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2819 53),(R (R Z4548 u103 103) u126 126)⟩,⟨⟨Z924,(R Z6066 u31 31),Z924,Z924⟩,⟨(R Z1945 u46 46),(R Z7365 u31 31),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3352,Z5229⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5448,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,Z6470,Z1177,Z1177⟩,⟨Z2243,(R Z7691 u94 94),Z2243,Z2243⟩,Z3716⟩,⟨⟨(R u68 Z379 68),(R Z5573 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1391 u123 123),(R Z6848 u31 31),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R Z2660 u123 123),(R Z4212 u103 103)⟩,⟨⟨(R Z651 u79 79),(R (R Z5777 u106 106) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1763 u106 106),(R Z7155 u47 47),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u57 Z2929 57),(R Z4614 u126 126)⟩,⟨⟨Z969,Z6146,Z969,Z969⟩,⟨Z1973,Z7421,Z1973,Z1973⟩,Z3417,(R (R Z5275 u106 106) u126 126)⟩⟩,⟨⟨⟨Z175,Z5475,Z175,Z175⟩,⟨(R u57 Z1248 57),(R Z6562 u94 94),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2322,(R (R Z7739 u31 31) u94 94),Z2322,Z2322⟩,Z3758⟩,⟨⟨(R Z461 u14 14),(R (R Z5668 u106 106) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1455,Z6940,Z1455,Z1455⟩,(R u53 Z2724 53),(R Z4362 u126 126)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5833 u120 120) u126 126),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1822 4),(R Z7229 u31 31),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u124 (R u121 Z2976 121) 124),(R (R Z4660 u112 112) u120 120)⟩,⟨⟨(R u68 Z1010 68),Z6226,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2044,(R (R Z7449 u46 46) u94 94),Z2044,Z2044⟩,Z3498,(R Z5325 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5333 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R Z6254 u94 94),Z1023,Z1023⟩,⟨Z2053,(R Z7455 u31 31),Z2053,Z2053⟩,Z3539⟩,⟨⟨(R u65 Z212 65),(R Z5484 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),(R (R Z6586 u31 31) u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2330,(R (R Z7751 u47 47) u94 94),Z2330,Z2330⟩,Z3763⟩,⟨⟨(R Z490 u106 106),(R Z5676 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1485,(R Z6968 u47 47),Z1485,Z1485⟩,(R u53 Z2735 53),Z4386⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R Z5848 u112 112) u120 120) u126 126),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u4 Z1833 4),(R Z7251 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u128 (R u124 Z3089 124) 128),(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5369 u103 103) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1108 86),Z6326,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u121 Z2128 121),(R (R Z7483 u46 46) u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3596⟩,⟨⟨(R u15 Z295 15),(R (R Z5532 u103 103) u106 106),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1322,Z6666,Z1322,Z1322⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7805 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3806⟩,⟨⟨(R u4 Z554 4),(R (R Z5721 u103 103) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1618 32),(R Z7024 u47 47),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 Z2756 53),(R (R Z4516 u103 103) u106 106)⟩,⟨⟨Z859,Z6006,Z859,Z859⟩,⟨Z1871,(R Z7298 u31 31),Z1871,Z1871⟩,(R u128 (R u127 Z3245 127) 128),(R Z5211 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5413 u120 120) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1154 u31 31),(R Z6414 u31 31),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2222,(R (R Z7643 u31 31) u94 94),Z2222,Z2222⟩,Z3675⟩,⟨⟨(R u4 Z352 4),(R Z5555 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1364 u31 31),(R Z6784 u31 31),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2608,Z3866⟩,⟨⟨(R u68 Z590 68),(R (R Z5759 u106 106) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1712,Z7077,Z1712,Z1712⟩,Z2878,(R Z4566 u106 106)⟩,⟨⟨Z941,(R Z6086 u46 46),Z941,Z941⟩,⟨Z1951,(R (R Z7392 u46 46) u47 47),Z1951,Z1951⟩,Z3372,Z5249⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5456 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,Z6502,Z1182,Z1182⟩,⟨(R Z2267 u60 60),(R Z7700 u31 31),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3726⟩,⟨⟨(R u65 Z415 65),(R Z5654 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1399 32),(R Z6898 u47 47),(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2672,(R Z4275 u106 106)⟩,⟨⟨(R u78 Z685 78),(R (R Z5798 u112 112) u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1782,(R Z7185 u47 47),Z1782,Z1782⟩,(R u121 Z2943 121),(R Z4624 u112 112)⟩,⟨⟨(R u4 Z980 4),Z6174,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1998 u47 47),(R Z7431 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3441,(R (R Z5296 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5338 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),Z6270,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7459 u31 31),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3550⟩,⟨⟨(R u65 Z219 65),(R (R Z5492 u112 112) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),Z6610,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u125 125),(R (R Z7759 u46 46) u94 94),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3780⟩,⟨⟨(R u15 Z505 15),(R Z5685 u126 126),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6979 u47 47),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u117 Z2740 117),Z4404⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5958,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u4 Z1838 4),(R Z7260 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u128 (R u124 Z3096 124) 128),(R (R Z4713 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5378 u106 106) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1121 86),Z6342,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2156,(R (R Z7522 u31 31) u94 94),Z2156,Z2156⟩,Z3616⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5536 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1335 u94 94),Z6682,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7825,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3828⟩,⟨⟨(R u4 Z561 4),(R (R Z5730 u103 103) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z7038,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u117 Z2785 117),(R Z4524 u103 103)⟩,⟨⟨(R Z887 u22 22),Z6030,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1903 117),(R Z7333 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z5220 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5425,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z6430,Z1161,Z1161⟩,⟨Z2233,(R Z7650 u94 94),Z2233,Z2233⟩,Z3683⟩,⟨⟨(R u68 Z366 68),(R Z5562 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1372,(R Z6820 u31 31),Z1372,Z1372⟩,Z2623,Z3875⟩,⟨⟨(R u15 Z615 15),(R (R Z5764 u106 106) u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1734,(R Z7109 u31 31),Z1734,Z1734⟩,(R Z2884 u64 64),(R (R Z4575 u106 106) u120 120)⟩,⟨⟨Z954,Z6114,Z954,Z954⟩,⟨Z1961,(R Z7402 u31 31),Z1961,Z1961⟩,Z3378,(R (R Z5261 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5460 u103 103) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1205 u22 22),Z6526,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7719 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3733⟩,⟨⟨(R u65 Z424 65),(R (R Z5659 u103 103) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1423,(R Z6908 u31 31),Z1423,Z1423⟩,(R u124 Z2700 124),Z4296⟩,⟨⟨(R u78 Z693 78),(R Z5809 u126 126),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1805,(R Z7198 u46 46),Z1805,Z1805⟩,(R u57 Z2951 57),(R Z4636 u120 120)⟩,⟨⟨(R u4 Z989 4),Z6202,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,Z7438,Z2030,Z2030⟩,Z3465,(R Z5316 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5356 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z6294,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2083,Z7468,Z2083,Z2083⟩,Z3575⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R Z5504 u120 120) u126 126),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1299,Z6630,Z1299,Z1299⟩,⟨(R Z2347 u125 125),(R (R Z7772 u31 31) u46 46),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3787⟩,⟨⟨Z535,(R (R Z5691 u112 112) u126 126),Z535,Z535⟩,⟨Z1507,(R Z6995 u94 94),Z1507,Z1507⟩,(R u117 Z2745 117),(R Z4474 u106 106)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5974,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u68 Z1854 68),Z7267,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 (R u53 Z3110 53) 57),Z5193⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5390 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z6366 u31 31),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2191,(R Z7599 u31 31),Z2191,Z2191⟩,Z3620⟩,⟨⟨(R u4 Z335 4),(R Z5543 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1339 u94 94),Z6716,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7834 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3832⟩,⟨⟨(R u68 Z574 68),(R (R Z5739 u103 103) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1680,(R Z7050 u47 47),Z1680,Z1680⟩,(R u53 Z2809 53),(R (R Z4537 u103 103) u120 120)⟩,⟨⟨(R u86 Z908 86),Z6046,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1917 117),(R Z7356 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3339,Z5226⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5444 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1169,Z6450,Z1169,Z1169⟩,⟨(R Z2240 u123 123),(R Z7679 u47 47),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3696⟩,⟨⟨(R u68 Z373 68),(R (R Z5568 u112 112) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1379,(R (R Z6844 u46 46) u94 94),Z1379,Z1379⟩,Z2645,Z3879⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1760 u106 106),(R (R Z7133 u46 46) u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 Z2926 57),(R Z4596 u112 112)⟩,⟨⟨Z966,(R Z6134 u31 31),Z966,Z966⟩,⟨Z1968,(R Z7414 u31 31),Z1968,Z1968⟩,Z3412,(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5467 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,(R Z6550 u94 94),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7736 u31 31) u94 94),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3739⟩,⟨⟨(R u65 Z431 65),(R (R Z5665 u106 106) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1436 124),(R Z6928 u46 46),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R Z2715 u120 120),(R Z4330 u106 106)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5821 u112 112) u126 126),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1816 u103 103),Z7220,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u57 Z2955 57),(R Z4656 u112 112)⟩,⟨⟨(R u68 Z1004 68),Z6214,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2038,(R (R Z7444 u31 31) u94 94),Z2038,Z2038⟩,Z3491,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5365 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R Z6310 u94 94),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),(R Z7476 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3591⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z5525 u112 112),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1310,Z6654,Z1310,Z1310⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z7787 u31 31) u46 46),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3794⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5710 u103 103) u106 106) u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u127 Z1594 127),(R (R Z7006 u31 31) u47 47),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R u117 Z2752 117) u125 125),Z4480⟩,⟨⟨(R u65 Z845 65),(R Z5990 u94 94),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R Z7280 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z3180 u64 64),Z5200⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5398 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1135,(R Z6386 u46 46),Z1135,Z1135⟩,⟨(R Z2215 u47 47),(R Z7634 u31 31),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3642⟩,⟨⟨(R u4 Z345 4),(R (R Z5547 u106 106) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,Z6740,Z1349,Z1349⟩,Z2582,Z3839⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5748 u103 103) u120 120) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),Z7071,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2822 53),(R Z4554 u106 106)⟩,⟨⟨Z930,Z6070,Z930,Z930⟩,⟨(R Z1946 u46 46),(R (R Z7367 u31 31) u47 47),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3353,(R Z5231 u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5450 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R Z6478 u46 46),Z1178,Z1178⟩,⟨Z2246,(R (R Z7693 u46 46) u94 94),Z2246,Z2246⟩,Z3718⟩,⟨⟨Z387,(R Z5575 u126 126),Z387,Z387⟩,⟨(R Z1392 u123 123),(R (R Z6852 u31 31) u46 46),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R Z2661 u123 123),(R Z4228 u112 112)⟩,⟨⟨(R u78 Z679 78),(R (R Z5781 u106 106) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1764 u106 106),(R Z7159 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u121 Z2932 121),(R Z4616 u126 126)⟩,⟨⟨Z970,Z6150,Z970,Z970⟩,⟨Z1974,Z7423,Z1974,Z1974⟩,Z3420,(R Z5283 u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5477 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1253 57),(R Z6570 u31 31),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2323,(R (R Z7744 u46 46) u94 94),Z2323,Z2323⟩,Z3759⟩,⟨⟨(R Z462 u14 14),(R (R Z5670 u106 106) u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1469 u31 31),(R Z6942 u46 46),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u53 Z2725 53),Z4374⟩,⟨⟨(R u15 Z706 15),(R (R Z5839 u112 112) u120 120),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1825 4),(R Z7235 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2981 121),(R (R Z4665 u112 112) u126 126)⟩,⟨⟨(R u68 Z1012 68),Z6234,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2045,(R (R Z7450 u47 47) u94 94),Z2045,Z2045⟩,Z3500,Z5328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5334,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1036 53),(R Z6258 u31 31),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2056,(R Z7456 u31 31),Z2056,Z2056⟩,Z3540⟩,⟨⟨(R u65 Z213 65),(R Z5486 u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1274 121),(R Z6594 u31 31),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,(R (R Z7755 u46 46) u94 94),Z2332,Z2332⟩,Z3764⟩,⟨⟨Z493,(R Z5678 u126 126),Z493,Z493⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6972 u94 94),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u53 Z2736 53),(R Z4393 u112 112)⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z5858 u120 120) u126 126),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u4 Z1834 4),(R (R Z7253 u46 46) u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u128 (R u124 Z3090 124) 128),(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5371 u103 103) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1114 86),Z6330,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2131 u106 106),(R Z7484 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3613⟩,⟨⟨(R u15 Z301 15),(R Z5533 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1328,(R Z6673 u46 46),Z1328,Z1328⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7819 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3823⟩,⟨⟨(R u4 Z555 4),(R (R Z5723 u103 103) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1620 32),(R Z7028 u47 47),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2758 53),(R Z4518 u103 103)⟩,⟨⟨Z864,Z6010,Z864,Z864⟩,⟨(R u53 Z1874 53),(R Z7303 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u128 (R u127 Z3246 127) 128),Z5214⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5420 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1155 u31 31),Z6418,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2224,(R Z7646 u94 94),Z2224,Z2224⟩,Z3677⟩,⟨⟨(R u4 Z353 4),(R Z5557 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1368,Z6787,Z1368,Z1368⟩,Z2610,Z3868⟩,⟨⟨(R u68 Z592 68),(R (R Z5761 u106 106) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1720,(R Z7078 u46 46),Z1720,Z1720⟩,(R Z2880 u64 64),(R Z4572 u106 106)⟩,⟨⟨Z942,Z6094,Z942,Z942⟩,⟨Z1952,(R Z7395 u47 47),Z1952,Z1952⟩,Z3373,(R Z5251 u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5457 u103 103) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1191 32),Z6510,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2268 u60 60),(R (R Z7701 u31 31) u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3727⟩,⟨⟨(R u65 Z418 65),(R Z5655 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1400 32),Z6902,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2678,(R Z4286 u112 112)⟩,⟨⟨(R u78 Z687 78),(R (R Z5800 u112 112) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1787,Z7191,Z1787,Z1787⟩,(R u121 Z2944 121),(R Z4633 u120 120)⟩,⟨⟨(R u4 Z984 4),Z6178,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2001 u47 47),Z7432,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3460,(R Z5301 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5352 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z6274,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z7462,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3566⟩,⟨⟨Z225,(R Z5495 u120 120),Z225,Z225⟩,⟨(R u121 Z1280 121),(R Z6614 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u125 125),(R (R Z7760 u47 47) u94 94),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3782⟩,⟨⟨(R u15 Z506 15),(R Z5687 u112 112),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1499 u125 125),(R Z6983 u31 31),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u117 Z2741 117),(R Z4406 u120 120)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5962,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u68 Z1848 68),(R (R Z7261 u31 31) u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u128 (R u124 Z3097 124) 128),(R (R Z4714 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5380 u106 106) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u86 Z1123 86) u94 94),Z6350,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R Z2157 u46 46),(R (R Z7527 u46 46) u94 94),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3617⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z5537 u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1336 u94 94),(R (R Z6690 u46 46) u47 47),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7827 u46 46) u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3829⟩,⟨⟨(R u4 Z563 4),(R (R Z5732 u103 103) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z7042,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R u117 (R u86 Z2786 86) 117),(R (R Z4526 u103 103) u112 112)⟩,⟨⟨(R u86 Z895 86),Z6034,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1905 117),(R Z7334 u31 31),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3317,Z5223⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5427 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,(R Z6434 u46 46),Z1163,Z1163⟩,⟨(R Z2236 u123 123),(R Z7655 u31 31),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3684⟩,⟨⟨(R u68 Z367 68),(R Z5564 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1373,(R Z6830 u31 31),Z1373,Z1373⟩,Z2634,Z3876⟩,⟨⟨(R Z624 u14 14),(R (R Z5766 u106 106) u126 126),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1735,(R Z7119 u31 31),Z1735,Z1735⟩,(R Z2885 u64 64),(R (R Z4576 u106 106) u120 120)⟩,⟨⟨Z956,Z6122,Z956,Z956⟩,⟨Z1962,Z7405,Z1962,Z1962⟩,Z3380,(R (R Z5264 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5462 u103 103) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1209 86),(R (R Z6534 u31 31) u94 94),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2295,(R Z7720 u47 47),Z2295,Z2295⟩,Z3735⟩,⟨⟨(R u65 Z427 65),(R (R Z5661 u103 103) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1424 124),(R Z6913 u46 46),(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u124 Z2701 124),(R Z4298 u120 120)⟩,⟨⟨(R u78 Z696 78),(R (R Z5812 u120 120) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1813 u103 103),(R Z7199 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u57 Z2952 57),(R Z4642 u126 126)⟩,⟨⟨(R u4 Z990 4),Z6206,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2031,(R Z7440 u46 46),Z2031,Z2031⟩,Z3467,(R Z5317 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5359 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),Z6298,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2086 57),(R Z7471 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3577⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z5521 u103 103),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1300,Z6634,Z1300,Z1300⟩,⟨(R u78 Z2383 78),(R Z7782 u31 31),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3789⟩,⟨⟨(R Z540 u79 79),(R Z5696 u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1513 32),(R (R Z6998 u47 47) u94 94),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u117 Z2747 117),Z4477⟩,⟨⟨(R u1 Z814 1),Z5978,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),(R Z7275 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 (R u53 Z3122 53) 57),Z5194⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5393 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 Z1127 86) u94 94),Z6370,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2198,(R (R Z7602 u31 31) u47 47),Z2198,Z2198⟩,Z3625⟩,⟨⟨(R u4 Z339 4),(R (R Z5544 u106 106) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1340 u94 94),Z6725,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2560,(R (R Z7837 u46 46) u47 47),Z2560,Z2560⟩,Z3833⟩,⟨⟨(R u68 Z577 68),(R (R Z5741 u103 103) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),(R Z7059 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2810 53),(R (R Z4538 u103 103) u120 120)⟩,⟨⟨Z914,Z6050,Z914,Z914⟩,⟨Z1924,(R (R Z7359 u47 47) u94 94),Z1924,Z1924⟩,Z3341,Z5227⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5445,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1175,(R Z6454 u94 94),Z1175,Z1175⟩,⟨(R Z2241 u123 123),(R (R Z7682 u46 46) u47 47),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3707⟩,⟨⟨(R u68 Z377 68),(R (R Z5570 u112 112) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1389 u123 123),(R (R Z6845 u47 47) u94 94),(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2649,Z3881⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5772 u106 106) u112 112) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1761,(R (R Z7134 u47 47) u94 94),Z1761,Z1761⟩,(R u57 Z2927 57),Z4604⟩,⟨⟨Z967,Z6138,Z967,Z967⟩,⟨Z1971,Z7417,Z1971,Z1971⟩,Z3413,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5469 u106 106) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),(R (R Z6554 u46 46) u94 94),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u46 46),(R (R (R Z7737 u31 31) u46 46) u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3741⟩,⟨⟨Z436,(R Z5666 u106 106),Z436,Z436⟩,⟨(R Z1441 u96 96),(R Z6929 u47 47),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u53 Z2721 53),(R Z4342 u112 112)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5826 u126 126),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1817 u103 103),(R Z7224 u47 47),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z2956 57),(R (R Z4658 u112 112) u120 120)⟩,⟨⟨(R u68 Z1006 68),(R Z6218 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2040,(R Z7445 u94 94),Z2040,Z2040⟩,Z3493,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5366 u103 103) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R Z6314 u31 31),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z7477,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3593⟩,⟨⟨(R u86 Z270 86),Z5527,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1311,(R Z6658 u46 46),Z1311,Z1311⟩,⟨Z2472,(R (R Z7788 u31 31) u47 47),Z2472,Z2472⟩,Z3799⟩,⟨⟨(R Z545 u79 79),(R (R (R Z5713 u103 103) u106 106) u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u127 Z1597 127),Z7016,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2753,(R Z4488 u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z5994 u31 31),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1863 68),(R Z7284 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R Z3181 u46 46) u64 64),(R Z5201 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5399 u112 112) u120 120),Z88,Z88⟩,⟨(R Z1150 u31 31),Z6394,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2217,Z7637,Z2217,Z2217⟩,Z3645⟩,⟨⟨(R u4 Z346 4),(R (R Z5549 u106 106) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1351,(R Z6761 u47 47),Z1351,Z1351⟩,Z2585,Z3840⟩,⟨⟨(R u68 Z586 68),(R Z5753 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1700 65),(R Z7072 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 (R u117 Z2843 117) 127),(R Z4558 u106 106)⟩,⟨⟨Z935,Z6074,Z935,Z935⟩,⟨(R Z1948 u46 46),(R Z7368 u31 31),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3355,(R Z5233 u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5452 u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1179,Z6486,Z1179,Z1179⟩,⟨Z2253,(R (R Z7694 u47 47) u94 94),Z2253,Z2253⟩,Z3719⟩,⟨⟨(R u1 Z389 1),(R Z5579 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u123 123),(R Z6854 u31 31),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R Z2665 u123 123),Z4256⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5784 u106 106) u120 120) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1765,(R Z7160 u47 47),Z1765,Z1765⟩,(R u121 Z2933 121),(R Z4621 u112 112)⟩,⟨⟨(R u4 Z973 4),(R Z6154 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1975,(R Z7425 u31 31),Z1975,Z1975⟩,Z3422,(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5479 u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1265 121),(R Z6577 u31 31),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2325,(R (R Z7745 u47 47) u94 94),Z2325,Z2325⟩,Z3760⟩,⟨⟨(R Z465 u14 14),Z5672,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1470 u31 31),(R Z6943 u47 47),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u53 Z2728 53),(R Z4378 u103 103)⟩,⟨⟨(R u15 Z707 15),(R (R Z5841 u112 112) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1827 4),(R Z7239 u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z3013 57),(R (R Z4666 u112 112) u126 126)⟩,⟨⟨(R u68 Z1013 68),Z6238,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2046,(R Z7451 u94 94),Z2046,Z2046⟩,Z3505,(R Z5329 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5335,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),Z6262,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z7457 u31 31) u46 46),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3542⟩,⟨⟨(R u65 Z214 65),(R Z5488 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1276 121),Z6602,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R (R Z7756 u47 47) u94 94),Z2334,Z2334⟩,Z3776⟩,⟨⟨(R u15 Z499 15),(R Z5680 u112 112),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6973 u31 31),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u117 Z2737 117),(R Z4394 u112 112)⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z5864 u120 120) u126 126),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u4 Z1836 4),(R (R Z7254 u47 47) u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u128 (R u124 Z3091 124) 128),(R Z4686 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5374 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1115 86),(R Z6334 u46 46),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2150,(R Z7486 u47 47),Z2150,Z2150⟩,Z3614⟩,⟨⟨Z304,(R Z5534 u103 103),Z304,Z304⟩,⟨Z1329,(R Z6674 u46 46),Z1329,Z1329⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7820 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3826⟩,⟨⟨(R u4 Z557 4),(R (R Z5725 u103 103) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1623 32),(R (R Z7031 u46 46) u47 47),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2759 53),(R Z4520 u103 103)⟩,⟨⟨Z879,(R Z6014 u46 46),Z879,Z879⟩,⟨(R u53 Z1879 53),(R Z7304 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u128 (R u127 Z3247 127) 128),(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5421 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1157,Z6422,Z1157,Z1157⟩,⟨Z2228,(R (R Z7648 u46 46) u94 94),Z2228,Z2228⟩,Z3680⟩,⟨⟨(R u68 Z361 68),(R Z5559 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1369,(R Z6789 u46 46),Z1369,Z1369⟩,Z2611,Z3873⟩,⟨⟨Z599,(R Z5762 u106 106),Z599,Z599⟩,⟨Z1726,(R Z7079 u47 47),Z1726,Z1726⟩,(R Z2881 u64 64),(R (R Z4573 u106 106) u120 120)⟩,⟨⟨Z948,Z6106,Z948,Z948⟩,⟨Z1955,Z7400,Z1955,Z1955⟩,Z3375,(R Z5256 u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5458 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1200 32),Z6514,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u124 Z2276 124),(R (R Z7702 u31 31) u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3729⟩,⟨⟨(R u65 Z421 65),(R (R Z5656 u103 103) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1405 32),Z6904,(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R Z2690 u60 60),Z4291⟩,⟨⟨(R u78 Z689 78),Z5802,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1788,(R Z7193 u31 31),Z1788,Z1788⟩,(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z4634 u120 120)⟩,⟨⟨(R u4 Z986 4),Z6182,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2002 u47 47),(R Z7434 u94 94),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3462,(R Z5305 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5353 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z6278 u46 46),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z7464 u46 46),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3572⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z5497 u126 126),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1282,(R Z6618 u47 47),Z1282,Z1282⟩,⟨(R Z2345 u125 125),(R (R (R Z7763 u46 46) u47 47) u94 94),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3784⟩,⟨⟨(R u15 Z512 15),(R Z5688 u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 Z1501 32),(R Z6989 u47 47),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u117 Z2742 117),(R Z4414 u126 126)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5966,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1851 68),(R (R Z7262 u31 31) u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u124 Z3098 124),(R (R Z4715 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5383 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R u86 Z1124 86) u94 94),Z6358,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R Z2161 u46 46),(R (R Z7588 u31 31) u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3618⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z5538 u103 103) u120 120),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1337 u94 94),(R Z6694 u46 46),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7830 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3830⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5734 u103 103) u112 112) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z7044 u31 31),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u117 (R u86 Z2789 86) 117),(R (R Z4528 u103 103) u112 112)⟩,⟨⟨(R u86 Z897 86),Z6038,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1907 117),(R Z7340 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3331,(R Z5224 u103 103)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5429 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1164,(R Z6438 u47 47),Z1164,Z1164⟩,⟨(R Z2238 u123 123),(R (R Z7656 u31 31) u46 46),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3686⟩,⟨⟨(R u68 Z371 68),(R Z5566 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1375,(R Z6835 u46 46),Z1375,Z1375⟩,Z2635,Z3877⟩,⟨⟨(R u78 Z631 78),(R (R Z5768 u106 106) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1744,(R Z7124 u46 46),Z1744,Z1744⟩,(R u57 Z2917 57),(R (R Z4582 u106 106) u126 126)⟩,⟨⟨Z961,Z6126,Z961,Z961⟩,⟨Z1963,(R Z7408 u47 47),Z1963,Z1963⟩,Z3382,(R (R Z5266 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5465 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1211 86),(R Z6538 u94 94),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7727 u46 46) u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3737⟩,⟨⟨(R u65 Z428 65),(R Z5663 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 Z1430 124),(R Z6914 u47 47),(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u124 Z2706 124),(R Z4308 u126 126)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5817 u112 112),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1814 u103 103),(R Z7206 u31 31),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 Z2953 57),(R Z4652 u112 112)⟩,⟨⟨(R u68 Z999 68),Z6210,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2032,(R Z7441 u47 47),Z2032,Z2032⟩,Z3488,Z5318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5361 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z6302,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2089 57),Z7474,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3586⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z5522 u106 106),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1302,(R Z6642 u47 47),Z1302,Z1302⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R Z7783 u31 31) u46 46),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3791⟩,⟨⟨(R Z541 u79 79),(R (R Z5703 u120 120) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1590,(R Z7003 u31 31),Z1590,Z1590⟩,(R u117 Z2748 117),Z4478⟩,⟨⟨(R u65 Z840 65),Z5982,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),Z7278,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 (R u53 Z3123 53) 57),Z5196⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5395 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u86 Z1128 86) u94 94),Z6378,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z2210 u47 47),(R Z7603 u31 31),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3635⟩,⟨⟨(R u4 Z340 4),(R Z5545 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1341,(R Z6728 u47 47),Z1341,Z1341⟩,⟨Z2576,(R Z7840 u47 47),Z2576,Z2576⟩,Z3835⟩,⟨⟨(R u68 Z580 68),(R (R Z5743 u103 103) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),Z7068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2818 53),(R (R Z4546 u103 103) u126 126)⟩,⟨⟨Z917,Z6054,Z917,Z917⟩,⟨Z1937,(R Z7364 u31 31),Z1937,Z1937⟩,Z3351,(R Z5228 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5447 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1176,Z6462,Z1176,Z1176⟩,⟨Z2242,(R (R Z7688 u31 31) u94 94),Z2242,Z2242⟩,Z3710⟩,⟨⟨(R u68 Z378 68),Z5572,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1390 u123 123),(R Z6846 u94 94),(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2658,(R Z3930 u103 103)⟩,⟨⟨(R u78 Z635 78),(R (R Z5775 u106 106) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1762 u106 106),(R (R Z7141 u31 31) u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 Z2928 57),(R Z4608 u120 120)⟩,⟨⟨Z968,Z6142,Z968,Z968⟩,⟨Z1972,(R Z7420 u47 47),Z1972,Z1972⟩,Z3415,(R (R Z5273 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5471 u106 106) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),(R (R Z6558 u47 47) u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2321 u47 47),(R (R (R Z7738 u31 31) u47 47) u94 94),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3756⟩,⟨⟨Z440,(R Z5667 u106 106),Z440,Z440⟩,⟨Z1447,(R Z6937 u31 31),Z1447,Z1447⟩,(R u53 Z2722 53),(R Z4344 u112 112)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5830 u126 126),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1818,(R Z7228 u94 94),Z1818,Z1818⟩,(R u124 (R u121 Z2974 121) 124),(R (R Z4659 u112 112) u120 120)⟩,⟨⟨(R u68 Z1008 68),(R Z6222 u47 47),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2042,(R Z7447 u94 94),Z2042,Z2042⟩,Z3495,(R Z5323 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5367 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1103 86),Z6318,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u121 Z2125 121),(R Z7479 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3594⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z5528 u120 120),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1316,(R Z6661 u47 47),Z1316,Z1316⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7791 u31 31) u46 46) u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3800⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5715 u103 103) u106 106) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7019 u47 47),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u53 Z2754 53),(R Z4506 u126 126)⟩,⟨⟨(R u65 Z851 65),Z5998,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),(R (R Z7287 u46 46) u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z3182 u46 46) u64 64),(R Z5206 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5401 u112 112) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1151 u31 31),Z6402,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2219,(R Z7640 u47 47),Z2219,Z2219⟩,Z3649⟩,⟨⟨(R u4 Z347 4),Z5553,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1362 u31 31),Z6781,(R Z1362 u31 31),(R Z1362 u31 31)⟩,Z2602,Z3854⟩,⟨⟨(R u68 Z587 68),(R (R Z5754 u106 106) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1703 65),(R Z7073 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2845 117),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z938,Z6077,Z938,Z938⟩,⟨(R Z1949 u46 46),Z7383,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3357,(R Z5247 u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5454 u103 103) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1180,(R Z6494 u94 94),Z1180,Z1180⟩,⟨Z2255,(R Z7695 u94 94),Z2255,Z2255⟩,Z3721⟩,⟨⟨(R u1 Z392 1),(R (R Z5582 u120 120) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z6871 u47 47),Z1394,Z1394⟩,Z2666,Z4260⟩,⟨⟨(R u78 Z682 78),(R Z5792 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1773,(R Z7179 u31 31),Z1773,Z1773⟩,(R u121 Z2934 121),(R Z4622 u112 112)⟩,⟨⟨(R u4 Z976 4),Z6162,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1976,Z7428,Z1976,Z1976⟩,Z3424,(R Z5290 u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5481 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),(R Z6578 u31 31),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2326,(R Z7746 u94 94),Z2326,Z2326⟩,Z3761⟩,⟨⟨(R u78 Z472 78),(R Z5673 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1471 u31 31),(R Z6956 u47 47),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u53 Z2729 53),(R Z4380 u103 103)⟩,⟨⟨(R u15 Z710 15),(R (R Z5843 u112 112) u120 120),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1828 4),(R Z7245 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z3014 57),(R (R Z4667 u112 112) u126 126)⟩,⟨⟨(R u68 Z1015 68),Z6242,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2050,(R Z7453 u31 31),Z2050,Z2050⟩,Z3536,(R Z5330 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21387 ok21387)
