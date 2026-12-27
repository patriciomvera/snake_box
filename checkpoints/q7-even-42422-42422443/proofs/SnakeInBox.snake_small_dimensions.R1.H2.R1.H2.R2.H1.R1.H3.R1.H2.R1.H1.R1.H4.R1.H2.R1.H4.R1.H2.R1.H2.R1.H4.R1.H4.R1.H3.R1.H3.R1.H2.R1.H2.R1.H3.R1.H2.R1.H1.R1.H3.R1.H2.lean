import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s17816 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144001175226777630) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 1022408384407977998) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107553867) (lf 114361021104176) (lf 6107553867) (lf 6107553867)) (lf 3195139)) (node (node (lf 1646737) (lf 139646432886828) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 1044959920871243838) (lf 26941189316623) (lf 26941189316623)) (lf 135804116066455) (lf 3547567)) (node (node (lf 1204243) (lf 9371909858729212428340) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 101164599672846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 62129454243941) (lf 1026907583170199559)) (node (node (lf 12684894363) (lf 1035941170838618188) (lf 12684894363) (lf 12684894363)) (node (lf 139650796044462) (lf 8560117997202043240474) (lf 139650796044462) (lf 139650796044462)) (lf 13577312605488510795824) (lf 102263507599418))) (node (node (node (lf 1204359) (lf 86868935229470) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 15234924564) (lf 127005338427555) (lf 127005338427555)) (node (lf 1071971074416656582) (lf 108864268189756) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3260685)) (node (node (lf 13624270987) (lf 8053801004) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 7969660049559096819724) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1040475) (lf 3391845)) (node (node (lf 1243006692703223812) (lf 1144013269855338548) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416614552) (lf 7674566191972782178324) (lf 12416614552) (lf 12416614552)) (lf 893027) (lf 126452763508780)) (node (node (lf 846764701211852940) (lf 1144027563506401358) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1441184869865881632) (lf 7969786161343779700768) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 1859763) (lf 113258624057422))) (node (node (node (lf 1220741) (lf 8412679154799943008286) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 1022418281489170468) (lf 11879653543) (lf 11879653543)) (lf 114912791167120) (lf 3293463)) (node (node (lf 81605370723245044522893318) (lf 8486340039101441851438) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879694480) (lf 7674638245168773726220) (lf 11879694480) (lf 11879694480)) (lf 5973352481) (lf 3391859)) (node (node (lf 7895918115861830975622) (lf 7516930102) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124085) (lf 103364025614356) (lf 4094124085) (lf 4094124085)) (lf 1663147) (lf 1035923580733145134)) (node (node (lf 2080595983) (lf 8053981274) (lf 2080595983) (lf 2080595983)) (node (lf 98531217821732469624815622) (lf 114359947362336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8121147479) (lf 139647037456474))) (node (node (node (lf 335889) (lf 927837185984806956) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 936845487771353136) (lf 11745452171) (lf 11745452171)) (lf 2007257) (lf 3424565)) (node (node (lf 3288473613) (lf 95665834033198) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 5903651735997144842254) (lf 33538930286629) (lf 33538930286629)) (lf 9003074085041039229092) (lf 3359103)) (node (node (lf 14563877015) (lf 963872580879171642) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 7969822184643240591382) (lf 4228309039) (lf 4228309039)) (lf 7584210991) (lf 1144013269854748679)) (node (node (lf 270361) (lf 1022395190134030348) (lf 270361) (lf 270361)) (node (lf 7047028805) (lf 8560118003799113007142) (lf 7047028805) (lf 7047028805)) (lf 1007707) (lf 8926494840)))) (node (node (node (node (lf 548871) (lf 783713204097630238) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608580) (lf 1022425976594284558) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535388872717) (lf 8560136028093227171896) (lf 44535388872717) (lf 44535388872717)) (lf 3326211)) (node (node (lf 7379454317793767374980) (lf 1144016568389681196) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 13959454800) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1108003719927611542) (lf 3293509)) (node (node (lf 1812127763) (lf 8486529193584326639668) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8560145012202737745934) (lf 34638307581975) (lf 34638307581975)) (lf 62129454227529) (lf 86870345089054)) (node (node (lf 12684845197) (lf 139646433181772) (lf 12684845197) (lf 12684845197)) (node (lf 4228358201) (lf 8560145018799807512602) (lf 4228358201) (lf 4228358201)) (lf 811059) (lf 102262634921991))) (node (node (node (lf 1335435) (lf 837756400431480862) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 15234973722) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071971074416623758) (lf 114361960628286) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3244303)) (node (node (lf 42334217707533) (lf 1144039658134208556) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 82472767504396) (lf 1450033) (lf 1450033)) (lf 712735) (lf 3260777)) (node (node (lf 12147925139) (lf 1144016568389681206) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 8560036929110215540756) (lf 1531963) (lf 1531963)) (lf 811051) (lf 8926494764)) (node (node (lf 34636831121435) (lf 117656066408534) (lf 34636831121435) (lf 34636831121435)) (node (lf 13624729795) (lf 8560118000500578123808) (lf 13624729795) (lf 13624729795)) (lf 8389599349) (lf 113258624155726))) (node (node (node (lf 188423) (lf 9371909846634584522782) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 15235055652) (lf 12416524453) (lf 12416524453)) (lf 1728595) (lf 3244315)) (node (node (lf 113810124955787) (lf 927837188266770478) (lf 113810124955787) (lf 113810124955787)) (node (lf 3691421747) (lf 101164465455116) (lf 3691421747) (lf 3691421747)) (lf 1892579) (lf 3375481)) (node (node (lf 1677910037) (lf 125351842578486) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860085) (lf 114359142055956) (lf 68723570860085) (lf 68723570860085)) (lf 8389533805) (lf 1144009971790233646)) (node (node (lf 88521357615255) (lf 139646433460314) (lf 88521357615255) (lf 88521357615255)) (node (lf 127008023044291) (lf 7674638258362913259556) (lf 127008023044291) (lf 127008023044291)) (lf 8523800631) (lf 125353252028516))) (node (node (node (lf 598057) (lf 95665833492524) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 1022420481854636088) (lf 33538393350181) (lf 33538393350181)) (lf 16443285653) (lf 3473719)) (node (node (lf 5436219409) (lf 98962086740020) (lf 5436219409) (lf 5436219409)) (node (lf 64324987297813) (lf 7674566188674247294990) (lf 64324987297813) (lf 64324987297813)) (lf 61029942616103) (lf 3473791)) (node (node (lf 14564139161) (lf 1035930175722438714) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 103364159832086) (lf 8523341871) (lf 8523341871)) (lf 8523735119) (lf 113258623778870)) (node (node (lf 88521290481808) (lf 1022407284762116108) (lf 88521290481808) (lf 88521290481808)) (node (lf 13490512069) (lf 8560145025396877279270) (lf 13490512069) (lf 13490512069)) (lf 1711436586065756268) (lf 139647037456508)))) (node (node (node (node (lf 286739) (lf 810734799445983262) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1044959917650018318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465223) (lf 104465953177656) (lf 5436465223) (lf 5436465223)) (lf 3178761)) (node (node (lf 2885787659) (lf 113258019799084) (lf 2885787659) (lf 2885787659)) (node (lf 131403519221927) (lf 15571116136) (lf 131403519221927) (lf 131403519221927)) (lf 8120901657) (lf 3260743)) (node (node (lf 10403111059) (lf 9371972909123995729972) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 114358739402766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 108807751456828358694338600) (lf 8925921324)) (node (node (lf 12684894357) (lf 963883578008715342) (lf 12684894357) (lf 12684894357)) (node (lf 4228325409) (lf 118757591285786) (lf 4228325409) (lf 4228325409)) (lf 2007219) (lf 125353251864652))) (node (node (node (lf 1597603) (lf 86868935409694) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1022420480244023328) (lf 3288670247) (lf 3288670247)) (node (lf 7583965263) (lf 118760544075846) (lf 7583965263) (lf 7583965263)) (lf 3195157)) (node (node (lf 9731940491) (lf 139646433361964) (lf 9731940491) (lf 9731940491)) (node (lf 3288719377) (lf 7674566187574735667212) (lf 3288719377) (lf 3288719377)) (lf 6107619407) (lf 3457387)) (node (node (lf 1237015) (lf 113257751363638) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 7674638249566820237332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1941707) (lf 810743599364210734)) (node (node (lf 2214846487) (lf 9371981935014948159574) (lf 2214846487) (lf 2214846487)) (node (lf 11953940559313576148996) (lf 7969849211738563002400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389566517) (lf 117656670568534))) (node (node (node (lf 1237127) (lf 8486529181489698734110) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 1022421580158320678) (lf 15637881001) (lf 15637881001)) (lf 1728707) (lf 3309861)) (node (node (lf 7600770206283894702214) (lf 963865985285799982) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959840803) (lf 8560145011103226118156) (lf 3959840803) (lf 3959840803)) (lf 57731139018789) (lf 3187075)) (node (node (lf 2214797333) (lf 8322416694) (lf 2214797333) (lf 2214797333)) (node (lf 8389107757) (lf 8559982887014198624278) (lf 8389107757) (lf 8389107757)) (lf 7315693613) (lf 927840488210939956)) (node (node (lf 105014166282391) (lf 1144039658134372452) (lf 105014166282391) (lf 105014166282391)) (node (lf 8486466154191170060422) (lf 103365099356196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114783959) (lf 1144039658738401380))) (node (node (node (lf 1384583) (lf 963869282075574316) (lf 1384583) (lf 1384583)) (node (lf 59926403915789) (lf 12348842040) (lf 59926403915789) (lf 59926403915789)) (lf 5973401671) (lf 3473723)) (node (node (lf 14026940559) (lf 1144013269854765108) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 6936723447322287325198) (lf 101716973740181) (lf 101716973740181)) (lf 135805324288167) (lf 810734803271188510)) (node (node (lf 10404368998033136959498) (lf 8486529196882861523002) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216705583) (lf 127553416003606) (lf 69823216705583) (lf 69823216705583)) (lf 16040911055) (lf 8926396470)) (node (node (lf 11208532131) (lf 1022420478901846028) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 7969822198936891752496) (lf 14027399365) (lf 14027399365)) (lf 14020088513050675347516) (lf 86866519228446)))) (node (node (node (node (lf 1138821) (lf 810734802667208734) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 1022418280415428628) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364581849158054887438) (lf 118759604551736) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 3293449)) (node (node (lf 9597722763) (lf 117656066375724) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 5903624713299868942348) (lf 131403384938639) (lf 131403384938639)) (lf 6107586587) (lf 3277145)) (node (node (lf 14161240211) (lf 98964100481076) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 82473304375316) (lf 8120639543) (lf 8120639543)) (lf 1049465172316979368) (lf 113258757996588)) (node (node (lf 1548449) (lf 113258019897422) (lf 1548449) (lf 1548449)) (node (lf 4094042145) (lf 6789194540624220913696) (lf 4094042145) (lf 4094042145)) (lf 2056419) (lf 139646903238732))) (node (node (node (lf 172037) (lf 927828392173748254) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 15235022880) (lf 3825606697) (lf 3825606697)) (node (lf 7583965257) (lf 127557845188696) (lf 7583965257) (lf 7583965257)) (lf 3162391)) (node (node (lf 81604190059559036492267526) (lf 810743598491795502) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583703057) (lf 90169349013516) (lf 7583703057) (lf 7583703057)) (lf 6107553823) (lf 3441009)) (node (node (lf 84023517546404981246148614) (lf 117655261069366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150619963546) (lf 8560117993903508357140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1958059) (lf 95666437718062)) (node (node (lf 17044242358287) (lf 1144031961553010774) (lf 17044242358287) (lf 17044242358287)) (node (lf 1026930679425286276) (lf 107762877497376) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007221) (lf 9060614234))) (node (node (node (lf 204807) (lf 86869741076510) (lf 204807) (lf 204807)) (node (lf 3020251147) (lf 1022418282294476848) (lf 3020251147) (lf 3020251147)) (lf 1777875) (lf 3326247)) (node (node (lf 2214731791) (lf 95665833852974) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 127552744914956) (lf 12148170899) (lf 12148170899)) (lf 130307766132901) (lf 3416479)) (node (node (lf 5972959257) (lf 139646433460278) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 91269531746326) (lf 1564735) (lf 1564735)) (lf 1941732) (lf 98964972961844)) (node (node (lf 105014031999119) (lf 1144040757646032998) (lf 105014031999119) (lf 105014031999119)) (node (lf 5436416071) (lf 6789194543922755797030) (lf 5436416071) (lf 5436416071)) (lf 13872496543863466164280) (lf 1144040758250029158))) (node (node (node (lf 1384581) (lf 1144013269854748716) (lf 1384581) (lf 1384581)) (node (lf 26941189349415) (lf 1022421581634715708) (lf 26941189349415) (lf 26941189349415)) (lf 119311441748119) (lf 3350935)) (node (node (lf 11879587985) (lf 927840485325258804) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 7674638246268285353998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076870068535266394278) (lf 963857190602063902)) (node (node (lf 102815008776339) (lf 9371981919621785370682) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 8560036932408750424090) (lf 140200551866543) (lf 140200551866543)) (lf 16040714415) (lf 139646903238710)) (node (node (lf 8338730055520019054755) (lf 1044959917515800588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 7969849220534656024624) (lf 15638077641) (lf 15638077641)) (lf 1148555360443678910) (lf 1035914782559272990))))) (node (node (node (node (node (lf 90119) (lf 6641611579735509680158) (lf 90119) (lf 90119)) (node (lf 88253503491431971867082756) (lf 1022413881966198798) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893198019) (lf 118759067680816) (lf 13893198019) (lf 13893198019)) (lf 3227907)) (node (node (lf 1384601) (lf 927843783054671916) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 15235268670) (lf 34637904994319) (lf 34637904994319)) (lf 972895731106496662) (lf 3195205)) (node (node (lf 1543675923) (lf 98963563429940) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 7231970431693979353102) (lf 34638441930791) (lf 34638441930791)) (lf 66527500755045) (lf 86870344990750)) (node (node (lf 1319067) (lf 117653784674380) (lf 1319067) (lf 1319067)) (node (lf 139650796044446) (lf 101165404979226) (lf 139650796044446) (lf 139650796044446)) (lf 958563) (lf 1026922978548154426))) (node (node (node (lf 1335431) (lf 86869472100382) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 1022420479572934678) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 936862535504150670) (lf 114361826410556) (lf 936862535504150670) (lf 936862535504150670)) (lf 3293453)) (node (node (lf 11476885643) (lf 8322236460) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 8559955859918876213260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 745503) (lf 3424613)) (node (node (lf 10182836929063844724740) (lf 102260621656118) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716906541208) (lf 87970862596116) (lf 101716906541208) (lf 101716906541208)) (lf 892971) (lf 8926396460)) (node (node (lf 1302559) (lf 1144027563506499662) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 8560081971703559094304) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 113258758275150))) (node (node (node (lf 1351813) (lf 8486466131094915432478) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 1022420480512458788) (lf 12416524455) (lf 12416524455)) (lf 14027440272) (lf 3326231)) (node (node (lf 96216999387275) (lf 9371783754641110941742) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318457376912) (lf 96766418878476) (lf 97318457376912) (lf 97318457376912)) (lf 827491) (lf 3424627)) (node (node (lf 963853893275631750) (lf 8053801014) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124077) (lf 8560145015501272629268) (lf 4094124077) (lf 4094124077)) (lf 9224444023323630321834) (lf 95666438012974)) (node (node (lf 2080563215) (lf 8322416730) (lf 2080563215) (lf 2080563215)) (node (lf 98531217821735768226848774) (lf 8560262115688654241824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121147447) (lf 1035953267547095140))) (node (node (node (lf 598033) (lf 963865983540641836) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 1044959919931719728) (lf 12550758563) (lf 12550758563)) (lf 1777813) (lf 3473717)) (node (node (lf 5435957261) (lf 1144009971320356910) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 7674539167076483022862) (lf 33538930286613) (lf 33538930286613)) (lf 9003056068993060733092) (lf 3383707)) (node (node (lf 14563877013) (lf 8486466146488078221370) (lf 14563877013) (lf 14563877013)) (node (lf 4228309023) (lf 8560117995003019984918) (lf 4228309023) (lf 4228309023)) (lf 8523735143) (lf 1144013270459334708)) (node (node (lf 270353) (lf 1022398488668962828) (lf 270353) (lf 270353)) (node (lf 5973352521) (lf 101166210285606) (lf 5973352521) (lf 5973352521)) (lf 1007675) (lf 139646903238776)))) (node (node (node (node (lf 155659) (lf 9371729702649489375262) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 936826794463068174) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386436) (lf 103366441533496) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3416479)) (node (node (lf 1138699) (lf 113254932774956) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 15235416144) (lf 97318524510351) (lf 97318524510351)) (lf 1777753) (lf 3342661)) (node (node (lf 5570256915) (lf 1026919678603984948) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 104463134605326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 66527500738633) (lf 95666437472300)) (node (node (lf 1269901) (lf 139646433361996) (lf 1269901) (lf 1269901)) (node (lf 4228358193) (lf 107762474844186) (lf 4228358193) (lf 4228358193)) (lf 111830139851395718072385586) (lf 102263507877946))) (node (node (node (lf 1597579) (lf 9371783745845017919518) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1022408385615937568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071970524325265550) (lf 127556100358206) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3260687)) (node (node (lf 9887652990688889487364) (lf 126452159529004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719405) (lf 84671790792716) (lf 3288719405) (lf 3288719405)) (lf 1040463) (lf 3309929)) (node (node (lf 1220755) (lf 139646433067062) (lf 1220755) (lf 1220755)) (node (lf 34638710399003) (lf 91269397528596) (lf 34638710399003) (lf 34638710399003)) (lf 109412288176133264657432618) (lf 139646432804869)) (node (node (lf 2214846491) (lf 1144031961552732246) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 101165807632416) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121131109) (lf 117656670388310))) (node (node (node (lf 319495) (lf 86868935524382) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 1022413883576811558) (lf 15637749925) (lf 15637749925)) (lf 6107619411) (lf 3277083)) (node (node (lf 113811198697611) (lf 927837189072076846) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959857203) (lf 7674692288364302270476) (lf 3959857203) (lf 3959857203)) (lf 1859779) (lf 3408249)) (node (node (lf 2214797335) (lf 1144039658134208566) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 118757188632596) (lf 68723570860077) (lf 68723570860077)) (lf 7584194637) (lf 1144009971924451374)) (node (node (lf 88521357615247) (lf 1035953266674679908) (lf 88521357615247) (lf 88521357615247)) (node (lf 127008023109831) (lf 96768029491236) (lf 127008023109831) (lf 127008023109831)) (lf 7986798647) (lf 125352379449351))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971319816236) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1022421581366280248) (lf 26941055082509) (lf 26941055082509)) (lf 1098997070428668052) (lf 3359035)) (node (node (lf 9731956877) (lf 1035926877187260468) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 87970459942926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 57731273252903) (lf 3539327)) (node (node (lf 7969822190145161576596) (lf 102262098313274) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341855) (lf 104463671476246) (lf 8523341855) (lf 8523341855)) (lf 8523735087) (lf 8926216246)) (node (node (lf 1335331) (lf 1022408384273760268) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 104464745218086) (lf 14027399367) (lf 14027399367)) (lf 14020088513050675347516) (lf 810734797835304990)))) (node (node (node (node (lf 548883) (lf 7600869293167915466782) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 15234875406) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523106831) (lf 7969885253729721565240) (lf 44535523106831) (lf 44535523106831)) (lf 3211529)) (node (node (lf 5033271307) (lf 1144027563506122796) (lf 5033271307) (lf 5033271307)) (node (lf 105015240155279) (lf 5903597691702104670220) (lf 105015240155279) (lf 105015240155279)) (lf 12691900403601495359512) (lf 3342663)) (node (node (lf 12013723795) (lf 1035926877858742324) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 118756785979406) (lf 1515577) (lf 1515577)) (lf 128108541542600) (lf 102263507337260)) (node (node (lf 1319061) (lf 9371909873022863589454) (lf 1319061) (lf 1319061)) (node (lf 4228259873) (lf 127553684439066) (lf 4228259873) (lf 4228259873)) (lf 2023651) (lf 8926396492))) (node (node (node (lf 7158066364012550996100) (lf 7896134291938117009438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1022421579755667488) (lf 3825541159) (lf 3825541159)) (node (lf 62127843418185) (lf 127556637229126) (lf 62127843418185) (lf 62127843418185)) (lf 3227925)) (node (node (lf 79174300680324) (lf 8322482220) (lf 79174300680324) (lf 79174300680324)) (node (lf 7583703087) (lf 87970325725196) (lf 7583703087) (lf 7583703087)) (lf 8523571287) (lf 3285391)) (node (node (lf 47832447049751) (lf 113258019799094) (lf 47832447049751) (lf 47832447049751)) (node (lf 105016045559963) (lf 8560081965106489327636) (lf 105016045559963) (lf 105016045559963)) (lf 1941675) (lf 95666437537838)) (node (node (lf 34636831121423) (lf 117655798153302) (lf 34636831121423) (lf 34636831121423)) (node (lf 11953940561512800755716) (lf 104464342564896) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7852564533) (lf 117656670634070))) (node (node (node (lf 1368199) (lf 9371972897029367824414) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 936839988602601510) (lf 1400875) (lf 1400875)) (lf 1728659) (lf 3162407)) (node (node (lf 7600842263877932630150) (lf 963865985822670894) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 108861046964236) (lf 3959840787) (lf 3959840787)) (lf 107598678076773038304280612) (lf 3219847)) (node (node (lf 3825410069) (lf 139646433361974) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810925) (lf 84672461881366) (lf 68723570810925) (lf 68723570810925)) (lf 8389501005) (lf 98964972716084)) (node (node (lf 105014166282383) (lf 126452159610982) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486466157489772093574) (lf 7674701308757696561188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16577781975) (lf 126452763656294))) (node (node (node (lf 1646727) (lf 98962086723628) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 15235219512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5973401623) (lf 3522875)) (node (node (lf 10805715085) (lf 837768494790950964) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 7674593210272011567118) (lf 103915996995749) (lf 103915996995749)) (lf 128108608413863) (lf 86870344515614)) (node (node (lf 12550660251) (lf 1035930176393625658) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672815) (lf 6493974574551758274586) (lf 69823216672815) (lf 69823216672815)) (lf 16040911023) (lf 8926462006)) (node (node (lf 11476967587) (lf 1022421578413490188) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 8560118009296671146032) (lf 14564270277) (lf 14564270277)) (lf 2089087) (lf 927828389891768350)))) (node (node (node (node (lf 1204357) (lf 9371756724247253647390) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1022420479438716948) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912858300559) (lf 127555697705016) (lf 114912858300559) (lf 114912858300559)) (lf 3326217)) (node (node (lf 11476770955) (lf 1144031961552699436) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 6051198665889813790732) (lf 131404458745999) (lf 131404458745999)) (lf 12765696388194831515674) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 1144013269855240244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 8559982885914686996500) (lf 8120639541) (lf 8120639541)) (lf 128108541313192) (lf 117656670355500)) (node (node (lf 12684796045) (lf 1144027563506221134) (lf 12684796045) (lf 12684796045)) (node (lf 3825606689) (lf 6936768493214165762080) (lf 3825606689) (lf 3825606689)) (lf 2056403) (lf 963883578881130574))) (node (node (node (lf 303109) (lf 927828392710619166) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 16845635616) (lf 7046832169) (lf 7046832169)) (lf 7583965201) (lf 3211543)) (node (node (lf 81605370651179753903570950) (lf 9371756733043346669614) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318457376912) (lf 7674593209172499939340) (lf 97318457376912) (lf 97318457376912)) (lf 729169) (lf 3457393)) (node (node (lf 118208171548823) (lf 1144031961552699446) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224218816401005428890) (lf 101165002326036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1859787) (lf 927837189676056622)) (node (node (lf 34636696870935) (lf 126451354222682) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 108862389141536) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 8926462042))) (node (node (node (lf 335879) (lf 1144001175227400222) (lf 335879) (lf 335879)) (node (lf 3959808043) (lf 1022420481317765168) (lf 3959808043) (lf 3959808043)) (lf 14564352197) (lf 3457325)) (node (node (lf 3288473615) (lf 1144009971320176686) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 81373390077966) (lf 12550824099) (lf 12550824099)) (lf 128108474179749) (lf 3441021)) (node (node (lf 5973155865) (lf 1035930175722324026) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 7969786155846221561878) (lf 4228341815) (lf 4228341815)) (lf 7584211047) (lf 98964099989511)) (node (node (lf 1318945) (lf 139646433427568) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 6936768496512700645414) (lf 5973286983) (lf 5973286983)) (lf 13872496543863466033208) (lf 8926494832))) (node (node (node (lf 1646725) (lf 113254932594732) (lf 1646725) (lf 1646725)) (node (lf 34637904994347) (lf 1044959920737026108) (lf 34637904994347) (lf 34637904994347)) (lf 119311441649815) (lf 3375425)) (node (node (lf 14027071633) (lf 927840487338524724) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 96766553096206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076843046387410583718) (lf 86870344810526)) (node (node (lf 102815008776331) (lf 102262903799866) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866527) (lf 91269800181786) (lf 140200551866527) (lf 140200551866527)) (lf 62129454063665) (lf 139647037456438)) (node (node (lf 1351717) (lf 15234859020) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 104465416306736) (lf 15638143177) (lf 15638143177)) (lf 140204511772862) (lf 86868935147550))))) (node (node (node (node (node (lf 155655) (lf 783713201681711134) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1022418280012775438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 127555160834096) (lf 13893197963) (lf 13893197963)) (lf 3260675)) (node (node (lf 1646745) (lf 102260621656108) (lf 1646745) (lf 1646745)) (node (lf 34637770743823) (lf 15235317828) (lf 34637770743823) (lf 34637770743823)) (lf 1108004270019068054) (lf 3227973)) (node (node (lf 1812111379) (lf 98964100300852) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 8560136005003482988558) (lf 34638441930775) (lf 34638441930775)) (lf 66528037642343) (lf 86870345056286)) (node (node (lf 12684845205) (lf 1144031961552699468) (lf 12684845205) (lf 12684845205)) (node (lf 1144019321196232862) (lf 7674692296060883664922) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 958515) (lf 102263507779642))) (node (node (node (lf 1597575) (lf 1144001175226859550) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1022425977131155478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781587041621250719886) (lf 118759872987196) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3162383)) (node (node (lf 13624369291) (lf 139646433181740) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 81373255860236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 712783) (lf 3457381)) (node (node (lf 1243022085866012676) (lf 1035930175722176566) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12416516248) (lf 6789140490831622602772) (lf 12416516248) (lf 12416516248)) (lf 909387) (lf 8926461996)) (node (node (lf 18144022454295) (lf 117655261102166) (lf 18144022454295) (lf 18144022454295)) (node (lf 5570601027) (lf 96767761055776) (lf 5570601027) (lf 5570601027)) (lf 9224480056518695862450) (lf 113258624122958))) (node (node (node (lf 1613957) (lf 963857189192777758) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 936838889090973732) (lf 15637749927) (lf 15637749927)) (lf 114912791167120) (lf 3162395)) (node (node (lf 96217938927759) (lf 7896134300734210031662) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879645328) (lf 7674674273965792755724) (lf 11879645328) (lf 11879645328)) (lf 843875) (lf 3473779)) (node (node (lf 963857191877664902) (lf 139646433181750) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107771) (lf 104463537258516) (lf 8389107771) (lf 8389107771)) (lf 1941613) (lf 95666438078510)) (node (node (lf 4228112407) (lf 139646433362010) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 118757993938976) (lf 127008023060679) (lf 127008023060679)) (lf 8523800679) (lf 1035953267681312868))) (node (node (node (lf 335897) (lf 95663551791148) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 15235153968) (lf 12550758539) (lf 12550758539)) (lf 16443449541) (lf 3408183)) (node (node (lf 3288604689) (lf 1144009971320455214) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 84671925010446) (lf 31339638464533) (lf 31339638464533)) (lf 9003074083391570215076) (lf 3408255)) (node (node (lf 12416458905) (lf 963872582355566650) (lf 12416458905) (lf 12416458905)) (node (lf 8523341879) (lf 101165136543766) (lf 8523341879) (lf 8523341879)) (lf 7449927759) (lf 102263507337270)) (node (node (lf 10805829785) (lf 1022399588180606988) (lf 10805829785) (lf 10805829785)) (node (lf 7047094345) (lf 8560136018197622521894) (lf 7047094345) (lf 7047094345)) (lf 2089211) (lf 139646433427463)))) (node (node (node (node (lf 286731) (lf 810734797969588254) (lf 286731) (lf 286731)) (node (lf 810740302977712260) (lf 1022431474152505358) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12249124497688531386380) (lf 7969849224932702535736) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3547567)) (node (node (lf 1006739467) (lf 6040420396) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 1044959922616074328) (lf 105015240155303) (lf 105015240155303)) (lf 8120901719) (lf 3162439)) (node (node (lf 10134659219) (lf 1026919679140855860) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 107761669537806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 66527500738601) (lf 95666571690028)) (node (node (lf 1548443) (lf 963883575995449422) (lf 1548443) (lf 1548443)) (node (lf 4228358177) (lf 108861986488346) (lf 4228358177) (lf 4228358177)) (lf 2023669) (lf 1144016568994218042))) (node (node (node (lf 1335443) (lf 963857187447865374) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1022413883174158368) (lf 1384489) (lf 1384489)) (node (lf 5436465229) (lf 114362363281476) (lf 5436465229) (lf 5436465229)) (lf 3326223)) (node (node (lf 9887797105876965343236) (lf 1144040757645852716) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688749) (lf 6493974566855176880140) (lf 62125695688749) (lf 62125695688749)) (lf 647199) (lf 3359083)) (node (node (lf 1253525) (lf 113255738097718) (lf 1253525) (lf 1253525)) (node (lf 94905178124558541550665770) (lf 6789194534027151147028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1958125) (lf 139646903238700)) (node (node (lf 18144022421519) (lf 9371972927815693402198) (lf 18144022421519) (lf 18144022421519)) (node (lf 1613893) (lf 8560136014899087638560) (lf 1613893) (lf 1613893)) (lf 8121131061) (lf 1026938371845161046))) (node (node (node (lf 581639) (lf 86869740830750) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 1022418281623388198) (lf 12416589993) (lf 12416589993)) (lf 6107586627) (lf 3195173)) (node (node (lf 113811198828687) (lf 963865983809404974) (lf 113811198828687) (lf 113811198828687)) (node (lf 3557187603) (lf 8560136003903971360780) (lf 3557187603) (lf 3557187603)) (lf 1859747) (lf 3424633)) (node (node (lf 3825410071) (lf 126452159529014) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 127553281785876) (lf 4094074925) (lf 4094074925)) (lf 7584194605) (lf 98964972421172)) (node (node (lf 105014166282395) (lf 9371981942711529554020) (lf 105014166282395) (lf 105014166282395)) (node (lf 7896134315035445444742) (lf 7674674287159932289060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7986667575) (lf 125353252061284))) (node (node (node (lf 1187975) (lf 837768490630152236) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 1044959920468590648) (lf 33538393350157) (lf 33538393350157)) (lf 1761367) (lf 3391803)) (node (node (lf 10805715087) (lf 98964100005940) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 7674584203072756809742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 108203214782563847118798886) (lf 8925839367)) (node (node (lf 1269787) (lf 102262903619642) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 114359276273686) (lf 34638576148527) (lf 34638576148527)) (lf 7449731119) (lf 125353251864630)) (node (node (lf 2617548835) (lf 1022413881831981068) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 114360350015526) (lf 14564270279) (lf 14564270279)) (lf 1711436586065756220) (lf 86865042833438)))) (node (node (node (node (lf 548899) (lf 8412526032412612132894) (lf 548899) (lf 548899)) (node (lf 1026919682362613892) (lf 16845488142) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436465167) (lf 108863999754296) (lf 5436465167) (lf 5436465167)) (lf 3227913)) (node (node (lf 1812062219) (lf 117653784674348) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 7674485122781442850828) (lf 131403519221903) (lf 131403519221903)) (lf 14564384921) (lf 3457357)) (node (node (lf 14161207443) (lf 1035926878395613236) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 127552879132686) (lf 3825655861) (lf 3825655861)) (lf 128108541542568) (lf 8926101548)) (node (node (lf 12684894349) (lf 113257214591054) (lf 12684894349) (lf 12684894349)) (node (lf 4094107697) (lf 7305658338692754096160) (lf 4094107697) (lf 4094107697)) (lf 2023635) (lf 8926462028))) (node (node (node (lf 1089541) (lf 8412643126002923978782) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 1022425977802244128) (lf 7046766631) (lf 7046766631)) (node (lf 7583965261) (lf 118761215164496) (lf 7583965261) (lf 7583965261)) (lf 3277077)) (node (node (lf 1171471) (lf 139646433427500) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 6789140486433576091660) (lf 7583703085) (lf 7583703085)) (lf 6107619359) (lf 3375473)) (node (node (lf 84022336846697872777953286) (lf 1144027563506122806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150620029098) (lf 96766955749396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1958115) (lf 95666571755566)) (node (node (lf 2214846479) (lf 1144031961552912470) (lf 2214846479) (lf 2214846479)) (node (lf 15369543875) (lf 7674728328156437577760) (lf 15369543875) (lf 15369543875)) (lf 2007269) (lf 117656804851798))) (node (node (node (lf 1630343) (lf 86869741010974) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 1044959919260631078) (lf 3154485291) (lf 3154485291)) (lf 14430134467) (lf 3227943)) (node (node (lf 1187857) (lf 95665028546606) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 114358605185036) (lf 12550840499) (lf 12550840499)) (lf 107598678076771388835266596) (lf 3375485)) (node (node (lf 5972893717) (lf 8322482230) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 87970996813846) (lf 12685107381) (lf 12685107381)) (lf 8389500973) (lf 1026919677798285319)) (node (node (lf 105014032031895) (lf 1144040757645934694) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 114360215797796) (lf 1646665) (lf 1646665)) (lf 66527500640313) (lf 126451891093511))) (node (node (node (lf 1187973) (lf 98964099989548) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 12349038648) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 5839151127) (lf 3211583)) (node (node (lf 11879456909) (lf 837768495059386420) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 91268994875406) (lf 103916265447589) (lf 103916265447589)) (lf 135805189808295) (lf 837756401035460638)) (node (node (lf 12550627475) (lf 1035930176930496570) (lf 12550627475) (lf 12550627475)) (node (lf 96114251522628260181950494) (lf 87971265249306) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 17114718415) (lf 8053506055)) (node (node (lf 12013838499) (lf 1022425976460066828) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 101166881374256) (lf 15638012101) (lf 15638012101)) (lf 14093884496544902529086) (lf 963857187447603230)))) (node (node (node (node (lf 1335429) (lf 963857187447685150) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1044959918052671508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 104466221613116) (lf 114912858267791) (lf 114912858267791)) (lf 3195149)) (node (node (lf 13624254603) (lf 125351037190188) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 6493920523659648335884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 745559) (lf 3440987)) (node (node (lf 1220629) (lf 98964368982068) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 84672327663636) (lf 101716906541208) (lf 101716906541208)) (lf 128108407095464) (lf 8926216236)) (node (node (lf 1548437) (lf 113257751642190) (lf 1548437) (lf 1548437)) (node (lf 1441185969646010416) (lf 7231916398394055458848) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 2056371) (lf 113258623877198))) (node (node (node (lf 565253) (lf 927828392979054622) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 1022408385884373028) (lf 7046897705) (lf 7046897705)) (lf 14027440328) (lf 3227927)) (node (node (lf 81605370723237347941498886) (lf 963865983540707374) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879694504) (lf 8560036924712169029644) (lf 11879694504) (lf 11879694504)) (lf 729121) (lf 3482023)) (node (node (lf 118208171532435) (lf 125351037190198) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227823600260169882) (lf 7674692292762348781588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1859755) (lf 963865986829303854)) (node (node (lf 2080595991) (lf 126451891093594) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 7969930276531855818784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523817079) (lf 8926494810))) (node (node (node (lf 598023) (lf 1144001175227432990) (lf 598023) (lf 598023)) (node (lf 11745452195) (lf 1022421580829409328) (lf 11745452195) (lf 11745452195)) (lf 1728709) (lf 3408175)) (node (node (lf 5435957263) (lf 8486529190285791756334) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 5903633721598635327502) (lf 12550824083) (lf 12550824083)) (lf 130307497435301) (lf 3473789)) (node (node (lf 10805780631) (lf 8486430117691059191866) (lf 10805780631) (lf 10805780631)) (node (lf 4228341807) (lf 96767089967126) (lf 4228341807) (lf 4228341807)) (lf 8523751535) (lf 98964972994612)) (node (node (lf 2214846481) (lf 139646433460336) (lf 2214846481) (lf 2214846481)) (node (lf 7047028807) (lf 8560081975002093977638) (lf 7047028807) (lf 7047028807)) (lf 1024123) (lf 139646903238768))) (node (node (node (lf 1253521) (lf 6040240172) (lf 1253521) (lf 1253521)) (node (lf 26941189349391) (lf 15235252284) (lf 26941189349391) (lf 26941189349391)) (lf 135804250415255) (lf 3408193)) (node (node (lf 14027202705) (lf 927840487606960180) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 7231952417295469838350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076870067985174806694) (lf 1026907583170199557)) (node (node (lf 837756402512576650) (lf 1144016568390123578) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551768223) (lf 96767358402586) (lf 140200551768223) (lf 140200551768223)) (lf 13577312605488510992464) (lf 102263507484730)) (node (node (lf 29140078370853) (lf 1022399588314824718) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302231115) (lf 107763951239216) (lf 5302231115) (lf 5302231115)) (lf 140204511707326) (lf 86869472018462))))) (node (node (node (node (node (lf 286727) (lf 8412499010814847860766) (lf 286727) (lf 286727)) (node (lf 88255274414891845003001860) (lf 1022421578547707918) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 7674692312553558081592) (lf 42336231399437) (lf 42336231399437)) (lf 3293443)) (node (node (lf 1646761) (lf 102262903357484) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 1022435875957178438) (lf 34637770711055) (lf 34637770711055)) (lf 1108004270018969750) (lf 3260741)) (node (node (lf 5570207763) (lf 1144013269855060020) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 103363622961166) (lf 31339772698647) (lf 31339772698647)) (lf 66528037642341) (lf 86869740339205)) (node (node (lf 1269909) (lf 7516930124) (lf 1269909) (lf 1269909)) (node (lf 139650795946142) (lf 103364428267546) (lf 139650795946142) (lf 139650795946142)) (lf 974899) (lf 102263507845178))) (node (node (node (lf 1204363) (lf 8486340030305348829214) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 1022435872735952918) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071971074416656526) (lf 127555966140476) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3211535)) (node (node (lf 7453250302387237781643) (lf 125351842578476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 8559964867118130970636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1040471) (lf 3408231)) (node (node (lf 1243022086067363844) (lf 102262098051126) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101716906541208) (lf 7231862348601457147924) (lf 101716906541208) (lf 101716906541208)) (lf 909355) (lf 8053424135)) (node (node (lf 18144022454287) (lf 117655797973078) (lf 18144022454287) (lf 18144022454287)) (node (lf 13356277955) (lf 7969822190140798730272) (lf 13356277955) (lf 13356277955)) (lf 2007157) (lf 113257751363591))) (node (node (node (lf 122887) (lf 963857189729648670) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 1044959919126413348) (lf 11879653541) (lf 11879653541)) (lf 14027391120) (lf 3195163)) (node (node (lf 96217938911371) (lf 927837186790375470) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 8560117989505461846028) (lf 1466419) (lf 1466419)) (lf 1876195) (lf 3252619)) (node (node (lf 963857191810515078) (lf 1035953265466703926) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064504365) (lf 107762072190996) (lf 33539064504365) (lf 33539064504365)) (lf 7584194661) (lf 95666438111278)) (node (node (lf 4228112399) (lf 139646433427546) (lf 4228112399) (lf 4228112399)) (node (lf 127007486173379) (lf 127554087092256) (lf 127007486173379) (lf 127007486173379)) (lf 8523800663) (lf 125353251962980))) (node (node (node (lf 598041) (lf 95665565057068) (lf 598041) (lf 598041)) (node (lf 24741897609229) (lf 16845766704) (lf 24741897609229) (lf 24741897609229)) (lf 16443449493) (lf 3424567)) (node (node (lf 5436088337) (lf 927840484519755828) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 6493974567954688507918) (lf 33538661720085) (lf 33538661720085)) (lf 1892455) (lf 3441023)) (node (node (lf 14563942553) (lf 9371909862027747311674) (lf 14563942553) (lf 14563942553)) (node (lf 4228243487) (lf 8560136009401529499670) (lf 4228243487) (lf 4228243487)) (lf 7449927727) (lf 8926101558)) (node (node (lf 10805829777) (lf 1022401787203895308) (lf 10805829777) (lf 10805829777)) (node (lf 7047159881) (lf 103365233573926) (lf 7047159881) (lf 7047159881)) (lf 2056379) (lf 139646903238780)))) (node (node (node (node (lf 548875) (lf 6862999530218191224862) (lf 548875) (lf 548875)) (node (lf 1026913085091496068) (lf 1022435872199081998) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 8560145035292481929272) (lf 1695823) (lf 1695823)) (lf 3383707)) (node (node (lf 1812045835) (lf 7516815404) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 15235481688) (lf 97318524477583) (lf 97318524477583)) (lf 8120901705) (lf 3211591)) (node (node (lf 10403094675) (lf 1026919679409291316) (lf 10403094675) (lf 10403094675)) (node (lf 93696104703966975552176150) (lf 108861181181966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 66528037642313) (lf 98964972404780)) (node (node (lf 10805747853) (lf 963883577471844430) (lf 10805747853) (lf 10805747853)) (node (lf 4228325425) (lf 114359544709146) (lf 4228325425) (lf 4228325425)) (lf 2007267) (lf 113258623778892))) (node (node (node (lf 1597587) (lf 1035914782559535134) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1022418281220735008) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 114362497499206) (lf 62127843434573) (lf 62127843434573)) (lf 3178773)) (node (node (lf 9887797121270329483268) (lf 8322416684) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288719401) (lf 6789122472035066576908) (lf 3288719401) (lf 3288719401)) (lf 1040415) (lf 3391851)) (node (node (lf 1482901) (lf 113257214492726) (lf 1482901) (lf 1482901)) (node (lf 94905178124558541550665754) (lf 7231916391796985692180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1941731) (lf 139647037456428)) (node (node (lf 34636831121431) (lf 1035945570093285462) (lf 34636831121431) (lf 34636831121431)) (node (lf 11953832472922519257092) (lf 103364830920736) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8389566565) (lf 1035945571099918422))) (node (node (node (lf 1171591) (lf 1144001175227154462) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 1022420480646676518) (lf 15637815465) (lf 15637815465)) (lf 1761491) (lf 3260709)) (node (node (lf 6420178585566483398790) (lf 8486466139891008454702) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959873587) (lf 103363488743436) (lf 3959873587) (lf 3959873587)) (lf 1876069) (lf 3449251)) (node (node (lf 5972893719) (lf 1144040757645852726) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 5903651740395191353366) (lf 8389107765) (lf 8389107765)) (lf 8389501029) (lf 98964972601396)) (node (node (lf 88521357582479) (lf 1144039658134306916) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486430125394151096454) (lf 101166076067876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114783975) (lf 1144039658604183652))) (node (node (node (lf 1253511) (lf 98961147199532) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 1130531062167699512) (lf 33538124849165) (lf 33538124849165)) (lf 48934106587159) (lf 3440955)) (node (node (lf 11879456911) (lf 98964368441396) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447603) (lf 90169483231246) (lf 103916265447603) (lf 103916265447603)) (lf 135805324288199) (lf 783713205506916382)) (node (node (lf 10404224882845061103626) (lf 1144016568389943354) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823216705591) (lf 118757322850326) (lf 69823216705591) (lf 69823216705591)) (lf 17114718439) (lf 126452763508790)) (node (node (lf 2886000675) (lf 1022418279878557708) (lf 2886000675) (lf 2886000675)) (node (lf 15638012103) (lf 118758396592166) (lf 15638012103) (lf 15638012103)) (lf 1711436586065690684) (lf 837756396002181150)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810734802398773278) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1022407285298987028) (lf 1368103) (lf 1368103)) (node (lf 5302181903) (lf 114361557975096) (lf 5302181903) (lf 5302181903)) (lf 3260681)) (node (node (lf 2885902347) (lf 117655261069356) (lf 2885902347) (lf 2885902347)) (node (lf 105015105872015) (lf 78074720927756) (lf 105015105872015) (lf 105015105872015)) (lf 119311374549144) (lf 3457359)) (node (node (lf 12013756563) (lf 9371981916323250487348) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 8559964871516177481748) (lf 66524279136309) (lf 66524279136309)) (lf 1049465172316979368) (lf 113258623778860)) (node (node (lf 1319053) (lf 113257751461966) (lf 1319053) (lf 1319053)) (node (lf 4094107681) (lf 91270202834976) (lf 4094107681) (lf 4094107681)) (lf 2023603) (lf 8926494796))) (node (node (node (lf 106501) (lf 8486430102297896402974) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 1044959918857977888) (lf 7046766629) (lf 7046766629)) (node (lf 62127843418129) (lf 127557308317776) (lf 62127843418129) (lf 62127843418129)) (lf 3293461)) (node (node (lf 43433863667727) (lf 139646433460268) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703081) (lf 7674584201973245181964) (lf 7583703081) (lf 7583703081)) (lf 8523571279) (lf 3408241)) (node (node (lf 84023517438318590189256710) (lf 117653784674358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224227824150620029082) (lf 7674674278363839266836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1958091) (lf 837765197128482862)) (node (node (lf 4228128799) (lf 1144031961552978006) (lf 4228128799) (lf 4228128799)) (node (lf 15369576645) (lf 8560172043696106668064) (lf 15369576645) (lf 15369576645)) (lf 16443547829) (lf 1144031962157006934))) (node (node (node (lf 139271) (lf 1144001175227334686) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 15235072038) (lf 3959791659) (lf 3959791659)) (lf 14430134419) (lf 3309863)) (node (node (lf 1140973581) (lf 95665565417518) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 118756651761676) (lf 12148170915) (lf 12148170915)) (lf 130307766132933) (lf 3391869)) (node (node (lf 3825475609) (lf 139646433427510) (lf 3825475609) (lf 3825475609)) (node (lf 12685099188) (lf 6789140491931134230550) (lf 12685099188) (lf 12685099188)) (lf 7315497005) (lf 98964972896308)) (node (node (lf 105014032031887) (lf 1144040757646000230) (lf 105014032031887) (lf 105014032031887)) (node (lf 4899528773) (lf 127554355527716) (lf 4899528773) (lf 4899528773)) (lf 13872496543863466164312) (lf 1144040758115811430))) (node (node (node (lf 1253509) (lf 98964368425004) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 16845832248) (lf 1433647) (lf 1433647)) (lf 5839052823) (lf 3244351)) (node (node (lf 14026940557) (lf 9371783757939645825076) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 6936768483318561112078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076870068535266394310) (lf 927828393583034398)) (node (node (lf 12550627467) (lf 1035930177198932026) (lf 12550627467) (lf 12550627467)) (node (lf 105015911243935) (lf 90170288537626) (lf 105015911243935) (lf 105015911243935)) (lf 17114718383) (lf 8926494774)) (node (node (lf 12013854883) (lf 1022431474018287628) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 103365904662576) (lf 14564335817) (lf 14564335817)) (lf 140204511772910) (lf 86867458752542)))) (node (node (node (node (lf 1138823) (lf 86867458834462) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1130531059751780372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967695) (lf 107764756545596) (lf 131405666967695) (lf 131405666967695)) (lf 3244301)) (node (node (lf 10403045515) (lf 7516930092) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 7674512144379207122956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 745551) (lf 3318163)) (node (node (lf 10182836929063844724740) (lf 1144013269855305780) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416614568) (lf 6493974571253223391252) (lf 12416614568) (lf 12416614568)) (lf 909421) (lf 125353251864620)) (node (node (lf 1548429) (lf 113258020077646) (lf 1548429) (lf 1548429)) (node (lf 1441185969646010400) (lf 7674638256163890004000) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 1859795) (lf 1026933973664432206))) (node (node (node (lf 1155205) (lf 963857187716382750) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 1022413883442593828) (lf 11342766245) (lf 11342766245)) (lf 114912791167120) (lf 3277079)) (node (node (lf 81605370723245044590043142) (lf 1144009971319881774) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318457376912) (lf 91268860657676) (lf 97318457376912) (lf 97318457376912)) (lf 663585) (lf 3359091)) (node (node (lf 711652314142883974) (lf 126450683035702) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548349) (lf 8560136008302017871892) (lf 1548349) (lf 1548349)) (lf 2056395) (lf 1026916381478387758)) (node (node (lf 34636696870927) (lf 126452159529050) (lf 34636696870927) (lf 34636696870927)) (node (lf 98531217785703672605851654) (lf 8560226086891635212320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147495) (lf 139646433181703))) (node (node (node (lf 204817) (lf 95662612267052) (lf 204817) (lf 204817)) (node (lf 12550791339) (lf 936845486160740400) (lf 12550791339) (lf 12550791339)) (lf 1777861) (lf 3457327)) (node (node (lf 2214731789) (lf 9371972905825460846638) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 82472901722126) (lf 1482805) (lf 1482805)) (lf 9003074085041039229124) (lf 3539325)) (node (node (lf 12416393367) (lf 927843785336537146) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 7305739397988488773654) (lf 8523341883) (lf 8523341883)) (lf 7584211023) (lf 1144013270325116980)) (node (node (lf 270367) (lf 139646433460344) (lf 270367) (lf 270367)) (node (lf 5436416069) (lf 96768163708966) (lf 5436416069) (lf 5436416069)) (lf 1040507) (lf 139647037456496))) (node (node (node (lf 1384593) (lf 8321941548) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 16845865020) (lf 34637904994343) (lf 34637904994343)) (lf 118211661586583) (lf 3522881)) (node (node (lf 7674638256168252850316) (lf 963869284357554228) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 8560117990604973473806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1908841) (lf 1026907585385365534)) (node (node (lf 10805797013) (lf 102262903865402) (lf 10805797013) (lf 10805797013)) (node (lf 105015844126878) (lf 7674674281662374150170) (lf 105015844126878) (lf 105015844126878)) (lf 13577312605488510992432) (lf 927843786745823290)) (node (node (lf 55528894308389) (lf 1022407284896333838) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107537483) (lf 108863462883376) (lf 6107537483) (lf 6107537483)) (lf 1148555360443678910) (lf 86869740453918))))))
set_option maxRecDepth 524288 in
private def p17816 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b3c36646618d9e198233cc6790d151a4e33c86928d071a7c35546578d3e195a328c69f0ca1180636986008ca71b4c34146478da6191a30dc6d10ca5162e362858a8c331afc2c5406b8c3601aa309c61900d51846309806a8c13184403540178c12005a302c605002d181e30380168c07180c00b46018c02005a276c55b098a13b2196c5e306590cbe2f1832e8bd317742f445ef8bba17ba24dc5e10935134e26184d289ab130c26a4ccb80aa332a64cc05119311ac62bb86b08d37179434d4c69847e31a2641c4c7190531b62bc8c6c828f01440a34bbf8bce2efa632c23f18c9088e0298222844b014c112422780a6089a115c05304550f4602a83d0879f01541e743cd80aa0f321e9c05507a517ee2f285fa8bfb17942fe45f78bca17da2ffc5e50bfd08a60298228841f010c107433d8bce0cf20fcc4cd03f10eae26583aa81a7013c06944fd899213f20a0c0510281050e0288142828b01440a240cf809e033a068c04f01a102ce01f80b2827f014409f44e1898e1382271c4c709c513ee26484fa89f3132427c44f7899213da106c0430419085602182148423010c10842138086084a1dcc04507710cd62f38334866f179c19b43398bce0ce219dc5e70675313e2ee8c4e89cb131c2724cc9809e3322661c5dd19851ab602986ac84d309b41348ab899af12342eb4cd58142150a08fc06b023e18c43094b7b96f62e5c0d38af499a7141418c8c1a915f301460185d517e921a645782b3056a21a2457c8e1055622ba668c53d04ca098c2d28ccf88aa115c019453b8a7a14ec0538c7e999b2ebc605839b17ed3326078841b1991332e1d483ce999302840684cc7809e014c15042738aa208041394cc5895e12844264cc38bc2177c4e44cc180aa120a65fc44f08d532f62558cbb8942266265cc5af0a9e17ae2ee85ea8cb71af432d4cb797a22d041728c0a996b19140b74cb386ca322a658c25b18d517b62ee85ec8597096c16546978d7a1a5a657c6df0c1a0e72645c5dd191617aa352c2d506aa0bfa331c2eb0d4a1af43314cad84ae0d0c6354cab85920c541854a55845e295264ecc9d00d532a614582930679329e221867a994b1af43524625808e1b4431280ba8c2b1b1c30a806a994716bc2a784c305fa0bec0fd833f09a617ac351c6a30d9e1b6a650c15f0111327e14682248c731b4431c46c18db21b042c546178c2e01aa318c6d30c61327630e861294770e6c51d4c9b820604da4cdc5e51336264e24e849f0942264a4cdc5e5131b26344d584a51335263625384ab131932660b0813e992f1b9c333c6cf0ccd1b0e36786c30b15325636886248c3b1b4c30e4c9382ce03e40444c9181f6022230bc61702421acc31a4c8f8f9e1f440444c8981e20222620cc410739321e0b48088990b03ec0f4808508891a062f28577190917e62f285cf0ade17e2339c6810ce531ce2f1836f18e531c622186d498d7178c1ad8c7298cf03f42238087058923b628a8875849a0c9a322c6d10c891b5e633806a8d63179c1bc85fc8a571ac4295469b8ba217da305c60b0dad12ce371869a890f1b5c36c867c828f04440a3445188a2114c01942c18bce0dec2ff4253920a0b0448f84b311fe12dc47d848710ea097c45c82ab06d215ac2ef853d0a72094c47685c9190e31aa160c4870a72179c48282c106f6323a160c5ff0ba2127447f42bd858201fc15e44879922121c47f8c89123e179c48284b5102e0dec2ff859718e1324624388ff1912247c2ba88fb09622412243c905090e323e2518816890f322448f85d10bce0dec2ff857511f6127c4824483890e165424145f58ad6177c2e483730be9323620284030065322e37085c58bbe17142b185f4990f085c10c8c87122932262508904990f0f2c2e984fc990b0de42fc4c83848a08fc27046ad89921334112460f8c1e1ab42954c81856a15fa276c50109d931fe26584cd00651a5635e869498fb05e40bd803298f715fc63cc6d70db21ada63bc55d18eb177c2fa4c6b98d617d2636c0cd04be0ddc15146e198da1b82190c3210a5531ae635828898e70b3c1964c7182e60cf2637c69b18db1b8c36a465f8d7a197a635c65f0d7a1ba2634c053044615cc3464c678d66185a180c043047e07c410842f785ee16441804bc380a609041468222977f0b5419a4ba3977e2e6411e8ba2977f08e411d8ba8977b2efc5e183e517792efe1f383e3177d31960f8820e976f16e417d4bb5976a2edc1ef8bbe976b0f941f08bb48003003c00083ae8063014c0184c6380a6090c0444c6186fe15dc1c14031844e00c41e84c5f978e31762bd8bc098b713242f285cf0b49316619280850a351936369864c8d1b08fc3464c5782ca07a2346c05303e2089a335c06b077a18442f8c6d10d19148629085f10daa183c33586bf065a14a42c545218a42148c2c5832d0d861b3c3374c558af210aa221c6e30cd510f621e80810885314e21683fd0819312e26185b30aa2312a628c315073d137e26384de8cff275425089ba8c1b183433f4c4f8b6215541a985ea989b1b94336c6d90cd90b2e165832c9897080426a4c4987ea146a357c3170bb50c8636c86ae863f0c84041831e988f12342e08c458b5a0c6c2ed4c43855615ac1b4839d0bea310633d8c3f8dc61b8261ec55506a217ba61dc12f05f5145603e80830589144e28980870a29) (q (ReplayFast.packedGroup 6 0x355458888c51625233e56a8ad7118b0fdc408c515092d189615e83a98aee0a4c2fe422980562b0c5d281df097e12f46008c0307ee355457d80f1088d00ae114888b19da360401585771af217dc2c685970332064c0c183a903d2315c042808302ba0bec28d8cd30c4a10d425d8b9116de30945a58c19037a0b8c4084625986a2e3c60b8b6d0baa11cc0de88468753020403f80f90a3633f41d4402b9b0208a44458ced0056020403f80d501f203cc076851b119e334c15982b70af630d456a8b11006e02342138cfd182d109e02383e70baa056c469860909521294312402b9b0208a44458ced1b0600ac2138d7f118a0b0c36c824d0482334c6c28431086a12ec36889809b0b30d46178c1717da26be23885d509d626ba213c1e918ae0664041851b05860ea666988cf0af6308c1ca8c16805733b41e983d10aea00ac1d485fd084e074c0674d83845236044458ced010a021c0f482c3032623143698d7f0b1a1654367846a918b08a46c088cf0566222c4624d818452222c0b38d7d0102021c1ea83f307da07a46bc82c31b020acc4628d7f8aea35fc2144d8198022ffc5fe8197030610ec21a83a315862df41d7808f0d0a187c0564d7f83a617f26bcc57706fa17f2669cc37097630e2467cc0309763002114c88b19da03ec21e85750bfa08a41be81e9010a111a114c229117b0acc15a8d78915f22f44678cd311a508a607d8447010a021c1fc83eb07ee0c9411482c3180a2ffc60188af17be13ac23889ae9afb059c24b4d7b82aa358a463c19316692316462849d094a231a462c8cd093e23126bcc863093a2192445c88b056a0acc64f8bef10c2127c4324d7782d20c926bac3251ae70e6c25f8c169ae3021c03f84449adf12f460c488b97de10f464f82bd111535660888c9891172fbc64f8d6f0d3614e42e885fb18022e94218843b086a12ec6018197158606640c98183166a222c0a48b5d03a20dfc64c81130675222e44581990326060c5fb8b3516fa0d34082808f1ab2048a63dc54918f535be15e8d6d897e30026b5c0fd088a021c16144658a9216c41a785ea88b7116c23285a49a9b052408181c3024218dc05d40eb81d6353231bc6330c51045e08b85a48423040c09041f583ea0842311c47b092d136e26d851c80cf019c03180690406194431b86231acb048c00580aa801b019c031800d002235926b4c47b028502be31080ae9acf187c0554d65815634ac0904d63820a04826b0c6bd1abf18ec6aec631024135560468d549ab718743134d599a5602b26abc1231a6a04da05ec08d0179355605d86270c3a02b2626cc75189a0cb263dcc7b0bd1354e164831505d5354647a834310ed353e1a68341110d353604c80b29a970e0406683829a931a2c2ec46c7859e1b1a6a3c0db01b22e7a6a2c0950175350e07380dd15cd2c9e01c803d00762c9a6a0c07f00fa0c9a69fc15f064925fe1a8834312fd34f604283248d9f0fa43674d3b83da080a436c351068a0d3c4364d3982ba051269bc1231a6b18c431d4d338cc20bb2698c14716a92efe12f8bbe9a5f08dc36b4d2d8b5217b2695c6210c6934a603e82c29a4f097c19e4d258aa617ba0a0c11102813456164830c99b3097c68a8cd89a4714e419e4d218b72169268fc5710ba60f2c27b4d1d840216cc2694d1b85921b0a165c349059534662df86c29a1f154c6874bbf86aa2efa685c3551a15345e0978bb698a30d3c6284d15831a0cf2689c3190bb53346668833a9a0317ec2fe85971a01137e2db84de9a2317242e189da9a1f15544474d0d898a172c3614d0b85aa0cda684c5b9025e11aa683c6190da934162d48c42865f0b3c1974d0382c20512680c539066933fe155839c99fb05941924cfb80fa111a67cc2d505f533de0ae813e99eb0ccc1c14cf385aa1692672c12d19c933c6372860b0bd133be2a785af0bd11146131826584ca1142676c5cf0ade17da641c55506a217aa61ec4f709f614b42b98c83187a088a370c6e10bd533ae0fa820c987b07c42704821848a1472061c26101860a8a33ccc3d104101ae1d7867900d533a612f82a699cf027c0674ce5821a04fa671c60b0d9533860af813e99bf05a424b4cdd8b56140c2ec4cdb86aa0cea66cc25f066932a609c8ca38c721822068c09f01a1327e2bb869a993715dc2fe4c438aa617a261ec4af095212b44a98939125e2fbe2ba869a8dc7044409f46d9849e146a369c5750bed108e29b84228da32fbc2758c308d9f0e9c1e846cd8bba328a363c5dd0a411b162ef8c428d7f179c65442cb8bc60b2a35ec04919351aee0298c9e8d67177461e46ab81ea0b12198c5e30661081601d8204840f00ec10342038076080a1d7c03d075d0ec601e83b0815700dc05540ad806e02b2057c037015d04e60248138826f012409b4135809204d2091c039024502e602380b8817b011c05e40bb808e02ea060c047018102fe02380be843b012c10e421f8096087a10dc04b0435049e01c8126876700f41d9420980760822092c0390249048601c8120877f01341df43c1809a0f021dec04d07790f0e02683c28d431b6435046198dc61862302c6b30c091a1e35986868c9f1acc32746218d661882354c6b30d5118ae359862a8d231acc34846038d8e180a342c6c70d09195636386548c7b1b1c31e46338d8e18ca295c6bd0a551a7e35e86ba8d17) (ReplayFast.packedGroup 6 0x16c2ea85110d521a642498d8502850c06229804b15ea07fc580804d161e00b42798b1506022bbc1e88b130baa1d6c3e582010e4d0f460258af5142628540268b0f005a13d40188115090100c60268b0f00962bd401684f3162a13d42298a15142616442da81ff06022c0457784691626116c2338b0d0eaa2b6a016c04b15ea01345878a1514260f44113802d03ee0fbc23f803102850fbe0268b0f00962bd41e88227005a1204589868d15de114c2da81ff160211a458a83ef0a3111a62da8d830baa2c343ad846905ca2b6a240c1611ad10f460268b0f010e020c2408b1308f60f4401781428903012c57a82431602091458a84530baa1d6c18a877488a7012c57a804d161e04c450a8a130b72114c23d847f16260b1c0fb82d50902089c11582450486327c58a8b010baa1dd43c487e50faa17241b78311192e1712240c04d161e114c0258af508f62c4c27983cb19da2c542408243160217543d384ab0fc912060268b0f00962bd42798b1508a633b46c08a13142a16e423f847b16262f0c1928aeb160212042ea8b0b0eea0d943f24d81942628540268b0f0b72114c23f815d17862baa229cd8508a616e40258af5009a2c3c50a8a131b0136160ae816115d612f45894493809a2c3c02c805d08da11ec2498b1288a704bc0268b0f07da0fa404285b908d6113c22981429b07175426887ca8eab0b9426887549b03050c017811509ea0f42240c15d03a2051409f811308ff11fc24085a49787012c57a8d8103ee2f0c69f8b0097870e6c1c88afb17862c2a6c0c24104862bec1cd8b008063021404180309aff090c1134d7583e208325edc28717b513ee120824f09f50cd616d82630669339e0768ce69ae7172463a4d6f8992174c690c44f1a4131be637849a9873320c63c8c389ad700b411143d387d60f4a6a4c15f028934c636e869f0af934a630585ea8dd719cc3758c7499bf0d9463a4ca798ea149c19646b98bb21a2c35c4c818ba613da61cc54d19011866164861898630c641ad8cad194e0e725c8c2b507392d560f88222935f094419242658b461894132833a9087210c37448cf9a921b9a462c50709a61764350c6a10d9522be0b3888b81f607a2423c2d902520bea421c69f0afd20ce2d883490bd5207621e844701e210aa368c143022b045408985a48cd70ef4316c6930c59196608181228c4b0b6c131833a8b6f13ac10e442981be00dc0a881270c6a188436b8003015907fe0af806984860c8a032c4eb043a0f0c34986588027194c318806900ca0484093801303fe0ec2213c5b709c9108e34986428453108c21441e386d20d741b08928805700ac4458ced03c608a433584271782317c25d8bc5135e146a213c88b005619ac1148ced084e35e43688bc5088e01fc03e80f10c4a146c0a28aeb119e2f1a368ccfb092d109e44581e30cd608a40158ced05660adc15c844700fe01f407880f70c4a146c24b8aeb15662f1c5e2808d006e109a335c88b0056078c11484bf097a19ac1cd8625088d19ae6b98cdf1869189603f807d092e0c94368422983c600ac0428087045235d45e08c5f09760fec5e2422987aa021c04281e305720adc01583f707d60fc411483250da20e6c5e28bbb177218940ad804d074600f433546d19ade2eaa312cbc508e22eea1d4c0871a7908a61fc8087010a078c15a82b3111633b425284ad04520c9445742299af21fd20f1c02b111633b40f184a5086212b41148085010e0ea46bc881d108e0c9442183190a0a305c1fc8c1a8453078c207888b19da0f4c114844501fa03c45ff841715f508a60f18431180230bc20b86251621078e015888b045210d40f183a90da22f0460084bd186a2e4424b46d199a623121d4c081010e0b0c5d28c01097a0fdc60141e3845210d4015888b1af2078c0428087064a051441983f707f20fac1d48c03097a2e921d4c5770bfa35e467683a9051a1b4425e8aeb178e2eac467cb550baa070c23988468da32f1461c8b6f1862077c36888ce90672f040ef84bd106630d20f1c277045210d4015888b118a0ea46698bc11622077c0f081e3097a02fc61a8629092e118c3198161169204840818b6c99a703f422348c5974a300425e84471806204603e8496845300ac44582291022077c25f84bd118a34a4698849700fa14546694d31980630d407a84469a5315dc2fe8d7919da20cc6018c35051a0fe41f5882f0da230e2419cd79010a05142bb83f707da30046178b6d075211dc2148832918b23146948081010e0fdc1618c009a53125c041807d0586334e2238c00918b0af46014811974a03d44628bc109762f1440882c31697021c4d7c083092d204667685771af20ea42fe8aeb051a2e5c408808507f60fb40a28bc717762d5427581c3119f11dc42148c581ea33b43128aeb057a15dc6bc85fd051a2e5c223808507f20fac1fb8145178e2eec5e28b5509d611c40e18842845300ac4458ced045203540f1843b174a2acc5e080d715d60ea41618d6b010e020c1278241049a107424b8bc7172e2eac5dd89af178908a6015888b045218944628ab315d626045d588cf16952e460418d289697023405d86290c7a195415e851504ee15dc6bc81450bfa2d54146814d172e08cc1838011826a004410d4981849a234e28a8324919f068c0e081c31a622dd2462c6251116077c25f84bd119e))) (q (q (ReplayFast.packedGroup 6 0x9c4295460f8ada0ff43074401880237026ecc0a3034131962c784c718ca0be248ac0db1229375e6128c270baa302a67fc5d10b49166e2b4859a8d8b0c6c2de86c4981b2e846064ca7890e33fa626c36914ed20ce626883294ef15ac63a46c5869a1b12337c66f0dce329a51dc0c7014d1b8651d8a768b3715541a886e088ab090415d425d890a120c2cd859f08ae115402a825c9a6f2c1c0e18b688a871744160425d84ba150a67fc35119fd284e08181491a6d1b261be8a128c33344c36485c30c3137562b784f69ba717446ca4dcf8566373a6e8c68b1a25373e2b085809b9b011402184e48b130dec2c44dcb83be0d8c1cf4d138b86344a68cc4c51a311b1e1a2835b0d8d33fe1b08cfe8b1305cc6854521868a17741ad82cf0b9a1482294c4430a5216241964cdb85aa336a6e4c3e50c29371e1bb83389b8b31c46414dc387fa14aa6e0c56d0a5536fe18a82ec9723014c02a84fc8d8f170c3634525913e0aac46a44379906121c5c8440d886e037c2c08525081934de69b81349b7b04140914bad8a0a16fc2ec4b9186a22e4212ec26104ba00ca198c35d04b60cc2062c0c501fd0cbe1ad832e8cc713142b2852a8a8f0e541cd8bac89a7153410085070a8e134c2c386629b7704c42444db98ade173c27c4c31856a30c20fcc25d044207e208bc11702f92efe1bb8bbe9a37170c68d4db78aae14aa6dac07f00fa0c92693cd27123a0c544aa4d27863236d2462c3791a4d151e2a388c491c7238c6db88b0982736e448f831512ad0f2602a83c900652e9e12782c491c70ad415588e297432e9c1c7839117412d865b0847718252fc628289cc974f2fc41c98ba69b730c6c18c88f081fb03f41624db7856621aa6dac31b11dd36ce19282fc9b6303bc1624d5586ca35526d7c25f06ee0cf235ac60f0d6919a612d82cf0432197e18582890cbe19a26d6c4ff0afd210e15988428a4f172461f844318ea149c6354dab8a9e16bc2694da98a0e3672408c561102136762e18d9c919f233c02d4da784a21472421c55d0a8e016c28388429b4b15741a682b5052909ce1a682ab04aa09ca6d1c34504b632e46388c6a90670d142f586d508860d7c2e48c6b0a4e1b822d9c5b30a0e367a35cc6b90afd1b863708c74859720cc63882ca9b3f0c5c2e185d899a3179c6684cf18a9233c26c7c5491b3d01961ee80648dd717243754d738a92363a408c549102135562ae8d729923014464849f782a627da50dc0dd14350efe1f083be8eb708bc3ad4cdd81ae35522dbc2350b6d1a162df8cdc81eb03d434244db8496136a6d0c5d10d0102f606b80bc9a8f091c1074d4381ba351a687c0e91a8531ce2a48d0e8d7b052435e46bb84821aea634c24d0d552d5611f8b54805b011c01641f183e231a2632c04318c91bae1b786eb18e533c66788d729b330b646cc4d9f8dc235ca6cec3190bb1366e0f381e50111313628f85231899321e1268c868d0b091c16244df8b6a138a212c20d09be083a14cc261053233521d7c5790849056e0ad861480cf00f4342861500120eba006c00d00cd245614089149ac7069c48a40a58c66358a051c0a50146150a6ccc2d70065365e078843e8817154c1ff840a992305746484cf38bce33ca6cac57706fa17fa6c9c34f063632e46718cdc98630d0c618417785ae0b64646417582ee05d463f4d9187fa102a6c7c2b5190631e42c04811856615fa1e7c3eb079d002e64a86390176002c09a42a58102204214ec2a50a720a72068c0ed01a136360b886450c5d2b7e1ef83a308222b7a108c1490421362e30e8c969b13020c03f81e89abb0ef408ccd5d0d1d045e08c81169b0f023406b80ac9b0b00f41ef86d69b070fb40444a1b812a286a64ec08f01c6327469d462382c2188a6c0c4230781285e0b38a169aeb0fec24b4d6985be048a6b2c103029211b46b04d3b81c610240564c9f839204fa64bc08f015931062e88a129787094404441418392050257ac08d01ae02ea577c161092d2b7e23b83bc951b15d42fe4a558c66049a523c1b108fd02760a88d628137026c04e8542947b08fc6ba4a1b882602ea30bc0390c2d0efe1d184eb077d285e01f80f30111106e20d841f0a8528561fb8446942715d42ff4a0d8b5217aa14ac5c906ca0c546208c7485170a2c14a854293ef0414172812289b70fd426d4207845e07b410349198292040c0de8d60922b025405c490d921a296c1cd8a68921b0e5c1cc8a58921712f45464909813e31fa170c2e1148229a41738a188fcb036450647d585c6054c09147cb8292040c09a47a7872e29b23c4c4c709921dd6484890d0a0a242a354c6a914aa291a3adc2e71a751d5606f8727811e02aa249c49312290b863938a1b05c2285a393c2e305ca290a354c237046a28f2296c52d0c211a6606f80e713ed14ce30a86110c3e18c46b2452d8c62049a27ac63f026d13ce0428087064d124e280891888ff052c09b446987e20ee222dca47143a0b94536445387e203da1f7c4c7099201cc038851687a329b41cd8a6281ef03dc223430181ee10fa0ffc5b309a20baa02eca3914e60e6c532405b8aba16f463a402d809200b456f40318a5a14cc151402d942628540258af5009a2c3c01684f50062045402d84811625016e18084cf08a6012c57a81ff1602284c50a804d161e00b427a8031022a13cc58a84e700ba) (ReplayFast.packedGroup 6 0x9dc1158175070229442638219139a368c6ab4175940e05d468e82890432132426389cd0b4214f419d851906aa245c4568333862a080452042898b4214f40ba833b067e281c15484c9099a09dc1158519098e293418a835510f2245c488892104aa159c1448dc30cb905d626484cd04ee08ac28c8175149a29441c38333039a293c1cb8a2a82eb09dc264874b04321f5c0ba4a0784ee14642648a4b0e9608643eb8d7f1ba20e1c5198a5d19ce0a045034d7f8992086413b85190a7a168419e83871afe296418a8bc3122d35fe2648219055622b2525c4c9099a09dc1158a4b0992133413b822b0a32293418c82ab1169288e5118307149d355e0188219118519a62e5856706da19a251acd7f1469146628c8a9113ab274426384c912e2355c4ea4469898e132c2344d7f945613ac51b47d9899213346bf474b8ef61f6410c874a9bab2a4454284d1149137460bc817b18fd36ce29e85a11b660cea535c9cf14d6246a6c1c53d0b42360a69ec1d318ad202e45f8363101531f629e85a1099a132c3a488bf0e960d6c4618c7d067914662648251098e34f428c4dcf87f637126e3c2511a2537161278cd69b87182c65c4dc18b3e163c2354db38e5e1cb40ba4d938b7e364a0c8c5a10b1e0d5c0c882fc9b3f05d419e4caf995e32e26c1c17506752fc65248a6504d627ea518c1d103d128be5248a7305ca288228bc4c70992020428b49d78ab630e24e8c4c913a10f461e88a3693a32744283850113ad274626384c917e22742516c57b14c924364868a31145e0e545164d1d898e13346a34a6b840222c2484c111121128ce5358a5d073628ca28bc07f0a2d344e1fc8cd699130fdc6444d078aaa2832678cc0117aa09ac56a4cdb85560ad43a149759a6617aa4adc3450bdd233e5888417185d0f360378073092d0e262d485490aba16f41e688cf07120e2c35c48cf879a16a42a4855d0b7a016c467895b0dd10f362a485a912ea2832017c3ed090211ec01783cc95772aec5628243044532ae25384a11349276e2e48365195527060288055091126ce3d187a100650e4e1cc83931839267602a8d8292e32704250849f093a276c4ce8bef1365178e0ef8c5081931014064842a8a53178c2f586dd0daa14a44b84cd78992131c28c4cb58a9217aa131c2db04c60cf2653c681057931461b18c5098e316e4021804105f92f0e0b98cda8c0716e403c8043008201dc6d940598c66180c02c812293331274252892c92f31274252899892ef2c045b281ad175519b61a2866c890f121c6e545c18b82335a22ac5e31b8103be077828f08a903460e580d092eb15742de86dd0db61b5434f868b187e15fc2ec838f00b5166e1b2859a92b71a7c4ad49738632258a4b8c25b080125a62188dce92c7329c6414331868a0cc46388a0c92bb0d142f6495b872a15fa413ccb50c5d00c64b480310946209a492c19308d5045e0518116918303e416246559a5608421b9c3f9178500c64bb892512ea16a40188963091a344c365860b0bd2154c4ad40319a0e25e401884b712d100c632a895d12ee25cc683897912ea256c2d48549124a10d468286dd19e21a7c1ac83730b0215f446082a909fe141c066829d006225c434685b509c1337e2e48cde9a0f00ac4b9465592e615742b089791ba62302008c63d0caa004267cc08d017128ee1c98c10823f0554082811e84bf097c51d4c6582e636ba618c25f02e6371a17fc5b905fd228e62783530402341c36d472b86aa04bc2dc8cf88d8f074c15046018206185a291c4ff0dd511361a28522865f37146564311891a3742185cc310b520c2c10e835b06320cbc21b889b06222292197c9b5138a0c462258520861b28f427c430b865230c4185831f06320d141ab8c0a861730c42d4821d061a0cfc45186db0daa1b7c333868b088618342d4821d059e170c1ad83191a263674363832f195a31ac1ce839f06220c2c0ac83e7021622c439588a5012e07bc11882b90c221134300466d8b52344c36585238cda182c63585230bd50c3609782df0b5211b410e88a30db61b5436f86670d16110c30685a9059e170c1ad8319068a344c197830d16820e7c0aa81a50cdd210e2d08c6486d30da442145518aa23472618c21d116e30c44ee4d9182a2185a6abc503139d352e1fb843e997b173c6ea4c618bee31842fd440d81ca103262ac0cd18a931d62168d9094ef157c218857c914717a46218549131519be0818d568ac719b4293c25b0659087610e85c31b3e0dbc18c8c750ad229dc2b185f3059e0ca465e8cc50346228c3378527183a302c333867b1a960c7c186839f073a2c1c07280bf0c5218cc09782111681228e1a184a1114536ee25089c29b3f367c10ec3450439367e25086e50cda32b44514cbb88621602188c04b00920c424dfc5531b851bae2d68d9e8d5f123435745638ac612846ef4563867e0dbc16785c30cde199c10e82570dd6158c2b484a7094232ec4d489bf089e0c642e983cb1b760c32102c1ed0409377e19f821d1145377618c830c90671504150421d8b8616a441942058cae194410e8685040920ce167836f1065376e2e9857309f1345618b8d14990315cc6404d8f8aba363a683c66105d50ce619c85390a8533be2a485e88987130c6838cee9a6734cc36d4a7786e629da678c55d19e1370612d860e9b6f0ff46db427184ce)) (q (ReplayFast.packedGroup 6 0x5e603b8041008a01ec0bc4175851e113c0ba879b093a1e720bac28f0b2a36540ba428f867605f403b8041008a01ec23584971ba60a3a19dc17d0b1a3654147c1750ded07762a485ee82fb068c03b807503d205f4301859703b908be0de8adc840b10246c341dd8aee17da0bec1a303ba006c020803f003205f41ab81a083db07b43ac83150ee507b618c831b0e99077603b8041008a01ec34081798b1a16542e8849708d505d624f84ad0df504a61178204819f153c2aa871e81671dac3a983170f75027e3b487a5062e1d4204cc7770eba0c5c3f04063865605ba030c17905ba36ba02bc0dd1b09009e22d83ad1b81005e031845b01be03640ba80610d322784356828f13f227ac05989f5074613ac00b89e5004e279c08481a500ae0f04211847e80af02cc23b89f4804f116c05989f50746027c4f181b108ee360435e401781be01840ba86990d5a27e406c89e1051e27ac05989f509d6009c0278909002d009e22d84c70992010c3e184d113d1005e00b804106ce018406f817501b2278414789eb0d321ab44fc80b313ea13ac22d84c7099234744f484d1004e07640ee8850804f279c2c985350a7a168426384c913e60cf40d4803110a2031c2ff837111b9005e06f806113ce05d406c89e1051e27ac34c86ad13f202cc4fa84eb01aa116c2c985350a7a168426384c91a3a27a42688017019e27cc19e80310bfe04a44a3401780c2037c0ba80d913c20a3c4f589e903da116c34c86ad13f2278c08280b313ea13ac1d1805700c600f4013808b013227cc0d480170c0a1a4c32583bf078212c40b8409988b61ab44fc89e909a2278c2d084c70b1e076467089ef05fa06ac172881480c3018404c836e80c305d419d80d9013201841e78a0908b605d43568a11099a131c6a389ff09a228042758c69141e284426384c9140a17544e5406181b202641e78a0908b605d43568a11099a131c6a389ff09a200fc06a84c907ee01844fe833b140213ac3e28c87140a0c1c4a3406187ee116c06c8099079e28241d181750d5a284426684c71a8e27fc268803f00c603540288161190e02245028241140213ac0308689076101860f6806300c2195c3288683043e081c18b8510879f0fac07b40b3883a132426583ce8133026406a80b2819f076414980ce8d5b0fe46e2449387460ef20bac17501d6124a337cd2b192d19761ec86d68c2f0f7436b46019b1618422dbc1050c2d0d9e02883668927039406f89ec86df039c3f2412b89921e241b7812b0a0e244a234ca2d1521116e542845f08d2116a1b7c4c909261e22094c36f025115fe0a4866e88d311a4542453b8c4202aa28cc15d0392222a280c1490c01056e1ed815a8773131c26583f507710dc61b8812888b72a2c25d8a8e87a30f44238847314490f465438477144d05060ae8140870f0c2439a4367821a31fa04fc04f013d0a3e120828f0d590d0604780e101550cce04680aa85f718c404e419b820a066a17cc5b709d600541e042a7839e07a2144c04b046a184210dc15d1461078e26384c90a25066e0a88122830b08cc183821a82eb03640728a028257140c280897082530bec0ba812b06c204a4095835918fa202a094c12b06b214d429e84c902521a340c241918afe31e465a41298a3216842c782fd18e205d409583590a6a14f40c8805306760a8c04f833d0251064628c85a10b1e0bf4638817502560d6429a853d053e0a9c027809f0d7e04a60948c7f018e0d8c1ad882a830b347414f417592b204ac1ac85350a7a061419d8175117e0a9c3bd84c7129614642d0858f110234741a88a73149229f41c88201147223c40c882fd013e0cf20c2c4c9129e131c4a5812b0a32066c0c28a6d071e298a0cdc12b06b214d429e82f9053e22fc0bac7790ef604ac1ac853d0b42078c1b3833d1ba22092095c4c70256252c4ac817509fe16bc264894f1102275c4a94175899204ac4a784c7129605d40c2c50312ad05d609589590256131c4a58175067e32e436e8ca51b5607ec0ce84c7129614642d0858f08b61b34478417582561de43bd8a7b068a360c494412b82ea0a241a0812b1a3a14642d0858f06ae0bf40c2819b025231c42638a8306660a4c29d433b89921334120822686671f443f4878d0e5e16bc197412b8512146429a859f0a7a168426684cb02ea331c199810f13aa0cec1a08383070e0a840eb80c703b200cc095811a870f1464264868d05f206441e843418a320a2453983551825043e638875e813f010426684cb013e043c019433b8a6a14f414f82f915010cce28c831514e505d60ba828906760d5443584c711be14642668213066622ea19dc17511ca131c46f85af11860cbc43542fb98260bec26388a9099222b428c84cd0426290453585010a2629b217dcc13098e14642668213148229ac15a8a5905f614644e88a6c85f7145c5d342f9899213341228226851314641a08a6914f20a242c785190a6a14f42d083830702304c17c88431a3a1b1c486428986821464534838705120c543af8d828513168429e833b14d20e1c264858f18e20be417d8dd10d1a0a221c3c05100a6288a1a0c38706821d8c3f48353069236cc3c64341870e0d043af88790686360c47b4341869a0d043968d8311110e1e28c85a10b1e30ea144cce5144505d626484cd04ee08ac0ba838114a208644ec84c9099a) (ReplayFast.packedGroup 6 0x27e00c86d50dbe110c306832d073a0b1c1898c7080f7027c1ae807a813f00642dc82ab00620d442aa80770f0a158408786b70c1617ba03dc03100f6027c1978770813f00c42d4897080f7010c02280190b72138c27f82ab00620d442b0810f18721adc2c2856280ef0cec00c40758036336c0ba8722806300642dc804100861a943c5803106861ca2018c7e10f161ddc018801b0e8e096c63584430cf60db4147403180361d1c1558728803300643cb801900ee1e3c3c9801b0e72152404f84650dba1a7c4b4401980ee006c00c873b0f4215843d48553013e119415986dd0d3e10d42c040198032006c3a1855f013e1d1c2d8842f1ae61c2a00cc1ed085a01d400d8079057e01ec03b84410032034c04f803f04020ab4018826b016e2a52100c55704aa01d400d8079057e15b41fe807b00ee110404f8041008629845988bc914be0ba417383211b6e1adc36e85810bd61f6a0f6c72303da1ca205bc01b008200fc00e8043153e2adc56082e505022aea018c7db0aa6027c2d885dd0ada01d403d8077088200c400c801b01a6010c5228aed016e1c0c62186dd0daa26fc22a82850f0a0dec5e941ed8a96027c2ee85b10bd210bc2a5856d07fa01d403d8077088200c400c801b01a6007403c86dd0daa1a5c34f85810afa13fc0f6841914160eec3078cbd04f2089457941ed885e152c00d801d00f209f4140860f0446294a03bc077006300c43ee87e700361d2404f84650dba1a7c40884ff008601140f684df0f9d07b6018801b0e921f9c23286dd0cb609cc3964077803601dc04f874704021bbc0f681df08ca1b7c3068c510e6501de03b82b303d908060f68077003608041598746840308040f68575013e1524133801b0e8a1dcc12b878684cf027c2d885dd0036010c022807900f60b042a1858d0b76173c3d987bb0a361f4c3a287730896138c26282c904321b043e486a709d9095e1b682ca8403027c2d681ed00ee006c00e807905660c6c3a384650db61a2c5d6874104461ccc2918db883db01dc00d8cdb0e4501de03c8077064e006c03a82c303da2fd204fc01b0eba1cc43ab874d06c2027c0f684370e1d05f6018801b0e9213fc2818db90e8105e65fb8ac304de2f2a0bac01b19b60acc38540a98036096c12b870a806300c43ed80a9056600c43f087290b7a00c43ed80a90ad60da43628c4d0f9a1d7437485b90d3e043e02180451b9a138c2a28dac8167295430f40a98062006c3a34031803600c405486d5187e1ce42fa8766815300c40548cef0b521e52018c0a90a9201d401f804300f6111c21a8bd515aa00c436e8d050bde09bc392403180ea01ec0548447007e10d456a8045185a101c0218bd51512157401885490bbe006c34f852b0afa160427f84d109be1f2439f827b00b500c621a85490036010c02286e90dca1a7c305857d0b0200c427f84df0e7e0ab438f40a981521d5c2d8879318861b5461f801b0e8617d43b840a992e216e43c985f3008601141b384ff09be12ac3e384a702ea1e8204fc5a90b621d6204cc0490a0100c62d78c428037006c133817d021e1d9c10e877d06761d3c3cb82c9062e16ac4518714803705f4133833d0a0613fc04c801b013e043c19d876f043a00c204fc5b900ee0104022807b1a3e125c23585a30c05006e0bc8099013e1d4c133817d067a05e408785bd1a0a1b6c330850309fe16ac00d8d1f0e421dbc1008353062e0b24175401b80f201dc1918d050db61a2c286850b0b56006c0a182cd016602a2166c7110d5e1c6a054c2011a0a1b6c34585ab008200fc01a804311462ad459285db16ae0b2416680a9029212340248ca8813f05e43de409982fa099c19e807500f610fc04c8267021e12ac3b4833b043a1dfa04cc10f00ee010c03c836f013e1ca43d48201085a0c8c04c8bcc813f043c68286dd0db6329433084ab0e2e0d4c6258769013e0b240ff436f89561d4219ec17904ce05f4087871d0ed608743c0833b0ea6154435086ea86770b543014267821e12843dd417d8676043c2ef8075007e010c022807b02fa1f243ca85b509ca15144b8844704ce1c920bec10f0b7a0cec03a803f0086011403d817d0b6a13942a28447067a1e5c38a87930b52320c2ae8c7b0db60aa43458cf10976175a19ec5df007e010c022833d06ce1f6c133c55d086a2b545ea8c2d151215f420382670d690d9e2de8041008a16a468286db0d16175c2e0848b08d6113c25087aa867b1ca43918d050aba10d4698433b89fe011402184df0f9205f63c887cd0e3e043c68286df0c1a05f415483510eda0d94147c319073905f608784ab0f3e12bc3b686ff043a31b43c141798942043a0bac4ff0a0e140c3d88d1f0cfd043e0ba879902f205d43ee87e30fce16a40be8c430db61a2c08785c30ef1043e3af85b9008201142eb85d909160c4c23585a3021d05f603b80750086011403c807b09fe141c26f8c8e82f305d43ee87e30fce16a4021804519de1b6c345817909be13fc375877882f31f8c3ee807500f201ec3e7851d0a0e111c21a8c3682eb05f40ba81790d921c140be817502f21b24147844f0df6127437c428f80820114147817d02ea05e4364846b0b4e16e42da86f10dfe1c242a785e90db61a2c19d8c470df10cee3648077003604fc242428f82ea05e4364817d00ee01ec24584971b421bd4379866d0e11)))) (q (q (q (ReplayFast.packedGroup 6 0x6540c08abd16f2023c1604011871605341548231025e2ca418382b505660ae41ca8b3f032a06045518b1b011e02ac30f81bd00210e2e0978b4d0e560b7c23f838b08a111fe15c82b505be0e3c0a98395024e18bc31a8c950c4211fc2448b67032a0604553872716a11226154846909110a9e0ae80ed054d12260ae85e517d22a0424481a3039e07245848915171112260a2813f0ba20b6469044698bca16e40ae81d1028a04fc2e88bef190a04542348c3688ff1cac6158455870607445b844518b7229b45378c0f16c6112e0ae81d10706051409f85d102290e2e15a838b057230240ca8181158e2e0439381050883187c3198124886f359424b442d8d7a34d4108442787da188a211c3df1939104e2098a1b0c5a09e2208c0e30c12185464a861f15ea10b40564235809a012c5ca4231882208d411d823117c108d62088bd9046a2fca208c233047a08e45ee422f847a37220d5c1ab08220704117441195c2070c5a740b787b2104405b42c18caa02aa134c41508222c3a0bcc17904d20b0220cc3f1088d05962468202826b328c09a40cb82ca03ec0654019809e00620f9c1f30419103601c853285f3186c2f882f8844f040c52341f783ee089a203cb8f097e2dd2202cbab1832130460b440188022a7c0738a988803038c06f8b20848b014c122808884df09bc26883be87ff2df45c7857b17250fe61fc84af0952128c4d543f987f2213c24e884887f3129c250883e84af2c4412b8ad4879f0c1c65443cb932626321dfc89d077e128445443c983460e0a1e0c5a912b90efe01588a6877b0eb422d43bb862e170c2ed4085810a33ea186caa508122d22132c19f03322acc5dc840917810806125825102210166100849d04ca0164168c9c9131225bc2a9895b0daa110c4a28cad11490996100805904ca12744e4426580b2168c13289890f8225142a982d1061a17bc36f860d114a0ef4483872b17860c4c1dd43bd8b620c544b18dcb11b6319442743bb9b96213a186c3511149099624e820180b2113c49d8059089e26ac4c283ff0f6e26e41de8cc308ba1124100890104ca1b542598443093605b41dd8967195a226a132c44f0d66226a100c3ff0aa6113c3db8595089216c41648993040226c4686869d0db6126c2f5816d067e0d24132896684030b2416f8571136e341410086db135a1a2c37584ff061a137a1dec059089e0ef44d585cd12890ef602c844f093a26dc2e1893a80b3016422784a1094e269a1ddc35504c9016602c844f094e12844d440598b7a113c2d184a1094e260c68286d5187e01644b0821d126d016602c84af107d01660b98daf189a2332004c26b0ea9001e047816e800b00240038005000601646b343b181ae1c9a1d7c0e3192d0dce1f5841d1b2d0dbe1ae836e86e30ffc6378c4286df0d14294436d88420fe440e433b8a9e0cec65c436986ca17121b3c833075d0cf605c8b0e86771a8c01d803d0b5e135219cc6730dbe17ba0ddc109037605ba198c30714250cbe1248d3e865b1d6c173864f0c6a09f200cc01919110c9e00c8d82864700646cd43218032267212ec01904b90bf600c83c885d300646484177803205da169c0191b310b4600c845084cb006413242cd80323342165c01919250b0e00c8c6280670064019408980320222160cacf04d62f4215fc5e519fd0ac60b9837b06710abe0a6813480b300e402c428f8a9610320bec04d02f9056e026815a850b170c6ee42818b62228a100c5af04010106026804080af011c02b425f81da34f20bdc17b04bd09f60a4865884f704143ea427987ae124a018c405006109ce1a88d0684cf03646b1425781ae33e2112c5b919e5088e2dc88468443072c67342038b5a1862100c5dd098507b62d684d2838f17744df41b78bc210020dac5ad1a35019e2d58da880cb08d4032401b80320fec1278c92801f1024033861f015a000c007801a82fb039c32e406b881201aa05bc1c30292040c23b80b709e905d60ba8bb3038e2baa0bac1b7036a2c2a0acc0190a7a367a091c15902ae176a088c5b905f9043e04a80d9035618bc64a86451a8a033e24f8170819b09b41a040cb80320dca020c3dd0081032601b8600816f18ac34880bb001e0ef2054c3a307ae0ec204fc03701ae182203dc0df01ce2b5203cc5e705aa35ba03bc0cd0af20ddc6744075803215e42e983cb09fa31540648221191a333c09e848880d7037c64b404582a616da021c04317660e3c5d54043873628ea020c03b1a5d00fe0ae8111193d00d60a781368063098406580a6803b00640288ca0803700f420483df00d5006600d8035003a1cfc00c8744803b00d400d8745006216bc00d80350e6601e400e822300ee1cdc0be844d0d96367200cc031007e01dc00d80350e6e0d1400c8043008a109c2a280750152027c506403f80ee006c01a873706b61cca01ac03500ee01ec389403580f61c9401f807b0dda00d201fc0310032010c0228545084e033a01ac0310b520d741a2825b00f6006416f8041007e00d40218a0d06621b6c36a86df013e1a2c221860d05620abc19682c70b0e0b441698c7106260e7c2ec85db07ce056436b86130c2218d4328861d0246080c3aa8a9a80f701dc03d835d06c21d9203dc07b055600c41a88077016e1e0c657876506321e1a05bc07b04aa0aac01883510aaa027c5068cb90f91) (ReplayFast.packedGroup 6 0x34246248ced018900260048003001b00140b489ae8013000c0028251025e34241dc83f51892369c2b984d70012167417780e501363762004cd09000600141fa8da7076a135c1288c4909b60aa409782ff01fe07e41aa819f031a36d412880311a120fd41dc812f003a046c004800c806301bc192400d84a20fd400e857300660984018838305460a7c05084f1053209744cd4009825e046c2b98251064a01bc0198261018e029c150853f09e20022002c00508b20032002c0c303320012062c0cd10d10016061800510d2152419f8003001a0fec395812f0bde1b7434f88690a9213fc53b80c501fe165c36982b50566218207fc5b90402316c28d4005800a1cac07f859718c20e0c02140ff800a000c00683fb025e16e4100851b18b61b846b783f8800b030c001800d0e5604bc22f818d091613fc00285971b2a03fc15a811707122204336888881ff0ad445084a1116900161fd82a90b7204441008cd70a3a146c26c820b18b615cc3708d6f0b4a125c27884ef00de0584002811b00660eac20183ca81cb039428980ff189103962b980e4822f221c185887e8137165c2ce851d0a360ed42b9811701360b4a008c2a90021045e2b98b908187000c006812f05ee092c1fd851b19da000c061886909fe033647182b505660e2443340c58702010a061c12f05ee000c125800d07f6146c67682a9001a000c1fd812f05ee092c68b85970a3615cc5c884db05ae088c39580cd018a06840b38d7d064607a41c180ed01860a8c16982fd0a820eaa062c2a9001a000c1fd812f05ee092c68b85970a3615cc5c8851d09b216842ce872b0b72060c08b80a305a604ec24a8075011210f4062413b892e02141e585970ae62e441e38177084103361548197002333341cc839517550036395800d089e016445e859501990036001812f1a120eb426d82f7067e003409780030e5634241dc84db05ee067c0cc818d002204442cb80cd9b2a3182008c01109b60bdc19f811107ea0eb400680cd0a7214dc2b9851b0a2601c41da82d3014e0a6c02140cd89b604442ce83f5019a039428d851301ff01c41da82d281cb165c1fa8b9105a60e9c1da882109f9033615482610062001421e8299054603fc1c1824502d604ec1e5401189ae1562006c8690a9217bc36e8695056a0acc42f8865086a102a002c26119aa0a82001c2a9025e0b7c008838b000a0ffc001800d0af62d2456a810501c2049431a862106621c9c17a8cf0801b0b7c56c8b4d01c2041409286350c421c9c066826b17ae0bd46134003832e000a004c5b91a120ef42d240058306000e1c58011055204bc16f800318be039400283ff0882068417a845f001215ec11d8b4915aa30b4678815103e100161c58c5f01ca000c00882a9025e0b7c0c4800d0af608ec5a48ad502a2049c31a864f04da0bd45ea8cf1041200141e2426d825e2d240a88ad50476039416f8c2308be09b461681f1800a0f84206400d98be0b7c0f882f5001906261c5818903e100360728ad9169a054415a82b7000a10340068bd683e30f9c62f400388820e2c00882a9025e0b7c62f80e503e206841ff82f5001215ec11d8b4915aa30d467881510005002656c8b4d033618d4310800917ad07c61c5844118be039409782df031a07c42bd823b16922b546118c3502a209b400141f1831a07c2220c38b18be067c1f3c1f10af60e64611427d824e09f40aa8b6e878b1424206438b871601f403f832500210e2e22383a9002104e6081813886831654369805885732d3421b8b70855b0ad4159870c83e32f1c1cc8c26802304bc2dc82df002215ec0f882ad0306065c0cc8d170b4602ac59b8b7f158a301c082844101990ab60f880110af6305c0f88011047604bc16f823f087a0ae4207838b031a2eac59d8ac91706054401c819b0c5e18d464a862106821d5460a82ad06e602f4580438f89a209ac1df438b83e22eac1cc8c0a8683013430b400387ce049c2068635000614ea15cc0e501c22aba0f8c0110af604bc2dc82df03e2054c09386350c420ae40c181970332345c2d180ab056a0e54565834117090cc62bd82a915aa308c06683fe85730e6c0088c5d03e2054c16f81270c6a18841cd823f057206345598b7501c20ad439342b987360e545d7423f825e16e40cf81810b46345a118c0f1083107c61cd80110af604bc2dc8b230332345c2d181f1015703ec05541f1872a2cf2055c447083202aa008c12f05be00440f8823117522ce40a881270c6a188415a818d17020d040cf8ac6846300441cd8bc683e300440f88ba9073230220f8c0110a8d060607b845301570fdc2354011802206040cc812f1672014c68b82f71812165c0f8868d0156065c27b8b63158e09b407082c10116023404782d315fe2e041e380d0830306640c08011025e0bdc5aa819704620a5c11f82110c6a188415a82b9072a2b341998b04847f0e5459f4231825e060c11f82110c6a188415a838f046108fe1c78b4284632b441a08b888303004439582a9025e16e416f8231047e054c09386350c420cc40ca8181056a11542348aa706822d42198c12f01560e545b3423f943a287c2258b1684630e3c61540ab82ba014c11182f7027e050c11f868d16aa079c64083c50111004660d838b05be05340088211020618bc31c82b505720e540558307066212a409c40ab97ca)) (q (ReplayFast.packedGroup 6 0x103c0068001000604bc16f823f00df2e9459a8afb16ba2b0c13e81ad0c5e01ae64a8af480af000c0068001008b300c5d284c1180100364c0812f001a06640354031807214b2006cc67025e0214395800105be011408b8d1705ee168c68484db00de36c400680311675003616f812f00021cac04280451a2e168c68482f709b601bc0a881270c6a188403d800d186a305c61b8057184617544bf400d80020b7c097872b010a011468b85a31a120bdc26d806f0342088c08b82df02a2049c31a803900f60b5c2d0859d057a1454162820f04ee01b41da84dd015a0b4c0d1808b014604fc148800c80df2f045d78bc516462acc5d58bc700de05542ea81270c6a10d44bf80ae808b000409780850e560b7c0c682bd008a36c40778293045a093c0408b2316760e445a2408181020284053cc17072230a2050c435087213042148ad6810300e45e08bc5172e2dd45de806f0096047a022c2bd04ee0b7c0228b8f17822c445a4819b0c6e099a022c04516462b6c58e81a70141011601680c5057a09dc28a82df0072029c0a881270c5e18d464a862101ca0eb422e845b017e1b5c11682c501020114056817505be09dc1e480ac808b0b7c0a881270c6a00b401c86d70c5e325431882770aee030c2fc85ff0db2165c0228111047a0a243468be2818709dc2dc82df051a0df4061813f028a0b6415f40c3815a2dec1198976817f0f8c2198b131b0e2b5a056c151024e18bc64a8431098202fc58940a1819a13045504085833e03d417b406f81c6039c559400d8c4210d421c802d12ee02b436b8233157d000600083f7010a111c03f83250019003e5338a650b49003600083f7088e03c406a806d00fe334c21e85b9025e1164055808508be000c16f800d0a2e028428d8d75084e299c2e985711a4205dc1b6400d980a2e945fa8bfd166a00b411e8151007a0f842964001801e030c006806f001e060c0cb845f000604bc16f8b3515860ffc08281250c6a188434380011801030e0078183032e066422f8003025e01bc5fb8c0117ea2ff459a8ac316fa09ec07184090cdd01be0078199025e01ae07c8117058901060208bde80af2b541998b10808b2c541338b9280630e5c5a0400f801e05a44d7803108be000c09782df008a300459a8ba502a2049c31a86870c422b0c000cc0517fa0f9420480011a75011659a818b01d60ffc08281250c5e3254600806f07fe2e9457d8431034e3512007c031000604bc59a80310006117c0078045025e0b7c5d28151024e18d431080571a2e0bdc16b824b041e30042678151024e18d43438ac317fa0f7c20483b280af06346008b7d158601ac5fe40458006067c0be400f8062117c001812f00ae031c00780c302a22b0c6028c0117ea01145fe40c396622ccc54e8b2d01862cba04dc0530111003e0638b9f173a2ed45cc8b1f1746003c55640578062117c001812f033e062c075816b173e2e745cc8b1f17362e8c5b98ae702a609ec02b863480830f941444031808200c4469404180621aac0978041034236c415e827708be0b7c68b82f705ae083c267809b16822c8c1cb8b3a8137029c0a881270c5e325404d8acf072e2b22053cbab15662f0457581530166049a04dc0c904ae029c04d400f82a6003a066c431086a3372064c151024e02cc0a881270c6a1a1c21c843507662bf41cb8b02816718bc31a8c950c42033405e4041806236c435582bd031a09dc22f812f0276063422f82df01660414092862f0c6a325431080e5008102ce5ba80c902a202ca09dcb1d16462d245528adb168e099c6ad806a81cb03241338b11161a01ac54b40c9971e2aac57282051715030e0ab8045847a0f840074041956609941d78bc080630af413b851508be04bc16f808700e208b41278117049a091c1208041033e063426f8b270b3a168416c8559092e11b46ed8031051605dc665813b008a10045918aa516762cac58e8b4702ae012c18680c8808b04ec072804502a210a409384350c5e30dc5f682f9185d01165d58bb9046a2dd45e08153084500c6593822d005a00c45918b49154a2cec5a68adb163a2d1c0ab83e1011a069c2084031810e125c236822d008a326424081a3018603940478030808b01140d5840682fb2e940b5cbf7072e2fd209dc13b186e0f74617413b87ca0f64619411b8422049c0aa8b5a822f091c12682f681ff18bc31a8c950c422bd4066c42f1b0d00c65bb8b83171a2e4c066803081cb2b5456c8ab915922b4c21d8030808b020c043849708da00b411682b9008a2c6458e8adb16922a9459d8b2b0212035c1f28037029a0f3a022c22d0106021c21b8b6d15522d945a980e307ca0112018c1530061033606b80e315c5031e06380df01ce2b02063caad01c62e7a062c0c5018e038c06e8a92818f2ac406b8ae8818b037c07380d91529030e01c80c302a2049c3178635192a03146178c3717da0f7417c40c581ce05f419e40c3807200b40618aeb178e2f045d5862901ba054c11740c396ea2bac5e08a1b1775029e0d18d5881430fdc5d28b3515f62d740d68085086d026e58881ad16d901be6a18d0f15f10106123824d022100c609380410c6900762a485a9032100265fa8ba507222fea002c2b505662192001c003000a094462c800919da0162004c0050012000c006c25119f90026001800d0012000c002825109fe) (ReplayFast.packedGroup 6 0x103c20a8417180207dc5ff405f812a3514060805f050e36f45ef82df00d1018e1538afb17f60574371813f03d2222c5be810101aa30040df8095082a351431381990c8e018c5fb41779b7a09ec1738bf5065e2f2a040cb7d020a2fdc561822f0c6636f413d82df17ea02043128176845f187c3248006845303ac57d422583322fda111c17f166908760de817f16f904ae5ae8473025505de5fb82df05ce05dc5e542138dc62df2100c14b02a22d746728b3483f311cc5b041bb800225c2057c32b0375001e0578006802f023401b8016826704cc03d41e3807a3262028c051198106de2158231084103de1a2825b06de160c2c281b701ed00762ad801c82db0c541a785b1052a0e7428f8d290cf9053e1a2825b18d619cc36f83c0827716c462783531a6504ae0a781031ac104964b187f0822b0d7c09d411186d60d9440f40e58aaa154c446407386aa01ca03dc5c31a2901ce2dc82d500960b34224816c800b0014292405d8b52322a007c00f0da1015e00782be8097003c1124047801e106a01ec00f022900c600785a4804f25c44e28941043a25aa00bc0470821003e00780170b3e164c0138073138235f2013c23b002f003c1f7805500a601442c9859f098e13244e083cd07a21ed43d687af0a06242c51a400f801e064c231805c801f005c00780270062066401e4031802e003c22d83ad0b3e163c6e78924802f005c2d084c7004e078c0fc805705fe08e41144027832e003a00bc199001f00c400b800f004e00f668e8234802f003c68e85a10096044401384c9099a0d5c07286bb08b600f451c8a9114ae049400b822f07c21934144404b801e3474013818d0fb21aa422d8a391522295c00b83e1009601ea02eca39097a2a3a018c00f033e131c2668d47004e168417f803105c204ac53d87a7146d00c626384cd1a8e168417f88ec801f088c018800f03f2084a007c58f0b26167c2d08dc7001e29f41ca8a72806308040cf803100b9080611185a11b8e344c100824b033e14d42c985f7145e2fc41024223951612fc51c42139522116c1d685a1098e13246ea82ff04661dd2013cdcf004d07e62d084c7099a088c1094031806207e2111c223176d08ee2cf858f08b60eb44924239864e086211ac45b098e29f454889fb04de2922119ca7d14420b9c524422f82a2055c50c41f988b60eb426381f880f728e4510807b145100c62c9859f0b32131c2c7824905ea00c2114c45b098e27c4521838f14f5088e22d83ad0a5e13341248424843321b46a78d50842315e41b3420f80e601b422341f99baa2fc41df40a381460c140fc412f825e203418c881681572fac0558b6a841735ac09f41f18dfa0cec383411b823607c2104c039007a2d1a103c191093e02120fcc30917c506e66008bff15f62ff42098b7c823709fc0fc40858372046c042420590f2128443941f985062bc20fbc3eb088907c65ed8af68373046c47d41ab84aa172c2b381aa836716b41dd41ad8556225a0c8c19111d20c64482416d82da0dc20d5c21906c20b2418a865e834f16a44b94191863606420cdc5a9123e16c44ef4191920a0c544a1418986b616a40c440f78ce203da0c4c2cf0cda1484226846f0cca0a120c0cc2508e62da200ec505003900b6023802c82fb08cc11c8bde825f0c6c18a8822825b04b4097831c82ef092410640af86861c9a040c081015d05d66068ba117620e6c5fc416b820a36346de415987262fdc1c68bfa81270c14157408181020d1c1a988288123024c048852a82770d94491413986a22212092c45b075a292452b8a2f1baa081a08fc97112fa0c2c4a9411b86320c6c47340f5895e03d207fc04f00aa08a207ec0fd094612b44ca40fd9096127c41c40f992d62354658894081ef0d7429340f58942212a050c2470141029e0538bc081df157414a409f808e027a074c149027103962d0815881c716c44ba40e197f62d741828bf480870754004c043001103760788d4a819b0acc15a8862819311946718c44818f09a446740c581ba03a457d40c3831a004205fc0e101c63002059c5fb0bfa165c69140af90321fac1a5880e815b30145ef84eb17fd02ae18483071821028e5b58b5906062d92008c01102f902861798cea811709040fb4085862a24c2040c7ef06921ffa03dc1510b6d01be2d88cb4806308340fa803080b335c407e405788b627b452d8a6304de28fa022c83d106e20ec4098d93106900c626685a4805b027c64a80bc801b13ac475400380a6090404440018b7204bc0018001001a00b40188059054e0112018c2df0006003400085b9025e00b402c80570306065c59a8c0115862df408d80e30c6a18840184059887a03c420c834108d500c621a8c96805b04bc2dc805900f601bc02c8183032e00340008003025e0b7c6018c01166a00b457d8b7d15860f8c0aa80e3024e02cc01880ff04ee08b40d181bf17f634fc395837e80df016409785b900de01ee0558341087901be02c8183001a000c0378afb16fa06e45ae406f80b2065c0068001000604bc16f8c01166a2bec56180ff023501660378057087a103c0068001000604bc2dc82df00560164684818118062e9459a8afb08322b0c0aa812700fe18bc64a8af5017a068c0d9827717f60e1469f872a80df015c21e840f001a0004001812f05be01bc03d8057075203da03dc057087a))) (q (q (ReplayFast.packedGroup 6 0x7e3ef8021003e008c01280ff136612dc3dc4099813200ac07f87a28133013c02a80c68127157c65d408d857a238c003408986221b6a040c1ad11a101fe36781b680c735e4015806300fe25ec4a888e112e20c6467689d310d219a203fc07f00c600ac4b58bef093a259203fc02b00fe02041a28cb10ce61b7c69286b3111d0206015894100562fbc24e893880ff00ac46a8575093a1a6c46840698002243a031c37b1519017e5a58d76808f16a4021c91d00832414250891f04a623cc0208817093a23fc5f78dd311f625c445c854901ed0106250891f097212d447d8bef11fd00f61598037857a001a014ccf71a72174401e401983c611f4681401189321b0a005c869000f00445d28041000e002c5ae81bd16f9002e0088ba500822d7400381c315f6087459a8103038a2fec12f8bf504420a5c5ef8307029a04843178639095203a2003c00b166a001c6018011174a0104095400b8022064c5d2400780222e940b3800b111600445d281971586060c5be8193166a06645fb801917ea09ec31a86210c5e191403180bf000d00660088ba5032e06640c1804116ba002c0c98b350292315c06a8080802335b425e8c0300222d7400c8b7d00163562008c4bd1806076c014801103be0fdc00c8b7d030e2cd40b48436805300640c68b7c8033006406f80d904522b0a00cc4bd1806118c25e8c03001608040ef8b350072041404e862f0c6a191408784bf15f6300402780f107ee365c20e8bff01d62b0c0478171093a0264216808902c22d7200bc66b1a89002e00b8ba50086005c5d28d6d006e2bec005801902c605a45fa8b35006e2bec1b9803715f603c402f8b5d0016068c5338bff08ee1af42bf864105be0b9432b8bcb147a085410681f317be05f401481eb060e087c0c280ad04ee136402380d280bf00dc57d8017174a07640058009097a12fc0af8c030032300201bc03716fa063400b8ba5006e2df402f81d516ba05cc06c8bf7030e062c59a8ac3011a3534160834306a2127c4b6405f802e2e9401b8b7d031a056201bc037002e2e942318042806f005c5d28b35020a043c01b40518c5218cc04e4043897a300a01bc017015e2e9200bc04116ba002c0d180171806059c01b8afb009e03b400c8321011230045ff83f308ee2ff456f86930c861af44634037802e300c0208b5d001600dc23b8bff00aa0fb41914037816a00dc00b8c030346010c1fb83f307da06e2021c00b064600dc0208b5d16fa042400581a300aa2ffc20b80430c7e1af40348b35025a2fd2021c62b0d222bd450d827901e62b0a01bc22303962bec01b8c01082a03140e68bfb002e300c0b3804116ba002c0d18149020602dc5ff805507da0c8450b8ac315ea18a4319863d01262fd46b48d40806f07345fd81cb15f6005c601816700822d7400580fb07ee026c0448bdf053a0a1c1c34017802e2df40bf81e50085005e0208b5d08e6068c08480350c7618743188647002e2b0c047803702de074c57d83b103320d0c5fb4043839a2fec0e58afb00822d74239848b00162cd408184bb180203ec02f8089013601445ef829d050e1cf2005c00b16fa02f418981830185005e0c78d7b1669002e00580bd062601fc04381a3002e2e940218ac3013e0292057c09d166902965d28afb097e300421f840f15ea189c008819d05f62cd2021c0bd002e010c5d2409f86e635b200bc0bd034601040318b5d002e2bec0e98bfb012618ec3188647006e2b0c0ca818f17ee09ec59a403797f601045ae808f013d005e05e81a3032e2b0c0208b5d03262cd41128095029a09ec171862f0afe05ac64a80a48017005c5d2800b032e2b0a005c00b16fa023c01b80bd17fe005c5d2804116ba0424034863f0c76191c0a6809901ae2bec0e98bfb013f02bc1124099809a08b407086d680d301045ae814d034611dc09b40178346021c03f822d017a2ffc0058b7d013e2b0c00b8afb01be013404c8c0504962f2c07080df006e055c0ed83130dae004431a89f700d1026605e81db062608b41ee8011001206740ec8098802f037c01b8157002e0304600401787b2005a060c04d087e103c6a286290c2a056c060404383b6010a04fc1db017a010e189819f0021002e0218bff03162b0c04f8ba5001603861ed80c187ae0304601409f95862d740d18477013e075c57d841715ea18a431e8227030e2cd204fc1db017a0c4c0044043817a0c4c0208042801702f40208b5d029a0c4c11681a30396073457d80e101ae027c20b800a81e730042298bfc8183117c5fe40bd817a2fd204ccb5d01322cd205ec07f017a2e9425e84bf1806285460040bd833201045ae8249179601fc043808305862f7c5fb8193166a0cb40cb8178814b12c457a4069833a2cd2031c04116ba0424081822316f9017e59a83d507ee0fc41f58c0317fa2ffc0aa83a3082e11c46ae404182ba017c0e8821302ba0a9c02f81d10436222c600806303262cd46c48d3f17ea054c57d80f31586023406a8039020a01a405e8277014a187c69d83b117fa06645fb81790faa136c3188c0504160102052c193166a017c0e88d891a7e2fd40a980a480d3064c59a805f03a2362469f8bf502a618a431981770449018e20a8afa80bf0a9c57d8193166a05745fd8063034607245be8105012a079c0cc8bf7065605bc324864b0c6618ac13d8bf500be) (ReplayFast.packedGroup 6 0x20c03e88c5057605d4246806881030dec0b980b280df00bc037806312f101be017806f093a2132037c4a9005d01261648c4f02761b6c2168048805f1744037802e80ff0d441a7887080df165c1bc8cd880cb0b44032890706aa272445283510019019645289c9069e01fc36d86610b6225146a981fb13920d3c4e2806f0dbe183436d868b0dba1a7c34a88a5056a16c416f87bf1986271c18d800700ca23b45e78a7103fa25146ce807b036a143c0838989051e364203fcc4f139101ee1648dbe80eb0234250805a80e70d1409c402d85ba00b2028c05112e101c643e8071093e21ea038c07100c6128c3f6407190fa1284440406d800200ca034c069132e12744c8402f857a00ba035c105104e0482034c4a5093e269a01fc03f1aaa1b94305806906a20772034c03f1b4a01a2032c34d056a0e8202ac5bf00a9016e15e8005000d015e3f582ab10050156282806c80a7213c02885a90a9217a436a8c3f0222016a028c8590056216c2a480410bd21b5461f8d55104500be0178006805300a45b0847116bd01364b88679101221540d387fa8093199c187403f92920154015894a807304bc04284b9032100d601a8995093a263a01ac4a5093e2692005c2bd001500ce1ab8219001900c62e4859a805f03340404029826207e200bc087002d00961b2816c80371794014400f8bce003a00cc0a30155005e1db820d09bd005609f814508ae044c02b401382960122006c017002a00345b480131682060469b842c802f005461284bb184600641ea83db002e365a00cc015184a12ec6118019199212f45d7800d0302006c207841d083e30842418025078609e4273807f183d00960068b6900262d0408181490231006e0098b41001a2da40688919170d006600a8c25001a06045b480131682040c0a481a31abe00d200ac00d16d200645c381bd002a308c0098b41097e2ebc0b3842d08da11dc61083ed092d006600a8c23097e060c5d7401580262d041fb8015170e006c00c81db03420c0420780eb160e03640288d4480332ebc00c88ae803700340de8b688033059c1fb800d16d2004c5a081a3086d00560c58acf001a2da40098b41020605240c18baf03620054610801902420dcc31784a500d62c1a00ccbaf001a2da40d88013085a2d0200acbaf001a2da40d8801300ea2d02009c193002900360068baf097a309425f8c2307ee2bbc0068baf00e600345d780190036004a00cc47908fa00345d78a7f02ae05446058b4108ce00c4178831e8027009423d8c21009a11e423e846d003229fc231845f08c22d0460f8209006209e434785f10c62194c3048127015208b400982df099e07d45e8402588f630841eb80908037037c0388ace8033103c0068baf097e12f46118c25005e03745834015975e12f42318c24801b003400a8c250976308a00ac1930a322e1c0068c251682055408281210c66065c56780150049005e20e8c20802b068c0e78b07012a18a432480cf15e9003603d8019001a04f4457400d80320fdc174803f170e01ec23e847b08da057409f81cf03a22c1c60e802f001a064c5a0400d960e02540d180fb07ee308408e800d000e0a0c06d80b9002a18a41ee8633184e014c1258c0b13ee2f42006cc21049a006c08b8003006613ec6058c2717ce32dc181800c802b00e45838095045a013405d80170c52005430a8153181609441268243184e046c0328be6803300fc5c3807b08f630842368c230032068c0e78b070826024622f8c1e803329fc230801880f705740a18d0302822e1c0cb8acf021a2d040d181cf160e035c0178d450c5201ec02f8c0a805f103c20b802f184101ee319810102a60482024c10900920694073813480eb11dc2164073897a3092038c0d901d62c1a019c2470065005e20b801680db156c35c40418b6216a40dd8040806f0ad401b4055894224f2027ccab138a12744da402582ba222a011c5a9063211341a2867d1b95008601083170b5a049418b85531a0a1b6c333868b03661234027402180460d3c40280250db61a2c3758c4709fe20b4010882f0a0a20c2010c3171bb6085c010401f803e01ca029c01f0195011600f80748037007c00d4033803e0b2a016c01f0065008e68286db0d161bac27f81b3091a198416483170b5a008c1a782eb03f60114420802d08ba137a022cd050db61a2c0d9848d05920c5c14087f48047341436d868b0dd613fc1648317089e014c0118d1f008a0a0434287f8808b341436d868b0dd613fc68f834f0aa616b442880450ba232cc42940459a0a1b6c34586eb09fe347c428834f0366122c18b86d5187e199c01084e919be214c620848506b204c403d402385920c5c2a98053069e038c68286db0cc216b417581f10d161bac36e86950bba0b7c02a804507fa314c63a81ff0e0221442628d190aca198c0118107074a09c404881ef0252181a02acd050db61a2c37584ff062e008c10b8ddb101216cc4034053889e00b62da8d050db61a2c37584ff03661244247848b0cc21b7434a855305be0c7c16483170b5a0d3c07182eb023a08dc23583ad1bae31d40cc819f080a2b24118802d1601013e164834f06c2038c216807a804b0d3c6964023869e00862d682c908da170c2f686db0cc2199c176842d061d007e1078099003e013c036805500a601c41628007055a0ad410880c70e31)) (q (ReplayFast.packedGroup 6 0x232c25b88d8801f007c0208cb50daa30fc36e869f001e00ac2a48093056a01c46aa849f00c9003e00f800f001a006c2d88001000621ca00dc00f00b600ac0078065003e32d436a8c3f1aaa007400d802b003e00340078065022a2efc00180708037007c65a86d5187e355463b85c70036011449b401d8056003c032801f003a32d436a8c3f1aaa24b200ec5b1000223e200dc01f0a92363c011893e801f004c00f85490bde1b5461f802b001a01b41aa8c65000601c46aa8893093a31b403b800f113500260048059014d004e009806c802f007c490834d116d004e00a807480233624460400f808a022a001c03d06b20ad4003851510ea00cc00a80370a9a0cfc194803514ea29c402381a302e636bc5c18263058e165c0508bcf001e0d9400d85c3000624842d68065002212642c582030cb6055402b806a8023067459d40038b8600ec01a8515056a15340148031003a1b7436d86df0cb6198434586c30c1a019c2ec810b074213fc11b850f0246015c0b7806b0c8e01ec3b089171222005c308857309f20354001400f856a001c28a8875006a00cc01b833f007a011c0b98daf01422f3c1638b8300c2068c5388015004a0ca4007837511e2256402486770276050c31e87cb16c9003e0238035001e255447781ed005a00fa007c55d007600cc01b81731b5e165c1638591006a0ad4003851510ea2e0c5388a75005200c461c8d730db61b7c1f282370c1a0e840098b65001e00e402188e90b7a004201cc55d1ae61b5461f804b094200e2025c5bd09760322024c1731b5e0b1c0d18035002a0ad419f832906ea23c400d89590cea00a400e813b0c8e1b744a78105008a05bc49a82591256157c0e34047806a0ad4003851510ea00cc00a802106d60d8c4ac80290dbe18341d081af03522d943718b82807b0ad4003851510ea00cc00a8037007a00d40108c11052633d458081c1170500f628a887500660ddc01a8c10805b0d340068da5056a001c28a8033006e15342ae836b004205cc6d785910b2e028401a89550b5a16f435c805509fe253461e84e109c615cc29883b507d213e40168003016205ea010c005007a011c02480150096206c412802110b5012e01e80278092005401340498066011e0008004807b33140264035807a011c01a812e808f128c0c8403d80be304a01ac063040d00c62d88046805309cc0144027895e12840294015802a009a016c2db0059009e3588081000e001443482b5005d009613b803c8047007c6454015802a329a002c0050946009401380310046018c00280690092020401a892701ee24ba01ac025004e00c403180810092008c034803512be007c19c8cb08093018c6e98005093e232201ac49f000900c6018811f004a009c01a8971009600c448d8069009e254c0d9848b062e0b242d4846d004622c42f48281009204ec36e898b139e085c08e86950b6a32fc04683ad00ee31d44d0404f80d20014365860b1a0a12844c5404b92e216f46888952806b00d41aa8069003e003201ac11f006312840024027804a01445f780fc804b0014012849d1089009602780630069008e6398068800b00144d2897100d216a44a0806f011201ca002c971128200144258069003e16a418c848700f900164a08005138a0d94034801f0046227c2aa805b004a240c03c89bb00ba25c2012c005138a008c4a080690b62009401882a918da2652002c023089e25042e88dd30a86012c46a856f120626ec44f80050355008e034801f004e25ac4a0806900e61b5422180f91ba6212c011897080fb01a42f58553130d01ce0348d25130d01be00f8069938601a424f899e80d301a46dd89dc80d3270c03184a310a9017e250819080af023c04b827480a303d44e284a310ad0136026885c80370d5402188b513be313c00d885b0dbe183402189df0bc6255a00dc9df003e003445a86b30db619841aa8043033605cc0d1832912ae0c7c609807b170606640cf8bab1592078400d404d80161ac403688548073250c1b48cdf0bea26f42b488d7008a265a017c039094600e401784af00c900be01784a3007301343fa803910021274017404d80722004017804d00722fbc400404d893e1fca01cc4a10fed00be038802f10e6228401c87f7062a007c6e5867d0c1603945064039805e016c01980151b2900be038801f005e22141ad88a10b52053c0c48319089a219444a867d1ba60e7c0ef87f6805f007c1aa800c803f0d44017801f0002227c25088b0805f0d3c00f83510409007e017834f06a20cfc00f8873093a01fc1588038803f00bc2c4804d002a0d4402887fd0fee16a400f849d0fe90146017801500960d4425184a9089e2252026c02f069e0d44437888d0b12128c3f8403989461faa017c073005e0d141a884a1111100be1a88345005e1fbc2518072805f0d441a28885068a0d4424f8063110500a662780428037023c035401983be349c5d54015802a006401784a9093a207a00cc015005e018c4cc40158ba201bc2ee8081002a017c5a582a51a061cac01786b109520aec028812f000e2d94538805708ea059200ac02f095200541bc80810056013200aca8d1936020400a8019063e0d5468040198036173c00c822b031a0cd200dc081005e173c2e885971a160cdc0cc831f007210141e98028802b00bc2e885970b1a006c00a8d49028e) (ReplayFast.packedGroup 3 0x280090042000c006800100e2004c459800b06323554373868b0cce0dac09989db0b5a1bac44c8217175a13fc6ed88aa80030ad4003800d13020024010801100020062006c009004e000a005c00110ed000e000806d0012002c00f8003005d002e00a88b7002e000e001800c80130024007800b00c60004007806d065230c4636801d067e000c15488b701de01c2004c00f000200ac00488fd1266268c6d288908013006c015843100da000400783771862000c0cc8071116e00241b284f31a821114614401d91ea30c400188768037003c015802511ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17816 : (runProg 6 (evenMask 217) (s17816,get4 s17816 0) p17816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s17816 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4920 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,Z6050,Z882,Z882⟩,⟨(R u53 Z1885 53),(R (R Z7677 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3319⟩,⟨⟨(R u68 Z170 68),(R (R Z5101 u86 86) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,Z6594,Z1135,Z1135⟩,Z2235,Z3620⟩,⟨⟨Z387,Z5389,Z387,Z387⟩,⟨Z1340,(R (R Z6991 u64 64) u128 128),Z1340,Z1340⟩,Z2667,Z4099⟩,⟨⟨(R u78 Z681 78),(R Z5658 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7351,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R Z2883 u64 64),(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4962 u91 91) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R (R Z6166 u64 64) u128 128),Z956,Z956⟩,⟨(R Z2024 u111 111),(R (R Z7753 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3376⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5169 u86 86) u109 109) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,Z6743,Z1178,Z1178⟩,(R u48 (R u47 Z2404 47) 48),Z3776⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5417 u126 126),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z7076,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R u53 Z2722 53),(R Z4170 u86 86)⟩,⟨⟨(R u78 Z699 78),(R Z5749 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z7429,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R u121 Z2943 121),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5023,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z6358,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2079 u102 102) u120 120),Z3428⟩,⟨⟨Z307,Z5230,Z307,Z307⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z6823,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,(R u48 Z2472 48),Z3835⟩,⟨⟨Z541,(R (R (R Z5484 u91 91) u109 109) u120 120),Z541,Z541⟩,⟨(R u32 Z1501 32),(R (R Z7136 u64 64) u128 128),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u117 Z2751 117),Z4234⟩,⟨⟨(R u47 Z720 47),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1789,(R (R Z7478 u64 64) u128 128),Z1789,Z1789⟩,(R u57 Z3002 57),(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5062 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),Z6471,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u110 (R u106 Z2174 106) 110),Z3566⟩,⟨⟨(R u4 Z346 4),(R (R Z5308 u120 120) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,Z6917,Z1299,Z1299⟩,Z2608,Z3880⟩,⟨⟨(R u68 Z581 68),(R Z5551 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1558 32),Z7243,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u53 Z2810 53),Z4311⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5954,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1834 4),Z7586,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4722 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4933 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z890,Z6074,Z890,Z890⟩,⟨Z1937,Z7695,Z1937,Z1937⟩,Z3327⟩,⟨⟨(R u68 Z174 68),(R Z5114 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,(R (R Z6669 u64 64) u128 128),Z1151,Z1151⟩,(R Z2241 u111 111),Z3639⟩,⟨⟨(R u1 Z398 1),Z5403,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z7007,Z1358,Z1358⟩,Z2678,(R Z4114 u126 126)⟩,⟨⟨(R u78 Z686 78),(R (R Z5686 u102 102) u109 109),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1607 32),Z7368,(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u57 Z2927 57),(R Z4411 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4977 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R (R Z6290 u64 64) u128 128),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2028 u111 111),(R (R Z7786 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3385⟩,⟨⟨Z244,(R Z5182 u86 86),Z244,Z244⟩,⟨Z1182,(R (R Z6763 u64 64) u128 128),Z1182,Z1182⟩,(R u48 (R u47 Z2408 47) 48),Z3797⟩,⟨⟨(R u78 Z472 78),(R Z5430 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,Z7105,Z1447,Z1447⟩,(R u53 Z2732 53),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨Z708,(R (R Z5794 u109 109) u126 126),Z708,Z708⟩,⟨(R u65 Z1698 65),Z7442,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2947 57),(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5028,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z6398 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2083,Z3445⟩,⟨⟨Z322,(R Z5264 u120 120),Z322,Z322⟩,⟨(R u57 Z1239 57),(R (R Z6838 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 (R u117 Z2544 117) 121),Z3858⟩,⟨⟨(R u4 Z548 4),(R (R Z5495 u91 91) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1507,(R (R Z7162 u64 64) u128 128),Z1507,Z1507⟩,(R u53 Z2755 53),Z4250⟩,⟨⟨Z732,(R (R Z5837 u109 109) u126 126),Z732,Z732⟩,⟨Z1805,Z7506,Z1805,Z1805⟩,(R u57 Z3012 57),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5071 u86 86) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,Z6494,Z1087,Z1087⟩,(R u106 Z2182 106),Z3577⟩,⟨⟨(R u4 Z353 4),(R (R Z5319 u91 91) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1308,Z6940,Z1308,Z1308⟩,Z2620,Z3884⟩,⟨⟨(R u68 Z592 68),(R Z5561 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1562 32),(R (R Z7256 u64 64) u128 128),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2820 53),(R Z4326 u91 91)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5974,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1848 68),Z7603,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z3179 u46 46) u64 64),(R Z4732 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4940 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,Z6094,Z914,Z914⟩,⟨(R u47 Z1982 47),(R (R Z7704 u64 64) u128 128),(R u47 Z1982 47),(R u47 Z1982 47)⟩,Z3351⟩,⟨⟨(R u1 Z181 1),(R (R Z5146 u86 86) u126 126),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1162,(R (R Z6710 u64 64) u128 128),Z1162,Z1162⟩,(R u48 Z2261 48),Z3647⟩,⟨⟨(R u65 Z424 65),Z5407,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R (R Z7026 u64 64) u128 128),Z1367,Z1367⟩,Z2690,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u78 Z690 78),(R Z5722 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1612 32),(R (R Z7391 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u121 Z2934 121),(R Z4490 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4998 u102 102) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z6310,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u48 Z2038 48),(R (R Z7826 u64 64) u128 128),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3413⟩,⟨⟨(R u78 Z256 78),(R (R Z5189 u86 86) u120 120),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u32 Z1190 32),Z6787,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u47 Z2412 47),Z3806⟩,⟨⟨Z493,(R (R Z5461 u91 91) u124 124),Z493,Z493⟩,⟨Z1471,Z7112,Z1471,Z1471⟩,(R u117 Z2740 117),Z4190⟩,⟨⟨(R u47 Z712 47),Z5810,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z1736 u42 42),Z7456,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z2953 57),(R Z4606 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5042,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z6414,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u121 (R u106 Z2117 106) 121),Z3495⟩,⟨⟨Z329,(R Z5281 u120 120),Z329,Z329⟩,⟨(R u57 Z1253 57),Z6854,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2576,Z3866⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1515 32),Z7186,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u53 Z2760 53),Z4270⟩,⟨⟨Z737,(R Z5861 u124 124),Z737,Z737⟩,⟨Z1815,(R (R Z7530 u64 64) u128 128),Z1815,Z1815⟩,(R u121 Z3037 121),Z4692⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5079 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1095,(R (R Z6529 u64 64) u128 128),Z1095,Z1095⟩,(R u47 Z2194 47),Z3594⟩,⟨⟨(R u68 Z367 68),(R Z5326 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,Z6961,Z1317,Z1317⟩,Z2648,Z4058⟩,⟨⟨(R Z621 u14 14),Z5572,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1568,(R (R Z7292 u64 64) u128 128),Z1568,Z1568⟩,(R u117 Z2844 117),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u65 Z840 65),Z5990,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z7638,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z3183 u46 46),(R (R Z4909 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4950 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,Z6126,Z935,Z935⟩,⟨Z2000,(R (R Z7726 u64 64) u128 128),Z2000,Z2000⟩,Z3357⟩,⟨⟨(R u65 Z202 65),(R (R Z5163 u86 86) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,Z6733,Z1174,Z1174⟩,(R u47 Z2308 47),Z3729⟩,⟨⟨(R u65 Z431 65),(R (R Z5412 u120 120) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1401 32),(R (R Z7052 u64 64) u128 128),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R Z2716 u124 124),(R Z4148 u86 86)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z5730 u109 109) u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1620 32),Z7423,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u121 Z2939 121),(R Z4510 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5008 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z6346 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u48 Z2047 48),(R (R Z7848 u64 64) u128 128),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3422⟩,⟨⟨Z302,(R Z5205 u124 124),Z302,Z302⟩,⟨(R u32 Z1202 32),(R (R Z6805 u64 64) u128 128),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u47 Z2416 47),Z3828⟩,⟨⟨Z517,(R (R Z5477 u91 91) u120 120),Z517,Z517⟩,⟨Z1497,Z7126,Z1497,Z1497⟩,(R u117 Z2745 117),(R Z4206 u102 102)⟩,⟨⟨Z716,(R Z5816 u126 126),Z716,Z716⟩,⟨(R Z1761 u102 102),(R (R Z7467 u64 64) u128 128),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 (R u106 Z2982 106) 121),(R (R Z4636 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5054 u124 124) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1033 53),Z6450,(R u53 Z1033 53),(R u53 Z1033 53)⟩,(R u110 (R u106 Z2163 106) 110),Z3506⟩,⟨⟨(R u4 Z339 4),(R (R Z5290 u109 109) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R (R Z6883 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2599,Z3875⟩,⟨⟨(R u4 Z564 4),(R (R Z5508 u91 91) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,(R (R Z7226 u64 64) u128 128),Z1553,Z1553⟩,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R Z4302 u124 124)⟩,⟨⟨Z748,(R Z5868 u126 126),Z748,Z748⟩,⟨(R u4 Z1825 4),Z7567,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z3074 u64 64),Z4708⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5087 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1130,Z6534,Z1130,Z1130⟩,Z2219,Z3613⟩,⟨⟨(R u68 Z377 68),(R Z5365 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,Z6976,Z1336,Z1336⟩,Z2661,Z4086⟩,⟨⟨Z637,Z5580,Z637,Z637⟩,⟨Z1594,Z7330,Z1594,Z1594⟩,(R u117 Z2848 117),(R Z4366 u91 91)⟩,⟨⟨Z859,Z6022,Z859,Z859⟩,⟨(R u68 Z1863 68),Z7655,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z3259 u128 128),(R Z4916 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4921,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z885,Z6054,Z885,Z885⟩,⟨(R u117 Z1909 117),(R (R Z7681 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3321⟩,⟨⟨(R u68 Z171 68),(R Z5104 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,(R (R Z6598 u64 64) u128 128),Z1137,Z1137⟩,(R Z2237 u111 111),Z3633⟩,⟨⟨(R u1 Z389 1),(R (R Z5393 u109 109) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,Z6993,Z1346,Z1346⟩,Z2668,(R Z4106 u120 120)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5672 u102 102) u109 109),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7352 u64 64) u128 128),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u57 Z2916 57),Z4398⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4963 u91 91) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),Z6194,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2025 u111 111),(R (R Z7758 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3378⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5170 u86 86) u109 109) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,Z6746,Z1179,Z1179⟩,(R u48 (R u47 Z2405 47) 48),Z3778⟩,⟨⟨(R Z464 u42 42),(R (R Z5423 u91 91) u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z7081 u64 64) u128 128),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u53 Z2725 53),(R (R Z4174 u86 86) u120 120)⟩,⟨⟨Z705,(R Z5752 u126 126),Z705,Z705⟩,⟨(R u1 Z1663 1),Z7432,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2944 121),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5024,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z6362,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3430⟩,⟨⟨Z310,Z5234,Z310,Z310⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z6828 u64 64) u128 128),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u57 (R u53 Z2512 53) 57),Z3837⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5485 u91 91) u109 109) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1502 32),Z7143,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u117 Z2752 117),(R Z4238 u120 120)⟩,⟨⟨(R u47 Z723 47),(R (R (R Z5833 u109 109) u120 120) u126 126),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1790,Z7481,Z1790,Z1790⟩,(R u57 Z3003 57),Z4674⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5064 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z6486,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u110 (R u106 Z2175 106) 110),Z3568⟩,⟨⟨(R u4 Z347 4),(R Z5309 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z6926,Z1300,Z1300⟩,Z2610,Z3881⟩,⟨⟨(R u68 Z587 68),Z5554,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1559 32),Z7246,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u53 Z2817 53),Z4312⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z5958,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1836 4),(R (R Z7587 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4726 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4936,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,Z6077,Z899,Z899⟩,⟨(R Z1945 u46 46),(R (R Z7696 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3331⟩,⟨⟨Z175,(R (R Z5127 u86 86) u102 102),Z175,Z175⟩,⟨Z1158,(R (R Z6670 u64 64) u128 128),Z1158,Z1158⟩,Z2242,Z3641⟩,⟨⟨(R u1 Z405 1),(R Z5404 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1363,(R (R Z7008 u64 64) u128 128),Z1363,Z1363⟩,Z2680,(R Z4122 u86 86)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5704 u102 102) u120 120),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1608 32),(R (R Z7376 u64 64) u128 128),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u57 Z2929 57),(R Z4414 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4978,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),Z6298,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2029 u111 111),(R (R Z7796 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3386⟩,⟨⟨(R Z249 u14 14),(R (R Z5185 u86 86) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1184 32),(R (R Z6778 u64 64) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u48 (R u47 Z2409 47) 48),Z3799⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z5453 u91 91) u102 102),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1450,(R (R Z7106 u64 64) u128 128),Z1450,Z1450⟩,(R u53 Z2736 53),(R Z4185 u86 86)⟩,⟨⟨(R u47 Z709 47),(R Z5795 u109 109),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1706,(R (R Z7443 u64 64) u128 128),Z1706,Z1706⟩,(R u57 Z2948 57),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5032 u109 109) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z6402,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u57 Z2095 57),Z3446⟩,⟨⟨Z323,(R Z5266 u126 126),Z323,Z323⟩,⟨(R u57 Z1242 57),Z6842,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 (R u117 Z2550 117) 121),Z3859⟩,⟨⟨(R u4 Z551 4),(R Z5498 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,(R (R Z7166 u64 64) u128 128),Z1509,Z1509⟩,(R u53 Z2756 53),Z4252⟩,⟨⟨Z733,(R Z5854 u124 124),Z733,Z733⟩,⟨Z1808,(R (R Z7511 u64 64) u128 128),Z1808,Z1808⟩,(R u57 Z3014 57),(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5072 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,Z6498,Z1088,Z1088⟩,(R u106 Z2186 106),Z3589⟩,⟨⟨(R u68 Z361 68),(R Z5322 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,(R (R Z6945 u64 64) u128 128),Z1310,Z1310⟩,Z2623,Z3886⟩,⟨⟨Z595,(R (R Z5562 u109 109) u120 120),Z595,Z595⟩,⟨(R u32 Z1563 32),(R (R Z7264 u64 64) u128 128),(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u53 Z2821 53),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨Z811,Z5978,Z811,Z811⟩,⟨(R u68 Z1851 68),(R (R Z7604 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z3180 u64 64),(R Z4905 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4941,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u86 86),(R (R Z6098 u64 64) u128 128),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1984,Z7713,Z1984,Z1984⟩,Z3352⟩,⟨⟨(R u1 Z182 1),(R Z5147 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1163,Z6716,Z1163,Z1163⟩,(R Z2266 u42 42),Z3651⟩,⟨⟨(R u65 Z427 65),(R Z5408 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R (R Z7030 u64 64) u128 128),Z1394,Z1394⟩,(R (R Z2713 u120 120) u124 124),(R Z4134 u86 86)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z5724,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1614 32),(R (R Z7397 u64 64) u128 128),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u121 Z2936 121),(R (R Z4498 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5003,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z6314,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2042,(R (R Z7832 u64 64) u128 128),Z2042,Z2042⟩,Z3415⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R (R (R Z5190 u86 86) u124 124) u126 126),(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨(R u32 Z1191 32),(R (R Z6792 u64 64) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u47 Z2413 47),Z3823⟩,⟨⟨Z512,(R (R Z5462 u91 91) u126 126),Z512,Z512⟩,⟨Z1476,Z7116,Z1476,Z1476⟩,(R u117 Z2741 117),(R Z4194 u91 91)⟩,⟨⟨Z713,(R (R Z5811 u120 120) u124 124),Z713,Z713⟩,⟨(R Z1738 u42 42),(R (R Z7460 u64 64) u128 128),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u57 Z2955 57),(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5046,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z6425,Z1023,Z1023⟩,(R u121 (R u106 Z2119 106) 121),Z3498⟩,⟨⟨Z330,(R Z5282 u124 124),Z330,Z330⟩,⟨(R u57 Z1254 57),(R (R Z6868 u64 64) u128 128),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2582,Z3868⟩,⟨⟨(R u4 Z560 4),(R (R Z5505 u91 91) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1518,(R (R Z7187 u64 64) u128 128),Z1518,Z1518⟩,(R u53 Z2761 53),(R Z4282 u109 109)⟩,⟨⟨Z739,(R (R Z5864 u120 120) u126 126),Z739,Z739⟩,⟨Z1816,Z7533,Z1816,Z1816⟩,(R u121 Z3039 121),(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5080 u86 86) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R (R Z6530 u64 64) u128 128),Z1098,Z1098⟩,(R u47 Z2196 47),Z3596⟩,⟨⟨(R u68 Z371 68),(R Z5337 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1319,Z6965,Z1319,Z1319⟩,Z2649,(R Z4062 u91 91)⟩,⟨⟨(R u78 Z628 78),(R Z5577 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1571,Z7295,Z1571,Z1571⟩,(R u117 Z2845 117),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u65 Z843 65),Z5994,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),Z7641,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3211,(R Z4910 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4951,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z6130,Z938,Z938⟩,⟨Z2007,(R (R Z7732 u64 64) u128 128),Z2007,Z2007⟩,Z3359⟩,⟨⟨(R u65 Z207 65),(R Z5164 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1175,Z6734,Z1175,Z1175⟩,(R Z2320 u46 46),Z3733⟩,⟨⟨Z436,(R Z5414 u120 120),Z436,Z436⟩,⟨(R u32 Z1407 32),Z7066,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R (R Z2717 u120 120) u124 124),(R Z4154 u86 86)⟩,⟨⟨(R u78 Z695 78),(R Z5731 u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1623 32),Z7424,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u121 Z2940 121),Z4518⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5009 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z6348 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u48 Z2050 48),Z3424⟩,⟨⟨Z303,Z5207,Z303,Z303⟩,⟨(R (R Z1229 u86 86) u96 96),Z6812,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R u48 (R u47 Z2459 47) 48),Z3829⟩,⟨⟨Z526,(R Z5480 u91 91),Z526,Z526⟩,⟨Z1498,(R (R Z7127 u64 64) u128 128),Z1498,Z1498⟩,(R u117 Z2747 117),Z4210⟩,⟨⟨Z717,(R (R Z5828 u109 109) u120 120),Z717,Z717⟩,⟨Z1765,(R (R Z7473 u64 64) u128 128),Z1765,Z1765⟩,Z2999,(R (R Z4638 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5055 u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),Z6454,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 Z2164 106),Z3531⟩,⟨⟨(R u4 Z340 4),(R Z5291 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R (R Z6900 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2602,Z3876⟩,⟨⟨(R u4 Z566 4),(R Z5527 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1554 32),Z7233,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u53 Z2807 53),(R Z4303 u124 124)⟩,⟨⟨Z758,(R (R Z5870 u120 120) u124 124),Z758,Z758⟩,⟨(R u4 Z1827 4),Z7568,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z3075 u64 64),(R (R Z4714 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5091 u86 86) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1131,Z6562,Z1131,Z1131⟩,Z2224,Z3614⟩,⟨⟨(R u68 Z378 68),(R Z5370 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,(R (R Z6981 u64 64) u128 128),Z1337,Z1337⟩,Z2663,(R Z4090 u109 109)⟩,⟨⟨Z639,(R (R Z5582 u120 120) u126 126),Z639,Z639⟩,⟨Z1595,(R (R Z7331 u64 64) u128 128),Z1595,Z1595⟩,Z2878,(R Z4368 u91 91)⟩,⟨⟨Z864,(R (R Z6026 u64 64) u128 128),Z864,Z864⟩,⟨(R u68 Z1864 68),(R (R Z7659 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z3260 u111 111) u128 128),(R (R Z4917 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4925 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,Z6058,Z887,Z887⟩,⟨(R u117 Z1913 117),(R (R Z7687 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z3323⟩,⟨⟨(R u68 Z172 68),(R (R Z5107 u86 86) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1143,(R (R Z6626 u64 64) u128 128),Z1143,Z1143⟩,(R Z2238 u111 111),Z3635⟩,⟨⟨(R u1 Z392 1),(R (R Z5394 u109 109) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,Z6999,Z1347,Z1347⟩,Z2671,(R Z4110 u124 124)⟩,⟨⟨(R u78 Z684 78),(R Z5679 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1603 u96 96),Z7356,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u57 Z2918 57),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4965 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z6206,Z966,Z966⟩,⟨Z2026,(R (R Z7762 u64 64) u128 128),Z2026,Z2026⟩,Z3382⟩,⟨⟨(R u65 Z219 65),(R (R Z5171 u86 86) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,(R (R Z6747 u64 64) u128 128),Z1180,Z1180⟩,(R u48 (R u47 Z2406 47) 48),Z3780⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5426 u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z7084,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u53 Z2728 53),(R (R Z4178 u86 86) u124 124)⟩,⟨⟨Z706,(R (R Z5792 u109 109) u120 120),Z706,Z706⟩,⟨(R u1 Z1668 1),(R (R Z7433 u64 64) u128 128),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2945 121),(R Z4542 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5025 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z6377,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R Z2081 u112 112) u120 120),Z3441⟩,⟨⟨Z315,Z5259,Z315,Z315⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z6833,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,(R u57 (R u53 Z2518 53) 57),Z3839⟩,⟨⟨(R Z544 u91 91),(R (R Z5487 u91 91) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1504 32),(R (R Z7144 u64 64) u128 128),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2753,(R Z4242 u124 124)⟩,⟨⟨(R u47 Z724 47),(R (R Z5834 u109 109) u120 120),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1799,(R (R Z7482 u64 64) u128 128),Z1799,Z1799⟩,(R u57 Z3010 57),Z4676⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5065 u86 86) u109 109),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R (R Z6490 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u106 Z2176 106),Z3574⟩,⟨⟨(R u4 Z351 4),(R Z5312 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,(R (R Z6931 u64 64) u128 128),Z1302,Z1302⟩,Z2611,Z3882⟩,⟨⟨(R u68 Z589 68),(R Z5555 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1560 32),(R (R Z7247 u64 64) u128 128),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u53 Z2818 53),(R Z4314 u91 91)⟩,⟨⟨(R u78 Z785 78),Z5962,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1837 4),Z7595,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4727 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4937 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z911 u86 86),Z6078,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1948 u46 46),Z7700,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3339⟩,⟨⟨(R u1 Z176 1),(R (R (R Z5130 u86 86) u102 102) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,Z6682,Z1160,Z1160⟩,(R u48 Z2248 48),Z3642⟩,⟨⟨(R u65 Z415 65),(R Z5405 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,(R (R Z7015 u64 64) u128 128),Z1364,Z1364⟩,Z2681,(R Z4124 u86 86)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5717 u109 109),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u32 Z1609 32),(R (R Z7382 u64 64) u128 128),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u121 Z2930 121),Z4420⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4993 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z6302,Z970,Z970⟩,⟨(R u48 Z2032 48),(R (R Z7807 u64 64) u128 128),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3390⟩,⟨⟨(R Z250 u14 14),(R Z5186 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1186,Z6781,Z1186,Z1186⟩,(R u48 (R u47 Z2410 47) 48),Z3801⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5456 u91 91) u109 109),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1469,Z7107,Z1469,Z1469⟩,(R u117 Z2737 117),(R Z4186 u86 86)⟩,⟨⟨Z710,Z5806,Z710,Z710⟩,⟨Z1712,Z7451,Z1712,Z1712⟩,(R u57 Z2950 57),Z4600⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5034 u109 109) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z6406,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u57 Z2100 57),Z3489⟩,⟨⟨Z327,(R Z5277 u109 109),Z327,Z327⟩,⟨(R u57 Z1245 57),Z6846,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 (R u117 Z2551 117) 121),Z3860⟩,⟨⟨(R u4 Z554 4),(R (R Z5501 u91 91) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1511 32),(R (R Z7172 u64 64) u128 128),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u53 Z2757 53),(R Z4254 u91 91)⟩,⟨⟨Z734,Z5856,Z734,Z734⟩,⟨Z1813,Z7516,Z1813,Z1813⟩,(R u57 Z3015 57),(R Z4686 u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5074 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,Z6526,Z1090,Z1090⟩,Z2189,Z3591⟩,⟨⟨(R u68 Z365 68),(R (R Z5324 u91 91) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1311,Z6953,Z1311,Z1311⟩,Z2635,(R Z3903 u86 86)⟩,⟨⟨Z599,(R (R Z5564 u109 109) u126 126),Z599,Z599⟩,⟨Z1564,(R (R Z7282 u64 64) u128 128),Z1564,Z1564⟩,(R u53 Z2822 53),(R Z4346 u91 91)⟩,⟨⟨(R u1 Z814 1),Z5982,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),(R (R Z7622 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4906 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4946,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z916 u86 86),(R (R Z6100 u64 64) u128 128),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u47 Z1986 47),(R (R Z7717 u64 64) u128 128),(R u47 Z1986 47),(R u47 Z1986 47)⟩,Z3353⟩,⟨⟨(R u1 Z186 1),(R (R Z5157 u86 86) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,Z6725,Z1165,Z1165⟩,(R u106 Z2272 106),Z3675⟩,⟨⟨(R u65 Z428 65),(R Z5409 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1395 32),(R (R Z7036 u64 64) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R (R Z2714 u120 120) u124 124),(R (R Z4142 u86 86) u102 102)⟩,⟨⟨(R u78 Z692 78),(R (R Z5728 u109 109) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1617 32),Z7416,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u121 Z2937 121),(R (R Z4502 u102 102) u124 124)⟩⟩,⟨⟨⟨Z35,Z5006,Z35,Z35⟩,⟨(R u4 Z980 4),Z6322,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u48 Z2044 48),(R (R Z7836 u64 64) u128 128),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3417⟩,⟨⟨Z281,(R (R Z5191 u86 86) u124 124),Z281,Z281⟩,⟨(R u32 Z1197 32),Z6795,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u47 Z2414 47),Z3826⟩,⟨⟨Z514,(R Z5463 u91 91),Z514,Z514⟩,⟨Z1495,(R (R Z7117 u64 64) u128 128),Z1495,Z1495⟩,(R u117 Z2742 117),(R Z4196 u91 91)⟩,⟨⟨(R u47 Z714 47),(R Z5813 u120 120),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u106 Z1746 106),Z7462,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 (R u106 Z2980 106) 121),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5052 u120 120) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z6442,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u121 Z2123 121),Z3501⟩,⟨⟨Z334,(R (R Z5288 u109 109) u120 120),Z334,Z334⟩,⟨(R u121 Z1268 121),(R (R Z6873 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2585,Z3873⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1532 78),(R (R Z7201 u64 64) u128 128),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2762 53),Z4291⟩,⟨⟨Z743,(R Z5865 u120 120),Z743,Z743⟩,⟨Z1818,(R (R Z7556 u64 64) u128 128),Z1818,Z1818⟩,Z3072,(R Z4699 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5085 u86 86) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1100,(R (R Z6531 u64 64) u128 128),Z1100,Z1100⟩,(R u47 Z2202 47),Z3608⟩,⟨⟨(R u68 Z372 68),(R Z5338 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,(R (R Z6970 u64 64) u128 128),Z1325,Z1325⟩,Z2659,Z4066⟩,⟨⟨(R u78 Z631 78),(R Z5578 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1579,(R (R Z7306 u64 64) u128 128),Z1579,Z1579⟩,(R u117 Z2846 117),(R (R Z4359 u91 91) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6002,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),(R (R Z7642 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z3233 u64 64),(R Z4912 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4957 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z6162,Z940,Z940⟩,⟨Z2010,(R (R Z7740 u64 64) u128 128),Z2010,Z2010⟩,Z3373⟩,⟨⟨(R u65 Z208 65),(R (R Z5166 u86 86) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1176,Z6736,Z1176,Z1176⟩,(R u48 (R u47 Z2402 47) 48),Z3737⟩,⟨⟨Z440,(R (R Z5415 u124 124) u126 126),Z440,Z440⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7067 u64 64) u128 128),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R Z2718 u120 120) u124 124),(R (R Z4158 u86 86) u109 109)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5747 u120 120) u124 124),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R u32 Z1628 32) u64 64),Z7426,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u121 Z2941 121),(R Z4522 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5010 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z6350,(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R (R Z2077 u102 102) u112 112) u120 120),Z3425⟩,⟨⟨Z304,(R Z5213 u91 91),Z304,Z304⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z6816,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,(R u48 (R u47 Z2461 47) 48),Z3830⟩,⟨⟨Z532,(R (R Z5482 u91 91) u109 109),Z532,Z532⟩,⟨Z1499,Z7131,Z1499,Z1499⟩,(R u117 Z2748 117),Z4220⟩,⟨⟨(R u47 Z718 47),(R (R Z5829 u109 109) u124 124),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1787,Z7474,Z1787,Z1787⟩,(R u57 Z3000 57),(R (R Z4642 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5056 u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),Z6458,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u110 (R u106 Z2167 106) 110),Z3538⟩,⟨⟨(R u4 Z341 4),Z5298,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),Z6902,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2605,Z3877⟩,⟨⟨(R u68 Z577 68),Z5537,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1555 32),(R (R Z7237 u64 64) u128 128),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2808 53),(R Z4306 u126 126)⟩,⟨⟨(R u32 Z766 32),(R (R Z5871 u120 120) u126 126),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u4 Z1828 4),Z7576,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4718 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1132,(R (R Z6566 u64 64) u128 128),Z1132,Z1132⟩,Z2225,Z3615⟩,⟨⟨(R u68 Z379 68),(R Z5371 u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,Z6984,Z1338,Z1338⟩,Z2665,Z4097⟩,⟨⟨(R Z651 u109 109),(R Z5583 u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1599,(R (R Z7342 u64 64) u128 128),Z1599,Z1599⟩,(R Z2880 u64 64),(R Z4374 u102 102)⟩,⟨⟨Z875,Z6034,Z875,Z875⟩,⟨(R u53 Z1874 53),(R (R Z7666 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R Z3261 u111 111) u128 128),(R (R Z4918 u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4931,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z888,Z6066,Z888,Z888⟩,⟨Z1931,Z7691,Z1931,Z1931⟩,Z3325⟩,⟨⟨(R u68 Z173 68),(R (R Z5113 u86 86) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z6634,Z1146,Z1146⟩,(R Z2240 u111 111),Z3637⟩,⟨⟨(R u1 Z396 1),(R Z5396 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1349,(R (R Z7000 u64 64) u128 128),Z1349,Z1349⟩,Z2677,(R Z4113 u126 126)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z5683 u102 102) u109 109) u120 120),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z7361 u64 64) u128 128),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u57 Z2922 57),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4974,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z6214,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2027 u111 111),(R (R Z7768 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3384⟩,⟨⟨Z225,(R (R Z5179 u86 86) u120 120),Z225,Z225⟩,⟨Z1181,Z6762,Z1181,Z1181⟩,(R u48 (R u47 Z2407 47) 48),Z3786⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5427 u91 91) u120 120),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1446 u96 96) u124 124),Z7087,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u53 Z2729 53),(R (R Z4179 u86 86) u124 124)⟩,⟨⟨Z707,(R (R Z5793 u109 109) u124 124),Z707,Z707⟩,⟨(R u65 Z1689 65),Z7439,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2946,(R Z4543 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5026 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z6394,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R (R Z2082 u102 102) u112 112) u120 120),Z3443⟩,⟨⟨Z321,(R Z5260 u109 109),Z321,Z321⟩,⟨Z1235,Z6837,Z1235,Z1235⟩,(R u121 (R u117 Z2538 117) 121),Z3854⟩,⟨⟨(R Z545 u91 91),(R Z5494 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1505,(R (R Z7151 u64 64) u128 128),Z1505,Z1505⟩,(R u53 Z2754 53),(R Z4246 u126 126)⟩,⟨⟨(R u47 Z725 47),(R (R Z5836 u109 109) u124 124),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1803,(R (R Z7488 u64 64) u128 128),Z1803,Z1803⟩,(R u57 Z3011 57),(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5070 u86 86) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1082,(R (R Z6492 u64 64) u128 128),Z1082,Z1082⟩,(R u106 Z2178 106),Z3575⟩,⟨⟨(R u4 Z352 4),(R Z5316 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,Z6934,Z1305,Z1305⟩,Z2613,Z3883⟩,⟨⟨(R u68 Z590 68),Z5558,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1561 32),Z7255,(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u53 Z2819 53),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R u78 Z786 78),Z5966,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1838 4),(R (R Z7596 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4730 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4938,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u86 86),Z6082,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1977,Z7703,Z1977,Z1977⟩,Z3341⟩,⟨⟨(R u1 Z180 1),(R (R (R Z5134 u86 86) u102 102) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R (R Z6686 u64 64) u128 128),Z1161,Z1161⟩,(R u48 Z2259 48),Z3644⟩,⟨⟨(R u65 Z418 65),(R Z5406 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1365,(R (R Z7021 u64 64) u128 128),Z1365,Z1365⟩,Z2683,(R Z4126 u86 86)⟩,⟨⟨(R u78 Z689 78),(R Z5721 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1611 32),(R (R Z7387 u64 64) u128 128),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u121 Z2932 121),(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4997 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z6306,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2033,(R (R Z7822 u64 64) u128 128),Z2033,Z2033⟩,Z3412⟩,⟨⟨(R Z254 u14 14),(R (R (R Z5188 u86 86) u120 120) u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1187 32),Z6782,(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u48 (R u47 Z2411 47) 48),Z3803⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z5460 u91 91) u120 120),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1470,Z7110,Z1470,Z1470⟩,(R u117 Z2738 117),(R Z4188 u86 86)⟩,⟨⟨Z711,(R Z5808 u124 124),Z711,Z711⟩,⟨(R Z1734 u42 42),(R (R Z7452 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z2951 57),Z4604⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5035 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z6410,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u121 (R u106 Z2112 106) 121),Z3493⟩,⟨⟨Z328,Z5280,Z328,Z328⟩,⟨(R u57 Z1248 57),(R (R Z6847 u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2560,Z3861⟩,⟨⟨(R u4 Z555 4),(R Z5502 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1513 32),Z7173,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u53 Z2758 53),(R Z4266 u102 102)⟩,⟨⟨Z736,(R Z5859 u120 120),Z736,Z736⟩,⟨Z1814,(R (R Z7521 u64 64) u128 128),Z1814,Z1814⟩,(R u121 Z3036 121),Z4690⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5076 u86 86) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,Z6528,Z1093,Z1093⟩,Z2193,Z3593⟩,⟨⟨(R u68 Z366 68),(R (R Z5325 u91 91) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1315,(R (R Z6958 u64 64) u128 128),Z1315,Z1315⟩,Z2647,Z4054⟩,⟨⟨(R Z620 u14 14),(R Z5565 u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1566,(R (R Z7286 u64 64) u128 128),Z1566,Z1566⟩,(R u117 Z2843 117),(R Z4350 u91 91)⟩,⟨⟨(R u1 Z823 1),Z5986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1854 68),(R (R Z7626 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z3182 u46 46) u64 64),(R Z4907 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4949 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z6114,Z917,Z917⟩,⟨(R u47 Z1995 47),(R (R Z7722 u64 64) u128 128),(R u47 Z1995 47),(R u47 Z1995 47)⟩,Z3355⟩,⟨⟨(R u1 Z192 1),(R (R Z5161 u86 86) u120 120),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1172,(R (R Z6730 u64 64) u128 128),Z1172,Z1172⟩,(R (R Z2293 u112 112) u124 124),Z3684⟩,⟨⟨(R u65 Z430 65),Z5411,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,Z7051,Z1398,Z1398⟩,(R Z2715 u120 120),(R Z4146 u86 86)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5729 u109 109) u124 124),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1618 32),(R (R Z7422 u64 64) u128 128),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u121 Z2938 121),(R (R Z4506 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5007,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z6342,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2046,(R (R Z7842 u64 64) u128 128),Z2046,Z2046⟩,Z3418⟩,⟨⟨Z301,(R (R Z5192 u86 86) u126 126),Z301,Z301⟩,⟨(R u32 Z1200 32),Z6800,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u47 Z2415 47),Z3827⟩,⟨⟨Z515,(R (R Z5473 u91 91) u109 109),Z515,Z515⟩,⟨Z1496,Z7122,Z1496,Z1496⟩,(R u117 Z2744 117),Z4198⟩,⟨⟨(R u47 Z715 47),(R Z5815 u124 124),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u106 Z1752 106),Z7466,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u121 Z2981 121),Z4620⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5053 u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R (R Z6446 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u121 Z2125 121),Z3505⟩,⟨⟨(R u4 Z335 4),(R (R Z5289 u109 109) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R Z6877 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2598,Z3874⟩,⟨⟨(R u4 Z563 4),(R (R Z5507 u91 91) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z7204,(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,(R u53 Z2763 53),(R Z4298 u120 120)⟩,⟨⟨Z745,(R Z5867 u124 124),Z745,Z745⟩,⟨(R u4 Z1822 4),(R (R Z7566 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z3073 u64 64),Z4706⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5086 u86 86) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R (R Z6532 u64 64) u128 128),Z1129,Z1129⟩,(R u47 Z2207 47),Z3609⟩,⟨⟨(R u68 Z373 68),Z5339,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,Z6972,Z1335,Z1335⟩,Z2660,Z4078⟩,⟨⟨(R u78 Z633 78),(R Z5579 u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1593,(R (R Z7319 u64 64) u128 128),Z1593,Z1593⟩,(R u117 Z2847 117),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u65 Z851 65),Z6006,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R (R Z7651 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R Z3258 u111 111) u128 128),(R (R Z4913 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4958 u91 91) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z6164,Z941,Z941⟩,⟨Z2013,(R (R Z7747 u64 64) u128 128),Z2013,Z2013⟩,Z3375⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,Z6742,Z1177,Z1177⟩,(R u48 (R u47 Z2403 47) 48),Z3756⟩,⟨⟨(R Z461 u14 14),(R Z5416 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z7070,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R u53 Z2721 53),(R Z4166 u86 86)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z5748 u120 120) u126 126),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R u32 Z1629 32) u64 64),Z7428,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u121 Z2942 121),Z4530⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5021 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z6354,(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2078 u102 102) u112 112),Z3427⟩,⟨⟨Z306,(R Z5221 u91 91),Z306,Z306⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z6817 u64 64) u128 128),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,(R u48 (R u47 Z2463 47) 48),Z3833⟩,⟨⟨(R Z540 u91 91),(R (R Z5483 u91 91) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1500,Z7135,Z1500,Z1500⟩,(R u117 Z2749 117),Z4230⟩,⟨⟨Z719,(R (R Z5830 u109 109) u126 126),Z719,Z719⟩,⟨Z1788,Z7477,Z1788,Z1788⟩,(R u57 Z3001 57),(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5061 u86 86) u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),Z6469,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u110 (R u106 Z2173 106) 110),Z3540⟩,⟨⟨(R u4 Z345 4),Z5302,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R (R Z6916 u64 64) u128 128),Z1288,Z1288⟩,Z2607,Z3879⟩,⟨⟨(R u68 Z580 68),(R Z5538 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),Z7241,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2809 53),Z4310⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R (R Z5872 u124 124) u126 126),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u4 Z1831 4),(R (R Z7577 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,(R (R Z6568 u64 64) u128 128),Z1134,Z1134⟩,Z2230,Z3619⟩,⟨⟨Z384,(R Z5387 u124 124),Z384,Z384⟩,⟨Z1339,Z6990,Z1339,Z1339⟩,Z2666,Z4098⟩,⟨⟨(R u78 Z679 78),(R (R Z5584 u124 124) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1600 u91 91) u96 96),Z7347,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R Z2881 u64 64),Z4378⟩,⟨⟨Z879,Z6046,Z879,Z879⟩,⟨(R u53 Z1879 53),(R (R Z7672 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z3263 u111 111),(R (R Z4919 u86 86) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17816 ok17816)
