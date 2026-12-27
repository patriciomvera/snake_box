import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s35151 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3195173) (lf 1153024869840420902) (lf 90119)) (node (lf 99517413531813) (lf 14630469660) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 8855419057754612645974) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404873) (lf 1153009474932572172) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3211609) (lf 1044943972181082182) (lf 1006739467)) (node (lf 33538124849165) (lf 9298239971626505338924) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 1022420479036063758) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 140747018469390) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 9298140896832749518900) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 140752723378208) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 6789095455934860443670) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025421) (lf 16107044869) (lf 33537051025421) (lf 33537051025421)) (node (lf 136351858458792) (lf 9298140900131284402234) (lf 136351858458792) (lf 136351858458792)) (node (lf 15101272225) (lf 972880880249536572) (lf 15101272225) (lf 15101272225)) (node (lf 9445881521099734106302) (lf 1153011675298037792) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597579) (lf 3244337) (lf 846773492338098224) (lf 1597579)) (node (lf 96218610196643) (lf 1135024762163740700) (lf 96218610196643) (lf 96218610196643)) (node (lf 127007486173379) (lf 9150612001129799385178) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007725) (lf 1153024868095590412) (lf 1007725) (lf 1007725))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 117659421818926) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 1022420479438716948) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 1153006176934510612) (lf 1974385) (lf 1974385))) (node (node (lf 14429659287) (lf 138547525812252) (lf 14429659287) (lf 14429659287)) (node (lf 12550824099) (lf 14362001462) (lf 12550824099) (lf 12550824099)) (node (lf 15101272265) (lf 846767996055027750) (lf 15101272265) (lf 15101272265)) (node (lf 66527500640313) (lf 6936768487716607623190) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819112091) (lf 1144027564110495822) (lf 12819112091) (lf 12819112091)) (node (lf 103916399583387) (lf 139651802185806) (lf 103916399583387) (lf 103916399583387)) (node (lf 64328745918533) (lf 140754334302278) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162371) (lf 8560118000500578123808) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3440955) (lf 7010609525898806263864) (lf 319495)) (node (lf 7046832169) (lf 1117019159478976540) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 9150621013826612281444) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 1153002877996924942) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 8412724199592309817390) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 6789149498030877360148) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393367) (lf 1116991671687872519) (lf 12416393367) (lf 12416393367)) (node (lf 103915996995749) (lf 1008926169741606966) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126020317460381850) (lf 1130507971886301232) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153058410315186360) (lf 1153040261929697302) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1564823) (lf 1144040758250029158) (lf 1564823) (lf 1564823)) (node (lf 68723570810909) (lf 125359358771296) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777063) (lf 5534689831825006821388) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195149) (lf 1044923081460154400) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 1153029269363392572) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 8855274919476792344620) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 1022401787203895308) (lf 1794251) (lf 1794251)) (node (lf 16175177957) (lf 1153011674090078222) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 3449251) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 113261777895476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419007622332438) (lf 1022435873004388378) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 7010609506107596963860) (lf 2056419) (lf 2056419))) (node (node (lf 10404368996933625331722) (lf 13825064967) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 93696104730989123407855654) (lf 117660227125306) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794263) (lf 124806918438968) (lf 1794263) (lf 1794263)) (node (lf 140754468946156) (lf 8560081968405024210970) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 2617548835) (lf 119852807667740) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 138554572243056) (lf 69823216672815) (lf 69823216672815)) (node (lf 66528037642343) (lf 6789077436038792790028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 846766895268331556) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286731) (lf 3326245) (lf 1153030367398641702) (lf 286731)) (node (lf 8412526037914533249156) (lf 16107044892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369543875) (lf 8855446079352376918102) (lf 15369543875) (lf 15369543875)) (node (lf 132506789388489) (lf 6936768482219049484300) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3359067) (lf 140753058463824) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 11677384750) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920480632667160590) (lf 1022435872199081998) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 6051207677487115059220) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 126452897726469) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1080961229026328720) (lf 8855464075059188760628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882073) (lf 846766896543399972) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800631) (lf 6789122477532624715798) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477269) (lf 16644087928) (lf 33537319477269) (lf 33537319477269)) (node (lf 1116994424494424216) (lf 9298167921729048674362) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1859683) (lf 140752723607612) (lf 1859683) (lf 1859683)) (node (lf 141304358969585) (lf 6789194540624220913696) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 855780691592855600) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1117012562409111580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 9298276025712291807322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 1153030365653811212) (lf 909387) (lf 909387))) (node (node (lf 11611021453) (lf 3457381) (lf 11611021453) (lf 11611021453)) (node (lf 130304812884109) (lf 126455514972206) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839151171) (lf 124804502519828) (lf 5839151171) (lf 5839151171)) (node (lf 13577312605488510992464) (lf 6936696429023057936404) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 1080958476085460999) (lf 1677910037) (lf 1677910037)) (node (lf 31339638579237) (lf 15435874358) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711884953) (lf 1022425978204897318) (lf 16711884953) (lf 16711884953)) (node (lf 113643491687329514818043960) (lf 828744800177422358) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319063) (lf 1008926172358901850) (lf 1319063) (lf 1319063)) (node (lf 9224227824150619963546) (lf 126458199326806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 17181925456) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293443) (lf 7969840204539308245024) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3350935) (lf 7305766438277950718008) (lf 1368199)) (node (lf 12416524455) (lf 1135039055815114780) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 9372026978707803340900) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 6789077437138304417806) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 3457393) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155303) (lf 9371954891426951331886) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564237461) (lf 1044959918186889238) (lf 14564237461) (lf 14564237461)) (node (lf 974965) (lf 6936768486617095995412) (lf 974965) (lf 974965))) (node (node (lf 14563877013) (lf 117656804573238) (lf 14563877013) (lf 14563877013)) (node (lf 103916265447573) (lf 1144034160575987766) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389402653) (lf 1044959919931719728) (lf 8389402653) (lf 8389402653)) (node (lf 2056315) (lf 6936696432321592819738) (lf 2056315) (lf 2056315))) (node (node (lf 53328528777241) (lf 1080958476085461020) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021037) (lf 138553498501216) (lf 139100906021037) (lf 139100906021037)) (node (lf 135805726941351) (lf 6124985642184786214924) (lf 135805726941351) (lf 135805726941351)) (node (lf 3326221) (lf 1153049058693939232) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3490127) (lf 1044938474622943292) (lf 1646727)) (node (lf 11611234467) (lf 119858310889516) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 1022435872064864268) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 1153018271159943182) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688721) (lf 125356405981236) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577667287) (lf 1022408385615937568) (lf 16577667287) (lf 16577667287)) (node (lf 1859763) (lf 855765298430066708) (lf 1859763) (lf 1859763))) (node (node (lf 14698111115) (lf 14630469637) (lf 14698111115) (lf 14698111115)) (node (lf 31339772813353) (lf 126456320278586) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114521807) (lf 140752723574840) (lf 17114521807) (lf 17114521807)) (node (lf 2089087) (lf 855768596964950042) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 131948911968284) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 139654889193596) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642341) (lf 6789095450437302304780) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277079) (lf 1153049058962374692) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 1153049059096592422) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1026933971449659420) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9372081014206750490710) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 1153018271025725452) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3490139) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 1144009971319881774) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434569) (lf 1022399588717477908) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194287) (lf 8559964871516177481748) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147957909) (lf 229381) (lf 12147957909) (lf 12147957909)) (node (lf 3691421747) (lf 9150620987438333214772) (lf 3691421747) (lf 3691421747)) (node (lf 103972048137830297584074776) (lf 124805576261668) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 6125057705276382412822) (lf 17114800375) (lf 17114800375))) (node (node (lf 4093911069) (lf 17046683653) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550600218) (lf 9372062984415078187066) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 811043) (lf 140752723623998) (lf 811043) (lf 811043)) (node (lf 141304224686305) (lf 792721500716531744) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 565253) (lf 3473719) (lf 1153029268558086192) (lf 565253)) (node (lf 2751782949) (lf 1135030259721961500) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 8855464099248444571744) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 5903624714399380570126) (lf 614443) (lf 614443))) (node (node (lf 9961593089371192508422) (lf 3457383) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709976289488486540) (lf 139649654702126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 140752723279892) (lf 1761491) (lf 1761491)) (node (lf 13577312604388730732592) (lf 8560009907512451268628) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797333) (lf 963865986829303854) (lf 2214797333) (lf 2214797333)) (node (lf 31339638464533) (lf 17046683702) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1044959919260631078) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 846759198686937110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111055) (lf 1135026961925505114) (lf 10403111055) (lf 10403111055)) (node (lf 33539064504365) (lf 139652339056726) (lf 33539064504365) (lf 33539064504365)) (node (lf 1044961022799544484) (lf 140753059471464) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3383707) (lf 855771895499833376) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598023) (lf 3227973) (lf 8560172056890246201400) (lf 598023)) (node (lf 15637749925) (lf 8264925065921484406828) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 9298240003512342544486) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 1153006176531857422) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3424627) (lf 5435957261) (lf 5435957261)) (node (lf 131404458762415) (lf 9372062977818008420398) (lf 131404458762415) (lf 131404458762415)) (node (lf 14094467220) (lf 1022408385213284378) (lf 14094467220) (lf 14094467220)) (node (lf 974899) (lf 7969786154746709934100) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576596) (lf 131950455947318) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163571348) (lf 1144037459110920246) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1843419) (lf 140754334122032) (lf 1843419) (lf 1843419)) (node (lf 1007675) (lf 1153009475872096282) (lf 1007675) (lf 1007675))) (node (node (lf 1297089471455658008) (lf 12080021532) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 138551150198964) (lf 136354743648356) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870068535266394278) (lf 7010429357724455305228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260687) (lf 6936768495413189017636) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253521) (lf 3293521) (lf 1153030369009254462) (lf 1253521)) (node (lf 12550791339) (lf 131952938975276) (lf 12550791339) (lf 12550791339)) (node (lf 15906414733) (lf 1022399588314824718) (lf 15906414733) (lf 15906414733)) (node (lf 16980484269) (lf 7010609502809062080526) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 138550545711156) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134471) (lf 846764697520144416) (lf 14430134471) (lf 14430134471)) (node (lf 8121131109) (lf 8560172037099036901396) (lf 8121131109) (lf 8121131109))) (node (node (lf 981886983751221386) (lf 15033475168) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (node (lf 1144037465285902542) (lf 1130507972691607612) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1720444884832075838) (lf 1044919782925271066) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 55528894275619) (lf 12482723868) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570601027) (lf 9298140911126400680014) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642313) (lf 6493974566855176880140) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195163) (lf 1153018272770555942) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 7969822198936891752496) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1135020364117164060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 9298167939321234718810) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579047833768) (lf 8560117989505461846028) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 9150422825756193669166) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 1022408384810631188) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 6789095454835348815892) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256632912558071889926) (lf 117656804573212) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959840787) (lf 12482723894) (lf 3959840787) (lf 3959840787)) (node (lf 16711885015) (lf 1044959919126413348) (lf 16711885015) (lf 16711885015)) (node (lf 17114783959) (lf 8560027923010472411158) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093878285) (lf 963883579015348302) (lf 4093878285) (lf 4093878285)) (node (lf 105016045559979) (lf 125358150811726) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859747) (lf 124807857963078) (lf 1859747) (lf 1859747)) (node (lf 1157564759124410592) (lf 6936804522011184791584) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1613957) (lf 3277113) (lf 1044931877553176624) (lf 1613957)) (node (lf 3288670245) (lf 1117018059967332380) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 9371981940512506298464) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 6789068429939049660430) (lf 2056429) (lf 2056429))) (node (node (lf 11745239183) (lf 3309929) (lf 11745239183) (lf 11745239183)) (node (lf 26941189349391) (lf 8265105211006091182126) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698602707) (lf 1022407285433204758) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347121) (lf 6936714443421567451156) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972959257) (lf 12080701492) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025196665124454420) (lf 981902372551442486) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696388194831515674) (lf 1022418282294476848) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303956185273) (lf 1153025968278323222) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269903) (lf 1035953267681312868) (lf 1269903) (lf 1269903)) (node (lf 68723570860077) (lf 131956025983066) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798918) (lf 6493893502061884063756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260681) (lf 882793493264105504) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3162439) (lf 8560262128882793775160) (lf 598033)) (node (lf 1400875) (lf 1008900880973873196) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 9372081023002843512934) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 7969714093854136991758) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3252619) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 1008905279020384308) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 1022420479841370138) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 7010591491709087449108) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 12482723847) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930791) (lf 1135039055815114806) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843407) (lf 1022421581366280248) (lf 1843407) (lf 1843407)) (node (lf 2056379) (lf 6789194537325686030362) (lf 2056379) (lf 2056379))) (node (node (lf 15100813465) (lf 102258474139676) (lf 15100813465) (lf 15100813465)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1153002877862707212) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 7010591500505180471332) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646745) (lf 3424599) (lf 1153040264614051902) (lf 1646745)) (node (lf 6862972516324592599178) (lf 8043744281021662281772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15839346828) (lf 1022408384407977998) (lf 15839346828) (lf 15839346828)) (node (lf 8523751535) (lf 1153025967741452302) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 9298122882434240004148) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430036119) (lf 1022425977802244128) (lf 14430036119) (lf 14430036119)) (node (lf 7852564533) (lf 1044916484390387732) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214830107) (lf 15301640199) (lf 2214830107) (lf 2214830107)) (node (lf 11511308765289616048152) (lf 9150548933142830039098) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510223393) (lf 1022425979681292348) (lf 6510223393) (lf 6510223393)) (node (lf 17249067199) (lf 6789140497428692369440) (lf 17249067199) (lf 17249067199))) (node (node (lf 88255274414891845003001860) (lf 1135009369000722460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 9371981930616901648462) (lf 14161600707) (lf 14161600707)) (node (lf 108807751488355205353373736) (lf 7305631306099873546252) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 855775194034716710) (lf 155655)) (node (lf 125906229502117) (lf 15033171996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221259681832964) (lf 9150566962934502342742) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 136904835915977) (lf 6936714439023520940044) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812045835) (lf 3227993) (lf 140750776565830) (lf 1812045835)) (node (lf 59927477723173) (lf 9372062976718496792620) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322920481182758551622) (lf 1130507969604599822) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 1153040261392826382) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 9060139013) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 8412724202890844700724) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348809) (lf 140754333990944) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 1153006177068728342) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378253) (lf 16107044871) (lf 1946378253) (lf 1946378253)) (node (lf 136351858458776) (lf 9371927876426256826426) (lf 136351858458776) (lf 136351858458776)) (node (lf 17248821409) (lf 1044938474623098940) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002361) (lf 6789149504627947126816) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335443) (lf 3260721) (lf 8560136023695180660784) (lf 1335443)) (node (lf 127005338427555) (lf 1144031961552699420) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 9298185953719744233562) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 855760900383555596) (lf 893003) (lf 893003))) (node (node (lf 9887652997286160605188) (lf 3375461) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460010125) (lf 119858445107246) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716473473078722576) (lf 1022421578950361108) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695761) (lf 6051252713483388846100) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 139647037456412) (lf 14429642899) (lf 14429642899)) (node (lf 12550824083) (lf 14630469686) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 1022420480646676518) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 7010555464011580047382) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319067) (lf 1008923973335646294) (lf 1319067) (lf 1319067)) (node (lf 105015911211163) (lf 119861129461846) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280644) (lf 124809065988176) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195139) (lf 1153022670414479392) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3473723) (lf 846777890384609336) (lf 581639)) (node (lf 7046897705) (lf 1135033558256893980) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 9298194966416557129828) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 5903633721598635327502) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 8486511175887282241582) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352197) (lf 124804636737558) (lf 14564352197) (lf 14564352197)) (node (lf 1153054011731837104) (lf 6936723450620822208532) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14563877015) (lf 1144013269854748677) (lf 14563877015) (lf 14563877015)) (node (lf 103915996995733) (lf 1026940568519524406) (lf 103915996995733) (lf 103915996995733)) (node (lf 8389402715) (lf 1022425978875985968) (lf 8389402715) (lf 8389402715)) (node (lf 1153058410315055288) (lf 1153049058022850582) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1564815) (lf 1144052852877934716) (lf 1564815) (lf 1564815)) (node (lf 68723570745373) (lf 126458870415456) (lf 68723570745373) (lf 68723570745373)) (node (lf 135805324288199) (lf 5682263784414951669772) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244301) (lf 140748226428960) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3359055) (lf 891816085681651772) (lf 1187975)) (node (lf 3959775267) (lf 9371783753541599313964) (lf 3959775267) (lf 3959775267)) (node (lf 1663115) (lf 1022405085738827788) (lf 1663115) (lf 1663115)) (node (lf 16980517101) (lf 1153012773601722382) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879587985) (lf 3473785) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 117659824472116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384979) (lf 1044959918455324698) (lf 14564384979) (lf 14564384979)) (node (lf 2056403) (lf 846758099175309332) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 13825531982) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 119859250413626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114554575) (lf 138001057972280) (lf 17114554575) (lf 17114554575)) (node (lf 1153060609606910140) (lf 1153018271965249562) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11208532131) (lf 123151745204252) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 139654083887216) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243913) (lf 1153003977374351372) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162391) (lf 8560136017098110894116) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 972868784883367974) (lf 548875)) (node (lf 8412526040113556504708) (lf 16643981340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646789) (lf 9298167937122211463254) (lf 1646789) (lf 1646789)) (node (lf 136904835899561) (lf 7010555458514021908492) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 1008901980485500974) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1044959917650018318) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 6124994653782087483412) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836931263069331460) (lf 131950455947269) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1080961229026295952) (lf 9150611980239078457396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769417) (lf 1022420480512458788) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 720658409120333846) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830101) (lf 16912449541) (lf 2214830101) (lf 2214830101)) (node (lf 1531963) (lf 9371954898024021098554) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 140754334220348) (lf 827491) (lf 827491)) (node (lf 141304358904033) (lf 6936768493214165762080) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 106501) (lf 3473717) (lf 7969849220534656024624) (lf 106501)) (node (lf 1035923583082487942) (lf 1026943867054456860) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466154191170060422) (lf 9372063002007264231514) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 972854491232206860) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 3359079) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 131953073193006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 137998642053140) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488510992432) (lf 7010483405318030360596) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797335) (lf 11677319173) (lf 2214797335) (lf 2214797335)) (node (lf 33538661834789) (lf 16107044918) (lf 33538661834789) (lf 33538661834789)) (node (lf 136904298930377) (lf 124805710479398) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956300009) (lf 8560117995003019984918) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12819112079) (lf 1035947770123173978) (lf 12819112079) (lf 12819112079)) (node (lf 9224218816401005428890) (lf 131955757547606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 1044959922616074328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326211) (lf 8560136014899087638560) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1630343) (lf 3547567) (lf 855785089639366712) (lf 1630343)) (node (lf 15637749927) (lf 1135043453861691420) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 9298276031209849946212) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 7305586271203111387150) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 3482023) (lf 5435957263) (lf 5435957263)) (node (lf 97318524477583) (lf 8855473078959908634670) (lf 97318524477583) (lf 97318524477583)) (node (lf 14497235140) (lf 140754333909014) (lf 14497235140) (lf 14497235140)) (node (lf 958547) (lf 7010555462912068419604) (lf 958547) (lf 958547))) (node (node (lf 12416458905) (lf 119855827861558) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 1026943867054456886) (lf 101716973625493) (lf 101716973625493)) (node (lf 191321466421276) (lf 140749300326448) (lf 191321466421276) (lf 191321466421276)) (node (lf 1024123) (lf 720660608143589402) (lf 1024123) (lf 1024123))) (node (node (lf 53328528777233) (lf 11677319196) (lf 53328528777233) (lf 53328528777233)) (node (lf 139100905971885) (lf 139653010145376) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162383) (lf 6494001601647080685604) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3178833) (lf 140750105477180) (lf 1187973)) (node (lf 12550774955) (lf 123156845821996) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 1044959917515800588) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 7010591488410552565774) (lf 1941733) (lf 1941733))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 126455917625396) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384919) (lf 1022413883174158368) (lf 14564384919) (lf 14564384919)) (node (lf 1728691) (lf 7969849205141493235732) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 14630469639) (lf 14698373275) (lf 14698373275)) (node (lf 31339772813337) (lf 131953878499386) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761487) (lf 140754334187576) (lf 1761487) (lf 1761487)) (node (lf 1720444884832141422) (lf 7969849208440028119066) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013854883) (lf 136347495350300) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 8265123242996786741326) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227529) (lf 6936669403027247153164) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293463) (lf 6789194543922755797030) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 6936804530807277813808) (lf 1138821)) (node (lf 30239724199971) (lf 1035941170838618140) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834058006599) (lf 8412724223781565628506) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579048063144) (lf 7010591487311040937996) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3539291) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 102266258800686) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 1022401787740766228) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 1153003977911222292) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 229383) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959857203) (lf 9298194940028278063156) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987383320) (lf 137999715794980) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130791) (lf 6493992586751244533782) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 17046741118) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 117661569302606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 140754334236734) (lf 1876195) (lf 1876195)) (node (lf 141303956250849) (lf 7969786161343779700768) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1155205) (lf 3178809) (lf 8560181059691454447664) (lf 1155205)) (node (lf 3288670247) (lf 1144037459110920220) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 9298185957018279116896) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 6051198666989325418510) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723237347941498886) (lf 3178857) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709974640019669132) (lf 8043708253324154880046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794259) (lf 140754333892628) (lf 1794259) (lf 1794259)) (node (lf 141303419363561) (lf 1153009475469443092) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410069) (lf 981880385338818606) (lf 3825410069) (lf 3825410069)) (node (lf 33538661720085) (lf 981897974504865846) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586587) (lf 140752723427366) (lf 6107586587) (lf 6107586587)) (node (lf 136905775456441) (lf 1153024868766679062) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819062935) (lf 1144034161180262490) (lf 12819062935) (lf 12819062935)) (node (lf 33539064504349) (lf 123159932829786) (lf 33539064504349) (lf 33539064504349)) (node (lf 1062975421309026468) (lf 140754334580840) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178761) (lf 7969849211738563002400) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204805) (lf 3260741) (lf 1153030368606601272) (lf 204805)) (node (lf 12416589993) (lf 98967589650476) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 9372026979807314968678) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 6493974567954688507918) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 3473779) (lf 3288604689) (lf 3288604689)) (node (lf 105015105872015) (lf 9372080992216517935150) (lf 105015105872015) (lf 105015105872015)) (node (lf 14497120404) (lf 1022413882771505178) (lf 14497120404) (lf 14497120404)) (node (lf 811059) (lf 8560081965106489327636) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 138547525812278) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 1135032458745249846) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101255887) (lf 846777891659677752) (lf 15101255887) (lf 15101255887)) (node (lf 2072827) (lf 6936714446720102334490) (lf 2072827) (lf 2072827))) (node (node (lf 1297089471455658000) (lf 927840484519739420) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 138551150198956) (lf 138553766936676) (lf 138551150198956) (lf 138551150198956)) (node (lf 8781695141208057757862) (lf 7305577262904345001996) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293455) (lf 8560081973902582349860) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1384593) (lf 3342673) (lf 972881979022901310) (lf 1384593)) (node (lf 11745452171) (lf 136350985551916) (lf 11745452171) (lf 11745452171)) (node (lf 15839346884) (lf 1022401787338113038) (lf 15839346884) (lf 15839346884)) (node (lf 1941677) (lf 846754800640425998) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914660876304) (lf 139650057355316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134423) (lf 1022420480244023328) (lf 14430134423) (lf 14430134423)) (node (lf 8121131061) (lf 891794095449096212) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236565) (lf 15033171975) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511025036863824265240) (lf 8043708259921224646714) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 882808887701962812) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 140747823775770) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894341157) (lf 1008908577555300380) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 8855446074954330406990) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 6789122472035066576908) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 6936804525309719674918) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 8560118009296671146032) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1144027563506122780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 9371954915616207143002) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052578913616040) (lf 1153022669072302092) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 9297996778346138517550) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 1022413882368851988) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 6936669407425293664276) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777027746147745798) (lf 123154362794012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550840499) (lf 1008908577555300406) (lf 12550840499) (lf 12550840499)) (node (lf 14564384921) (lf 140752723410980) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 7305658333195195957270) (lf 16577781975) (lf 16577781975))) (node (node (lf 85835946946058649289785356) (lf 1008919575289135182) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105016045559963) (lf 131955220676686) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 1022435875957178438) (lf 1876069) (lf 1876069)) (node (lf 1157564759124345056) (lf 7010591498306157215776) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1105927) (lf 3309881) (lf 140749300170800) (lf 1105927)) (node (lf 3825541157) (lf 1135032458745249820) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 9298240000213807661152) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 7231790287708884205582) (lf 1941707) (lf 1941707))) (node (node (lf 11745222795) (lf 3359083) (lf 11745222795) (lf 11745222795)) (node (lf 34637904994343) (lf 8486484154289517969454) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 846759199962005526) (lf 14430134467) (lf 14430134467)) (node (lf 141303419314353) (lf 7231862348601457147924) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5973155865) (lf 927840488345157684) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447603) (lf 1008923970718318646) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569931) (lf 846773493613166640) (lf 14698569931) (lf 14698569931)) (node (lf 141303956054201) (lf 1153030366324899862) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1564827) (lf 1080989262411497479) (lf 1564827) (lf 1564827)) (node (lf 68723570860061) (lf 136354072559706) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118798886) (lf 639588118269378572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293449) (lf 8560172043696106668064) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335897) (lf 3211591) (lf 1153040264211398712) (lf 335897)) (node (lf 3154485291) (lf 1144008871808253996) (lf 3154485291) (lf 3154485291)) (node (lf 6107521035) (lf 138001326563388) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 1153009475066789902) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3375481) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651750) (lf 1135006070465806388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254295) (lf 1022421579353014298) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023651) (lf 828743700665794580) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930775) (lf 1144050653250650166) (lf 34638441930775) (lf 34638441930775)) (node (lf 2089185) (lf 1130507972423172152) (lf 2089185) (lf 2089185)) (node (lf 2072701) (lf 6936768489915630878746) (lf 2072701) (lf 2072701))) (node (node (lf 15100813457) (lf 442396) (lf 15100813457) (lf 15100813457)) (node (lf 34638576148527) (lf 138553901154406) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454243941) (lf 5903633720499123699724) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227925) (lf 828752496758816804) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646761) (lf 3473751) (lf 1153049060707205182) (lf 1646761)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 129755929673868) (lf 1022413881966198798) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211023) (lf 1153029266276384782) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849705) (lf 8265123228703135580212) (lf 132503030849705) (lf 132503030849705)) (node (lf 16577650839) (lf 124805307826208) (lf 16577650839) (lf 16577650839)) (node (lf 2023543) (lf 140747421122580) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 15301927012) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614280873) (lf 8265123232001670463546) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287299617) (lf 103360737443900) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783983) (lf 6936714450018637217824) (lf 17114783983) (lf 17114783983))) (node (node (lf 99517413499043) (lf 1144016568389681180) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 9372062995410194464846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 720652911562194956) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277089) (lf 1153022670817132582) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548871) (lf 3260709) (lf 7969849215037097885734) (lf 548871)) (node (lf 6641602578041397330052) (lf 15301640220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 9298140915524447191126) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 8560027917512914272268) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812062219) (lf 3277145) (lf 1044953867785797712) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 98967723868206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920481182758551566) (lf 1022425976594284558) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 1153049057485979662) (lf 8523735119) (lf 8523735119))) (node (node (lf 83417800140907063963435012) (lf 113258757996549) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328744) (lf 9298167918430513791028) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526963769431) (lf 1022408385884373028) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 6125039690877872898070) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093878299) (lf 16107233392) (lf 4093878299) (lf 4093878299)) (node (lf 1116994424494424216) (lf 8412724206189379584058) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 141302345441441) (lf 1044959920737026108) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304359002353) (lf 747685504442744864) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597587) (lf 3309873) (lf 1153024870511509552) (lf 1597587)) (node (lf 783718705347707014) (lf 1008926169741606940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023109831) (lf 8855473103149164445786) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 7969849200743446724620) (lf 892971) (lf 892971))) (node (node (lf 9731940491) (lf 3391845) (lf 9731940491) (lf 9731940491)) (node (lf 130304812884133) (lf 123156980039726) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 1130507970007253012) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 6493974571253223391252) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963853893275631750) (lf 11543085061) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 837768498751226002) (lf 15033172022) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272217) (lf 1022421580158320678) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 1153018271696814102) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805764239) (lf 1135024762902249558) (lf 10805764239) (lf 10805764239)) (node (lf 9224227824150620029098) (lf 123159664394326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 127558583386192) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227907) (lf 7010609512704666730528) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3506491) (lf 8560136028093227171896) (lf 1171591)) (node (lf 11342766245) (lf 1144040757645852700) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 9371981942711529554020) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 6051207674188580175886) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3408241) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155307) (lf 8855446057362144362542) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564352149) (lf 137998776270870) (lf 14564352149) (lf 14564352149)) (node (lf 1153054011731804336) (lf 1153012774004375572) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10805780629) (lf 1144013270325116980) (lf 10805780629) (lf 10805780629)) (node (lf 99517816152213) (lf 1035947767908483126) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510305309) (lf 124806381568048) (lf 6510305309) (lf 6510305309)) (node (lf 1121531562716496056) (lf 6493974574551758274586) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 855771900466610318) (lf 11543085084) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 103916399665325) (lf 131956428636256) (lf 103916399665325) (lf 103916399665325)) (node (lf 135805324288167) (lf 5903624713299868942348) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260685) (lf 8560262115688654241824) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3440975) (lf 1153030368875036732) (lf 1253511)) (node (lf 3959775243) (lf 113261241024556) (lf 3959775243) (lf 3959775243)) (node (lf 13893198019) (lf 1022418279878557708) (lf 13893198019) (lf 13893198019)) (node (lf 1974509) (lf 7010555459613533536270) (lf 1974509) (lf 1974509))) (node (node (lf 792721505079378060) (lf 3539321) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 140754333941786) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 8560136008302017871892) (lf 2056371) (lf 2056371))) (node (node (lf 14698111123) (lf 14362001413) (lf 14698111123) (lf 14698111123)) (node (lf 93696104730988573316399126) (lf 123157785346106) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794255) (lf 1022435875017654328) (lf 1794255) (lf 1794255)) (node (lf 140754468946108) (lf 1153022670011826202) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 11476967587) (lf 125351036895260) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 138555109113976) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243881) (lf 5903651734897633214476) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211543) (lf 1153024869706203172) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 140748629082150) (lf 286739)) (node (lf 8412526040113757855876) (lf 16912449564) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369576645) (lf 9371954913417183887446) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803273) (lf 792710505600253964) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3440987) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511147) (lf 1116988373153005614) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893165199) (lf 140752723230734) (lf 13893165199) (lf 13893165199)) (node (lf 17114734831) (lf 6789077440436839301140) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268876947) (lf 136348368306183) (lf 10268876947) (lf 10268876947)) (node (lf 1080961228892078224) (lf 9371972909123995729972) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12691792317210438467608) (lf 1022421580024102948) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798647) (lf 8560009908611962896406) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477261) (lf 16912449543) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665770) (lf 9298185936127558189114) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 124807321092158) (lf 843875) (lf 843875)) (node (lf 141304224751857) (lf 7010555469509138186272) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 172037) (lf 3522869) (lf 1153025970023153712) (lf 172037)) (node (lf 1035923583015338118) (lf 1035951066443415580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489772093574) (lf 9372081016405773746266) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 140746884251660) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3408231) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 136351119769646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 1022435872601735188) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510795824) (lf 7305631310497920057364) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 11677319175) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286629) (lf 16643981366) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930329) (lf 137999850012710) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956299993) (lf 1153022669743390742) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1319055) (lf 1080983766396960858) (lf 1319055) (lf 1319055)) (node (lf 9224227823600260169882) (lf 136353804124246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1062977070778040516) (lf 140752723837016) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3416479) (lf 1153024869437767712) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 3178821) (lf 7969849224932702535736) (lf 204807)) (node (lf 11879653541) (lf 1144052852273938460) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 9372063007504822370404) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 1153003977508569102) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3359091) (lf 2214731789) (lf 2214731789)) (node (lf 131403519221927) (lf 9298194936729743179822) (lf 131403519221927) (lf 131403519221927)) (node (lf 14497235092) (lf 1022405086678351898) (lf 14497235092) (lf 14497235092)) (node (lf 958515) (lf 7305703368091958116372) (lf 958515) (lf 958515))) (node (node (lf 14563942553) (lf 123154362794038) (lf 14563942553) (lf 14563942553)) (node (lf 103915996881045) (lf 1080987063388209206) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101288663) (lf 140752723509296) (lf 15101288663) (lf 15101288663)) (node (lf 1040507) (lf 7969714100451206758426) (lf 1040507) (lf 1040507))) (node (node (lf 1297054836503805968) (lf 927837185984806940) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 103916332548268) (lf 126459138850916) (lf 103916332548268) (lf 103916332548268)) (node (lf 135805189808295) (lf 6789068428839538032652) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211535) (lf 6936723459416915230756) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253509) (lf 3244369) (lf 1153040264479834172) (lf 1253509)) (node (lf 11611234443) (lf 125355869110316) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 140754333827084) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 8560117990604973473806) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 131953475846196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 828750299010629664) (lf 119311441649815) (lf 119311441649815)) (node (lf 1126035161941164210) (lf 1153025968144105492) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 120409073868947) (lf 14630838362) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 136351925076026) (lf 66524279136309) (lf 66524279136309)) (node (lf 2089175) (lf 855787289937690684) (lf 2089175) (lf 2089175)) (node (lf 14093884496544902529086) (lf 1153025968546758682) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 138546787041308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 8855419053356566134862) (lf 1597507) (lf 1597507)) (node (lf 62129454227497) (lf 7969687071156861091852) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326231) (lf 7010555472807673069606) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 7010591507102250238000) (lf 1204357)) (node (lf 56628003266595) (lf 1080977167783411740) (lf 56628003266595) (lf 56628003266595)) (node (lf 56630687948871) (lf 8486511200076538052698) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855486620552901755048) (lf 828739302619283468) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3195229) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059277) (lf 8043618181331607306286) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412305) (lf 1022405086275698708) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 5903651739295679725588) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1105948) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 9371981916323250487348) (lf 3959873587) (lf 3959873587)) (node (lf 15101272279) (lf 972867686110003236) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 6789140491931134230550) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946329101) (lf 17046683655) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124557991190806554) (lf 119860592590926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 140752723673156) (lf 1892579) (lf 1892579)) (node (lf 9482770506747171700960) (lf 8560081971703559094304) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1220741) (lf 3211577) (lf 1153030368069730352) (lf 1220741)) (node (lf 3825541159) (lf 1035953265466703900) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 9371972933313251541088) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 6124985643284297842702) (lf 1958125) (lf 1958125))) (node (node (lf 9961593105863934074886) (lf 3211625) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8707709976289488437388) (lf 8265069182209072152622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 1022401787874983958) (lf 1728707) (lf 1728707)) (node (lf 141303419363505) (lf 6493992585651732906004) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972893717) (lf 1144009971924451374) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025198314593337380) (lf 1135020364117164086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107521051) (lf 140754334040102) (lf 6107521051) (lf 6107521051)) (node (lf 136905775325369) (lf 855766397941694486) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269911) (lf 1144037459110920197) (lf 1269911) (lf 1269911)) (node (lf 68723570860085) (lf 125358956118106) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 5460875833932270125068) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 1153025968949411872) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3293509) (lf 1044936275599687736) (lf 204817)) (node (lf 15637815465) (lf 8264952087519248678956) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 9298276032309361573990) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 7010483402019495477262) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3506547) (lf 5436088337) (lf 5436088337)) (node (lf 131403384938639) (lf 12080037940) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1022418280818081818) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 1153018271562596372) (lf 679987) (lf 679987))) (node (node (lf 32437539397651) (lf 139647037456438) (lf 32437539397651) (lf 32437539397651)) (node (lf 846776247694688404) (lf 1117019159478976566) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1843415) (lf 1022420481854636088) (lf 1843415) (lf 1843415)) (node (lf 2089211) (lf 1153011674895384602) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455625232) (lf 1008905279020367900) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1135011022429913260) (lf 139653278580836) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076843046387410583718) (lf 666609716033650700) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326223) (lf 1153018272636338212) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646737) (lf 3359063) (lf 1044939574134571070) (lf 1646737)) (node (lf 12550758563) (lf 138550008840236) (lf 12550758563) (lf 12550758563)) (node (lf 13557596300) (lf 1022405085873045518) (lf 13557596300) (lf 13557596300)) (node (lf 1957999) (lf 1153024868229808142) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526761) (lf 8486430114392524308532) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 1022421579755667488) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 8560181044298291658772) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 15033491552) (lf 18143888236557) (lf 18143888236557)) (node (lf 94300641405253634983526424) (lf 8043744288718243676218) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510288977) (lf 1022424880169648188) (lf 6510288977) (lf 6510288977)) (node (lf 17249067255) (lf 1153040262198132762) (lf 17249067255) (lf 17249067255))) (node (node (lf 88253503491431971867082756) (lf 1026922976333217820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 9298167932724164952142) (lf 13624713411) (lf 13624713411)) (node (lf 108807751456828358694338600) (lf 6936696424625011425292) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178785) (lf 7010591501604692099110) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 1153022671488221232) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 981902372551442460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007083520195) (lf 8486529214475047567450) (lf 127007083520195) (lf 127007083520195)) (node (lf 909421) (lf 7010609501709550452748) (lf 909421) (lf 909421))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 9371783754641110941742) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 1022418280415428628) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040714415) (lf 693635711844433940) (lf 16040714415) (lf 16040714415))) (node (node (lf 84023517546404981246148614) (lf 125353386082332) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 1116994970222805046) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 140754334023716) (lf 136904298930391) (lf 136904298930391)) (node (lf 1144050661371723990) (lf 747680006884605974) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10805797015) (lf 1026933973798649934) (lf 10805797015) (lf 10805797015)) (node (lf 103916399648939) (lf 136353267253326) (lf 103916399648939) (lf 103916399648939)) (node (lf 64328477483045) (lf 1044959921408114758) (lf 64328477483045) (lf 64328477483045)) (node (lf 1157564758855909600) (lf 828750297735561248) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 122887) (lf 3359035) (lf 1153040263674527792) (lf 122887)) (node (lf 7046766629) (lf 1144039658134208540) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 9372026976508780085344) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 7969660050658608447502) (lf 1941675) (lf 1941675))) (node (node (lf 113811198697611) (lf 3391851) (lf 113811198697611) (lf 113811198697611)) (node (lf 26941189316623) (lf 8855419035764380090414) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1022420479572934678) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 738671708118220820) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268893333) (lf 981883683873701940) (lf 10268893333) (lf 10268893333)) (node (lf 101716973740197) (lf 1117010363385823286) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569883) (lf 1022420481317765168) (lf 14698569883) (lf 14698569883)) (node (lf 136904835801273) (lf 1044917583902015510) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12819030159) (lf 1080990361923141639) (lf 12819030159) (lf 12819030159)) (node (lf 33538661785629) (lf 138553095848026) (lf 33538661785629) (lf 33538661785629)) (node (lf 108203214782563297027211302) (lf 7969633027961332547596) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326217) (lf 891800692518862880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598041) (lf 3227975) (lf 1153049060304551992) (lf 598041)) (node (lf 3959791659) (lf 102266124582956) (lf 3959791659) (lf 3959791659)) (node (lf 1695947) (lf 1022398488668962828) (lf 1695947) (lf 1695947)) (node (lf 7315693613) (lf 6789140487533087719438) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 3408249) (lf 11879456911) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 102266661453876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788998) (lf 1022425977399590938) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023635) (lf 8560117993903508357140) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707979) (lf 1008908580172857402) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339772698647) (lf 1144052852273938486) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602703) (lf 1022425979412856888) (lf 14698602703) (lf 14698602703)) (node (lf 14020088513050675347516) (lf 7010555466210603302938) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123156108083344) (lf 113254932594716) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705591) (lf 139653412798566) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755045) (lf 6051207673089068548108) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277077) (lf 8560118002699601379364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7379454317793767374980) (lf 3490135) (lf 8560181070686570725444) (lf 7379454317793767374980)) (node (lf 26941055131685) (lf 8486484153190006341676) (lf 26941055131685) (lf 26941055131685)) (node (lf 15839297676) (lf 1022418280012775438) (lf 15839297676) (lf 15839297676)) (node (lf 7584210991) (lf 1153030365788028942) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849681) (lf 8412697181293080428596) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804116066455) (lf 1022435873407041568) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 1153049057888632852) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025429) (lf 15435874309) (lf 33537051025429) (lf 33537051025429)) (node (lf 136901614280857) (lf 8412697184591615311930) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585320401054597152) (lf 124807186874428) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17114783935) (lf 738678305187987488) (lf 17114783935) (lf 17114783935))) (node (node (lf 125905692565667) (lf 13825064988) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 7969714092754625363980) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326241) (lf 7010609516003201613862) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155659) (lf 3309861) (lf 1153025969352065062) (lf 155659)) (node (lf 8412490009117514285188) (lf 15435874332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369543875) (lf 8486511197877514797142) (lf 15369543875) (lf 15369543875)) (node (lf 136905372803301) (lf 6789194529629104635916) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3342681) (lf 140751984590928) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 8264952088618760306734) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758518798) (lf 124804099866638) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735087) (lf 5903633724897170210836) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182728842672787832836) (lf 125353386082309) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8855234388183685070992) (lf 9371954894725486215220) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348761) (lf 1022418281489170468) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800663) (lf 6493974572352735019030) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 16643981317) (lf 18143888187405) (lf 18143888187405)) (node (lf 136351858360472) (lf 8855446063959214129210) (lf 136351858360472) (lf 136351858360472)) (node (lf 140752589619360) (lf 140750105632828) (lf 140752589619360) (lf 140752589619360)) (node (lf 141304359002337) (lf 7969741125347505913888) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597603) (lf 3391797) (lf 7305766433879904206896) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1035947767908483100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 9150621008329054142554) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 1153025967607234572) (lf 909411) (lf 909411))) (node (node (lf 11610988683) (lf 3424613) (lf 11610988683) (lf 11610988683)) (node (lf 130303739076749) (lf 125356003328046) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 1022425976996937748) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 6789122476433113088020) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 11543830572) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 15301640246) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 1130507971215212582) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 6936804516513626652694) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819112087) (lf 1144031962157006934) (lf 12819112087) (lf 12819112087)) (node (lf 9224227824150620029082) (lf 125358687682646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598382910851810972958756) (lf 17181728848) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260675) (lf 846764696245076000) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3522875) (lf 1153024871048380472) (lf 1237127)) (node (lf 11879653543) (lf 1117024657037197340) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 9298240002412830916708) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 6124994650483552600078) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3441009) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510351) (lf 9298167915131978907694) (lf 97318524510351) (lf 97318524510351)) (node (lf 14161584277) (lf 1022435872735952918) (lf 14161584277) (lf 14161584277)) (node (lf 1153054011597586608) (lf 6789194534027151147028) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12416393365) (lf 113258757996598) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447589) (lf 1135026961187029046) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389353501) (lf 1022435874480783408) (lf 8389353501) (lf 8389353501)) (node (lf 1153058409375531192) (lf 6789122479731647971354) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1318945) (lf 1008900880973791260) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 136354475212896) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 6051198665889813790732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293453) (lf 1153040262600785952) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384583) (lf 3457359) (lf 972880879511273532) (lf 1384583)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 846753702403866636) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 792711605111881742) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564384967) (lf 1022407286104293408) (lf 14564384967) (lf 14564384967)) (node (lf 1859795) (lf 1153024868632461332) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 14362001415) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (node (lf 2089179) (lf 1044959920468590648) (lf 2089179) (lf 2089179)) (node (lf 139105000063164) (lf 1153024869035114522) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 12013838499) (lf 126450682740764) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 139654620758136) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 6493947545257412608012) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227927) (lf 1153025969217847332) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 1153040263003439142) (lf 548883)) (node (lf 1368103) (lf 17046683676) (lf 1368103) (lf 1368103)) (node (lf 1876165) (lf 9372062999808240975958) (lf 1876165) (lf 1876165)) (node (lf 136905372803241) (lf 7969786150348663422988) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 3473755) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 1135002771930923054) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071970524325265550) (lf 140754333843470) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194319) (lf 6936651393026784149524) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147925139) (lf 9060139036) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 8855473082258443518004) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 1022425978070679588) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986667575) (lf 1153009475603660822) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214830093) (lf 16912539772) (lf 2214830093) (lf 2214830093)) (node (lf 94905178124558541550665754) (lf 9298239979323086733370) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 811075) (lf 1044959920871243838) (lf 811075) (lf 811075)) (node (lf 141304224751841) (lf 7305703374689027883040) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 303109) (lf 3424567) (lf 8560172052492199690288) (lf 303109)) (node (lf 1384489) (lf 1080987063388209180) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 8486529217773582450784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 1153049057351761932) (lf 811051) (lf 811051))) (node (node (lf 9961448974183116652550) (lf 3424615) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 138550143057966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 1044959918052671508) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488242360368) (lf 720657309608706068) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5972893719) (lf 11678048302) (lf 5972893719) (lf 5972893719)) (node (lf 33538930286613) (lf 16912449590) (lf 33538930286613) (lf 33538930286613)) (node (lf 9150593986187843141784) (lf 1022435873809694758) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141303956299961) (lf 7010609507207108591638) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1564833) (lf 1117012563415990362) (lf 1564833) (lf 1564833)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (node (lf 1062977070778040484) (lf 140754334449752) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3514795) (lf 7305766425083811184672) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335879) (lf 3195205) (lf 1153025970560024632) (lf 335879)) (node (lf 12416524453) (lf 95669054717996) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 9372081021903331885156) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 7969687072256372719630) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3391859) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155279) (lf 9298276001523035996206) (lf 105015240155279) (lf 105015240155279)) (node (lf 118761350267028) (lf 1022407285701640218) (lf 118761350267028) (lf 118761350267028)) (node (lf 974947) (lf 792714903646765076) (lf 974947) (lf 974947))) (node (node (lf 14564139161) (lf 126452897726518) (lf 14564139161) (lf 14564139161)) (node (lf 846777897163571364) (lf 1135030259721961526) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101288655) (lf 140749300523056) (lf 15101288655) (lf 15101288655)) (node (lf 1007707) (lf 8560009910810986151962) (lf 1007707) (lf 1007707))) (node (node (lf 10625756950164750401552) (lf 98959670804508) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 131956697071716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394310) (lf 6936642381429482881036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244303) (lf 6789194542823244169252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3260753) (lf 1153049060572987452) (lf 1384581)) (node (lf 11745452195) (lf 126455380754476) (lf 11745452195) (lf 11745452195)) (node (lf 13624713357) (lf 1022398488803180558) (lf 13624713357) (lf 13624713357)) (node (lf 2072813) (lf 1153022669206519822) (lf 2072813) (lf 2072813))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 136351522422836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 1022418281220735008) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389599349) (lf 882786896194338836) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073868939) (lf 15033171973) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (node (lf 2089167) (lf 1022421581634715708) (lf 2089167) (lf 2089167)) (node (lf 1720444884832141374) (lf 1153030366593335322) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1351717) (lf 139646432886812) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9150566958536455831630) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738601) (lf 1153006176397639692) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162395) (lf 8560081975002093977638) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 7231952435987167510576) (lf 1138823)) (node (lf 56628540203047) (lf 1117005965339246620) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 8855446081551400173658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150634525732254580904) (lf 7969822179145682452492) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624369291) (lf 3318163) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511141) (lf 8264979110216524578862) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434513) (lf 1022407285298987028) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 6493947549655459119124) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447000599) (lf 113258757996572) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840803) (lf 9150666023434607001652) (lf 3959840803) (lf 3959840803)) (node (lf 14564384969) (lf 1022435873675477028) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 6936714444521079078934) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093878293) (lf 17046757502) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559987) (lf 123159127523406) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 140754334285892) (lf 1859779) (lf 1859779)) (node (lf 1157564759124410608) (lf 1153018272367902752) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1351813) (lf 3227961) (lf 972874282441506864) (lf 1351813)) (node (lf 7046766631) (lf 1080989262411497500) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 9298194964217533874272) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 6493920524759159963662) (lf 1941731) (lf 1941731))) (node (node (lf 96216999387275) (lf 3260777) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433647) (lf 9298086850338686091310) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 1022405086409916438) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 6789140490831622602772) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825475609) (lf 12080021509) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 1144027563506122806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 50033349713947) (lf 828759095103651888) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185305) (lf 7969849206241004863510) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12819062927) (lf 1144037459715145824) (lf 12819062927) (lf 12819062927)) (node (lf 33539064438813) (lf 126458467762266) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731273252903) (lf 5903597691702104670220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227913) (lf 7305793446681575456800) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3342661) (lf 140749837041720) (lf 335889)) (node (lf 15637881001) (lf 11543167020) (lf 15637881001) (lf 15637881001)) (node (lf 5302214667) (lf 9372063008604333998182) (lf 5302214667) (lf 5302214667)) (node (lf 8389533805) (lf 720654011073822734) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 3539315) (lf 5436219409) (lf 5436219409)) (node (lf 131404458745999) (lf 981883680853508148) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106587159) (lf 846761398985261082) (lf 48934106587159) (lf 48934106587159)) (node (lf 111830139851395718072385586) (lf 6936804515414115024916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437539397643) (lf 12482723845) (lf 32437539397643) (lf 32437539397643)) (node (lf 846777897163456660) (lf 1135033558256894006) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 17114603727) (lf 1130506872911527992) (lf 17114603727) (lf 17114603727)) (node (lf 2056411) (lf 6789149501329412243482) (lf 2056411) (lf 2056411))) (node (node (lf 10625756950164750401552) (lf 1135006070465789980) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 138551150149804) (lf 131956831289446) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076870067985174806694) (lf 8559955859918876213260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178773) (lf 6936804524210208047140) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384601) (lf 3408215) (lf 140750239694910) (lf 1384601)) (node (lf 12550758539) (lf 139649520484396) (lf 12550758539) (lf 12550758539)) (node (lf 129755929673868) (lf 1022407284896333838) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211047) (lf 7969849201842958352398) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 9298086853637220974644) (lf 97318524526737) (lf 97318524526737)) (node (lf 16577650887) (lf 1130507970812559392) (lf 16577650887) (lf 16577650887)) (node (lf 8389566517) (lf 1153030366190682132) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477275) (lf 15301640197) (lf 33537319477275) (lf 33537319477275)) (node (lf 11511308765289750265880) (lf 8265105217603160948794) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288929) (lf 891816086956720188) (lf 6510288929) (lf 6510288929)) (node (lf 17249067247) (lf 1153049058291286042) (lf 17249067247) (lf 17249067247))) (node (node (lf 88255274378863047984037892) (lf 1080966172666970140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 9371954909019137376334) (lf 13624729795) (lf 13624729795)) (node (lf 108807751488355205487591464) (lf 7010483400919983849484) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211553) (lf 828753596270444582) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335435) (lf 3211569) (lf 7010609521500759752752) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1008923970718318620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023060679) (lf 8855464095949909688410) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 846753701128798220) (lf 893027) (lf 893027))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304812916909) (lf 113261375242286) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396716465226540187664) (lf 846758100450377748) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9372026984762097385646) (lf 8559982885914686996500) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10256777044238889312262) (lf 126452897726492) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12148170899) (lf 13825065014) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043033) (lf 1022413883576811558) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 1153012774138593302) (lf 2039929) (lf 2039929))) (node (node (lf 10805797007) (lf 1135020364855738446) (lf 10805797007) (lf 10805797007)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 140752723689542) (lf 57731139018789) (lf 57731139018789)) (node (lf 1157563659344281824) (lf 7969822190140798730272) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 188423) (lf 3391803) (lf 1153049059767681072) (lf 188423)) (node (lf 3825606697) (lf 1080990361923141660) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 9372081019704308629600) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 8559955861018387841038) (lf 1958115) (lf 1958115))) (node (node (lf 13892968591) (lf 3457387) (lf 13892968591) (lf 13892968591)) (node (lf 34637904994319) (lf 9298140893534214635566) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569923) (lf 1130507970141470742) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107210014896) (lf 8560027921910960783380) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805780631) (lf 1035926879402246196) (lf 10805780631) (lf 10805780631)) (node (lf 101716973740181) (lf 1144031961552699446) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698504347) (lf 1022421580829409328) (lf 14698504347) (lf 14698504347)) (node (lf 1153058410315186392) (lf 140747555340310) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1237135) (lf 1135033558995271782) (lf 1237135) (lf 1237135)) (node (lf 68723570810925) (lf 139652607492186) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777095) (lf 1152999579327774732) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178765) (lf 8560181050895361425440) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598057) (lf 3260743) (lf 1153025970828460092) (lf 598057)) (node (lf 3154468899) (lf 8264979109117012951084) (lf 3154468899) (lf 3154468899)) (node (lf 1663171) (lf 1022399588180606988) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 8560027918612425900046) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715085) (lf 3424633) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 8264979113515059462196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511405016791359471638) (lf 124804905173018) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 1153022669609173012) (lf 2023603) (lf 2023603))) (node (node (lf 10404224881745549475850) (lf 1135009369739460666) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638307581975) (lf 113262180548666) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114554583) (lf 101161714188344) (lf 17114554583) (lf 17114554583)) (node (lf 141304224653501) (lf 7969786158045244817434) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1335331) (lf 117653515976732) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 136355548954736) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498697) (lf 6124994649384040972300) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293461) (lf 1153022670682914852) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138699) (lf 3178841) (lf 1044942872669454404) (lf 1138699)) (node (lf 26941055082509) (lf 9298167914032467279916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 846754801915494414) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 972855590743834638) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 8486484157588052852788) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 1044959918857977888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 5903651740395191353366) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378261) (lf 15436144742) (lf 1946378261) (lf 1946378261)) (node (lf 101716906541208) (lf 8855419042361449857082) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248821465) (lf 138001326407740) (lf 17248821465) (lf 17248821465)) (node (lf 17114718399) (lf 8560027928508030550048) (lf 17114718399) (lf 17114718399))) (node (node (lf 125906229436579) (lf 14362001436) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459205866317692932) (lf 8412697199984778100822) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136905372803303) (lf 8560009903114404757516) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 846767994779959334) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p35151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x332c6478235008200bc21d835d01960dda56dc6e506a235fc6b18cc51a5a344c655833306ba2b6a8dec51f236346c403e51bb829a46e6071807ca3530f7459751a18c96190424781c3017e364c4afc3dd07be2a3a4a9c0450096257c4df848f0cfe1c144a9899f07ba1dcc47e88cb116245ac28c89a4933b19044ce8ce58c0e1af25c6c6410c1a1af24cec99d1b162e343ac8b66971b2f4c1dd8a04933b1b648d48743171a26740a68d02933b2e3436c91a90e8218343078ce51a06192c32086c31b524684071807d21a201146d0848f191e12044ce4b8da35233945c691b70db21d0c3ab85231826151c51551b78af236a28dac7c111d21f928d9c5290e8546c617e83eaa35b085c3aa875907d646b28d7c06103ee20043da51ad8456349a8d4d19f0e7a46a28d5c5130f7301843dc8884a3531b8c3ac84cd06920f428d3c441027215ec28991a58946468e44188d910d946863258039006611da8cfc6410d794676193837ea3371d641e951998c9a1904870807d232f0114171480391b2200a672c6e10c821d6430391970d7e16bc14b83ce989f23f48bd916a9847053c03e4b8d8eae308c3ac8b8d1476056467281bb189e364a88ac6870e0e4452627c759171a1d5462783dd16a5465e37086d90c0e1d041a385aea32b09741dc8390a3270be48c8c69105bd463e1c891850a71463611c81f4a31745b42a08651098212fc1368269005146261fc83f30995461e19183212271450e3aa869b22854616423884b1125460e3aa87170d261e0244fc75107ba227a3b0c7570ec146063a98760a2b345643c0487991c221e2434c8a110d122f633c8707117945fe4258846a2fb20c48bdc8cb1161444e3a883dd2225109621285cea2f30c3c37648f591ea20f43b6c74d0eda1b441c65177a16e23aa8bac2e505b545ce03d830ca2e310546cf486391ee218a88dc58d223545be382867f0ed545b632386e70a8145ae20a85b8a2d30c8426584050051459e22e8472a277113c03e508f8eb242341d5908f06420c8c89d51658cc61e728b1c1cf02be1fd43f7c8e70fdd45863fd915f8f720182846c7590c9e09d413b908ca2bb1fe441bc8d9106d20ee44b883aa2b7199435e51598dbe0e928abc6790ed522fe34886c28c6722fc31948ed8d220b6a3d6c7ad11d91ec63d888eb0eb945561388650a2a7103c23951518dd61332444c8f711111dc63a68770a29f1a143b850ab8eb242aa44fc7090edd1ebe3d7889ea29b19e4384876aa29712d425b8028861309541814305861201cc18251498d0e1d3438483e10ed9119623484650051451e3a687050cfe1db22dec58d0b7945163c28780a2870f943c05141849609142d7513f8b2a166411348bd917a1daa45dc63311d623dc45d48918f5e224289ec8ef111544ee236846b005144e6231845f005142ce859888aa26f176c2dd5135a23e23ea899c5970b3200a2898c7070ed544be47688ef118944b684888c2a25719cc87351298cf2449e3a6876ca24b164c33485aea24702fc13883e305bd448688788f4a23f2384457511d84c20b0a1c1c3830c65446e20a85bca23322c4465887aa22f0384185510d8ee6443416151158e9e09841ef8159215f42bc3b95113862a0e3215cc6250c621ab415c8484a223098418a83948ed71d343b5510f91ee23aa40dc8cb1035443640d88cb11f9442e11286970451442602482250d2e42fa1bbc37700c220e43dcc8c10f7117061f98428859b01242e082cd044d441e01b824503c60822882c0e303b902ae019829d0155440e3ec910191d21fda87fc0cd039903d607a80f30dd943f618d83a4a1f71a440558665011a09cc32850f98b061b0a271c4e309d21bb287bd0f71f12090c7ca50f7847e09047d050f5806a051c03e50f38b8e112c86945cb8b2a172c32850f183c6081a245c04b091543be1dc883e9f77091c12282ac9f733ee47dd843b1f8143b667c843519f53ede7db8fbf08663eea7dbc439087e3eda245c48b07ee109a7dcc443087e3ee2874d0e921d610ac1f98472a1d7111c23950e98916422a873c75904d61942872c14f08a24382871c69508ba1942869c04921a54386024824900f9437e0788112a1bb08fc1b950db8a7e194286cc0f1028e044a86bc2670ce643562308650a1a708a4013842a89e313dc27886eca1a3012c225807ca19f3f243538fc2a19b0a7418650cb8b2a1d5438b86eca1930a8c86050c781e20d2c08950c5a182430e33982aca18300cc055480191d2200285fc2450092078c11450bd859242ee02482470455216647388588c3f187c31286d7071a23444708840a17305940b48028a16f23dc41e50b58e9a0c54384839521421db2859c7ad11f142c63a683df0d0e09843b890afa1420e4284cc58b0df2197484c50ad8b2616b2855c3a90c7a1d9a854c7e711b21f3a853c4b3214b1d5c23085409133424444c50a3840642762c9840f0b65425e37b865f077e1d7241fc74d213a1ec44759097107e1eb447c876f0ee21b2430e875ca12f0e3c3669096a14323e484fc8ef107d42763a6883d11ea0e3c368876ea1370c4c1c6509983e616a284bc3910c4a1d7284ac44f0c3122f631988f9070723bc45e4381870601dc1c05093862a0e4a848c8f711e9423e2a086eb075542362a084bf098200a2845c3f7085d184e038807706191846308807b0c25) (ReplayFast.packedGroup 6 0x164c8a045c180961702891c69d224547ce3429130a1fb1d6487e50f1848a43c286cc03521b143ce12590f2a1bf00d486f422580920892113c049044d08a60248228845b0124116442b809610aa217c04b085d10a60258428884f012c213442d809610b2845c04b21151e063aa8780845701241154207806e081a1d6c759075915063ab85408ecb1d4c3b241ed8b3207b21fdc59707f5044e01a81128183011406045d78b2a175a092c047024916be2c985ae8b63164c2d845d58b2a17522e9c5950ba517462ca85d08b9f16542e74205806e0812106c0370419082601b8208841700dc10543a58eb20e921d3c759074d0ea63ac83a887571d641d550978e96425a2d9c5930b651d9e3a987668ec71d4c3b151c3806e470a2d6c6610b5945b63ab916ca27f012489f47a18f420042049c0930ca147c603081050fb21ed28f7cbe1155e0b9c53a51ed8856165c1fc86eca3cf1bb408091e6a3d7192413b82750dda12ee25d84bd005147a67d6906b0af641b28f3c64923cd34b609a80311a59479e32380992265479633f85baa3c71b6c39f51e1808a012416e51df8cba07cc14244258e2a1a3c2ca85ff084947762cc864904120aba8edc301237d476673c82bd200d475e7b181751c21475676f81731ec9474e38a85190e85474688c8586a39f05340ee51cd889211341fd51198a5644628e5c73f0e82053c1bf51c989661bb28e3cbdb082a2eba8e2ceaf1c62120475651c380ce006c1044faf9bee06547554e559f5e39542408fb0a383149c39f51bf8d1e1b0a8ccc847109646623d8c74b0f6146f68b7909111451a0e2c686830e1a085c2dd48f58e9623d28ddc13306ed443e37a865b0ebb1d2c3ae4fd78b2a443a7e6c71117193c5e7eb8f1706ba3f3240ac8cb102946e67f28ee70662411a8dbc17b1999426e130909aa21f17fc389899c9eaf3d5c76081731f0523d63ae910f11e9219e4658866a36300cc01c847ca35b20f46fa817b1e9120f60b981871bd51ec63d8883ca3530c94376519f8ea209841ed838ca33324048a34daf866a22a645488cb105536a632286c291a3238425288d09b4308c46984cc5998a0182636c2c7059e0eb25c6c68d0f012d7632282ae933b1a2c2e848af806a00e426845ad8b2616b2371c8af11c221922d6c6070b590b26164803500721b8c2684883919622a23e5c523099d1ede01e88e70f9602c2320c1d510de23043fd451d91b21edc030451190e6073c42487fc8593144436c8b8d233e183c32086c3133a0b2428e91a10d42340c441873d18da2d726b5c6f50cb6162c1a9835103de0ebc2d2875d1a6b229c47088f098db35ac09b8da901aa038406e8c6d191e020401e80b10f96239c3fa91b703a9220e6d486d92342340c06a871f1b5e110409c857b0942147e43688d91106144a288c6d9171a467c30786410d862674164851d234217fc350871f08fe36a468180d50a3e1d0c6d78441027215ec288842d1a6a368406e804300fa43d40a08cb32332332a288cda91b5e110426a91a50a2114b60a0807c8a3f14b428f807d01ba139c69a452d88fe1d5c3aa842d1a6a037403e852d0ae146868dd89490e85466607484d90a22046c43fc87f0fc7239c3f151198a5a01f24a7d17b111d25260a591b88a3b19042ff85d90b16192c022804b091e147439e89491a6a253a467c8ef119e1b5a69acda91b421204647494f8dc6011c02586d909fe26646d784d91b4125260238cca8a3b192c02286410096123c02387570eaa1b643a1851d199625241ae8d6a9293012469a451d8a0225544a5894f128e19fc88c851d1292129c20a8adaa233150c4a65101890213644cc4d979b2e29741da8a529b2f0ee41df8adc9aff01843db88d910420bc26b1c1cf079f0f3c3f34931857a13644984d2d9a26041c68ec8810fb323a43ec4d13887a144a662c9530f6932ae44188d918b31fe40eb47d3904a225c3e94c4f81d2046a164c64105921b0a5aec52900f91f0688087c092bf257c5ae8ad298231dcc5f4482f91c220ba4e1c6f9137f2384468c8d10dad269619a882791de209a4cfc8d9110522c63fa874991ce1f2a1e7c8d90ff10b268cf85ff0c1e17644ce8b8d0eaa1b643ac82c90e86270c1e7807102821dcc3a482f907d6364a3a4c7590ee60c0c3a48bda8ee746a45b747499b260b3c2c587490dc61b6432586410ee6267c4588bae8ee71c1433f877309fd267e382867f091e1dce2088773226a16e2458c7050cfe1dcc47e88cb116245ac5cf43cf8c1e17fc36c8743138617642c587490dc6192c32083cf05fa466403e90d107b20b3c02389bf09fe123c33f8705133e26921e7c60f0bfe270c3ac8b6f131e0f3c5ed8b2f07be46b24e1c75517d10b268cf85ff0c1e17644ce858b171a1d5c3aa864b0c8214041648c2d1386316429185190a5230442b8807d094e037417e848f15a610443418ada96bb0f6c5ae4adb8e16137488c85b88593148c164499f8ee6313c4cf495391d21f02164d19f0bfe17644ce858b0e92192c320875912a62dbc16491a91b250f3e03e82fd155d0b265c6899d0b36467c30783cf0bfe1d5c3aa864b0c820b2411380270a3215c421581c3091d0f3e307873d0bfe1d5c3aa86e50eb21c7c8d48d93237a15c48d0848d038210ac01383f32362049c0a483eb05f2081c1a983cf15b635ac69a8d1d1b2e)) (q (ReplayFast.packedGroup 6 0x186a3e3c05d00b2017c0fa88070fbe1f1c082800701394be602e80590012003497c52fd89da049297dc73d07094be604e92f7a53a041a97ac0eb02f6041a979c8070fbd4bc61ae81e104394bbe04080b1013e4bb64a987cca5d70414954811a8167020405952e98fde1efa3b6c75125ce18cc42188fd0ed94b9e36786d325cb449c971d0a107194b861268208a5bf1194953513b807244ea96ecaf125b729d41d88b6ea5b302fc1f552d7914e1c9296ac7010a0a1372969c6f10dfa1c9447188db110642442d1861d224d4b463dd88da9a6b34d42d152cf862a2d2a966c0ed02314b2e06480c71f214b2604280b0a58f03540658e529d7700b4018802f1d754b162208da4a587051c1aa4d2f9b3634bc2db8daaa58301cc0388386a57f01e41c350fb888e43ea95ec8a711f54aee0f081f4a5730a6410352b7876e274295ad2b507620ecc4e252b594ba0ef44f852b380424302958c3c113894abe20884e0a55b1d6418d83ab0c921bb2955c26b07514aa63ec87e4a54f1a5432852a58d0e449a951c23d22bd4a861f2827122861b7c1d6529f874e0ea436f86450f014a763e287dca53701c418552998d0e2b1294bc6fd0edd4a560a983aaa52719c41e48762a1371a1c84d529188a2186a947c1f30df21692946c311137d4a2e3188394a5130ed446f52878d0e1dc2942c62507254a0e13382b0a503099c16f527f84ce194293ec1f3066949ee1cf86eca4f311943285277904220dc1bc52758e26175a565c687159549ce10185aea4e344d4341517d8e1a085c341917d06c149be18d83a6a21b1a248865161a2c20732936c64f056149ae18a838ea4d319ac1035267849208aa932c5d90b5d498e25884cca4c3052c1c3525f880a132a92ec31b06a1496e1528650a4b3080c33685b2a4af0c4c1c9525584ba0e42929c69d0ca14946268814d089a14ba927c26b0749493618d86eca49709ac87e524984ea491e13b914aa48b022c860524383f60ab2920c5fd231d212e425886ca47f104426e523d8bb21cfa91dc01f064948e62309152a46f140439152358966132a919d1210eb948c60f38204a45f0fcc213522d8eba45dc1c7522b90fa2332914c6930e2e112422885cea44f1a4c38b85d70b9e092c30d52258962132a05bc273016e0b7a911c85b109e1002910c24b0449487e0a3837ea43b07ac112521b81ea486619f8112a42f0ffc4248060a42b1bc42d15213989e1c8c450c8a111b51036335840d2159484646788f8a41f09c4171520d86ce0d3a905c74108a21d0a904c2570c29481e37885dd0e494816453888ca407094c1bf520185be0b841378228a3ff20943da51fd828e044a8fdc271074947e607a8112a3cb209417851dd9e72136483c51c98966103c26551a78f461f328cac7e30f55454e3359152a31f19ac20790aca31b19a48c0518b8cde46028b5c4e70a5d45a6126820ca2b3095430a51458f6a209417951118a0a1c8a432c86510f21372886c25b0c6543ee1f9842a86ef04dc1bb50e98f421eaa866c32322d135ae3a58d6aa18f1d5c8c550b58ea2463a45ec74d11790ae634482b8a1371d3488650938b26477256dc58d15b5188601990fa8c3f188430f4c6d81aa469a627c70b22d525263aa915891ef012c87448ef87ba42d2474c58d23c9239e3ab91c891c31d64636483d831220f246fc7512135236601f8c4e91af094c4a448d58ea24652469c02f2319232e3aa914491930f6c88848c1828e431a45bc0e121990e463a883908b47162c2d14105805a04122dcc58d0b7107de01781f683f300bc0fc41f5805e07d21ffc03107fd10060188400814300ac050409d8056027204fc02b013d028e01580a2823b00fc08e411b807e046a08fc03f023d046601f8118821300b408440af807a02ba059c03d016502c601e80b0816b00f405a421b8082086a10ec041043908660208218821700b408544038062100a10fc041043d041e016810691571d4484944198086106220dc0430835105e02184168edf1d343b745bb8b1a16ea3f9c8ef0fe5229647788a48f7723dc3dd48a191ee22aa43ac8f710e91e9e46087a690a72304429480f9182203a402c8c110091f1646087c490df230445b48239182208a3e8c8c10fa1217e460886e90bb230442f47a591b21e92428c8d910a1203646c880c8fcf23643f347db91b21f6a425c8d910b920b6425882c90fb228443e4633919618ca45cc8cb1191229e47088de90532384414485791c2229a424c84910ad221e424888690e7212443948619092218244bc8971171209644b88249023225c4084807912e201a3d1c8e90f4522564748894909f23a442747f191d21fc23d0c8e70f41202e473880a8daf235c36b48cd91aa1b5a3dec8d30dad1eee46686d680c31ef403047b58f7601823d9c7b500c11eae3d9806080231eac00847a78f4e00423d4c7a900211e963d280108f471e8c00850af87be1a1c3a6815904c242ba423c8471096240489351378cee163489b51f791f2222e477888b0a71453e3a6914e871b1d441c643958ea20e521c7c751071d0e4e3a883928a731d3c29c45a58b1616922d3c58b0b4d16a62c585a8a3b7199c8ed51cd8b2e47327e6c7551f992e363aa8b8c933b16544ce51f58cca46fa164c7530591464e1339192859b091c1665109848a4422885c049221502ae07080aaa283) (q (ReplayFast.packedGroup 6 0x50246358739281a0abc1289092a80b4f74a0253ff80664ffaa06c6db0dce164c2ca94010e8a4564a05c44f099531760c5818f18b9501636d89412809502667f8c63191e060c0ca8ccd21be3252a03c649055e424c039807704a2077467f5405a80607746478744a80725048e75401a802318c0bc818b18c24f3c62e5401831e060c0ca8ccd279e3252516ca2d0bb628ba9ffc647007211ea9eed3dd029601ac0ee4c6b82f231aa9fec51d27c94fee8ff82eca7f305a40b29132a7ef093c10453f58ce246029f6ccef19ce0cc464a53dd92824cc29edc2f90d7d4d8e12b837e98d7338c0c5818f195e31ac942c0f1011244ca647c5930b2a01e403b8614928301cc07180df2125243603981dc90df2f2c5e386710f064602287c8f311d622e485b92850d51107e33c86fd224d013e01f804f1c990e163dc850c80a318d431e82de809f323c6468043008239f4731890d0b8e1734027873f0e8213b49b1404f991a323c0208e63008639f448685cd01f2013c97e8e82809f25042cd841f0082398c1c28e6f191a323c0218e7d121a173407c85c71d0a16d4028804f0e4217d443788850a1e4f740924941883e010473183851cde323464780431cfa24342e680f90b8e3a148838e6127da3a0c390894127b64fce19893f1822639029f7c1eb06494fb60208e63191a323c0218e7d121a173407c92fca7d7441c9ec90d38cda42b2486c0411cc6010c73e8c8f191a2434114802303d613d48698124a5fb050c97e490d8082398c85f8e61008639f403d8077121a3a0c276842b004a0492486c0411cc60924737824b1d0a01dc20f85010e421d1c4a083311c8222060778112883f010c73e84f90082398c0218e7d1102107c0a0814321a639bc74185c70e423a12440c3270006013420f811127ba390444087d90211107e20f80411cc6010c73e8c8f191a24329eec04d00a204fc0a18e5b1d064f74289450f808639f4026805109aa13b42878e82883f107c0218e7d0892111c03c84cf096213f625b8124883f01e40218e7d191e3234077841f1cde0cfc27e441f808639f4224807b00f201d420f53e990a62212486c125004a03e42e6842a883f010473180431cfa323c646841f0452008c0f584fd89ea049220fce830082398c0218e7d008e323c64685c70b9a4f7c74280f90e420494486841f00f913d627a84fd0dd94f9e3fb87d902094f963fc81d4a1a701e403b90d2a7c7092411453e181de04f409253df8b8e173439f53dd8af63a029edc13d028239041988e6ea7b3078c10253d781c243029eac24704aa175296ac4a725a94f4e190827507493d4e2eb92210b9d3ae62d982512159380e7a98e0302f63ae29e8c67305654f3e0a490dea6ff1bc49bf53cd8e5e1bb29e5c6652793037c23c5295a52a14e29e3c0e3239d4f162538538a7871c248935375a6ea236a9e0c68b0bfe1af29dfc1bb07554ef62ca871b276d4eee33193b9878e1d8a9dbc4b10dd94ed629c93b3912223fc8f946c7a4661daa362c6c70c6a1b12627c58d189d4ec6375853d211a0eb29d7c3110e1e1eea909c67b0b1a178490953ad8a3a31629d5c5e90e45438e2ca90e2a7530ff42d153a7849a0c0a9bed37d0e45228639188a10b714e96893862b07194e8e45388c6a74317ec9cfc68b0d791ef631987bca73b4af4893539b86221eea9ccc5fd0e894e5e20a91f311fa219c2414adb882a2b6a9cac25d07194e4e2ec82e50d5516b620785aca72317648c7538b8cf21bf42f4936b224d491e3759355248e0eaa851c67321452a569b7938b221e0eec2a39391152e154454a5391a6e22a8a9c7c40507f5483647e88fb1106229c2d2872503de48329c6c6df069d4e2e2a3938b15454dde9bb88fca71748e45535389881e19ac2d9834d09a14e1e1a684d2a70b080c33682aca707229446252d7a5ae23ea9c0c5e90b4a4df4392537f8bd2168a9bec8a511b94dee15a82b103f609b401453798bb6168a9bbc8b90d554dd6848876aa6e71bdc1da875ca6e305ac853536f8a92272a9b6c40f09a149ce3369272a6d744b435453698c0a48742eb51b18c1e46c403e536783064bba9b2c0c703994a9e215842709164a9a9b1c1410e6a03ee09280f981f603e4376536188ba1a74991535f90c21f529aec26f26b7088c34b82daa6b34d2c3d5527581d2042223ec61524ea186a23ac47d0c7611d29abc0d50a2212729aac32104ea0eaa9a9c83b0fbd4c8621983ef020e4c841ff535185aa4c8a9a7c5b704354d3606a8c58870b05041248384a6971f8c08c5349805603443d553478c7a193c23c5345830e041a9a1c0eb02e6041a655ccab0a194c7639e84510c2e16cc39e931d2683198430b47ed90c21fb299fc3ef07fd4cf61ff88490f914cee30c933980ee14ba99bc0710a5d4a6e03b929aa66b04640068218a6670c2c12982550e8d4cc60a581dca65f094c185532d889610b2995c6dd09994c7e0a6931f265301d40ee53278c6a4c963218478a64719cc93f532190921f8298fc14d0a5d46be01785e30bb646ba98ec73d0c311ede04287b6a637038c185807703b94c6606f91cea62f01ec18553158c76193c15653138ce21d9a988c23b005e00fc096915ea61f14bc38986eca61b130c376530b81fa02241cf8170a61303f4376530781d2041a982c1e704114c0e1a28112a603091411252ff8b56) (ReplayFast.packedGroup 6 0xd2c6354b1784a60e1a588c041007a31e2587c08701812c2e7dd822896132c246a482331a612c2612082371a3d21fe2248dac80db19c40369180871301cc038838880df0af4645406d80de01b41e5887e946f19549c54a35825604c46638881195921fe3c7838080df19c48c0806f0b0601b20abc5db17bd055608d887f0a1901be036867100de0554677806d0796055c6b4497b8bb62f620abc5930b2a1e3c3088d6702ae25ec51b89838bc217a451a4157831e062c0bc8c65193a290466a415580da0f2c338827b02aa090c9698b09026e055c037942118d20a8c14e818b192e326c0178ca908861a9c4c1914482af01b40ab879127e9055e03683cb0ce246043c7815696134b4c0aa806d0796164c2ca8d01192a1e3c3c88971032a318c151829d27da33ac5848b111616176c58b4b098b26165467d86a71612177458752d382aa01b41e5867125a634043c7879102ae1c8467e84c928114b4e1e5815500da4fd43c7879112e205e49698156a697221428952d398d21c84520857f19c1290686f8065147125c6a10897a82ab05546d8815500da15cc1e585950b321e3c3c88971006a21bc4e88a41110208a4a0f4881827a22028ccc749015d1f063e081ce948300d44378cff00ee044c07380ef199204dc0ab81d106da26269a587f492e333fc657818b13a2055c4a0c36d13b5055603685930b2a4fd43c787910c2101be3c8918080db0f2c37385930b2a19c40aa871f148225c48cc92d300da33fc037861708a2502a037c97125a619c41e58155148246640368cff19de0f24033806f00ee092c12a8ce9280e250451c8113199a03bc65b90a706ba2d0458d815913c525064b8867107960554520919925a601b467f928527da2b9a036c71f0b2616542cc806d1282077403c8077028a082430b898915cd4b4e52081550b2616549698bc2a33329042ca8bc312e219c41e593dd02aa1c7c8cc8cff1482164c969c5dd178146662c9859504ae185c03c838898d7164c2cc93f698d3071ca00818f18d21c846324971a33229040aa85930b2a280c4b8897517822f0c2ee8c6aa333055438f85930b2a4b4ca1291990c2d509612a8257045e4b4c0aa871f0b2a164c30886a114820f2c13d896f12e62b9ca12942786da2c92a12cd651ac234e409c844122894b4e1e581550e3e16542c986110bb229041e486470ce246043c292d3099211ca969c6e70b2613441fe8bc115ce2d945e58b2506da0f74969542399aa333c1988c92a843165451b85e1140d507e6648d311ace0d744ed541d8256046aa0dc0c128330fac0e2514581a64512a0bc6e70995505600e8112a82328e48b6540d8aee33ba520c3cb0ce229040368941239e07740a294058dce1332520c1550e3e19c45209405281a1c7c2ca85930c2250546d8540d8c7e164c2ca86bd0d860bfc2288616a80b29040aa871f079618fc2c985950ce209eca02940d28225054360829d2802505c5035415a82a164c2ca8bd70bba2f3aa0bc5dd140928de2c98595147e177451b54158b261654a09c5e10bd22f32a08c5791b49503e2ca8599045150362c985950c221aec22886170d4201dc1178257049614bca0685791ac1503626a81370af2351469580d305e613ac4108cc30fce0d7408f54058e3e164c2ca827b19f650146d690ed19f2010ca0686110d764a1430b86a119d6339c03b822f04ae035c017852f19de13ac65b812d2289503667d871f0c7e191c67f83812812132423c82a3053a4fb43608ceb0d4e2bb2a04c64708e55016323844d08e52906a018a4119f9500e2bc85771b454a162c9859904a20822849c8970f6936b62ca859709ce10aa523cdad1b4e15ec6804155879219c48c081550f1a1e1450583af165a191c373859517b22f9c5b683dd228e23e484f926b02a605642a08bba948315d467d4a39806a4a120aac67107961b9c0aa815700da2504a0181dd028a13324c4cd19195e0cc46b3406d80d601b40ee497b8b261654457ca39148e176c52041578b2a164c3088bd9141626245e88bdf0bb621ba0aac6e7115e19c48c0878302ae0f241e5815492d70184424840282ab501437385930b2a05545ea8a0f17ba2f8c2ed886f0e6e323c2a2897b177d0556a0285930b2a05545038a09140a176c32a867f212633fc39b8cfd0aea25aa849c67f0af225aa0aac155130a15148498bb8a7ff23e49b5d09f071d0556a0286e70b2616540aa8b6716d2176c4378737191e15145b1897b899a437c8b6496ba6d645ba0aad405075e09ec4bd8737191e191c37385890b2616542a291990c2a08bc26690df0a824ffc572896b176a25a459183dd02a94666373940a92ff164c2ca806900ce18524bdc86f12fe25ea46fc3df2332237a4bdc59312f615145da9093a7f245b24bfc5db27fe16544bf93f921254ffe32386e70b2a1504849c545176d21be67f8179031631ac6718caf00ca437a0abc3c907960ebc2c985950ce209ec5e3886f27ea1e349ff8a0312ea2f045e18b65178a176ca029093053a055c40fcc6b19fd055e5e28ae714061b9c2c985950e6e055ca05861482af16545e18593178225cc4b7863f0c921624117824b02aa0f641ef82db154905562ed86550cfe1c1437c83130e9a451c47e88fb11f2220c45c89bf213e168c2d286a90d560fc446f838f03e2035c176815702aa1e8c40f50938c92)))) (q (q (ReplayFast.packedGroup 6 0x107a9bbc6790caa107c2f49376aa5f096c8ef460991d618ac304552d84ce199c328552b8896109aa94c6f90bd25492919d233224d45de9b991772511549e2ed8682a72b0c4c1d89394aa4b0db43818724a8cb04c4a3251af8bca46ba8d8c60d23614b7e2ca92dea19b1bac86653e9887a4fa2a91c23b28a1510e0989442a90b04aca42530f90fe4c3aa39c43328e552fe09694bea863019ca185445826251129b4c6df26d1484e3859212a3d71d648f551ed809647b2423c709108d53fe22294fe9ac703b46b1544b8256512aa64c6fd29914d9e0659366a8bb0214a2e551b818a4d9a9cbc685272d4c7612b931ca677114499d52e78c4e4b9aa88c3152a353d4e3498f52a78719e49e1550b825e542aa7dc44529f553e609994f8a8a704cca2954b1819652c2a2fc0cb28bd51be223946ea8ab04bca2a54778b0a51da51ac139146950fe06e943ea68b04c49a252ef818a4bba9a7c237269d4ade1d892b6a5630efc95852078dfe481aa80c0e12a21528612894a0a9c70944a8054c7878e538aa4ec463298d51c61279470a5ff094497f52fb84ae4bea9d0c24b29394aee11892baa6ff19549bf4c4f8d02313a965c661274102ce06280b2a573093495c52c781964b2a8ccc0d7258d23a638288e891b304a446c48cb8d1a232a464c7511191230601a88c0916f094c45b481d81920bc48cc881caa431e3c8c5551f8f225292a2dc08728b5024606e8090809f00f40274b0f81b22c3a917c447245d0b2631c82c8a213078c88445c1888e1702878c03721e1547634e80bf05c5211e1ee88472225546e12e83dd07193d4e38b8f52aa3317f42fd879ca9db0c7ca76528385f24a0a304d0b707191036304840caa2f099c16d55158c3a1894972551389ae0e12611c2531845544612682990619543e3378766a943113ca50550d898e1bb2a85c4d901da0472a84c03f025e1472a83d0ad040d541606e80c10122024a16ac27305aa024aa81c69d091d54062d58208a9ff090c09d851ca9fb199c36054fb82761c8428940058062214428e800507fd4be607094ce8f8f4be43e354f98662042aa7bc7f7039953d69138610a9e718d432282aca9e3025c04a8650a9df029401454ed863a00a2980c1e3260153ae347845d0cca19429f4d3e907fd49363ac924ca9d31a6c1f48780a9cf1b743a154a58cc6460299bd2c901da5292170c075266d0b66170864505b153963348766a9c743f4a70c63d0ecd537e4808770a9bb23e484f926aa987530c23954db83fa07b2a6cc3b913e5535e89983f30dda0c8401453798caa4de244cd157113215f2a6ac4d920c9534e1d9838ea9a3037ca67c089218153363328255227611caa65c65726e5532637786c6a98f029ca62c26d013123be13088eea98719cc8608474a983068c2a052a981d24aa2983c129260d52fe1ba940b02314c2607f9308a97b0654a5dc08129754276335909c921b01dc48654bb818a027aa5cc2930ca152de0f08218a96b0fbc21983fe8f831f0404f54b3889201f2a58c08528bd52be4308060a95b407c1ad9012a9570d6c4ed54a98e5a03e2987c449029a139c2158581261d4cf699e9490a94f1144a5142b58e3e0e02155c2ab0c7a0ad2a52d0a90231528e0a69458a94316ac30b549f8b6a08a29f4d3e90a194bee0a792faa447488c20d549d8b8e08a29f3d3e7039d526e0a78386a93305eca475497889610aa4c4c9890399525688181cca927037c860549181a2027aa47c083013d358e0958d63023552362598540a81720ec3f552a982524aa4a05548b84920dfa7e6c7891f9952262248426a90f1fdc0eb548581d25112a41c7f703a9520612890d0a8ff03bc97e547d8112431200ac015003201f2009c013002e01f2a3dc33d0dd94d4e9a9810aa8f301c4039833b06fd51de39d8389239d51d6003809ea8e7010c1f79216a8e30cf4104546f87e643ec21386950ba151b61a491fca68704c49a1546b81fe12cc0b8546986924362a33c08b011a1942a32c02d03ae1fdc3fc87d90a3a000c0835463858202ba9ecc24527b151863fc81cca8bf1204058545d857a02baa03c02d280d516e06c90c0a8b300cc06f807ca8af0f2c989532181d605fc990545589b2046aa29c0eb06620412a04c23528114bfe22792fea8a320ec1b9544f805e04bc01f84452545513609580ed1ac6046268ec135020e3474286544b84760d6c1b95449885a10bc03a80210181511e11881e103f14aa69548106a7fb034c9fe42c78cca11ea048c091058e0302a22c18b2887073c8818106a883111c246922ea87f0b2c113801f018150f6018843d22bd50ee04280ae907b20f46e181771b9d50e626c8cc8a86f2f042ed8bc2a86b023c8994a2d945a28aaa19c481172d50c6022806305c60c2aa17cb65285b0f74592542ba716341c6aa8333193950a60638c86a84b1a9c67d4af58b6e2bd2a10c32f02660412a0fc129281703a408c540986b20dca8a2c5e1179936868a28da11a31003600681f4a80f457ca00c7dd020d4b862c9859925c14ca603c9328a7ef038c9fac14503b94f760d682e2a7174e2c650832d192d4e2e19783311a154b4e06f81dca57f16542c98257257e185a036c67100da1d9a961c38125860e1a8a2c23d046e34127ddcfbb031205dc6494fbb994205cc66c4dad8dce133a6b4c97119c532b63ee810898d3) (ReplayFast.packedGroup 6 0x1134268526b822201f210dd61f075e0f749b5821b113e23e484f926b2c2f585c506561f8aca0ebc1ee87032c561a14b0f9126ac570ebc9b5821b173d589634e928083ef07840fb562184f60f4ab0bc1591779561e133869105f20b6a448d17f1202211444884a7224e18a63148538a7ff193c16e536b8e061bbcb02421b8ed21c7c10d86f127fe585cac385730f3a4dac1e5918d14d94dae38f876927fe561c2b9879d2c2e086c37983dd062a4dac52986710ec158662f08c4eab0f561c1e5961727fe086c37983dd062a4dac2a88a6aab0f585c9ff821b0de60f7418a936b0aa22b9a9ffc21b0de21b2c1d787030cc6585cb10961907961d4c1ee89c514da164cac3862b0c524ffc85a8a68ab0f0c549728a4f07ba211c89388f904b2427cac3926b02b229a2b10d617075e58641e5870307ba29944e28685224e23e484f926b02b258845345619ac2e086c37987032c325892b14c6f315cd4ffe25984672be5086e1d783dd062a1c0cae488a7105245b4252821b06da0cdc39381030a02133210dc3dd062a086cb0b962926d70ebc9b583cb138a29c49ff8a68a6d70ebc5768ae526d6107ab14c21b0ed21c7c2a896238f3a462a10dd51f2c2e086cb11962507962714b13c54514d158961d783dd062a2b9444f936b93a223e40ac936aac470ebcb10c3dd113e587e47c909f2c3b49acb0dc153214d58661d7831525ca2a14529806d2b95086eb0b8ae7079629aa0fbc811100e086c90381f6ac2f0ebca88d6172a214ffe0ac93ff083d585e8bf8901113d58563159126ac230974b0856138d0a449ab02c31507ba54543ae96052c0d584633c884685370a2c14d865093af0f74afe939513ad23be34388eeac1f3aac0c88ee0880f19ac89c8029080e11cab06c26b0605582e3bc8798ac130eec5015607aa2a48cab02c8eb0c5642dc889527f8d3a49fab01c64305b955f62f4957c95bf297c84b8adeac0301c41834bf38cf21a145f955ff808e01140e2486187c24a92008c861002157f61db9510abe70f7418a854102a657cc3b755fb84ba211aafcc217108220bc1b041d380e602e605c920083a3074402a81d2abef44848f9553d84de54f2afac14102494df62f4937d26fd4ee61e390fd0c7a4ee2af9d0a1072957c6125822aabdf1bf48ab50b3a16644c2af6c679226157aea7881708da70edc12e86590da522a60f9928f11520ce2af4c3130dfa4b961ef868704c24b92194c5a506521c92af3c64f05bd567e22a959eabcb199c15755e38cbe5322af0c40707f5577e342876aabbb427c1c945bd8cfe16f2aedc261072557662f48c2ea87f091ca1f55d7a0da41bc39090468e331c6437655d58cc61e148c0434186821bb2ae9d091102545963b291650ecd1ca62ec8728aba3037c99855cf82d65502973c68f0d8145b63a692e6897f45b425f8540ab5b56b4ae155cd848a089aae5c7570d22435aae4c8412b914b9e97386d7137e45fcae4c8fb27494b9e31792e6a30b461429c55c78d224552050c081018a0282a96c6912a5957161238302ab571d5434d9154ab270f44823531780ea4c5a85ac15921691306ad583ac897f12fc26095930ca1570e332956ca06f15e481b55c18ef20712adbc3c72b6d5606a789580ab7f064c6f255bda5824cc2addc3e523f54e6e381939aab731a4c2e7527f8ce201b493f55b787ca54eaadac06300514f9e0b993e6ab671994ad8c46108f156be2c6868108aa18caad6d45b091d56ae13583d68da71b4c1c955a9a9da1bb2a9cc5db2a7154f6111953c87530eb41d4831b07ad569e221851cab4b0c6caa055a38e26173aad0c6df0e89567e3448632ab3b07bc142559b8092012c2eb480f8c9e0aba10cc219101e1fa2accc7f102bd565e05895959162073a3e0c083019a05d43e053e781d604c49f3557b8b1a55ea8d4c025004e46a2ac9c27304de00a2ac8c46d08d653b4014958f83f60d3aac6d13908e5562e25c86ecab13009c2038eb8ab0f1a742338650ab0b02240b8558381aa358aac0d30902e11b4632c81f30bd24e042d286d11b5d55fe32a85e90d5155f69bf9383a7061aa2abdc70b137d45d635591750b7555e62ec9272aa670c74a9955778d261c5c2e855758a3a4d32a99c2692a6555ce31d864f056555c6137822303d955be01b8033055555b622e84788da71b4c31950d58cca4352946c703251955ae38d899caad301dc0388302aacf094c181556586220cdaab1c26b06360f141d5524b878a492a628c4550a71311e62385dd18a131562f48c54aac311bc2388650a70319549c0555f84aa0c2aaaec6550bd24dfc9c186aaaab718d43218472aab319bc8b3555787fa4dfaaa8c3fd08e55386a7083aa9d2f3a5c0c595508cfb19f435555558e261742704ce091f15554e1f1953a9eb73d140c08df09c1338240ba8f5aaaa33a5c0bf8f449f5f3ebc0c5818f1ba13a5e74b81791d49553e2ec81ef0b5d55361248226a2eb083c8ba5543a1e20b6c171824d2a85552e12a830c988b17846225549812e022423c55478dd60e7c2a0514188ea11e401c9138a12b45042d790950b655516171954381ba0c3275cc5b31d720812aa0c27107c60eb2a9fc6670d8520c61b082c3103620c2921c269248554f634b82db27261742a9dc27121f954e632d86f50b4954de230912aaa6b4b0c1a7553383f607b2a98c5e925ae)) (q (ReplayFast.packedGroup 6 0x494a30fd24b0376558a287c3f10a922f2a1f8c5470dad0dc60fb958d1796283c3178be907761bbc4ca8991062a1c0cac98a7707e22f8c32b875d11e623c447588b9114e42dc8cf9653115618ac30f88d10a1e1aac39287230882035c1b8836f27f5187e317871f07e21e5c86b43f183ee283c3178be90dde56345e5959314ee0eec18a838b0e061c7c1f883812afe2bcc1e8861f1aaa355c558952d05f24c540f78335105220b447888e5221e1c949c88bd487e307dc507862f17d21bbcac68bcb2b2629dc1dd965511d642dc8cf8ab105f21a4447888a711e6220c33383150ea21c0c8518bd50d82162c32d93930bb226fc23087250e46168c1f88bbeacab443c8518bd4ab270eec32f875d11d642dcb2a558d83ee283c317854917d1435e0fb8be9141e0eec1c5957f2b2523462ec927313ad18be0fb88d10c5e435c421888307161c7c8b283cd14ee283c5e58997132619bc8c5879d2b1a2f54378865d0a8a2efc853846108f24be4239939307fa1a2c2d185dd17b9435e0fb88d114ee097450783b71156054c0ac90a7177d234686b8841114e20a446881f70c5e2f2c18a870328ae55fc57986f3066e1c9c08185010a0a13342588bb0a1af07dc468919f1562283c338806d0c5e2f2c38f91810f3a1a4486b93898a8a2efa468c671075e1d9a317c1f72a3e2f8c4cb8993141e0c543a8838b0e0618bc53b96551086210444188d117aa19a4a72938907994e1e84e840f270d595612e83b71156594e0ac86d68c5f07dca8f8be3062a1d44381867128ae1d9cabf8af3075e1bcc31788431082220c41488a711a20cd4b188bd503de1764892462f83ee515c57986710ece0ebcabf951f17c618bc36bc551177d18be0fb8a0f062a1d443818159115618bcb298bd50dae129c2aa8bb0aca71bcc381952911c623744418827119e4dfc19b84a52ca30ff4b27c10309a1564e1c09592ab1b198ca879389a13a103c9c481ff096e5632b26d1030215591e33286c28c3f0f6c0fb86ef062a1c0cb238af3233e45dc420865b0c3e229c5ea84a5246d592e0749406ac9344949ec85d08daf1bcc36b88cf105a237419a954f0e49591e1da8af2ab8f1d64ae350d78eae435aac4c66b2b1143563ab90d4a8bb0324a2e56458e0e584ab21c593249916f638285bca51f197494756418b0a4f1aa38c1e728e14d660209358a41b1bc490654d78096535ab1fc0730c3536be32e928f03e636bab1ac6650d7d57e62fd918eaa3354648c755579106555a4d2c9a511b957ce2ee8c48ab730c54afc919eaaff0db457955258e2e56e29d1c88d112626fc8bf862f07254e7e33286bd299a1b0a9c2c3b513a14dae350879ea47f1c5c91f95b889bf010c01f84dea5d71954968c5e927564e8c935c67b09261aa2903c4931729467e18a919e946f162c96893aa93af2f542f48be2913f03a4975453784c20e32257c67b092655fa10dd51f1735080641795c883ef227c0fb8201062a1c0c1ee88fb105e0d9447c909f043612bc2b9951f29ca154429b95fd124a29a45388a3714d914de4888a01141228dc50244af8e3e07dc3b4821b22c9080610d931303ef07dc9b59635077627140fb936b076a0eec37788fb114e23f4441821b0e060c543a889d1214628142c5865b137e12944688a09095e280429b8200895f4dac1dd8751062a1c0c47d821b114e0ed44e890a3140a23f444188d114121bbc2c589bf094a196caf9820193960be41004363894e2e9a131c269044907de47c83dd062a098c5d781f7177a585c253928a83ef07dc47c909f141a57f453a83630de2428c5e943638aa2098c5d788f9213e2834afe8a7503ee23ec45387690e061c7c5e487990a0a1c8c2ec90a317a64eac2ee8be117b6199c9cf426391f2427c50695fd14ea07dc47e88b904360f7418a85612c2e23bc1ca8aaf04b2189431589d717a61bc447c909f141a57f453a85612c2e23bc5578bbd13160c5438183dd0a8a23ec4178365043623f445c81f7072a0964312862b13ae2f4c5e4851504c6099431784b1064e220c3a88363137e0dbc25684af0f52201c0fa85a907fa132a4ebd26b270a0be45f04363914e20bc38183610e4a083c2ec927317a6481ca988bdb2ad62f820fbc8f9213e275c47d88a7105e0f74381831515e228341b686f32a4a0d8c1b0823703ed4a2e84f913d251558f69398c32a7bb06bc9ee563ba0ae15e47d153db8cce1a449ed562f8a6a58bab1cc68f091d58de24986acaadf19e4354420184ce1a448f08673055a080415880a92ade45b4280872329a71764a7e53a98eae165434b90d6a7271b0423985d9275148de8c7840f0bb248dc26552798d1e49e20aac12f02a94dde24b848286cb010401f8364a4d749cc9c99384946f0f7420f88fb114e23f44418703062a1d442c586f126ee54c451b937f275626fc06b837106de10f42538384a2db132c266840b24d507de47d88a70e4e20a41d992e5066a45b419b81f709ae1fac46c486182b2534a29bc3150ea2218447788fd0a6e23ea945d28b0a7122d640088b4ac674e443414537937e14dcb1955f384c258cc22995f2ac6b0ee49b548d1914e23421f8c37107e2129c9f456338ea21a1c130863291a3162c37888d12c5558c63799524ac5f1d4412e86590c6558b62498482ac574dfc9d583fd0a02132a9d5c6f1275549fe3a9927eac3f) (q (ReplayFast.packedGroup 6 0x1d9c3cc4c6b806e291c31f86371b62505c39d814f12ab2c5c3604935a34255023e5c9551382085c49a40378b32164c68d824f040e01b463583470b2a42fc01b8a470c921ba43e5879b1b623624699968107562f742db8d9f009646823e5c7cb2dcf315c5f147cb8b32164c68d824f040e01b4635834b148e1b9c6d887cb0f2d346e68d96d12a1e5b9ab7bc06d14ed5b9e68d86e70f2e1cec26556d18dce134426583491b2b1cec1c04d1b948e164c6d88d951a364afe2cf8bd4a3635b445f151a182c6059c8994be79b2e2fa2287c50f17cd45c64eb8ab0948f095c95f873922e2323c1bf91a1148e0d2c8d8568196e25a045f451b18c6e1d8c6c482b38c9218dc5f496e7141e0acc1e18a76948f4afc12b9171191e25fcb66913b148e1b9c3e551a1a2e225fcb668257191e44ec95f86e7148e0dfc1a487caa2e34afc39c873d23421b6c31f86470dce165402380450096270424784ff134245c44d351a1a3624afc306873904ae1b6cb7b899323415bde95f8739148e1cf42c349d793ae2cc28d8d2bf0e7218fcb234a4797964afc39c873d04ae5bcc1bf91b1148d5bd65b883db16615bce3738147099946c695f87390c7e164c31b85952de6482436185930b2a482495f837d0c6e038c4cb91b0ade701d499856f181c25bbe00990c09a1b34340c3817519255bb612a92e2add7164c2cc96c0add3191c31b8478903f264c4cb8a0f2c82207ab73c9970c921ba451c83ab2d022dc24d2c63f04a62692b72c5930b2a095c2278616ab6b318c675827f19cd46de2cc859700d701acada4d0da36e3252632cd391a0e09fc6324ca39a1a35641988ca2adc708fc06982f2adc30abc1e956df8af23662b6ec5950b2e13b421556db891a170258ac5930b2a2c342ed8b14adb3164c2ca8a450bb628f25fcc6770cf62fe2b6bc0d900f95b56a2d82dcada70c4c1da8334ada32bcc6358c570b262f542ca8a7703e6346430887391a355b3e0f98a76ad9b164c2ca96cb80ea01cc30a4c458b2a311262bc5930b2a2f542ed8bdc989b2ac41738a76988b31142f485db18ad31162c98595188a31326a6c6a71a995b2636d87410e8a15fc3cd56c78b26166414b96c1849a081aa12ccff284a33aa624c5931892165462986db2d815b162c291cea68b001c9a256c38e8611448ac543581ee50d2b60c74117be17746d856bf8e8634c6228861480df01bc69856bd86220d82b5dc4610cca11cab5cd6b91ea2060c70056b982f2063c6f756b7ad6e3acc0c78dd8ad6f062cb5b556781c6559a2ded16f226a16f2b5bc1951c015ad655182e714d1130626083a69f173b240c58f8aad6719b42fe85aead6315e42bb9086ad5f146439f56ad8f1e4602b55c34906fd5aa6306860f00f95a9e347804b008a5a9622e848eacb31a14b2c56a38d261c5cacd56a18bfe568ab4fc3c12d25520601b9480ad3b19cc8b3569b88b214e2acbc1870102565aa59c04b29655a6622e83f3091d21861898860a4ab0edc92a511391f2427c47d882911fa2054441865d04ba0c4c1d886f903e64a3c8898285066a59dc19c85a9087e09048dd5615877209741ef928b8d0e23d270ec381209d20fe1dd883e9123061c70e4395894e2244945839511f25852628c4a718a15a5e366875ca2371c2c88d55a98eae191c23695a8ab731c34adc48bb8b16196c45d910e8f631ec41c952e38b2a164c30b48f591ea5a5c36692e2ad2f449c36488f4ad2b0f749e156938cae1d72422c8ff108a0c549d2c70927495a4636683928ba3175c2e883f72a555a3e1288206ad1b0c8413a83ac9113519c055440988121342314d0911112129c3149130a2371a0488d52658ebe4994355560788d60feaac5c089005154563ab958a8dab1b54365862b0c3a1ec41c64609aa2a581c304875cad1700dc01a8352a18709ac1e290c2ad1317a42ee8bd6ad0f1e2c5c656858d1a456a450c701082a1a0445051118e024442886c58b22194a0e3339282ad07169413e86aa84f3079413c56818776283ab3fc64f08e559f6818859f1fa9571606e82cb2b89143e2878b30acf707dc58f4b1987be2c62599cb3303ee2dca450c5dd11412c661f08b18acf305ac85256778512033c14246418c82128ab3acb8103ee2d1a886c65d2219457609b81d722ba0dca95ec6fd2bde4af49d54a99a2421dc2546ca8d07ba2a62acfc2612b3d59ce30b86c4ace345fc480914eacdf201441c566d8e122cb2b35c6790ee159a62ed8c4eac0b1c24b0256678d224352b32c16b2ac5598e33295c6a5af1bf496b95ee989717842ed8c4aa127148c3a145f7a12617dab30c7150e89597e071830cacbb120479f565ba7221c8ab2cc6fd0ed5595e1d7950eacab007c0118170aca71b0436286630f314cd63f3880d2669564e04080aeab1b0a7497c557f889a00e402280dd18454e4e0a290dea4a7038418649a58cca1b02472cdf3032a3a9a287c37116e2143c9b88bbe8a1f143c5f4837116e223945ea8669134a2bcc86bc3c70ecd26964728bd50a1e2fa4381831106da1bcca87918f213a0ebc2ec81ef134a1c924ebc21717b92396507850f17d20dc45b888e52afe2bcc18889d72a3e15145e54d578d6a519a4ebc6f10b36275c6ab8a771b5f0f249894d57877a36ba472c50f17d20dc45b888d1878e543a416c6652a821ba48c395c68a1f143c507462f84e2) (ReplayFast.packedGroup 6 0x5b0c3a046bf8b2a166412382288bbf24d4024863f0c920f8c8cb893485df0bbc2ef881f128606ac09183af0aa618fc32485930b2a16645ea8b710cb61bd418a86bf05ba08a41b5822f1a92322c4a2922d0d42021440e4945928a143a35fc2ef0bbe070c35f4945806e5b2240fc2ef0dd200dc40f89450c9218fc8f089358dd224d22efc9430bbe2f2c523c549141d2516b458944928706ac5f4481f864e06ac09182ef103e250c0a983270356048c32486e9075a0f424a1c3270c9218fc17791e10356048c01b8595103e0b6c16f8cdb217e00d4651481f87c60f4201ac0350b32165c04780f100511f2e1cd83d08d7f18fc32482db06d6363a2efc5d9006e1b6c2878c570e821e4c5f142ef8aa62ac20dec7d305dd06ae091806d0bbe0f1c4a181ab07d631341828d3e8357143c4a187cb0246177c1e3806d075e00dc36d85930b2a2f745ea8a77141e2dc45f1870d0bb6097418a838d108645ec89b820f06ba06ac3708741103e1d120d5c0370c7e192416d82dd28b606dc0de81ab18be1afc0ba8cb68f971f2c4a1c63723021e3428747cb806e1f2cb738d668f97048c2ef83c7006e35641f596f70f96164c2ca8611191e5b3439b878f1aca0774a068bca8f9700dc4a1836b0f95250e01b86db1ace31243a08c448f9701b436d863f0c92164c2ca85992d1e184490591592daa3192370d6cd2a95177e09183af15e610ae31b91810b3201b42c9820b0dce0c445ea850f14ee0b4c37c865d0f1a2f8c62b8d1911521cdc08184cc86d716542cc824b0451048e2a987cb0dc2048c6b742d395e65b3c5ea41238246070465e413d8fea0732091c123006e355437485930b2a166401f835d025a348c114822d05a642f485f822f0496320469e834f1b0a03244a18b0d162a177c6bf4123806e35542ca8599064e0da40918d23045208b416990bd217e01dc1258c811a7a50ac6c2813d21be336209ec08518ae2072091c0371aaa0dac19385930b320d7465e8123148e01dc09e82092715048e19380371aaa164c2ca85990b2e03bc9c592850412361403d85b71af2048c2154a478366069c0de8cd919e63204063943b0e921fd40e681131f75275e5798be90782283a370c5530dc22ac24d2c6770d551b8650786490dd21b845b883e307491b861c583b72dee5a0235fccd1196a0d7466a45538b2a166415b822d0aa60fac8b88d248aa70adc37085530b2a166411680370db6265c4c9850f13ae3344507817919d2038c35f9569060a5aa40ee87410b0a1d12370c997132646822a9c2b70b2a45c42ca8599056e08b4692855307360ebc37086bf0b2a2f74287859317aa0adc2cc822d1a3e18fc31b8c4d0f1a2fa488788f322f61a0c2ec86c08dc316542cc82b7045a347c31f86370d7e1b0c62646bf8c8e1b9c0368be9141e151c2fcc541177d154e32486e90b32165c1d5816702c6265c4c98028806f291c31f85f9006e147c8ad82b28a3f148c8f142b38d7e36c201bc5f90ae60acc52386db0dce1ba43708595006e0e0438f87930e76255426689a508fe154c8f6858317ba111469789a1136628d406a851f093926962fc85550b2a2f74523859512aa165c21482b31a5e2ec44d28d9d09b2220466449a58b262f542ed8be292ab01e403d837e806f31ac2fc8a47006e25541bd837d0e762692626cc4d17c5269601b80390c8e1b9c31b840b099a043c4d291b7014a11e24d2c99700f9255601c86e725821e5c4aa89a5070e01948b64c6b8bf2143c31b96ac97cf21fc26645f98bf201b48c58be707021e348d84c53986a176c61e4be78bf2543c8c586e70692133439d850e9383052c1bf8073266126ce4d98d989343268467c45f98bf22fa24dac47f0b8117e6523863f0c6e17e44da86bd0e761e624dac0370bf211341598a470db61ba437085950f3636c435f851923da2f9c61c8c530a925b622fcca470bf236c48f186bf134a5bcc1c346bf988a164c2ca8bdf2be6314a2fcc6bf148e00dc31f86370f3617e422386c111af094c32386e70c6e11e426680e121e9111646b84450886368a46bd2c51b5517e62fc87cb8b2a2f722fcc7990e3e1e6c35f82b3148e34bc3e589b30d420acc52385f91b4200dc31f86370d82235c21b80430566291c99489a1027215ec06a8513136a1ee246bc03911ae31b44d049b39b4a16dc69549a7829644124d0cce90b6e33fa3e5ca470f321c7c3cd86bf006e00e43e586a10c7e18dc3608d9911ae31b467c47cb881600da35fc2b3148e1b6c31f86e70c9216540338047008a012c4e089b717ce1afc3cd84ff2d4e269c4d084150a8634a44d987cb214e06ec1714be7adf236c22fcc6db0dd200dc5f3844d0dc21654127814f070e14648f68c6b0566291c6d88d330bf2367a635c24f0d7e2f9e6349404916b051cb5546bf829e1cec1c345f98b6e2f72159c5950b324f8a01bc0372da20aca01bc037148e18fc31b86bc856700dc52386db0c7e18dc68d82b30d7e1cfcb798b16856731ac01b86490dd2164c31b850f0f1a36b40a38c6905660dfc12990d9055a0eac5f38d75257e342a159cdad18d200dc287878d0e3e31ac3508a470b2a1664193837b045236841598d751a16348c21f859f288e22d42fc4dad9b5a346e01b8a471a3625560a7863f0c6e148c4aa4d1b806e291c31f86371a361af2b7ccd330b6e367a68dc6370e76))))) (q (q (q (ReplayFast.packedGroup 6 0x18dca1286c117bd28fe1278c69280a011401c86470c6e11340a796d708f1147e24f851f1a01285e67d8cff0886165406b84a310da1f6c0839307024e04cc65b807d19de5b7412489a1147d27366a68db090bf191c31b93c88a3f06b4646449f961a127c42f851f1399284e32a957c8a3f2c3432386371426051423c80df03ba2f9c50981450b2a11fc2e085930b062fc450b86db0b261654602851e97e3160c31b864708f2037c31f8915273d2f9e50984c90b2a11fc2e0863f0c6e113c50a8be712e24ca42c186bc97cf01d436d8c652381284e3738a130999285e3088971142b36942408d9c942716043238637263211e2508c129113d27362ca847f0b8233e42408cfa90bf127c586885f139a33e402586e719f621fc67e84412dd2133451c857519b633324e6cb0d17e2191c31f80ad091e2c3450889cd18ae2c3422785930b2a185448b8647279644ea4e6c0ad0c7e192412a824b1a8634a416e82bd13992846056863f0c8e164c31b859517ce05145f8848f1b3a284c50885db0bba285450b86bd1a0e1b025f3c0ad0c7e191c5f3848f1b3a5ba406f863f0b2618dc2ca8c57142628442ed85dd142a285c68286bc97cf1b9c5f34bf18b2a2fc268dc1292c9534660a684cc9a0f038c682c79303b9217e24f8647082218fc056848f13f9127e586849f10be333467d80cb02fe32542648cfd0aea110466d8cf90902127443587492961336e06585950b8211fc3db485f90be5ba2651cdb11a9a369a640c06503b9315e01c86e700ee0194038814d18ad31262a2894490bf2c342ca885f17e317042b590fa90bf2c3424f885f17e2366466e80cb02fe329c2648d9b088215d43dbc49d0f6e21aa5f8c49f161a037c6248581239d2fae5f88beb0a8e2fd2624c85f01be31240658435035232040ee8573093a21b443587e70e9252c4a2f8ce1196a001ca2a4c8180721b9c03b806518af45b462b4bf18a9215145f84c578dce102c2668145002a044a42fc85f1893337c0bf8ca9028a4b4c2c18da690bf165423f85c101be00f4065848119ba06140bf8d79194e13240a28d9b0aea102c42f871f189236743908d9f18ae3572624c63f0b2618dc2ca86112dda43e40ee485f9b3611040a280df0b2616546248d9d1902357409d8513110a217c25186a10c2a08bc128915f005e343a640c257002a51b2624c0df0db61764624873f18cb1d1462bc583266131265e385831b3d24d602380f71269127e0d18c49007a191c2c986370b2a325467d80cb18ae21fc0da90ed19f232dc23c9549032e120409480e919e602ac6758c6510da127c35094251a0231ae39b861098cb00b42c985990fb61474084822f04720c9c1048ce698af5014624cb0d007218dc26480f103463124aa49132989333ec67e80ad0c7e191c023804b17fa32dc247910119f10276976809c988b13646b14c05a412424a5fec6db0dce011c02584fe962b513c9a5481d857e2072586c6470c6e11ca585c0ef2265275e2ee8c32934b043c8994993864e22024a2cbfd143a15246024035808a00d24a1c7490fea075249ac5990b2e00ccac548e1848e0b2c89f481f89d614ba386c8dd0e451b863fb87d929f11b56040809c8cef052c90145f981aa073a2c4c041046e1eca2a9c3752cde07d2215c6e92d8e0d44970436b81d247c2169c29d06090ace151945a8503095435d861483570a0495d415787ba2a4a091c5dd02ad00de15981ab02460f6455882d3006d0bbe022804905c50b4e31f86490b2a42fc97082da806f0dac0d589d71662048c32485930c6e16542cc803706b20bbc6858d2316160b4a177c1ab05de0dac1e8403786d606ac4eb82ef006e0f446aa42ef85660bbc55842b39662048c1ec86490dd20f6c5b8899713260aca0d5cb3102460f6401b86490dd25a2c0d583db16e2265c159d1a1075906ae558836b02460f6431f86490b2a06ac85f82db05c65bac17c82f505ee01141598797128a1cdc647913b282d06ae21580370dd20d3c1d7836b0b262fa45ea865b0dea154c17282f917c606ac89796928aa7048c1ec80370dd2265c1a9968b0c7e19242cc859705be02ec0878028885700dc3748353069e0dac09183d90c7e192421580490d7e0b7c01a83ad07a510ae01b86e906a60d3c1b5812307b218fc32482db05c601142a9436b9662048c1ec80370db618fc32486e90b261664036842b0cee2dc41ed85f92d16265c2878ab10e820dacb4782db05c60d4c37080dd0b1117e62cc806d0b26082c0918b31085617e233bc59900da164c09183d908564ee41058b310bf300dc36d850f05a61d042ec881e885717e433b842b078e2dc2215caf30bf219dc1d7842b166119de09183d90c921ba41d28b708bf31b540918b3107b601b41ec80370c7e192437485930b2a2f745ea8ab114ee143c386865d04ba1e345f1954318ae19dc1a783af141e17e4455884322f622e48ba45f98c8e1b9c0a981590bf1207e6838d1906b20dac68246d5966201b453b8af3076210aa2c4c6db0e821d0c0a496a88aa700d447083d282472cc42a98ab102460bbe4c985de835716545ee8c571349048e2ca8bdd0e1a164c5ea81ab17d21bd432d874b05de0b9409183af0b122dc418a910f11e623c447588b9137e42dc36a838d04ba29dc17c8be318ae1aaa159c0370b26165440f86110565207e36d85930b2a) (ReplayFast.packedGroup 6 0x18fc31b86c127ae038417f807c8f6b048c586859519921ed46b184d521f5082658682f3088a048ca0180390dce164c2cc859700ee0194038812722da1334086888123fa29041048029010e14444bf8ce313372684645497f8db61d14222812312e21a8445489a1190e322463e872118d922a66708cdf085631b2288c123038e2c3401c886f0a2205e46708ccf162a32d2288c17908550bce0918b0d280600e436d86490dd2164c2cc85970bb2113ca02810305e601dc0328111021a051c64792e3147200a48d980a70f1a1e4c1eb83ab16ca29ac5018ae717922f041dd83130cbe1be445442f3961a501409194030b2a0bcc09c85110096170487d8a3908fe13544358cdf02f2358c27c8cc290d7110424e91a30a19144609182f302722c342279405280614446cc844110d6019c117824b04a228e46948d0f19ba01040178179275914461798593161a113ca0281232806071c36d86e70b2a14444bf92e30c2a21ac66f8935147213fc66184d916aa268a4bfc437008604e4033822f04a2095451c8cd3199e00bc9fe451185e6048ca02940302f21442435c5930b2a4b8c30a871f0d4231b2288c153086e010c09181390b26165c586844f007216542cc851110d64b8c30a871f0d4228fc02380ef29de44ea435c22f04a221c46884511886e048c09c886b0d421444251486b886e04e42c985950c221c7c289899f26990bce2c98b0d089e50140919403038e16546d1897f147233840bc886b1b36010c21a82f30c2a482411782511376345c438c02f275921ae0918179161a165487d84d51ac613e466342f38d422c34a028123038e500c227897f147233846d18647086a128c43588710e922094a588c8901b2516c89d94cd04f608bc1798d4692ff368c0338045009625fcb5392e31912366c240899b16ab1e4c2c34a3f98da337c6cc8c451985285e09c812b198d273e3538c7b0902350a4dec043008234a24ddc139026e35924d0c03d02462c342ca8993039e0adc3fa87fb0e924b2423f85c11342457c0178d112962343a4d0c22f227e36824c9d595287524a606a942890bf31bc6538ca9103f12049ab4803805a00bc64b47b599c6369466495830a3f36aca1c8d9c88573384671872119a9048e28f842b0245127e1ad92a88857127c42f842b0dce346224fc85f028a10ae2c181dc859f03b40aa41238a3e127c5868c750246113c14082cf0e725b92140c5930b2a0a02167cb0d0a3e127c63a82cf0246113c373842b25c61cdc266442b99de33ac11f8cfb01ae3254099802d0b2e113c02280390c8e18dc2cc824b04a233a467393ed008210ac67e8479010e00a407381090fba1f7c8af952321da0d74b6e8cb688571404a0242cf8b2e048c02280390c8e18dc2cc84c919fa33ec23c844101b2021c01480e701de04340878cb722764a14097822f04ae092c12a8ce719de33a4675802f06ba035c9ac412399fe048c673823d005e011401c85950b3233ec221842b099233f41678ceb284a301406b87b51006542465b80ef2266021cada93e319d2264c95d47b581ae21b42648cfd0aea128a167c42b099233f467d8cff008a00e436d85950b32165c4708ce9059e03446318087005203bc65b87b519de1d14390835d16aa5b6c4d047b5885601142cb8599007233ec16780d118c6021c01480ef196e132467e88e101ba1b6c373859504a643d42238cf9134213fc26c8ba8859f048c67388e119d2037421584c919fa00d467f8cfb088608f401780450072192437485990b2e1ed463180870052039c0778cb7025e4d641af835d19ea33bc1678253028e22d458b8b0f06160eac3c492d88f6b33a402084c919fa33fc67d844319ce08f4017881f22be22143da8cef0aea53ea3daccff0886339c11e8ce9008200bc40f87b51022026c0f0864904a643d42238cf9269e0adc45a93d10605207e2648cfd027633bc12985f7881643d2215ccff19f6110c64a842b18c603442fb881f026604d4677957f19f9207e0918ce711c233a40208cff047a00bc01c87b30fb2207c97a8ccc903f238467480450b32165c0479435005232dc073935906be06dc67a45f799f610ac63180d1192a33fc221812319ce08f402280390c7e192431b94250d8256d415789290bee50d465b81951a3517de6318d0d139110ae64a8045007218fc31b85990b2e0364043802901ce10ac0938133025204d46778cb719fa50d4226957f0e76333467594250d8205fc50b8573103d10ae67d81230856035c67588e119d201142cb85990072021c0148c9519ce1b9c37481bf196e0404ac681b719e60d5467a8333032e0d7c4e7442b99fe048c673823d005e33ec221842b0a3a21b43d987d9008a165c2cc8039010e00a40738c950c7e164c31b8595280a501c08493ed28b61cecabf806d17ce50943608c470a92128a215c6e7008600fc67c8cb7088e5b74266412399fe011401c863f0c8e164c31b85950b32165c67d8443147e33bc1218bf1192a10ac016813319d65094360847901ae0364043802901ce301467e85f70e3e315ca0389bd024626ea62bc19728b60a8c67945f7889a33ec67580d7284a33fc22180390b2a2f9c28c852921f601f467c8245008626842fb4c0599de33fc36d85010e421d145f34bf1947e33bc67f86db0c8e164c31b8599099233f43a2872117ce4ae423c4be78c7e)) (q (ReplayFast.packedGroup 6 0xd2140c0cd26864a74222410b961a00d426481230bce042c2bc8ca88217179c091857902462c3428f89290262179c085958d0b32164c95c8035089a34446438cdf007a369c43f82812dbe369411e84390855147e09181310bce042cac680e1161a147c01a844d099200e437386e9008a021c470913301ce04040a196dd00fa26f4b6f822f04aa17dca038435087236922fbc1230262147c5868035008a00e4043913301ce041c3ef883b2afe16642c992b901aa1ee468883311ac1179e085958d161a00d4264812300721b9c37485e7125201140439133037e04022f3c10b2b1a2c3428f80350992048c2f38ca9192617dc63787b50faa1d2443987f5039e017424e8cdb0902329a3dacb0d006a13242ca94b1259226d465345f78b32164c95c8b0d006a13242f38c971952042cac688030a3e113409180390dce1ba4022808711c255fc8998c99193a04040208231026e5b7465384352ae9179e586851f024600e42f38045010e44cc07394428bcf042cac680e10b32164c95c8b0d0a3e00d422681230072179c611889f0bee1ed465a85990b264ae458680350992038401c844d1846042cac6942319be1ba41a9863f0c8e16540a196dd00fa123c12a824719a23374671848115e91ed607594428bef048c0988b0d006a113463e8c73190e31dc638823b2dba321402184350855179e0918131008e012c43785f7024633046388435103d042e07085990b264ae4586851f006a11342648123007218fc32386e906aa179c085957f184624a4023804b091e1ed4437889f198231c465c8cbd09020ccc49d489f824617de09885f7260d21be0918929290a330a3dac6470c7e012c2478047024604c4586803509921ba41aa85952dbe1ed46888d7d19860ccc44f893f082a24ea3dac5790245042e09187b50af2042a35fc43522bd042e09185e7026216642c992b9161a00d4264942b0a3e042c3ef883b0f721f74401844d1ac2344411d8da710fe0a0435f89bd1b32369442fc43922bd1ee6091805701aa24a46b088e106e634ac1ac81c31b191ed658680350bce147c09181310b32164c95c84c92856042c3ec87f703a117de3ec94868bcf2c3401a84c90b32164c95c880301c2147c2268123007232a42bc80d50bce011c0a196dd184601f46538c9d045e010c21a81372759179e0918b0d006a132465480d50af216642c992b9192e147c64885e72856327435f823b19320d748ae45e7824604ac5868035099232a42bc80e10a3e113401c957f1846012c653843510bd147e58680350992048c62e806f2b1a147c0c88ca08a3f062c091406f961a00d4264806f024514469a2809e888b05d4a47442b82e60e16075940685e715dc0e7420984ae44ea01ad6e902462c3401c86e7006a030c06a80d3125235140228087226602ac6be8191041213346d280450072021c89986db021a102c4d188d70e8a25c2104d40504aa043489d40358dce00d4266406f82f2062c649403b831632a201ac2f3024618fc323806f006a24d451c804b17fa123c104803b1916147c50a89988077012c49a8a17088a500c1c2842b007621cc44384a31b46366466184d90a1900ee01d85930a2217742f3890700c1144601d85930b2a26e448485ef00c110ae2c985950bd217844dc4385809624d450b844528060e1443988870a26368c6448d9b090212721c2c6470c7e012c2478049007624d450b84450c6e16541c286c116120184482890b1212273c4d94385926a285c2c98599257256346d08061032200bc685420997fa012c02485930b2a247c48e89191a5e26cc28f85dd0bb631b2037c209161a0bcc2228123280601bc6348511146a220408989a30bee28fc38f842b070a338a215c445024610ac62c899f0a26331c68b803f005e08f428e45f7824628d42229403038e2c3401c886f02f20e162ca8ce1199e32d4017823d007e0e1426a84d921f63372288c06f02460d2428881791629144631b806f18d21b9c58682f3088a048ca0180390c7e1444360825301c21ee42fb8a17008e45b22fbc63f0c6e2c3436080e104a631a409189a1115236843da80450bed1ed663b87b518f122a6129940e8f73094c2ca859919c633846678139047a1ed41148cd08f6b00bc3da451180de31a417984450246500c2ca85990a22338c6708ccf12e204e4017823d06f608a466887b580824eb2288c06f18d2082458682f30246500c01c85930b2a16642158971145a0dec1148da10f6a1ee450b89a5008a00ec28847b9808e2c2a3dacda1024600740438b110a22285c2aa81248a23111409189a110e231da215cb0d088a048c01c85990b2e36ac3da8139008e03bc4d08029010e322a037cb0d05e61114091940300721b6c2c985950b32165c3a289bb0a2210ac3dc8a3f12e2011c0778ce30052021c645899313420adc95c8d492b9a01ba3dcc1231376111431f86e90b2618dc2cc86a10d824ae41a780ab010e22a44bf899a88570bcc091842b0d4205e4454442b824605e4288812313761b6c1798745088a500c6718ce119be3354215819104862f7c66c86a7069a334c66780ab005e021c639803d0f7253ea288c12313761b6c179874504122c3422294030b2616644408113134628fc2888a4104160a8c58ac19119b128fe51f8d68934700e420589a2948305e40914a3f92e21ed24d1c01d0032) (q (ReplayFast.packedGroup 6 0x336e01994d699b300cc9fc4cd580664ec2669c03326f533460199248999f00cc9234ccd80664b7a25dc0330975332601991ea998f00cc8f34cc380664742660c033223132f60199186997300cc8464cb78066431a65ac033219932c6019908e88cb00cc2324caf806644e2654c0332295329e0199132994300cc8704c9d8066439264dc03321a100a6019802880fb00cc03e4b1d842e326a546ca8d07c20f7c58e4c7bac6231ec46d47198eaa1c6264dd11b226a591264cc22b24ce092c3a34c978b161be418888ce95332a64b4942278d361a4c1134c95825a0462649c12f09b2120443546bf80861afa62bc65f18ad17de06485f68077033401d451181da144245dc74b1175228637888a099231d3cacf4c878d1e321a317c7590c5d21161ee88448ba3190c2e84c8f8dee5a7a63ac3db2b7131163788c74801704a400549cf81d63112085c433021511a618d89ce817b11a405e4c8d846252da645c0c7287512b6256969a99130314ac94c5d89623172369c7510da5321e22e95ac8da31bcc3684c858cf64dda63ec6f126f931ee379939a98f31bcc9464c778de24e0263ac6fd2a6126660189472820b0124a18400b81d20412000c0050f86027c000800b133131ce14c92f88d7f035435f485d90ba0f0c1e08a5298e31eb484f831326e618941c64c6f8e2a4eda636c66d081e42740f781fd0672593c635c033081e12dc8a59139014e11ea634c6490759319625885190999318e31a863b091d318611991ff0bed317e1e394e498bb012c02385190e2a13fa62cc44f081e185a62bc25d07725a443ae4c4785f2516a622c17d284130161e983d7073e0d4a5fec17328a50bce09c817905e52fc62b881b9214d264e06389928dc304cc0c386e121fd217695889d0882f1f4442e80b10016105a5f3c0e928a92d560a39218962b00ac06287aa96231d6418d93bc9617105496a4b0980ea01cc30c46e38e0219ec20a85e10b7316e4371848295eb02fc34e83e3241d29063979308888b03342224a3f8876110c83e4a358caa1c0428292d0945b1c0428293aa870b1c54b5742858cb2096c173828485130ec412e831303e61be432e88f311e223ac4418815105242dc84c82852cee0a24b698339072610fc11f817b02660e1250bc1590725285601986e5230e4552494c31106da24a24e7c3c5069d273621e83fe938719cc13680a7055d26f601792a293770c7c1aa49b9825e046a05ec273017a02624dac7930d8926ce019807d184609543a049a58cc2181c2d7452d8066011c29649a38196120405a49a186b6507a4cdc6650d16180435e4999806210ec90b49898ab61e7a4bfc64f08ed25c6173952e927f0f6c8bb493b9cd60af47fa4935a30219c41e649298df249f210cc219208a0ccc76e491d842e446a485c2612169242618992e48ec7198c3c6876284330cb410c490587be2412483c68b2d412416130928a91eb0ee447a48e187be4a2246bc311102122a647e88b92add227e33c86aa8f73198c3dc4897807e346a437c7130bfe1cfa41dc1710389207e33c86570d8d0cd61b68311066900e633085b2806700cc01c84749023162c4e148039ef20ccc7cc47fd8dd613423efc6dd09a11f566e78ea902ea3a6a04ec081018a0274ac947b98f1a46023dac049008a193c32182e28c83058c19195408bef0af417645e780e601dca0a90c08a3f442c94082248a2304ac4c443958ea61d641e8421d898a1bb210cc3311dc9075e00c811283a30a741eb40598c8e18dc23d405783c2016402b8811100e225c10e944706da17d2091c709062a0e52085c3ef082d01be10c8118806b179c01a812300de04c40c581cc806b048c03787f7031601bc09187d9268600d401d93070216074449a85791985074601a81230af2337a085cc61036a317a01dc9530fb2144201ac10b0c8e18dc23c85e703a200ec0eb8da51a9200d411f8d6683af00ec085851f03ae090c1208d388a3f110c21c851f1b31075e0eb85e700de5194091403b8c6e07442f3864708f2048c037803b0f6a00d40c585f6806b01bc09180350316010c21a86408f6b042c2ca8599045e08a45844641824601bc098842b1a36338c49a8cc88bef17dc31f8637021607443608970806b00d443f8d9c807717dc01a863f0c6e042c0e886c1161a1324091803b12e236922fbc0350e76369c01a86370e76148c31f810b03a21b044e68a2f03af048c0c5806e83a300d458681d10e7a5b920e8c5e7161a00d4091806f089a164c2ca81d10c22185428c822f04a243ec2fb818b024601bc09881d728ca1fdc21a87d90f6917de0378b0d006a1324091803b1ac2344437085f683a3179c091806f026200b40858b0d006a1134264863f0b2618dc2ca86c30e6e528430b8077045e092c0e885c1137a19043ed851d0f6a10d401d8d6129f234423dac06f0246343c6ae818b29f119062f3812300de04c43fc818b03ad17de2f3812300de04c45868035099200ec0eb45e78216048c06a80d31a8907465868035089a15fc2b5852e80df00d443f8123161a00d426486370c8e329c23c81d100de24d4648812b0216326c0698ca9086a15e42f3864083a32c3401a84c90246042c64d80d3194e32a421a85790bce128c43987fd03a1179e0858b0d006a132464d85930b2a1a843538cb118d632ba085c6470c6e042c23c451f90fe) (ReplayFast.packedGroup 6 0x19948b35119826205cca4a9342a2031f8c08d50f98062485a87ac35b297d43b61a1821c82171204a58935f02153fe6068851d0f86027a7f7c3450dd93fae7f78feb048208cc7fc4feb9fde3fac11b901a9fdf08d4121823f1fdd43967fd8233203922c60e688b1015d4386860866b28cd437612195a6801b08ec1ad944b106620d43f18801001a046241ec7d5031a20f2868c71b09fd43361b682170029060695a89d082fb05f40c08dc48fab46b43ea4009857a0022863cf011d1a05ec6f050bb8f061c448c08635217306bc3c050b59cd2120481a509383da12ea847ce4109023bda762c23b047e3f526b2cedf1c823a847498ec5025a3592822ca09294a423c5048785208a276a847c78d141141167fa837114152b6e20280288dff0c6c4f890450ace156c37f907c919727a450146ff8dbe411456d94e907b2232c37f878314151bfe822855b0ada1bfc2b7908d93fa282450189ff146a463c5024adb93b60f6c4e549e18d022b6a37fd08d068a1bac26886df208a2784846825107b215bc18e831f0dd21b942d592ff29422454b478b8d0d7615b491786ff1ea6147c6579350a11b1b7c822856f13c242344fe8a0b141215b42ad89ff140628d484e8a04a11b0f64b4388cb0ace41f65018a0d13d3150c50049e193b60f6c4e5855b0ace53a45018a010f06150c50649dd93ba278c4f489df13c2279c24985dea08b276c1ee8a0e9feb0c6c4f84fbb82e2581c0144f99867e43627bcc1991c013b860bf8eb29daf1c5c4654ec38772097432f9697071918be019862e9cd72dbc4648b2e9c67534c6274dd1995e44aa50ac6e9142923d612e88f49b6342dc848831507ba4e92144d09712e623cc4418289251d22ee22a867b117536b62a294ba9b57197cb0a4da784ba0ee44234da5a4e245226d1c12d01d20cbc0844da188820b3a6cfc6eb0995191e323863f091d367624094b126be10626cdc139195536660f182cd009216ac8788caf0535166e980824b0b35363e03b96009ab31a746ac4d8d83d608a26c2ce571f0a0af47c84d7f826604dc7434d7d80f2044c4964d798ec218eca464d758046044a6b7c1c5017e15c2289c4410a2535a606e807c9acf04b41ad93369acb0d7499b4d23a612348a6b0cfa320b615ec82b4d5d8092092c03e4d59817e48026aac1e70415348e91d8170912322446fb8fa503263aaa448c8910312348a6a6c3e11395274e24989d29a9308a41714c7580ea01ec1834a979ec63dcc3538f76935702fc02842ef8c7a18d4177494b92962e2c5a883db1591252e4a58a9707c22c6a4a5c3df07ba2a2a1b0d0bb03d9005638483608027004c00a8170926724cc4a58c751355351e18d83c729c135161d98908912322447704d43961e071269fc31d040d34f613083df072134e61e3916499d311ac6744d33806a1bb2697d4dd2d2934ae3c893ba9a5301c41bf4d258bb64a3a691ceab031a374268fcee11dae0d64761470386da1c0c3934c718e222e348c196bf0e812b2e128825706a5284e1898810925b587c26648a38cfe19e4565486b868e081242bc26929b51bfe97f94a10d66175a131c26704c5166e1a7831d044915a601580cf22bd158e01f950b086e46521e7c35b03aa0f3c64a455781a2526224bc3b518e109f62f486550de2162c496892b0aae19ec2b48ab10e9a1bf42b18aa308aa577c47e92bd25ae220c45c86330276168c2d2956f113e10f411c827d092e4fea2b1c5630ad22ac42ab854d0cde118455091f308e6555c47e45698ac61e1c8c545578ac62a7c2b48557156115a654f85630ae617a437886fd0cf255641fe8c7d14264dfcaae80d71146220c84888e322621c9409d886a8ac72a942b48aaf0b362a7c2b18ab10dfa4af48ab850511fa23ec5508883114e12c4b1545638ac6150c551459b895e28d44618aa1212259642a18857156115a62b486ff153d15a655286a10e3e347c551918b0f3a166c28285691541347e2ae856315422ac428292bc90af157c55146ff954a12bc46388a710ae28d455084b11a3e58aa2cdcaa50d42166c38f8d23153e115433d8493095e28d49758a1311862a8437f83fd10c612c45548483099648a420892269a471a8438f8aa51a461e7c2b48aa10e0231f41fe95589a47462c2a18aae9a3f1c0c54441579632055c544416181da0582037c88f112645fc369400984664cd43e780af000e00240374d1b86b6047a68cc3df2549345e126834e9a23056492a4d05ab321f324c0c7530d16198c328497d99521bb24b7c5c5217d19f6173867c87f732a41fd496986ba14420edc5a712de261c4be898103b625a44bb41dba3161ee40ed49819316152448841db93021e0c0ed91bd132125a68c6918f0e6e47244b485451221169e2d38d050a8e2442687c1fd1a1b31ac2654d0b8e221d0a683c60724e534162a889688b4f262ca90898683b719542d341d983b2076c03e4d01989e44d48f94cffa7fe540a58ec3e1163933f615e8e328b4f00bc01885db0b4d33ee0f2956099f304b41ad8c952816437267ac0ed02bd33ce15f8c8a90cb08ac116807b004e10a22efc70b082a1a0422a84a710ca120a019c0330bbd33be01991a099d700ccb544ce9806656a2673c033296520b6019882c99c700cc93c44078066101a670c033217112fe01984be99bf00ccac84cdd806653b2611c0331845)))) (q (q (ReplayFast.packedGroup 6 0xa54ab043f78eaa55dca9283f70b953c9e33984789baf062c0c78dd69e4333741e84f17832a37c2764c1951bfd09f613e8aa6925f24bc5394bf98cf22fe245dc25d077222ea204c4090051387e70f907496272c4c7e8901306623b2270fd05506b63cf210cc2191c3e3c5c6cb943709262e7a78bd4ad1e4108668ac82e90d4e126410c459f8b3e365c96d459f9e2e347c2cf8b1b9e4e41041af8ff285133c2c1448493163d0a265a58b1b14b20a245a74f2992c6124c4ba42a7854e52e278ccb2916462c842ef8b1e901f18ec4074f0b95c2124c5734ee38cae19545e94ebf96d2176c5b34e1f9fa6408c196901a8433086475f88971e312c4e3538b12818b387c834904320c63b8c739802b018a10e48dd4ebd979a2e9c5cc85df17690fee1fd80289d473e147e08d851f7a16dc55449618e6e1aba002c003000a04dc71f40038262000c249896122c131568e38b9e9007200c7518ea7065a3aa2621cef522064d0a199cc4306663b8c1988fe0800704c4a2180031e552be657c8eae989704cca034c4386660cbc1968ebc962708647f14b01989631546214af99f3a0cc47be4af795ee2c4c58085df15f13b6e37b969286673f6c76d833320853be61269545060938363348eb892d738344b54c41988228fc840843320fd392e0218e4a9d0f4824743812d1d4d3b4e9f78f1c8c37114430d94f500ee38ea4bdc97b228a2f42736c6131da5392635086111cbe47b480d8e5f1c9138360698e0c92d7383406b80cf1bf51f1e73690f71c8e1f1c3538dfb1f3a3c2c067896b0be2225a6e3c02d005e00ac6e347c79efe3e847ca8eb106621f1a769c2e122e614ba736d0f71c8e3e447368df09d233a447694e3b889245aa51fc435147d31062f585f10bc63102002c1cd0ff24584002803d1c7510ae81c90811df23dc47e080d31cbe010c904842a9e3b3c748258f3506ba400a78ecff71e520d6478e4ff786b60d7c7fb4fdd86b614427dfc56f161d3d8631e967e827b021409e4d8f8b2e46a263acc751b1e14ba4bdc5e912f50bae81790331da64c847b042e985d60ba45274e8f9d1e405a7dcc0d9010e03041f495169e1b3c1c3538f0c9c874f6486991069c7338e47234cc5807e331271ccfb921ee390c71c4f7b81aa110c9d64f2b81aa073c3fc87fb0a3a1afc51f4ddd807e3772733c0d31ccd3c6e34d92009e2b035c9074e479c8e3aba75bceb71ccd3b7609891e09d131a9c7444eb781ae465272fc241047208fc72f8fdc9d1f1a9c8284e499cbe3922744d133086a3efa736c0d123c535566aa820b0b321bb272fc22f27d63faa724c23b04863f4a723cea50d4e3ac2721d1330d4e478a71fcec70d4e3b7258acf890d4e3e822cfc23b0b3d25ae87b8eaf1efa167e19891a087ef0fdc213443f805e167c21f896a81672c543a480b29c733ee444b8f0a9bbb010c0208f1a998b010401e8e4690e300fc72142478092091c03e4377a3c2035466283771d1a3adc2bc803f10e10dde8f080d506ee37747444377805e0cb47478d1f007e0dda702cfb9088610d4a378fbe9007200c19783311ef537866f08edd047a3ada6f0c23b04863afa4dec443092238fc9778dd686d30da422182191d7d0da68f08369137a3774744832d1d1d377601f857903b64eb24dece391dba3adc2bc81cf007a26f43fd4cc58af22b9a1b4c0cb01aa38c201dc03b0932110c248836906623864acb8e6c86d33814acb8e5e807700ec1b48cc51e5608f478a4cc5a60e1f643fb8579039d0da611d824306d24aa478c403b805a225c01d83311c923784a5d803d198900ee44b802d1bba391401e803b0f65491e0da8f62a47706d427f45ed82820e1c1c281248003524400087c30bda2144201522d8c7a09bc13395069c8700f4721521981a20314740520f893603547ca91b3a3662f1a8e0c0d52381482e21d933ca41304cc09881291e1147fe21d8400939f409481d901d1daa38447b189cf01a21f743e29498a3e3053c1248ca10a4e0e1a8f6c5f30bda179462046d59c5a1b547404d69808a35a287ac0ed21e947ae2b7879a86eb0d741ba508f849a094c1ab4e0da11e033406a8e0ca11f37c40688f908d631ac472980c51be136ee6dd908f01a2032c6db508f9bf6031472b4dbb819a03540638dba9acb423c6b24f039e063cfc72694b11e75479e8f6848ea3c73e447ca8f070886225a8f0c13702563a328e8c04501b201f28e0c0c71d0146f62bc90769ccf4b1c8cc8e66a3671784aec51b1826259340e650379d9e15e47524db98aee40da358c0cd018e36e2357c4510a5d1876358861d0d5d46b62bc903aa32f18e432584789a6b443c37a8d34925f0b9c5564927925e0b9c4934d7f847e465c0968d7ea347079465451a182664d4c1bc409384e6024c16e5197a4ee0bb28cac0c91cad4216025844700f93bd609881cc9de315e42bb90849d23034c7488ebf1de23bd409582391331392e01e8e4a8f8f37fc06787c6a31b03240678db6823b03a408e47c79efe3c346ff823904fe1f1c44b518783da32a21fcd22f084e0fe4268517181a645c28baca6d05ce2a9a09ec0b10e9204f28b8c0c91cb545b63aa915da952049242fc04310bd456653582e715494556a098378a297019c103513f826e502441b9460a273050c0924cf981da33e289bc3f3005144d60ab8ab0a2673ac444b8f0ca25f) (ReplayFast.packedGroup 6 0x43c4abb8ef91f0a1924a6780730186081c2cc8cfb11ce003c78e859f13b9003e6ee8feb130628fc0ed915f10721f741bc8e8f1c7e485c00781088c930f4c1cf87550665167e75e859f177a15145e4459f9ad61524a1b4333806a3df210cc72d00060ccc2cf821886d73a7c1a8421988ea1cdc29383f92a4a00d4199875500061cec39687830ef219240be8219214e463c29184c3261a3a7c00187550a02355457b43338432148c00187370e761cb43c187790a4e473c0d4807301be1d54324918f006a11d41fc84c3261a549468f8d551b1a0ccc78e8ad484331cb4001821906d6167ea2d95c10a521d5401a80fa86d708643aa80030e6e1cec39687830ef219240be8523214e1ddc8c785290a4e1c7c3508501006a11d49a383f909864c341d4952506d60c14aa18357051203ec1ab95c12b8a167c4ee436b8e6e54948c785290e5a1cec291871f00061d544b58181064e0d5c68f916d21e208bc4c18ddd06d506066aa818116260a264e989d48433148c8e780df00e606a4b2080db0eaa000c39b873b0e5a1e0c3bc86490eee463c293803508ea4d1c1fc930d07520b7ca928d8d1fd6347c9188289163608644e84d1f9a7e0d5a58dcd8d24620a2478592b51a3e380c1988b1a9d4b271417389ca9d3f1c7c19386ff1dd241d48258243234119261e98e9f0c920ea274fc3d307ae0c6cb4683a9249a4c3441d863d19a242b48a54e9182fe3d2a72fccdd06a1391e1a883570dd20a9a702c6ef24251f561ae800886d7076c3ea8e051c8e3c3401f836a8fab1f5424c8491172d392e01f8e4a9bff0c741a9483da45237fca92422783c6089a3eac1db22c105f641e87d502fa56fc74a4dd5831206346ea4e4980f64ce271cc18f02f237aa70fce1f043938de3aa85950e2e432c70fc3431ee10ece77183b2962b2b942a38af095f309546b4494186662742323ca0b128227421d9ca0d13e227448bb89ca854b06546fd40038ade000a149c87f0c8d00160c78dd48007000c39b918f000904161d983c116dd001600187830e5a148c0828005239e018c06f875508ea0a9401a8f211e4d088678b8ea4800b041400180050442132458687550e5a0a6c264870d262a0d02110c005020a000c39682a504422be401a87770eaa0a4c3bb8755262a029c33980a922564c8c7e88e4885270a4cab04af786ae2bda57ccedd00052bde1998af715ce26862a18ae48443000c0828779000a0a9429387770a521ff426884b5096e04949278f2b2bfe57047df91d1010e3ee411080288683029c05494c2854b10247934005800614a43968755000a0a462648b0d1d3d00163bb8779020a000c3c185290e5a1cec29385230e6e1d54280803507f2549414882950546172c75d87fd11ce0d4c1e8915d075a02a44c181b9000a391c87b8eb710e23edc71c915f10721fa41528b151e1a268472a8bea854b43dc7e08f9d15f24552002c9831d76399c1528a3f1e5201f4117800506821a9c0c58e908683062c71b903728663b32152c6a11d7a0a944ee8a070bb6387a152c2a51cbe062c77989991ddd0a960c58ece8523000c01a8777020a1e0c396875508ea130c7448291054a0d0432891c31e413a264078f2690770d4c78a42a1869a0aba14dc2ab05621c32082c0030e5a1d5414d8105006a1c32082c0030e761cb4b2087790eee0a6c77285290a4e1d543508f9501c20a3c150810500fa0bd441d941123f203d466f865090772c3c3bb87790e7620ec3748a39069e3a2241dc72d0eaa47e407a946722da492c41d4f9585363d3e26484749dcb132414e847487eb437c78a429b8eee1de435080030a4e1e0c294872d0eaa00d47a78ee5049a0a6ca80828b020a11d498683f5260a118c66e4ee58eee1de435087551dca00d4070828f0542519c12381050ca211bc3fe918709a13d3e01a829f051a0a74328810508ea3c8698683f5197a118c7904f1589820f42772d5731e4d3b7601a852922d93a7e87691f880071a84001857f26261e7a744c11311020074724c0c12b812c0658091b30a9222ba6ffd577084e009c1124c41851e0a8432842b18c6e1924158470d829203d4981821c8ce319c40c8818b1dc919c67d581971d61102631d926c87ef32a420442eb87ee0bac0cb81991b8910ae37988cf0e190fde0c8818b031e373a175cdf5032a3aa2001c7550d4215fc3ba800302920bac08980f500da1e7a175d4570f3d000e350857f05c21ddc3aa80350ce20a74154829505464274ab0861b1d760fdc7c28c411bfe3ef4a2b84d1239e12dc89c83811c923a7c4c188af08560bac78a8e8900063a42457c6a1115d3a7e4bd8e87031605e474f4e879c8e05fc7a74dff8ce20aa401a87770eea37fc7de43f7a4520fda6ffcdaf1fa1260e76e8e868ce31a842bf87770eea260c914852f07f201dca9292270bae19c423a92ff1f2919c64c187750eee3ef491483f90bae1a842bf80351b5e19c47e88dff05c2473c79e82cb2b81260e2bf86a12676463c7de8daf0ce21a842bf933b0eea1ddc01a8fd105c2473c4bd8983211a282a7e8c7552612159caf54dff806a1dd43aa814301f5260e6eb8eb11bfe05ec7a748af930622ba7dec57f26d53e563368263055d3e16224842c9eff0a4492d4f7da61a11d27b8c14923f113f60a1852f09fa24b279ed29b262e14ba79ad5610fbd3cae044946a8b97)) (q (ReplayFast.packedGroup 6 0x87c1ec877f0382070c1f382632abe1cf42938529000611f4148835704a201f4b778927139d0a4629485271aba1cf438890a70006462c1fc85d70522182c12883b288fb14a42938d5d0e7a429c001918b0d42167c85183572902094423e459f8a52149c6ae873d0e22000c1fc85d705220944280803b162a277440191b9233206246b242918a4e14a4280807d00763ca451f42638d421c443a08ca12aee4cbc0c0421f80061c44a748501230657fc3c089b300fa060412894f30b3d028629487110eaa0a4435085270ade031470280030e2253a4294918b0eaa087c3bf81c103860f9c1e983d104c61cf46ae85df2abe02822efc2a3052a0d4c37495610ff90286a99873d21460c9ca4e85270e221d54350896b06661ba418f80a11f0a185414dc067011d098e8c583d1075e14a42938711214e1a843a0836719420decabb807d0616256c4998a9702b2246c2a18920843f1c44a7485290a4e462c3aa95ff0f0226cc03e86450c7e087c1288941138603042ef421f8e221e0432285290a4e57fc03e89b329d2462c3a0824f0c9225044e180c0818b14a438887550d42098cb6680fb04c6381410f8003198e1c44a74856f214e462c0e283d907ce03140708f4f02fa41f2062c6a12d9a1c44853800323161d54062870d213a0a6c054820d841a17b435091ef0a8e5ad22f6cf970322409214dc29b1a6208365028a0d13e228044fe88bb1389031639e80730006462c07280a90bda4904062820d07670ecc51f8f0b256a46e22f6c0a90a02429c2cfc03b1d2e5ad42a2915884c71d5438880030e82167c702821f198e018c03994e90ade1a8441e926723963e1413180e1060a0ccca4e9533063e023a2cfc52909922c3468f426380e61c4400194e9107a429c280818199f600ee0c0803a843f14a438880030eaa1a842cf96cd01f61d5438886a10006167cb668e1f0e7a331c061807329d2149c2b7918b038a1dfc1f383d307a219cc05483272146185410f828d066619442459368843f02841319301055d02862da827b0e221c7c3aa85d11efe028410f8233046a08c47e7421f843e08fc11d8fca8143260c2f680a1043e17dc3fd87dd24ea3a9c6e68e9902ea07322fbc823100a4aec7e785f71cb9087e7ab8f8323623b02050c379106620d440589530fb249d4050835d25e2087c67e8eb4814338d40508dc88bdb260c2f68e8d1e123c048638c428bdb0de441a88391002208c2f692bb1e2617dc72245ed9e0a3a2c6ef86e11e21167e66385290e2215bc3aa859f038217b43c04cc78e22070c06c88b5a64e1e022cfc7110e82018c03994e923161d542cf83e728f222d441e822b23960f4ca99949d015232a46634e0580061c4485c91cf1c07037c9934de186ba0d7c80a4dd586be0d748274dcb9e723c7c1ac8f2c9ad7038488b8067136535560a486ae9a7f1f1c0bc8a969a630f547bc8fac9a3f47e419f821c99f71f1c54b817702e63b9a1fac11301e60fd2662ce111c5e1a9c7164b1b8af24eb2589c06900ca14ba57bced51dfa1a9c77d4a3f947e3a447574adbacfa40fa56ac6ed0e820cec8e545938d4216542c98d3119452b2e321854093a71a841eb83d32c86493418d859513a528fe0c581791d3927767e18efb02e63dca4e9cca3159618524dec60500f925fe8c0894187520f4a3eaced502e63d8a3e3d0cf1f2d192638885290eaa1e040e285ed8c7e03ea2efc0fb0389167e38887410eaa1e040e2863f01f217b22ccc18b032205e474d4585a49a3dc2001c56f000511c622e866f08f10a2609687d4801f18f44bf40038afe003c14480030ef20b84860801d299e516c8e7913903890f560c88e38833306140cc8de486d342fc6c68352851315fc144800f0d421d543cf866f08ea11e4226840508c614bc0328cdd06d10886110818f0316372a144cf4f05110ddeaa383d486d748bc20792268513003c001875505121e1ca87866f079a11d422684790a5e019465e83698eea0cca144c00f0512000c350850107ae1e7c290847505d648bc207922704310a262c2931e8433283450589fd13fe3814503420bad1a0eb4aff82771951003e00187550d421cb4294800f0992082c586821d1ee203d418e916d0a46149c7b0931928b614a439b87790eee086403994cf2b810866a2d96ef24a6018c05282df195e0fec41e842c84173d3c00740c59a3e0d4201dca07140227f42ef89fe801f1cdc3c1872d0e76149c00187550ef21ddc10c800f0076533c03180c51e5600d426884711fa1031604493d3006a0fe4984808e8077000c39b873b0e5a1e0c3bc87770432003c0d181b5231e1c7c01d835706a2347c87881b9045e423cabb82d9198a3e14105836b1e3a03146ea8ea284171cdc001873b0e5a1e0c3bc87770432003c29181a305d6060201dc71f0a46003c01d918f06d21d548c7820b03460a22105c20b1aaa007ca35436983464f4c105828985d62502047ccaf15b60fea01dc1a3036a463c04781b922d2076c1448475100636ec4c1922f007654946f0836883b7068c17541819406124c4fe408f8346463c3aa808f08ea130c1758180811f068c0da918f27a6082c23a896b13061d549178405006a0bac9a3952526120a243e381db008a023c01441db85be00ec11689bd1bc20dda007c523034606d48c7871f0eaa1a8428083d307ae30141d0839f064e) (q (ReplayFast.packedGroup 6 0x19c602c85192b7a1a8402c84b10a3200d433880350a3201641c083270676135427584e31966340c665818b142119c63ce8719067636522efc39b07d501662748059099219c202cc5df26320164411886502ea158483e48659046462a2efcf4f10ca208c28c84b100b24db48e786a100e6030c94885df152e331457b8083013e1f0c3ed92f5035204ca432c56d00b20a0428c84b10a024db45058a0f257a281231cc4eb038901660dc8058853725cc9d640598ac2208c8c5805901431324274867080b3016498c805901124c2c28c85170a3612c441186a1036a13a427381bb13a611f415182950152058c14d80a080b3208c8c5851b0962208c27488650992437c02c863890cb068cb5b907c8fa71f4c176483da05a3c941ad901c9077171c43248358d421e722c9c7530792164a411c5191045164e2c9817090471a8441148338eb249ea411c56d0f39202e3ac839f19de1bb2402cdb7032a38c23e3c7f51de9058604281608bf315e42fc449f8112533c1e4817081431f1c57b80a1031615e424f4639869a387c92686390c9a5b82401c36b21811f7e61b85471829127e77d907720ae127c79f47d58d3a579ca8144bfabce12fa14dd09d1aba4a440f6829a8eff4d1c4a045a5a70616923bdca8d0ef62e441ed8b5a8ef72a3456842a583160a92386ca6306e2296a370d129225a227a358c131020d16662a48545157d0bde17b82f500f9060635881810b32061474a46b1830216647544671961a387c31c864b08e5192622e8c6308e518fe97c82ea854b063c6e9428185020a946f281951d290a960c1817f1b89001600282a51d5d186e02481eb011d00160c580048c2b29ac5b296111649182e32a865914d902ee0bf80ba8bef365c96e45ed81e205c22efccc503062a5a2dbc7d51f2d11f61e983d105460d4a113c22708fa3aca113c18b044d16ae0fe85b28b3f032c06b8e6889fb375c7648eb081a3033c068903a868b225c6258f2c843324d41e8408784321ac201dc13102563a4a001c0030eaa021c01d84fd09920d142ad84c9029203c4089808905c22c4ca6194cf1472556c31d853f0376492caf543458e22556c1a244fd9e9e00ea1a2c1bb0f01087e1db83bb14e9079e1a28251260900ee3508003010e079c01d81bb0ab6460c99d40a184c61f1c57b9485043d00ee04380030ade06ec0d185670ab602848c5918f03ce000c04384fd006a0b848c180890a0243042cf8b010ce200ea2cfc7552616172c3bd930c89fb1a840f3855b0006021c0da81bb0346460c8c5933b231e4c9c3c086dd0d424cec496852f029e2c0483d8f431dfa4174b5b849e88fb06447734227832e3eb20f3c523010e13f423e81bb0006079c38887810c86460c35091532d96533a0f3c5290e22000c04381bb0f0218fc2b791831f0a13f439e81b529d2159c23e84510eaa14043508d6b03ce4c3405041e78e221d543c0863f2612190c8c18089261653cc128822703ce31c42cf85ab1e520fea2cfcf1d1e31164e036930889fb000c04381bb0e2253a42b3847d00061a84050844d01121c443c0863f0c8a1d548c78529261a4c243a08d6b261651c40b8947d21fa01cc1bf447d810e000c0dd87111169021e2ad80868303065c2cc817f1e9105d60c0817502f23a821d9c1e904490dae33982950ca104ce09481331e590b6e22e9502841b083481f4281831605e40c78dc28433034c8c64181831605d67708f50817706540cb8dea8143556c3ef8780810f028435080bb010e0fa479e40878176021c35080a11c9215bc001918b23064cec8c781750292132423a93e1263e0714a1f945b05320e1c5808fe920223f24837908920f6417406a8191065a44fa0bac6a10142000c8c1933b231e02ec170918b0eaa473c79e8e6d07661a6c13382810db63cd205dc003014202ec0a4852f245215bc85386af05c214048e78d3f007502ee00180a11c921a842c9808705c215bc853875501761df43bf81af07d205d4914836b107a186c84e866b2602175c2e8842708ee0a9c95941758a021a8499d81808177021c35080a11c9215bc85380030a02460c99d80bb0d3648040d681808177000c8c18174810f1a840508e490eaa02ec26484c5161a3d84aad84751c6e387c3be821901560a7400f80871a9231d210cc0bb0142000c2628e370ade462c0a486af05c214048e78d3f043102ee0508e490006462c23e86df01760b6c95083d307a20a5ca4d835285b71a8479e4281960238bc77e8fc905023dda05dc0a108fa1c5c2b78f850efa1dec36e86df162639241708003231613f490081bf01760404047826f05b642fc8f8883a89fb11f438b877d02eb028400186a126762a5c8c782e1239e1f1c27e8fbf198a05d414088af1df913f627e81c488fb1a840508b131c9215bc001918b0eaa53a41d981c307ce3cf41e983d10b265274851861b107a3e1411595331952023c18f86ec8767028498f86a10142000c8c1933b231e15bca7490a723163cf43e38a970d424cec2808b011dfa05cc01d4291825604dc796421f9e863c943538f3e841b3fc42db9034818b19cc13482ae8143000c38894e90a52149c2b790a723161d543508e05018a028410f84c9098a2c347b084750e1a3dc47df8d6b213a4ab4862949d0419098e7338eb6843f02840628e0500061c44a7485290a4e15bc85385010d42) (ReplayFast.packedGroup 6 0x370e6e18c3e93c7278c6318dc30a8e2dec0fb8b408cdb37d40c18f488b5719b42d54ea9831e3eb26c2c9e3178d271e51894d9138d29263808c0c857b36e46c285790aea396415e8f8693ef11549da46d98db21d124e4c6dd09950ee64fb8a4907722722751c1911ef13a7e33795b09bf715d42bb8dfa9b7336e474f8f9093bf1c1c38489de9b0b36146dc857720160af473f4e9f8aea3e4a395c72b0dd93a7625984cc915322a4b354e9580ea58fa748ce910aea15dc7d84e2b9c5615e46fe4e939de23f042ba8fc49aaf355c9eb42798ca2519c13c4e91a0e615e47d94e8f84460b72746c249076539b63798e6c9d1718f416e4e6d8dfa4dd43924e678a0a22820f3c03503cd397638387091675395633c90b30a7139160dd94c69c7f29b41de8a0483cf543c0f34a138ea2284a71ad6111641375e95a92b714a5374e331876683cf375c65b8e3503ce374c6eb4e398376429a6e9cba516ca2f2c5e48bc50e0e195c33c8a030776374a71bc3dd13b538d60f3879b1c61079e6eb8cb703cd38b632d86c69c532f2450183c115cd378e8e48b849b6f09bcb3348d582f23eb20f3cdd703ce23545358bc90cbe36dc5e58ba50e0e15945cb86851ba747247008bc091ab079c6eb8b6517962f245d287071b6e572c8538aa502a60f7c68c90a111a90dee1be837a90bb21745068a75077a2bc210fcdd3043e29741e18b6e9ba727c44e283b91419337ead0834e8a2f33ac39f41e79bae32dc7188cdf1bae15943cc81e70bee5a0425990a724be11843328bf102a606ec0b48ce119ba239c397938d03ca599c28b4cdf9bc615dc2bc906683cf375c0f38cb782d632c2523c2690051079e7168dd70aca374c8f484b3099a132c91781e702a606e40dd816502d2023c7148a4717d1079e25985650cce1d5ca46864319be38d40f3453ba0f215dc7da41e78cce1d5c65b94fd0a764c54395860703ce1bb271ac2f92a0a506266fc88101de337a716cdd7214e375c0dd81b90aca38b4b404e31ad623f1c2ba8fc29c5b054cae584610cce145e239922f0a2d38a6ae5866704d2435434588f70a2f055c28b8e550aee15e48394cdf99be1cbc6744e05979229ac1e18a02827b031c09e4e018dea1b1a6f5d1f72c25379622985389bc73ea42ba8fa69baf36cc6e2cdc51bad377e2c586551179375e5de85451419374e3cc91e89b931dcc0918b2e9b8b36cc2a489e89b87306c2a38a329b6f2d94b048bc89b672ecc5e48da58a8e280a6cecb83178d0ed65e48b65076a2b9a631cc631711365e31d86430d8530b62a2854918592e0e592837116c92d265a48371170536565b58159177135ae5d98547179135965ef8b2b06da2bb26a4caa515ce2f2caf48b649a7f029c0474d3597160dc45a84d1f93e2282c0fb89da9a37143c5b18b2303ee2eea67ecc35170a07dc5a54c6398c630fa67dcc3d170e07dc5a649f395ce2f0c5e58b25154a0db418883e122f9278e51989e303ee27ca56fc68b15bd33be2a38c1299b72d3c61b8da5158d2b7e663967294ab23ec41488fd110607cc84c96510671125e3b788f9213e1eb456f8cdb092e3b0c52a4cdb960a4e5453f4adf95be2e224c0cc3f130230d2665c4510d811ec612e87b0985b30a4b3a8c2c998f11443624c7596d60dc45954c71963e0db45704c6383ee2d3a630d17f29bd312e1908b0d86460e746714ad787c60c1254bc68f2d490bee17d82fd00f90c0617f830100f9298e1ee8b2a91ab235469e8a6b2b962a9251cc74d0e0a48448b74a3797122b1c4778b4e91bf1a2c2ff86c08dab47d439b864a8d3f4c9c360464b8cca4b9a1bdc37b00f916be1ee8b1e8a2f2c7c54f88ef16bd0cce5b583df15550bd618a831315ad0b4e46f8ac6807700d42b6803b0d421464b1140a394c63b7a048d42f179500ee2b5803a80b31174793403b89ce13a402c86a10a321e7c28d85170ada00ec02280dd0122070c0dc8af91ad2250412682f527aa0a7c2d7403b8ac213a402c93c700761b5431c84b1264e028c92683d3053e3c9c325958080770164350803b053a0b4c1f183d2807706ec27384e909d601649e386a10a321e7c26a96b9232e387c199803b072e58822d7c5af0d3e5412051c39507a20e7c2748332807736ec51b803b161a28e43df81cf01462a5a36ad58d263218e2051c6d5014610d42498dd91bc6105c6df49b38a321e72168c2c505a219422d7cdb3136616bc4bd4c43a3b20aec15f8e62982b1f9c46c4b9186420c741e64b5b886a36725aaceed1c4e05ec7b64b159ed2388c0bd8ee8961b00ec3a487e31e06046c46c80ed1d412c0612b949a95a3055cb7a913495330fbc219841a952f3dbc77b94991c512a3611f90e494c7061c70d4a398fea1fdc3f1895314c652ec51c8e4c94c7376446c8de2946f3acc7008f51146e3c3a52dc17b152d105e46c84170fd128e63fa87f70fc6254ca3a811a946f23648da949893bb03b4a0e48df987e2e2458288df186d274e33c8a9890cb04c443249cf8e9e56ba4c0c65b1a6925ce0958d1a8cfb196433e496b81e62d5249ac65724d524ce0949274823b04a408e49218b2a260248dc45f2bc121ae127886a9177010463048b58de228da2dcc6810b71154e11d855290cb0334acb48238eb2336a13fcdef04fe3d52214c5950851200e2ed8b268ce3519c401405980b219c41a485190701)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198c1708b131e093c0e7028db299971a2c38e4a499c0a21fc36a839100b229243318f030ae21a3c665852f02920a02781ca490cc61d4c1708b131e063c168609245003e007401a8ce30ae13c0e524875300da0a54a7585709df71a3c2b84a498f32331c29781491491381643f90a69b0b19040894c698f325ae2524c79902e928c637e8a48945f09c4b06487f90fe05ac51786d51ba636ca43fc87f0daa198c3b38a2f945e28c41c8816b05c2058c24f86d515bf570c2b84a33aae21c72518c3911b3928be43f816b1b6521fe36a839105c201643cc8ea910fe533c1e98e7890ff1e64333887f044e13240a486af158a11ca43fc6670f3239241e8887f2146563456f86c2944b47943f54a1f8cce56c2485c1491c751b5636a83912c451b561c88bc70a021b545198a1f145e28c437e86790dde195c63494c91216054c0b58a25257a18a451588db2cb531a636a83911b09242e71495631c0921fe7a796b68dab1b549b88d6a8dab1b541c88eb08dab0e443ca90a707220b84589805902d214fca6184c9089a1014113852f19c2053c6044615a47233f21c8c39100061c4430a878329d22f147e6876307b20f9c1d78a030ace15bc5cb8bb3174a2d945528455094e242a30ac3910ace36ca1c8c3911405149e3878315137d0e465e5852718d21d6430a83910cca429c2b8868f0daa570c64393d710fe519a2c2c7590b0931a663487b90c2931a629386151df615c41c8805907a60604264912e8a4f3bec2b886150a4e14a463486d49e031a4417c953e9d9b3b9c7d681731ecd301e3838705180d304e8ac8bc49573475c7cb46159572595c55c8efb0ae2185422e866f1b5e23448a9862f15ef3b345e28ba5154a45645358ae7178244c412d95d323bd185655c8efb0ae2117457b927f0c2a2f1257bcbb3174a2d9488a8aa495733bec6b549d38a8e2eca364c8f90a8e1eb4609433d867a2bdc364870713a62ddc1ef8ab895ef0cf476686570a8e2bdc3634efb8722429a766c67925312bee76d854715f5359e47c909f030a14da1c8c391140534f669e8ab887232f2c1c887b91b6605ac6b38ea997920eec5b24d6782d62d942b281531ace2e5c5d28bc914d6197c12e87070d0a47cc36388f90d9a57726b3c16b0aca0e440dc81bb02a6464c5cb8ba5154a252c59dcb3b2c890e465e28bcb1d52595c5d281bb0372359c2b88ea90722016476686790e0e1dac47d88790ea606e40dd85011766129c26e841116ca448c6d794c722b24f3c01a8f8b073e19248c5872d26190e46383867902a61dac85888f9213e2a9434e83911d9b328c238439182a60b7c12c942d07213aa66b38d6a9827443c6094d6782d62d946b38ea919463a7a754cd671d923aa45e54ec9875e0edc9898a6a9d5315940b481650eae149c0dc81bb02a642c4552805105b21d843b380490e5a33644738e1f07f2186a73ccea91c41359e0b58b65179205ac0a98bcb012220fa69ecac9156a57dc54a4ca3ab1a543a634d6a7060130261e883d3063a07ec1a94b3ba14234f256ac8d51ecd28de89493c30e0e2cea4e3ca37187d1cc613a832103d90cf65178c09138e30f2199c58d137e55ec3828c0c80b34c7c398873b0e7a4f1c3628ef9035e473c06d806300e64c649e387310e7a1cd439d81a3066615c41498059067a12fe3758ee880b31b1402c8bc50ea61d9470f8a5b1405016602c86c507a6381456a433383461cf439d93c7239e01cc98c8735096612fc199833d867a1ba4634433da49a472a199c73d0e761b1419e80371b22328c199433d8e7a1cec6bc84b30eae1cd419e44bf89664f1c8e780db097d0cf619e88e695ab41ac83790250d4e2f1219ed1cb15aa252c19e905f05563812398c1af0e610a260648288998b08fc7664ac58c76190c35e49c7970e305c88a8ac492c32e242a38b7a8eff1b743a047318efe068c0d681a9029a473c9e3807500e6030c1708ef71cf225843988d670ec62e346cb82c9117e15c476491bf23b618f41d489c71989359e6b38ef980062f126b3d1cf1cf205344b08ef701864c643bf81a3035a06a42b8876508fe359c02c8e049acf417c8238f671e66359c73a4e79a39e0b8473c80031f9a2f1273ccef7239e0b849e385710daa06a40d681a30efe4f1c8e7807301860b8477b85711cf2543c8f54cc5929648746624e798e821b7c38983a71ab208ac4a5902d1e7239e48278289200d3bde0d190a6998b3ff480f90411e5e0a2473848bf80a222fa232c46507f5314e6298c3895ef1bd46094acb983605645c54a5b95ee296c66244bf85b201240288757159612fa778c3e116491dfe77881a30efe3bce85385708eff4c640d1805908e21dfa778d3191e9e159c7798ef1264e42e2779c6dd0e224942778c0032d8a0b8485d8789187628bc2a38c169ddf32a42664ee999a20eb24bdc97b179e5a245ef42b185623fbc15546e78dd21b9c6994ee584aa1d12770c6db0e893b760f296c09d9f020c0428dbe9d9b021440e4ec98d1e17fc8f34d5d8c76190c360469f8cca1a7a227c44f1ab93b063b3879a9d7b1ccc3764ebb8c7a19143604c9586b6325275bcca924be00a22f6c0890bd93ad607880289d6723ec45388fd110617a490686eb2c55297e2f4920c938f271c75983c30776297a759ca7f076e2e22758c9e3178d3abe60c8c0b17122d3c091c1590245) (ReplayFast.packedGroup 6 0x11b623680150eb216ec33193710c5600cc13883e32cc653ac3da882d02a62e945cb93b30c291edeb5386630eb2462ca8782d308e2321ca758d5711ee33441ce864b0b8634ca315c01508da16ec6d793710e9a1d645528ba517661a1c89888fd0f722f1c8c5950f05a61edc5cb845d2b8653ac1d0862a8f6f29ac5528455221a2f048c795190bb227ca315cbb3226223ec43c84a70e0e09dc31583992a1d1b56019864107c61b54ae346e7806619041f1966327a61ed465746db82d61d64019864107c654b436ad68d08d51aae2078eb88c57516ca4981c52c720454957446d802a16ec468846c8c13032c3db446d974a11b45e245ad88ba18ba236c609002a16ec2d6846d0eb20164a8783af0c5600cc1f195410dbe454444091f9028a35ba315c707182629ac5528b2515ee19641f0918f0bb21b82304c5bb2a1e054c00a85bb0b5a19e438386090cde1dac47c913d0c2b2ecc253853908a611543178b968c130ebc0a985ad08da304c5d98a6b154a2bdc314865904b64274409959c8b8b17a4947446d802a36bc2dd446b88da11ac3da80288b7735ac2d6d3710029125e20a85b8867b05e429c401596ca125c00a833c892f00545e381f7164911963a893a2824705646284015802a3b2409187b900290ed610c876482472f2c04883b5174a2c940918bb2876b024472e856517e6449c47c909f2c3a2c92169c6db0dcd005600a8b64806f1c1c7164015802a30fc605803700b2318c5a78bc707ba3abc24b82d308ca30dc8a388fd11f245ec84f95fd14fe159417c86910b5a302a169c6910966318c5e38b4f062a30fc1ee8c0b0e0e01641da82d32b9230dc88f867f2bf629fc17c85650b5b38cc5fa4497969e0c5461f8707158e3aa49724015802a2f2a232c9070bfe1c4c24b874485a71d5c48385ff0e261d146c7856512aa109a100c20f2235005600a803704020eec23286f51c720b4a100cbc71c72278a00ace5d077600540488201178e1c743cc86ef13c6364c6c88609096645e2100c201006d0b4e2d68cee84030eec23285ad0dea2f0200ace5d05a60eec01b80590b2a024400a8bc70f321bbc4f18d9320be182425983d3061e561c9ed85c50dd9005672e83bb1fae17fc389820f0e8a0d9c59283150402005224bc7130b2a12cc4738565067e48bc2674465ac0a2c92169c3bb006e39744a582d308ca2f1c0fb8a8b120a36ac32d8a59214633f2232c3bb08ca125c5458ac32c0a19fc37a95fb1582341c528449787762414972865b062a16b45a544659fae4c044d28aa5120a4b9432d92ce85a70b4c189831515b10b4e97286090dee2a1a01bcbcb006e0b4c5c485471c722dea169cbc9178a00dc1ec83bb0cae28dc47c909f0cf2397491986cd071e1eb40ac805910fe119471c86d4806f0b4c01b833d9a6a2f1a199c6570dde19e436342d3806e2f1c67d8037178e28c433c82d31712195c19983af076a57bc4f18eb30c290cce01b8bc729922e22169c037178e318c33c8037178e195c1dd94c8806f01641698b8b187e1d441dd803716a20c5419991c91b850cce61c8c0d18a630d437a910f11e623c48bd8333189e129c5fb8565183500de1698b8b187e0eec61e86570ea200dc60689b700b21c4c24b8a49186a162c37a910f11e623ac45c90b716a20c54387919f067a1eec56484a72a7a306c473831f214e05a475b44978e260b4c5c58c3f077630f432b8c0d00b22c1c1898edb11e623ac45c90b7067a2d4449f8ac92a7a125c5198c34892f2c1c61f8b8b16a21c3c1dd8edb11e20c4c3898751136e204425284a718361d5c6c78ce1214d0cf65c5862b0cf60e4c5fb856515950b4e02c82d3170e2ddcaf688f90f5a3aa45c4910f1bc62582169c33d00b20b4c61d8bd7077645bc2a388f9182e1eb488791c918610b4e19e8c070cf21dac47c909f14f6302c61b82d3169e0f74afe8eaf14fe15945fa8d010bb2176cb1e42d3867a29ec61b8c0b180e19e43b588fd117245ec44183b5160a0b4c18986ab186616ec2ec8b4f07ba3abc24b856521a62fd491789c68b771dac47c909f11fa45ec68085bb17ea083c2b2951d1832096450b46ab8bb659a432a8d250d562fd453f82e5017e589253dcc070cf21dac47c87ad00b2195c1dd85470d8e119443f8a7b0dab428c36a4a7b80b247224e3c4150f3641c243fc8f90f5a0eec887909f0d922d2c1ee961c88cb2bec8e48464867b016419e8b8716ee25745c495ed11f21eb45248b85221e0ebc2a381e71dee2dea19ec059067a30ec5a683bb2c0a1bd45248c30867b397402c86790ed623e484f8a49067a2d3c1ee83152bfa3abc53f93a9138e359c563433d9cba19e43b583bb10fe0cf2524c713146717f43cd873e90ff0eec47c87ad221e2d2c3648da7275229b219ec657067a24142b28d3c8dab2d04afd8a7a88cb1bdc37a8b0285271c4c9cc405985261194aea805888cb3be402c439183fe4272149cdb30ace016650186d500b2374c78140599c0a21fc36a839105c22c4c7248059149231a43a986630ae20a4c1e483030066312caa0429380b20e4443f8e050daa29246348f090ae21d4c1708b131c9235241e68303017a02fc14084c9029213141a68343021e0a4c67386ed146611926a4c3af178e0be41e58d489e13198c3a9829d231600d46ab4c6998d20b845898e49053a0f4c41683029e0b)) (q (ReplayFast.packedGroup 6 0x20a489e85390ce605fc5978311192e2f4c449909d081e463c5f281fd0e6e34324d2c0590a8e24164828551177a15445728ba3177e2e5453495f7212d2416482895b12c30f042a88ae4920b24144adc551177924f634b95a2920b15444798bbf0aa224f43cb890511f21eb4887893f976a2e8cafc85a6927b15443c9893f221e2584647893d12b62bf24b0c9ad183e256e84e840f0a4607f42f084ca927f23ac8488905a3e62e8a479c5511729224e379833706720db40f7909d16a5222e34b82de88cb0f84232403780b2156401b46d3876e29a213ec27d155917961d793131bad01be5728d45154500de02c855b00de00dc02c951f16d600dc8c58059006e01bc5af86d32a422dc40378b6100de179433d876b11f623f445c8883006e543c22a874f00b2129c5b6888b079a23cc52e889316cd23ce2bf93869127196437885e92d06377a143c65905ce096c143488baa1e19bc1e588a712b62b74379832916ce427491b81fd18d51c3647c818511151b4e2a88b6280df01642ad806e8247163451c406f80b200dc037918b2a3e1e3c63a8bde80df016401b86d31126515ca908551127e23cc1b8867b28ae2d240ac84550e1a01bc0918b3e91e719ec6158c0f1506056422a806f0245224e1da882d8f1e143a369c03700b220b42a8918b28ae1e3c4498b931746056422a8679175a299caf788fd11f2427c3694893920a224a416c037076a016401b85510f1e15fc41688d5879a543a416c8d517262eb437e882d2bde056422a88fd11f623e444188a7227a14e4252962b0996103c5d348d5a6260ebc33c870711aa23cc3b54905a3e623ce47c913d0246346a46ac679173a2ccc0ac84a7226223e489e909f0a722b84318925691931bf43848b3c912759ec5ce436597360d945d5488f84de3a3a423ce27032a3bb2366c55900b11b1e3838d44806f01642ac80368d471bbc391468186f61d0a07dc14101f5179637e870716f10bd6383870b17b900de02c855b006e01642a882f517d22dbc5de8baf173e4ecc09142f58aa223242a386d70a8e15445ca8ba305ea346c33f964511f21eb484f83bb1d86443c5348d0717690bd633f964511f2427c1dd83d105ea17941c7905f035e235233fc3dd164517963c98d1a8b4f25845db446588aa129cb2288f9227a14e419e815302fe060c75584651bed1496292858689c3118c65444899a8a42bc572442b965e2c745ed41f7951e07dc56743f1964207dc5d6436587be2cea101d0eb085900de02c855b006e2ebc01b80590aa2151c5d14117882a1a04385858d094e1154091888f111a219c8bd88790912120c6428c4f09ba138435184910bca542464889cf0f9e09940574037806e2fa402c83f1006f00dc5f08059040600dc08b4333862610aa08bcb6f17f215443838904806f080c08b836506662f7c377854716fe2fb461283bb0d0a340401b85d9231e307a199cbf91192195c38383bb0a8e0ccca6486c7184e1bd4680939118410cce383833317dd045e101811716d20d942d3854716fd169e33f913111fa45ec2d385471a0259a42ec918f16f9169e2a38b7286cb154402c41178406016438f85a70aa223cc1dd870717f2195c2a388930d8e1b2c36686f70dea47cc47d8879105e23f44338707134a0f741b295fb108e18c44db84151a0213742708c850bca178c08b49b794fa2bfc8518c1c934b2d145a18961a7223402449c5471729080e02c88930aa22ec45d782030a8e3002101c2030a8e2dd2101c2030a8e300c416c1f71671080e1dd86790a8e2ce4b0295fb105a1bd453c820317fd253eb028b209127016444983f117d124fe5fd8371166d224e02c889316de1544b0b8dc9177924163b588f9227a2e7c0918bbc9127016444985511193151c5b1489380b2224c2a888c911e7151c5dc48c98776195c33c854729922eea449c0590aa20eec2a38b9523e623e43d6910f10ff49045da420384065aca416c3bb2c0a1bdc37a924115f91ef61dd865722522414368c8f90f5a2a522f0c67318d50ca645386f30caa17a4194881088cb22046a140599406005600a887f2baa00542b7882d178e005443f84650ace01643de95b717661d3c5e28ba517862b9c253858d0bc231ec5924059802a21fc232882d0f7a2f1c02c8daf0da11746b5187170b2a1d5433785d08da356dcb5187170b2a1d545e28b2515ce29ac1b683bd0da22f0433485d18ba256aa3dec01510fe11941f38567105a2ecc5d28bc70e02129c3a78bc5172e2c94552867b08aa36bca638c13060a29ac1c08ae70cb2096c379836d062234dc3de482d802a21fc23283e70f061c443c086352301119600a887f2baa11942b7801488cb2e945b2801510fe11944168bb311922f1c5e28159094e2f0c5cb8455112523263c1871129d22322449c539129e5862232cba5002a15bc00a856708ca0fa44644465802a21fc2b391830f0611945e345d18b2a17442318223195e03d477744658e022f145b28bb3172e2c940ac84a708aa19ec18a8539111e224c8bf86d314d63b24a2b962908c923265b28bb3172e2c945528159094e11548c288c891e319ac3554117822e46aa43fc87f179112a62c784a9137d21fe4e9882d8ace00523ddc6df0e8518ae23285388b773364ae54015940600545e5446d80660f8cb3187b51059005600a846d11a216ea30ac4b524bd) (q (ReplayFast.packedGroup 6 0x437210dc88b05be0b645848675041e4f64892876b12f623f4441917b11d22bac5378bd717b217145e640a5867a10ac49788fd1106134c1fe840f26fe09f41738a6c806720b429280590f1e00dc01183a1073e0e6c0b381630aa21d7c1d787911b5e1d64052821b00660b8c86f93cf1126019475b935b0e3a0d8ea86847485c700cc3c785a707020e841cd816302a61d7c3c888c91aca1b9c33c876b037223e489e8479264e114c3da8caf05c614e411184a50e3a20ca10dc52500b21e3c1c081530f220c14110888121be4f3c03c81b904363594373842b11fa23e440a913d08f211d4229848b081e14e4352827d094e063c1438a668437381c0c78f88814b20b429280590f1e169c01b802307420e7c1cd816702c6054c36685510ebe1e446d7875905ca029486f93cf05a601e403b806504360d8c6b286e70cf21dac47c913d1d6e4d6c38e88332a1a12946f2847a86c70b943c783810f223adc9ad8619231e25ec70c818f1f41086e0a9821b067b2eac5dc8aab165611945cd421bad6a10ac49788fd11f2220c89e847908ea114c1fe840f0a724dfc1b140a585ca1e3c1c081530f2223246b280a50372001444582d90d4e4f6427e90950c2102963c7838111921b9c3c88d65085624bc47c8c71227a115429c857f10e1008e4168059006e149436685510ebe0ebc3c787911b5e0e042d380a51102086c6b28893067a026ca2d81c507b20f8c2bf912904c623f447d8883114e12442638e4b0d4a04dc0ea87f9117a23c486080710226008c35548f1803e23c245ed12911fa22e440a867904fa182c14386ad0dc2249486e46a584c63e447838f931ca6324c7c744c7a45e11cc231848b00ea4302248c92f098e43040388113004612dc3558490898f118c2399153098e1246b159174867b224c352833d0921224e18286131b090cf62d38d650cf21dac47e88832bfe5a3419e864122811a966b285a707b20f8c56b912911fa220c19e84918922063c0bc8de689233d140c18df0867b24bc23a83fd26fe103c8ba421b91021e446d782e928b6179c0e2925307b20f8c3b788fd04363d640bc8f8884371d343c78791067a4304038811300461aac10d433d8e9a1e3c3c8846322a6086e4498bb904362aac5e78a7108aa4432174c2e9031e05e46f442e9917a3d1a052c52500b21e3c3af8791006e0a04a2d82e92d1a57fc0e2857f067a0294777433d8b4e0e0449f8d650cf21dac47e88832d1a516c3ac924521820eb400e84630dd2049432880770c26442c74b82d90d4a24ba174c52500b21e3c1c0893f0dce1e446b2828128b61d7c01b83e315ae3a5c11f842b125e0ba447e88f918e2220c89e84550d4a15fc0e0898309220cf4438c4a50999124651f849100ea1154438895b1d2a562421391c5005a05fc7a68eff2a2614e24adce97147e1a9c74346a5a182007c2318a3f08e61a9c35283fd242a23c48ba493f927e062c0bc8e98927f3d1c0bf8ea6920b3e240c58ec6905b0164416852491cb384c0c78f9a919323940c5818f1b9922f60c18df2831b3d6c0bb818d1bcd224e4978c4522e91d3eb5a8abc8e1b2f845978bd317b6549c557442babda10aa295c52b18451b9e57286d796460db45dd45a78e0e2322292c6cd060110ae590914915410c0602c855b06010ca68c4842e86031b5c5f48301006e169c36b8329175e0c6caa08153094e10aa194c03706021c341948f0107ae1b9a194c6d7175e1b5c2d3803706020f8c1388059094e0ca41d48153085727dc5cf43298e0e129c3a78b9f08aa0ca422a8707094e47cc47d88f9227a14e40a99541061e2bc4339874f1022263c4d68bd286031b5c2d3870d006e0c045f48525175e2abc30f8b9f14ea10ac4829644885711543a788fd221a2f4c965842a8a4b2ebc55784a70e0e2e7c292830523de11545f08a750cb2096c6a588bc8a4b1154925956307b2054c6f543018dae2fa436b8baf0dae169c386805911262abc180890507ae129c5cf84552c8a23e489e8539067a060c0c28b2f163a2f6c4c7868b1336591c8ad956904aa0764b788df486032e7c5978b1d17b6263c345899b2c8e0bfc18081d90a49224e2d386d70e0e129c3a78b9f08aa24fc194d1f311fa23ec47c8883227a14e40bf818517c220a45788be5165e0ca41888892927f129c3a791f311f22abc383842b15e22cbc92089b6920b2abc1f08b2e8daf151c2d3c05912b601642d386d68e6f199423c45a780b200dc39b8551172a1a145d191f311f21eb430f8a690786269488785a68e6f1cdc36b80588e6f1cdc02c48f382f23d9a39bc551174623cc2a8896115ca47cc47c87ad221e3b6c49f8bb88e1b00dc39b8905138e2fa43a7831b175e2e7c38684a723e6115447e88f9102a44f429c81530306558caa08a75155e44341438bd317c257e421549c78a8e241602c895b00b21b5c02c890511e6273c4e383c313a7154453449cf8aa22e8a4e3c685138e15444d249c7a3e623e43d6910f0aa2169e5da887f0b4d269653495e31775241639b861f006d1cde01b8059120a1cdc4d28be915e20f5c3a78baf173e129c8f9870708aa23e489e853902a64d5459788f1136f325c5e9473780b224144d2873717d21c365d78b9f094e47cc22a870c8e6f1cdc48249ad8a4642742078d0e8e6f1d3c5f48baf173e263c57884a723e61c1c22a88fb11f2) (ReplayFast.packedGroup 6 0x2ea4382916f11fa23e447f88671172427c3f987af015e026c0e5857c83fb154400a41c98e3e15cc082950f0336159c3ce419b864a35e208bc023022e072410041178336041408b81f18f06462a08bc1c90046045c2a28bba822f066c082918b0f0a045c0e48023060201bc28281f10a8a462c3c2950f07922ee45db80030ba20e0436b821b060a406208bc1c90336008c18081050ea6543c8c583cd0f0a01b408b8545177625b45dc8bb7146a000c3498bb5213a103c7bf81fd09c2132a08bc1f10a0a2db44c38bdf022e2eea0f8c54517762ee437992128393159c0cdc02303e2066c0e482018a8a2b920e4c1f103362bcc1808023020a4dc456e85e52a1e0f3438387b915da455c47c87f304f623f42498937214e026c0a98899216207240e58a85090e4ea457541f1804604140f8854515ca4dc42b98add15e624e4a87918b214e17941e6879d02a616ec23241f1804615cc08283df03e2459410c879d0a1e04141e6806d075e008c18086850e0e1dac47c909f2472572c100825912122db47338b6684b32ab47338aa68403429c0a9806d2b9611841d7875304022da4345836b143d08066a2831307262aa412c892083e30f7c01181eb8a8a346a0cdc0230ae601bc2b883df020a008c180857300de0ed43dc950f075e0f3403681eb23e623f447c88ff22f6427c3f987af1c72429c5f8815302d2026c0cd857d039607240c581f116d60d941898393155618c49d4939717ad07c6853815323e623e484f88fd1172219c383827b015e255c24381f0815f1a1418992e50726189431882652ade1ab424282410fa602ba0f8d1f311f620a447e88b910ce1a14383874d12b2255c5b48713275254644738a9316ce0c3c15c858b0df219544088633067212a4ab784ab08ae08f40f885eb21d1066e230806d075e1d4c2498e9f16d60d941b580ab15561a5c16c820117ad026e85381530a023a740818e9f013615dc0cd41eb820a0f7c03780230f72543c1e6806d04f60ed43af83af09660c043a98b71132e26544c88be3062619ec24984611c72429ca60815302ca05a40da8d7d04c612242be81cb0392062c0f58bdd05ea080c20a808f03be121c415884310f60e4c26e86310d9616e48d78338890f105433d886722f622e42418487189e446c31185e311761ab20f5d0a702a62dc418984b30ae61c4c9d4951911ce2ac45ea95db0caa210c45c926b0bb207aa244c89d1136219c84f83932bb618c4558848327521292131c57317e2429c4c8899516e20f34036827b076a12cc3a985010a06141c74e90d916623a7c74883db1da602ac2bb872b1f2243dc13193fa87bf008c2b9806f26e215c21c7c6f914a90c06011806f071e159c037802306020e3e2a28b94860304141808d790eca0c960b58218860301bc5d087070046258c5708573020a12cc180879d22ca429cb3c8cd916be0f346a295cb153d0c060378ae1096604145d0878d173657b447c909f2a1e0ebc853967902a62d7c18985af071d008e011855b00b10416192806f020a0c042b38488820b0414578832580de152418042f787be318429b41eb9b1e0c9421381eb0ba904160378301020a15245d74105820a143c03783010a922e7c5f291f30de6141447d88a70e062cba082c06f060215cc24884c707a204142a483c117d2263c5ed8c550966118471c8bf1214e16f4a608165041e079c6be82d90a524f3c17b863e86533e141944105898e0414248871f00de0c04269854907822e7c5f4898d13162dbc92093a923e62f4c8898a7489a72ec45d78b610dee253a263c06f06024dc41e0449180de124418044a5882a2f72248c54907822ebc259967917d22abc3638b6e88f71bcc381406f8ade01ba1dec57318910b8e2a48545185101be03786cd08f615941e0950f0f6e0f32143d2b51bae2b7210dd6b5177101be1de806d0ea60a1c23d868f04361b3422e936122561594171845d00da1a3c895875326c21c1c2a2806f16c507de0fb8a9a85c72eb41718ae288f70ef410d86cd0ae6588a1dec56507821b32171c6fd05c50a1e287821b8d9a0a1c10d439d8a8a2e8a143c5650f720f0213ece3516c1086e10d856517461514366421b873a1b3410d8565078219bc22e827d0c5e235213ec8d50e0e1d341438bb915da2aac25386870ed623f447d917b2a1e09f45958bd711ae1a0c9c88bce850f57b447e8815077a294c542847b2cae0a1a23dc09b08e10ef6af688fd117220542a283bc84fb19bc3a985950d2a1c4cacd827c877b29a455183bd12e219f49c88bb487831524244439d8d9a086c2b283c11b5e595c22e927f0e0e0e721e0c6cd0aca11ec1e084898a8a2ef21e0c3c1134111ee36685730f36086c383856508f60f446c58d8926c20e762a2839c88f719cc383845d0eb209ac31790e311461dac47e917b0a922abc5ed8b2f2c661c32232d0b1150910ae3308ce4873b2d8c2448aa2867b041456e83bb15e10b8e5b08d45154109f638990e3073a3344376421b8d9a15949c440a58caa1692019c4a71ca9008e292918b0a4a543c02c8583006e008c1d0839b105a016429286cd0aa21d7c1d7878f0f2236bc1c085a70066026ca2d92f9299e131c131807121be06d44c18e4b0afe086c19e80a50cf21dac47e88151172241435281d50ff209f45298a7306da295a13ec6790cb20a1c356889f1256)))) (q (q (ReplayFast.packedGroup 6 0x94c0909331038a4364147878d07010a3e2aa828e8433008c036855504324f1c07081dd028a498a147cc650f31086603682191946024410c878d00da008c2b581d101e615542b081c51102127a10cc09100da008c2b581d101e615542b081fd0f320864048806d0d721aec35a80230c72071436c8ee1110222240c041d1988e2c3a079c1bb00da06bc07981d12406051c14041d1812206bc07981bb004615542b082e903320a040e8878d090907462aa960b07a2146425e40f3837601b40d7809101e60e04901878d028e07440c040f380da024435c86b501e60e54100c035111103ce0e081bb00da06bc011856b0aaa024435c81fd0ece582c28c80e10d721aec35a8ee10db256846ab9467051e0be41d5941a814308f421f406d80461584050809104021e341c087910956068c0368485073901b610080910cc61e34050802309561e4448681a3035e1d9c0578487028a044c07984b10ea60f34036810509c61c6c2658c590d3d12ae050809104021e341c087910956121446444ab812212ac0dd81b90402198c050876703fa008c26983cd074246441cf878d07021e443a990df279e12c403b8d330e3608ac24288e50a1e141c7788aa489a7198c3b3875300da0f248c984d315a23eba269c0f1264e57aa255c0a1012208043c683810f22121417440a1840202443c880a101be07740a280232632498a050c20109561d4c01180a109a602249858537079a533c0b191b709c114de98580890ea601b42c984e32655134e050820101221e343c884d289c3138c93144d38702127e242893e814312ac10080a121be03c4038849e8143008c10084ab01221e443c6875303fa13841ec81c309a60f341f183970bce0ebc05084b11a66132c37d871b081e08ac287876f11f620a42838bc7164a29ac5e0892915cd141e2a282bd15451216373854509091386440856b0ea60714a2d8b0f00da0a5434884c72ac24892269c7531b5e01b41f5952d098e11bc91244c789d23dc2255c0911ba60806100809103fa008c2aa856b0f323194254c715279e4364258923b09961d142ff85c08433319407893cf0bda12c410c84ca894b063c0c58db487eb382c0c78f8c83ef07dc569420189521d6404881fd004615543cc8201094a319428c8c5d09560f5c1fa80a719690fd61eb826b0cce008c38a8281055e12f426083f500ee051c3a286072609072e65381cb09e2241a25ec759072e12ae38a84b109960b4e169950c89530f44252820183fa008c2aa856b03521e64057890d26521c542588c650a3213fc0a2820128b2465a252c09103fa008c0c088810aaa15ac3cc871509621464265866509fe237c2e04491985a3ac2244c66508c611e2243d34708f232f41d64485978e509c573446595220dc454e445795a20bd682082f5203d10a606480d71ce50d8602583f319c10246011856103fa008c048842906c215543cd879d1d821d4c38a863702090d862148091028a044c0798023096207f41ca83610f3a0f7e38a8d3287ab550413882d911163632080c4bd064604021cec39d030605fc6e6439d9bd2065474c433984ce0ce415742938dfa59b2062c2972ae10246048836103fa0f7a048c0c505ca0d840fe8023075e1e6c3a9879d0e2a1464149839d0502220425882d3099613fc2b591f90b82051c30987451b5e176404883d907aa115c2a28bb9177e21fc32a88a888af2f145b28bcb164a18746d888c287ab119422b409180460d8406281fd0f361e7438a851905260e74140875305a647e40a388810962184c6d780f51a660f5476980911c46063c7d840918122151459143d5873a0d8406281fd0f361e7401187150a320a4c140875305a647e42b586131b5e0f547488457978a3c2c5b28bcb17662e5cb38886087ab008c0fe8361018a1e743cd87530e2a1464149839d05020b4c8fc86131b5e1194048439d80460d840fe879d0e2a1e6c3a984b118ba0b4c2428d32824304841bf4293853a22dc7729252818b0d840fe80c507bd06661ea81990cd903161b081fd004626cc2148023073a1c5401a80c523fa0e5407a40c5873a008c25884cb006a10a4440871509fe15ac2e08c5d08ae0d840fe8745052618148cb80f50dda4c14062879b17221d7c8a044859016348a232c5790aea37f40c18f4c88af0d840fe83df06c207f401189b306c207f401183950f361e743af87150852220425882d3099613fc2b591f90b8201c40a387450b7e11bc338442983fa0d843ce83f198ca008a1efc79b0cde3b021cec36103fa1e721b2c03509c50d862aa802286734a0488482d8818b203c33989c3018a44dc23b432586c20aba180d5550c0626f212cd0431e62408412c8e7285eb39c479782891ff90ae67858aec84cb092488542638af6368212cc2891ffd086628c84b10e2a48ec0b3882284034ca40828597085107f62b680228397499c84993cc8393051488286c283373b7c7b2817b1c35045e0398d28820b05148fc40af80c6320204dc16b0da901be33785ac80470414011806f2a3e0052037c1170046041403787850cc61d841ce406f8046045c082806f0f722eb2037c06f022e4dc41ce406f822e2ec438f83f116c1008e0118117073a07f40e48117020a2eb4a87819b0f06041403781fd2a1e0ebc08b8b931756124c5718bb1214e4dc40a98b61079a42c413d8aa12752) (ReplayFast.packedGroup 6 0x1bb2043c221047e3ebc04384a505e2207441080810fce32542148dda839300241e581c90f3e582c3cc868d0cce1d543ba828d265206b42b6919306c2194424582af0cce1d543468651121a4ca405783c507960a74ae894590b9635740a292590c2e30247a942af87961e7c33383c1069a4fdc15743c1a63e02bc231845f19ba0f0414b89a706a50f0640781fb1ddd0d8698f80af04d209b47778341868625f2146c009079607243cc879f0d1a0d0414a90d505190d0600483cb03921e643cf868d0cce0f143ba8fd10eaa0a041a1836285530f046d941c980120f2c21f8009079607241e282a901be57440ee814508fa1bac248846129810aa600483cb078a0aa42b08490855307241548361002a164c2b8845d1c6213241a04593802a38c4235c4c521490d8600482a906860f2c0e48295053a0f141d78153037217b40dd87570a7a15842b286ed002a1bec2a48baf17ca2dbc5f48b9f21461414858898f17a62abc97588a10b76222c5eb42a980120f2c1e28491001205d40e4829505521d5c29e85610afa00541b0831d2a661bb42e4871c86c315840b2853f1c6211cc58983611a7d072600483cb039210fe2b3828d8ada0f0400a41c9887e0a5c0e4800907960f1414681a3263644144d381af028a30241a986eb063e11ac248428d887e0a3414f800907960f14b5c85a70b2510fe004843f078a0f2c2cc96b9035e06b414785948b4f190c793443f8012068c0e483cb087e16661a68e88839300241e283cb03920be42cc85a68b5b2b445aa45a7ad7244140d781450b29169637280fd2bd5166600481c9051a199c1e583c5264a164a006c12b0019164e248857d8eae436a0e4c00907960f142be8593035a06bc8c981c90b29165ea5084ce8393199c1a68b5d03911656423894b0a8a15244af90a71701164eb5c857d8012199c0d196b7069a03cc1574539987230d42ee898088d711ac2a0418d831a382229bc7990a0f3a8c73c44e1992a3702250c4350832212c25044a5894a201200ec01f002e00741368ce289a7401c6ea8f3889831dd43bb8fd0897b41b42ba906a89571b149a086c282f7296c5ef87211c5e3ddc0bd8efc89533dac712817b1dd5127e7278dbd02f638f2242c01f040902ee05d8dcf03063a6a21fc7952d6d0a961528ead032a37e2214c18b1b810fc61b29262873b3aec2e19638807700ec00143959da23d7c0bd8e0e867b0cf46f6818f1e990cf60bc81831bf90a266a08c831ab6349c1448cbe80db1bf49ce872680474c24ac24009804601b400490d907e101b61c080088047008c2aa80091382008c004806d02ea0e040a3936307090a4e149850e86730d7c7fd42ed87c609c48c8400980da462c00441339a3615146ce40a3a77e0e92004c0230aaa01b401191d30672028c0d781a300124f1c0999151098104ce011806d0ac20bb2051c02300da15840048485026612a4051958d208d0ce600493f7004601b42b0800906720f5c242829d1f46063c70d4339804601b42b084851f46064482342ed87a20cf2004c0230aaa00220dec1bd030a065c75042b984d649120decf6702fe3b9a051c0a31f4504ce7d181891dbd032616c8ad0801301b401191d3037a243403680230ac2068c0d681a9035e0ae41ca83d107ae5a3426084850a3e1b7c374901d1e5a39bc7fd81050192375476f813300110ae6036849f1ece3ccc73a9047204a417c21480ed057e3254854943a837b06f4036802309aa15b42b0856b087e06ec0da81b906720f5c13d850f090a3e8c80e904f1e5a39bc06982bf05723b7c0c388d91c361fac15188251fbe08e417642b9a79e415c6b082b9178a2f1c37986a725ad0ce603680230ac20e7419c433d867a0ce62429046837b12ac486833907ae09ec01183d100da1a842b081a3035a06bc24291932d1a3d9480e904f1cde089406482bf151a06f4a1d44ab86720f44036843f0f9605ac1eb81b9090a464c737901d209e0afc2cc8aa4895347547d1443f804601b42b084851f4605e47b243398d420ce403681a3035a06bc21f849f867a4aac42e443fa08e40947b38e75198a417a19cc06d00461a8426a833910ba3eb48239025087e08fc06981bb036a06e482f8f331cea25cc15f8a24887f01b442e8ad4867309ec01186a10ac20ce41cec3c11c510ce6036802309aa3eb482390252dc620843f3833920be25cc7998881036a3b3219cc1c103763ccc4ee8f668217042c81d428f80a20ce210cc22b045a01dc6ba41fd9daa062c7cb41cb9e6e39dc8269005051240aa090cc43205a3fc41608e68821740d4734903102163d8a079c63d1b510246b2c86c919b501b6048806d004603cc09081fd03460864175828f072a06e41c092030f1a01941e883d702c6059c1cf83a123260a5c0e5428f82420864011855503fa068c4648561051e1464242428f82420864011855503fa068c4648561012201b435d966109090866048806d0242008c2aa81fd034615ac0dc8dbb0ac21aec35084d521b212a486f93cf024e12141ce82191f3a063c70a421984320a3c8d2850c873b3e7c0c78e16851f11042219058843315d42bc8f9e83fb0484011855500da07f414093c724c507f609080f3004615ac2aa809100da1ae435a888127ee0664aff81c5072a00d4243950505f20f32090c0f3004615ac2aa809100da07f407081d10432)) (q (ReplayFast.packedGroup 6 0x234048834309c61e740878491078e5a341d482771d6d0246002806b011a15b43ce81c9035e06a405781a30012462c1e9894103ca5a34080827709ee023a046c00500d615b4048879900120f1c0e481a3035e15840f5808c812300140d781a30392024406f92450cca25fa048c009039200140d1806b0ada1584486809101c60c0cad281328123001403585610ada06bc0d681a303920024048834301e60eb40994091917e03cc4a083c70b5902360468bc70f320f1c5c1408d921a023407183032b4a3672046c0f312820f1c6ce406b800a06bc0d4890d265202bc0d181c900124c7c00a80992cbe49840358343028a5164046856701221dd41b14091864e462c0cd8090811b001404c81a30f3a02342b88d79000a06bc0e481a3015e0f4c65c8940811b00241938005035e24340e480992cbe49843ce931f034606a400a80910aca462c0cd406b800a072404c81af0346082c03580df2926491404689410cde19c43bb918a80d70014994856f0ace243493081c92cbe005498f81af035a06a40d1800900d61e7c3bb87750ebe02d49a3847508f20b7c9178453040e04242eb85450aea05ea035c32723061864035420b800a06bc0d1820a82f72edc5ca8ba317721b8c5dd4109872a127c2a282bf0e9d02d658a857509510266002890d03460724004809901c6441418181450c4256941e980b50f0a042205ac0050346072404c80e3121a0c0c00495a5294a0f4a04cc005035e06b44869329015e068c0e48009045a0d0c04c817b0eea1e1405a86ec82f700141169329015e24340a2945902f656cc2b8417b828a4ca4057890d28b2570a04cc14528b20d341a188bf01e61b146cb894112420264af8817b0e3a07b41a0422d800a243493081af015e068c0e48009045a0a943ba878507a6250418d827705190a96346890d24c24c7c8c18b8d0dbe1b741a985972c6908b600281a30392042406f924529d63bca084d5c3021215c2105c015263e02bc2a28109099a45447748d1a80d701ac0484207a60237fc112419b8a8a0b8c4a2417b8d1a12aa084c4b324a23a72048cf751e8241e482d8cf9207901ae0bd819a800b072400280078ea6466a002c1c900120244002806b28b6001c084877508c60a020f2c3d312820c6c6644109800e02440048799078e03fe2b08132800f024400387790eea0724035945b000a00241408343069a387c00a81bf0ace15bc1b0875f0f0a54342d98545172a2ed45dd8bb9146a2e8a05acee907a5001e0e4806b000a0244a2d8006816711c42b8406b8166024400484b100d60c6c1e387190f3101ae00480b3000a02440e483d30ebe02d4035879d1aae03fc1a184e3276e4ef491284fb038a0fac310869100e6316436040ffa4c60fc431c84e7063a0c7c1f586210d22018ca33808e80d712c43bb871928ce0c7418f83430ffa101403590c0816b02440e483d30ebe002405984b1000a0a041a48343069a043c17484e3276e4ef438c84fb0f3a02d435d8561038a0fac85e82c503da36747499141067a151439089ae816b1e740049225050204440e283eb0d220394360844f268e0b72059c00501220024059831b078e582c3cc877504164932059c09103920f4c3af800501661ddc3ba95c101f202d4a33835b218102d604880b3000a57049f08280816702440e483d30ebe0014004879d01663c2485385711e0a1a3cb53946708ba459ca7596992182337405a950d1dde07941e040b3800a0244003c79d214e2b7a002c1b9000a024400484b101fe0f1c3af84c10f3a06ec0da85612caa001c1a180f109c64ef4af586b50d2208b40598d9c800f1a843af83c707e20cec98585a50d6a001a002c1b9000903fe0e483d30f321dd441940b5ac720e74a4b8eba800b002419c83c701221d7c260879d01fe072400280892b1a533c03182e1099a132c92f834301e217b4a86846f005206ec00a8db7016607a4490871c81673a440ab877b057a1192002c00906720f1c048875f09821e7407f8005099613341a180f12a1a4d1c665857d2bd500160048339078e02443af84c10f3a03fc0e48e4905c22c4c00280f11c3e044448584c90d5e02d4a7895eb01663eea05acccb0f3902ceb29857d04de0c0a002c1bb16260b8472481b5001213043ce80ff0d420c9c2528faf007a24b42978127029e232400386bb0d6a0c0c27e8dbb000a53c415b82430886081c0b8857101ce11fc05a80b30f9e1f6c3f3810909c1081e15b803d02ca15942be83f904de0a941fb89a3040e1f3c6e390dc81ff03fc29e8efb2bd5001e00388c8867302440e483d300121e643ba924d0a7a0aa2048c1c90122516c21f40918852002404881c1067218e427d84f30dda0d0c8a84339867202421adc07102490ce621493e102e9024619c85610ad615b421481c507b207241d78009231612c41e9924d07c62c4437d84e9099a0d3484e922507fa38c45e3853917d61f7c3b780910d92275a19cc429038a07242c98429039200248c583d3063605d419c835a8b270f9c248d18b07a5118e1a193b6887f5ae4214d18b03920f4c0b582a887972c7c2498b2a87834b041a94361838a516c19e83bd05c71414171435b9c62005219cc4c50992138c48590a50c9215c2178cdcb06b60ce2043c66121e1001e2528faf04420afc043823f000e2072157c64f29190a3632683532346) (q (ReplayFast.packedGroup 6 0x16426a81d51daa284479281b309ca13bc81686ff1a6507566a888c11f324ef4264931d0b622b6c51541c7a07a15dc00681c70b0e280a08bc3270376075481682b321b23b5400680e906e62364a0f84d506be045c1c089551fe21c7c650814f207a2f9c2bb8d2d206a40c49ef90fa86e73b54098800d0fc61fd40dc93651cd10ace0dd81b5001a20f44ed400d82f23d8c00681d5836a3c92006c1c703fa05e47b18191204a51a480e8009069a3b14193818f1c22003473480c70376045480e8137107a0dcc41b87f9036f46b40ea400d8566516c00481b1036e3f5413d83271e4a00348164485818e0dbe0df8e68803b199c00e413fa07601dc2b9813f029a05140a5812701be40f476a84410b3e00b480e8f25009e17bc7ea84850fae1f743f087e322be221c289836f283d12164998da3064e409486482a3090917be0749311066232b22dcc12901d2225c083822f0fba1f8464d908510a6221c81f9031080617bc689452b84ae326a239ce7b1d0210ec99f43958012283a080c5550ab611cc080860d0c1e17643c983952a420b2414785230a5616e40ec85868b73247c48b89231a022462295c66508ba1a3c8fa84a90b724f5a239c55b0f26148c9a393270cca55b42c383952a4211cc0248c5d051e4f74487891f122e248c4e58b1d123111ce3c985230b0e0404306860f03b10dee4f68a4d1442286458e8a4285ff4e1450641018c5e26d43c98ac50e6e038433286bd0d2218dc080837b0c4a0bfc66086770e8d0406070810086f71e4c4da86650d7a1a44562873701c218dc29584730c7a4e34205837a8c7b0a74312c5230c4914ae39f852b0e8118dea908c5d051e2452317c7930a46161a312c7472ace161a311c5192cc1188634d8780823303b41af8118858b020401582c4854b0afc152435d9cc60d7472645638962158a30ec56d00b1082e2b585550c3a082c2aa85611765082e5f9820b285a280c0ac883f0ee223e484f8bc91a22515c535461d8aaa15b45e546198aaa15b41c58b828ba31744292441f94be107a308c1a12ac518163c192928bf71a2c2fd964889ff12c438a851918ca34cc27f8343110117ae18e958e8bcf00240848d2b06b517962a48c108bc7197c3ae41ef83de49922eec009078e00da2e8c0091a8e00da2e5c009139509b61368a4687ef199c1fb41ebaad25b040f545c98cfe2d8a2e2c715097612aa1e8c2e7152505461e8815107a5125e38584968a6f27f44ff8b1d140d00d638a8743067614da00ec0350039001e01a800686d700d41b544c7806a131a082c035020903ee01a80fa8b0b00d42c245c1806a3af22dfc0351b6d16ee01a96668b7300d462045b3806a4f32046c035011916be01a8b0c85a300d416845ad806a387a2d3c0352b01169601a8fd08b3300d46e84597806a4382049c0350125165601a8d988b2700d4af5457d806a29022b1c0350e31087601a821c8a7300d46374537806a545227ec03519c513ee01a95ca89ef00d4a7844f5806a56aa279c03526c113c601a90d489c700d4a9644e1806a54da16ac03505a9130601a94ea895700d492644a9806a519a252c03523f1127e01a9308892300d4a3d446b806a13d207cc03501f111a601a92a688cb00d49a84463806a4c8a227c035261910fe01a88e681eb00d407a4429806a13c21fbc03521cd0f8601a8650879f0eec5b643c19a9a276a1cec5d92d0900e60ff8038872b19949e043758dfa1c244f543718c7a191435e4363989e2aea1b0ca0b054327c41b889da82a3199c13382f905424a0a088c11102a10d6e2b985550a490d0601a814724363af219ec0350eb249348fc428f8ae614920abc28f02ad0ce6125836885ef277c3b542e98d0e0bda101d08b04050a9e18882a685c704ac1e7422d825a08b216ec697111d0a2e1458edc858b00f47fc400188760002153c3e121990a9606388b0851b04bc2b142798cbe23d2116c23506e9082e0048a02840f00244e841eb962e0d3a0ebc06503ad0796073812483a3249c4c241c987ce15c20cdc55527c105ee0018bd682670a8c43541098ae6155401b40ff8d3a33fa046c2a704f1001e002808d000e06d42b693e10301008e0028198800f001c0468023000a15bc2b6801501fe07440c095c12d0a355471840ff800e02340048005004619943aa80ff008a3efca2d92432a5a32bc087818081ff0234003868d00461994ae086c280470024002802301fe1dd43bc924d249643f4a67806319a103fe18d868d2c8e4be463982ff258611a2011c68d0eaa159c2f69585004626ec3ba8c732c8d023600380050012023407f831b2ac60eac04593d701e6543c3cc410185324e9a07fc08d01fe00140c0810103ce1324235912f0ae10406b538ef2811b001c00280090112023418d81bb02c6028c30f863d0c8a0ae497c86c100c600149e9800906361d64654808f249a13c42e1871c811b02340034099994a35c40c48cf6811b022404685ed0a7e158400a810119461e6404c8e30820302342f68561002a0024088800522ca1e647188cc70a5d0266264809185c2530a046c00522ca1e641134007800a001c0cc406baa1e087a003c009000a01ac3aa82eb011a001c3ba8091063643f4a868f6081231994260408d800a01ac3bc850680d7459429b40078a0e001601a81c9000e00140e48009034602bc0d7806b0ada) (ReplayFast.packedGroup 6 0x3b144df81f90de20de209ec00f1f2e04fc79280090256031c0a5804101a2003c7cb80ad027e3c94004921f203a01ec09e868901da0f6404280c702c2057c22a826100120adc0078f970082353c6a5851112d23fc488e83b32602205c7ea909f0706467c3298283075e0cb41568a52827b003c7cb813f1e4a0024095813c82971fc4a7b413f838202b209bc3431a6502b600780d102a602b40e2807b205a0b047f882b700824f842b682252d1a2b42068c153001e3e5c0638ed50b6e0344085c7d90fee3bd2068ced5001e4d0c7cb40bf89aa11fc108821322be1e9c218841307da109c81a407b801e3e5c006800f1f2e322c3a487f500f63c940959364816f003c7cb800902ee0d24812407b80f6003c7cb8c8b0e921fd406380b7203a04dc0db40b781de003c7cb95f509d60bcc81e407b801e3e5c64587490fea054c0638ed50b6e3bd203bc12b2599003e0d48f25034606b40d78f631cd240b4076800f1fe20b64160835f00ee1f3c3f3880d192a507c646901d1daa3f541a585ca80ef06b40d18f63035e40b40078ff11cd20b04a1d859f2075003e00784d503523c940d18f6301da06bc0d68e69007e01040248077016e009c0ef82dd03d2078c16f8d591faa10bc017903509b240f40a6807b1c0601f205bc077056e012400784d503523c940d18f6301da06bc81681ad1cd201040008d51017e034481e814d0a5e528c8e78e1119121f3c3ed87e7192a407439a910b06fe02dc1938ca9126634cc4b58ed481a3003c0d48f2509b240d400084d500820164281812f035e06b403b82b71cd2068c7b1803f0452147c9d0888b207e09cca49903b1c22167c0158c890f9e1f6ca7f950925ea407411e8ed502960344a4540bf80ee0adc00781a91e4a068c7b181ad1cd206bc01f8041086202fc81e84d9206a112c223903b207e40c42cf803128761f3ca7f9509203a08f41328fd5245a0b7a05fc1ad0082068c7b18e69089a112481d9031206a0fbca4f8b5a80ef010411281a3035e5a3403b407b810a113481d903129620fbc8d34077835e40b4020822b23062b42007c1a31ec606b4734808503523c9407681af205a003c81e89b90fd21f4481d859f2962518ca1d80b1206a3fc415b847f1076068c7b181a91e4a03b4007903d13721fa43e881ad1cd240ec2cf81af205a0214a318ff128760adc81f944f26023f52007c1a3035a01dc7b181af03523c94020903b00f6012c27394a3091602fc793800f23160ea44a0821f204902fe27381d509921f3c60a8ed480f706b481d859f03523c940d18e69206a042c03d8435082e083203bc44d0892042a020c07700e600040ee80bf1ec601041b382b31f2d02fe0cd80bf1cd2053c00091ad00b2003426a80c71ac607f205fc041026e04fc0a7822f28b640ec12b80bf091a2c3a05fd03b1e0202fa12bc0d5000211bc00690310af200c421d829a817f02fc02080011aa2118c23282d71fe240b41ac83cb164904fe0a980411c2204fc7cb8ab9026e11144a987f721fd07f627c8f24833704fc7cb4115834604520a7d035029e491c0d48f97001a010409b822f033607f42bb903d13324464818820d89923b520fec1a91f2e073c3fa8749207652c41b7419b835212147cb414fa06a04fc02083671e4a04b47cb800d022a3d8c0a78e69038640b47ee80d52075053e79280c7029e46b46b1414f9e4a03b4021822f09b240f44cc9031029e13243eb8ed50e920d1420992c880f706b485a4041845e01dc039807b203a32841278257027e3e5c0cd81fd041a40ec06a8fd5005e3fc40208001001a46b49d68139026240f476a84c915b6556c2d885d3185d07f680e813f1f2e40ec06a82570336093c7ea802f00e601ec03b8ca11fe2010411781fd22be1fec00685f883fb04ac09c81311e4a40f4a3f8ed4833740fc221903a827f00044864117864e002208ac1171f2d00060008f25022a066c76a411580023c942b98103022a3e5c0fe8485288603ac9234115800206a4792400180020452068c34b1fa900062b981a30b0240f409f8ed5000240ec22082cf1ec5000681d8441025e3d8c26a84d9206a0dcc70880d10306020c04f87bf0f921d2443981d5093a128c818847f241600041f6952b207d0dce7b180df035a39a42cf84d9206a136c26a8441025e051401f860908fe48bc8188373193640fc0508fd50806090c11b901d1fe213761a58e42880700fc09780a100621104a848061235621b44248721094631dc201437380f608bc21383ed21f104fe0d18f6302fe04a4076903b0ae6041c3ee87c50b0240f42208d1d09b240d42ab8e1101be06b42cf813f0b710756a20922f1cd2167c23f92c8838f127cac241b3832a4bdca5e4115822a161a0a7c4c9260e3b5208acf9703663e5c095800d207603542b987c1289a071c70885350a66053c08a8e68829f03546b1944d0e1e1354076812b0bf21fdc42787f50fde1d242808d4f1a9652c40428993259240d426e815f0d12098423f8449245e109c43d8877062a40c41f68633119e10ec2d08400822b045402280d9038640b441e835f029e3fc41248cc3070d071e7cb812b001a40ec2fc87f7112a15cc2a541b39ec6045e8d681c7022e0acc00681b30aa206d40dd81b91e4a40ec734812b0bf21fdc4a987d92976002c7088ed5099217b4a348f991ec20e920d9cd5113aa))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac66a856d0f0a1a343aa8cd1096a12fc25b84c107c2054c27b802908a60e44032806900ce28044fe8701278a223443c88a716164b5402584112a4a176488886a3017d01a628280679452150c5254065943a018e2a18a208097290c2a18a26808f15dc2ba8e56808b37ec715403985724d1a009c013078a1a3433286c30d7a095401c80e30606068c950403986361d540228365008a004c2ad804700161a3433286bd08a21b0c12a80130eaa08041e28fcd23061abc30b8c592ad200e423b8641195d0116009831b0b0e158c02283e7009501161f380130b0e018c332868d0d861af412a8fcd171a460c36e8c59099e4f841a480451ac252ac29d406380b20c6c2b1404b9f9a0012023c68d0eaa0e64278801789820722009c0170ada004a022cf411e1e15ec79f40178d1a591a009c3e70d1a252494f8095171a1b749e9918324963f3418d95bb0ade002c0f59569081a2c5c216835112363ad2005c0af008a004c00b8109029e002c09e4045808a004c02383ea808b004c0dd83e902660424025804505b63bca009c047002e24540998109002a0194031806700d257fc009856700922b4417787610bc901268de8fb4808f2454004861f00ce053c0318047060e005c0bb8000808f2454004831b021204cc024813f0319005e48a8009021204cc024804701fe0c6c0578017031b2bd4ae78570815f04240574017922a002407f861f00ce053c0318307002e43040238109033606ec3cd8177078e06320cdc915001203fc18d8047021204cc0a7804b008a57fc0b585710f360f1c05186450c9e123a07fc047122a04240a78063002e019c0cd90c1015e0c3407f817707d62b441fa40ff808e04240a7819b00c6019c18681330096012402280ff05b215c40dd84b3055e580c2a0419b808e24540048109029e515c3cd40478212019403181dd0eea1de448a80090ace04cc0848015029e01940318017008a011c03380692b82004c09f84ab249643041838177122a08842628db882ef053c0e84109922a05dc004835b1c8a04220bbc5730266174448a41338aaa31742b68133029e1e72099c915000a1d9409989150a9215142b089b0826705dc0998bc682ef05dc48a80af0a0e0194031806700d2187cb774177801224520a7c91502ee053c2a485471352179c48a4177922a053c3ad85610a4a24542a4814f931e245433187b90ece547c002414d878e374a0a5cf1f20121364807413f87ca052a09ec56f12c5002e4c2813f027a25d4249804b21060114005806300ce15b41f4800306160004498908682971ed417784f4827f0114005804b008e597479d413d808a002c02580492012120480641338c32257208fc67b2c6d047650583cf17c904561e380d180122822067c00913b502fe3788a3a817b337469940b78ce611a2058c0f10b2502b663982ea80f72f44574836d164d013e25480bc806b146401a40418a32000a00dc7850ec100668f78000801f10d458d400b922a002c73a800f0322396a007c01b1c8200640058e7500ca01a4033806300825bbc0078e6f266215440c28e510342492c2f6401b8016065c73a401980ca019c007837f1cdd002e032806900ce018c02096ef04f6003c73780491cc6011c7268019003651b4099829d1c82398400081e1009e467400592f311a5013e0248e63003601040078e6f026639840f080471c9a0064a368e41025203a4032806900ce018cb77829d000209ec0278e5b2ba215cc00483272186234c01b87ff09aa4402027c00f1cde0064a36818b1c8101066df800f1cde01247318019009e39048fe832706960d247308e750356202440088490081013e0ca891480830124731800f1cde00648fe834b1cc208c40258e7d00f6011c7268041025e3a0c2648472808300ac02792190f65003e0208049008e0d74726812d001e1fac08f400f801e0124023835d1cc608d4726812d28a101ee21984371cf61324741400f80ca006400d8067064e003c730820500f60a8c73a832f27e101ee03383270036003c730820500820124023835d1cc608d4726812d009639f40278dbf005602b4720811d065e1fa473a82970002033c2b4885f08663a14a718e7a801f0c9c007404180821f7403d80471c9a018c00b80b11c820cc419793071cc239d486481951b7d02c603d80ad864e075a03dc0471c9a012c73e84d91d061354024835d1cc608d4096806500d2013c4818e81086a010441c87dd045a1c7c29785811266396c72091c109921ecc42784728083012c73e8e81086a0124023835d1206393426c8e831cc608d4096804f0d7e457c72d8581129a125424d8947152e2542007c06500324fca006d1831f090006000800f235a3e5a000d03b00f63c940008ed501d2003c7cb80d5001a39a40dc85b7288500060078f9701aa01ec792800d1cd200040dc81c31ec640b407682e3203a02dc0208d6280f700341b740778e6a526a006c00d022a3d8a020c4d500b100360078f97001a04fc792800f1f2e04ac063814b001e04fc7928f970256031c0e6807b027e3c94076808502be09840b0813d064e003c7cb812b015a0f6406880c7007a1fd43fb87f90ff61d243f18801106e02c44ee80770d121c3c253831500821c3c344901d10620d2c05f802f1fa901060078f9702560adc0208d4f1a9625a47f8911d044a4c0440c81df1faa) (ReplayFast.packedGroup 6 0x5cc0228d3b009a0a940e08d6c809702143d040459af606a467880d5008a3604220857b00961354029c04d0a1a267c9f2404b835233c46bd80451b0215ec06a804d0b22163c9f08c9f005a06fc63f803d00a6039c07b8cd702e602140254053837e31fc01e93e1193e00b40d48cf11af601146c0857b0882035402e8d53009a014c3fc81cf0012497401b4053809a316ca7f851d1b0608ec11a8d090b2a3482025c7a10fea073a022c1a919e201746a98d7b009a16442c78143089a012c6c1825515f203fc63f80e1007a319c015808109d606d409293e101ce327c0be80448097050c06a804d0b22163c121844300b63424126804b1ad2038463f8c67007a00ac9a4808100a607943d0405b848600bc02981b527c2335c64f805b25e62ff202ecd7b0b1e16340a0825300be07ac29690851b0611346bb805d19e2067466b8b5b034901766c082530a5a10c46bd85910b1e16342c580d50af6037464f93e109aa017420d83270696216c6848801047a07e206ecd811af615ec06a804304a614b4218804d0b1e163401680dd18ce06fc63f84810832128442c86a10f5608f4a808d0881bb36046bd857b01ba03be0df8c7e81bb1204432405f9af6013406180e301ba03846788c7f18ce020409a8d81088203bc02f8c9f030e0b1209ac135034f132464f41358056020401e804d0b22163c0c381b519ae03ac022405f80be038463380dd18fe02040718cf1018605046bd857b01de327c9018327036a4f9c66b40ef8af6316c2c7858d27c2135402e833f08d635dc20d935f28bd01760048d9a80b716442c5833103f1014e2768d77008601340298439295d015606a8d7a80a7163c2c684d509da35dc21c841a809b0134678812b197604c464f80ef0272360402e858f0b1a162c9f092fd09aa13246bb92231ae5013602e805b0b1e162c026819d197604a40968c9f1aa60b0c404884905b901360268d53025a06a465d404d99ae014c02685910b1e0af464f8135025203ac6c08cbb00aa0ad445987a1010a06960d28c7e80ab04a465d80eb00aa014c026805b0b22163c2c58327034e06946b68c7f010a1e8c3d487cd100e50eca3181f9056e34849808d08856b4bec6c1805d00b616342c582b50be90af602e8c5b0b1e1634171885b057a32ec9f0888109aa0cfc20d846b1aed0af602e805b0b1e162c0978d8105ca0af4404884908020b6a172d4771b0d0b8e02e805b0b1e162c400884f057a220465d82dd825e10046c082db899235ca15ec5910b160c9c1a582bc858716442c5939311820c9c15ec1f91a11065eb07818b032e3e92132d50f00764e1a12fc1bb1d21095e7528a08843317648c788ae842b1544500421381ea47f2108c67b0be2142c93588c7118a229c1c186cf0e45071684881c483e7104427f41c5a29a276a0afce3713e104563d68eda814b17a40f980a4821b19e417b410593fa105450340458f4e500200bc11505b60f1c00482dd08da005c50081050ad60f1c108871b0df61b7ca8f875309d20fc42148615008a193c13a8277073200a4086815f038a2c3c9a3415fa7960772022c3c70432377400489cb0d0e547c501876b11f244f447e881b07920e2c1d683d9038606bc15e82e51e1255a408980e7008a084c0af8047808e39fc2bc8e5882bf00ac0408dad0f861efc3d287ef02be12b2109c25f0586084c10a89e684232204277932a820b547c16e8017079204143b48570820b198cae18c871e1223dc2e1864a802f198c3a980171a660c84108839705c611b416e951f078e1ee412b84cd022604140388b0f0912030212bc7691a660c8410882e3072e15c428d82570c722c3c71d8489011d095e98c8264802f1d4ca8f84b104ae04cc00b42e3896e0c8c6994105910204140e242dd878e00248c58785141d0b6e6e9811583de0454142cd470011045616d90ab022a0f1c004828505b70f9c5074285878e00241428a0f2a821a6c950875f03bd0a161e3800907923a941828257078e00243a98001050a280c507803b099a36e43ba8104850b1e3c3c3850e83df351c004950f079227146a3800905b607bc1f182572a820c3cb4683c9075e276c38489d10cf21dac1c78a05081e38320f7c2db0792351c00489cb060a3a944e289d113b6196433c83af0002452447e8815117225c414281ef14090b6e6a380d084430a6c03c822085af1b44af6413d894e048a053c0a702790b061e185e28573492c70e40bd8e2a02f41c242b3862a0e32157c06708c502f625891d306823192005c00b017909b6005826c855b002c2e2429b80161a02141c00b06010996005848683b3002c0ec4257801612fa118c00b196d08b60058eb68443002c28b41e78016079a108c00b0b5d083600582fa8413002c8a042058016397a100c00b07f5023e005808e83fb002c2cc41eb801608220f4c00b0bc1077e0058a1483af002c63641d58016528a0e8c00b19d507360058ce8836f002c27e41ab8016101a0cdc00b19c106360058cdc82ef002c611414f8016516209fc00b294d04f60058cd28267002c66841098016333a07fc00b227502fe0058ccc815f002c25d4095801632f203ec00b196901a60058cb080cf002c6574065801632a2014c00b0051012e005807c8027002c009878b0ef21dd4255856d00b2012c0d184be8097002c00987890f16001c33287790eea)) (q (ReplayFast.packedGroup 6 0xcd2027c4f7009d01fe262858480c3117c9c7401b8cc6006a02fc55b0c39017612a81d10619016e134832480ab1d44199405387c60f52022c36b1c8d00fe8e993e080730bc4269402b9c4e064c7764025804a0eec1db8a80804b29841e18b8e801b0094835800d1dce3d9c0158fad01aa4462015d06b001a06f47b380551e66003477380e90252041c95487d70e921fbc0d681af1cea417c042802b07b633d2015c0cb287500960d1906b00aa3ccc0068ee701d204a47d680d5044e042c083400da0d6014c02d8f67001a030c02280e30002036c73a80df1c4200ac012906d088200e423f807509024194213802700e600fca1d945d056e0894800403f808a003406f8e2100a6016c7b380c301c6000406d8e75005600948368441007211fc2409065245e418403a842707da1f3c42889cc8073015479980ed25921f3c3f3950928aa0904119906520de43cc800402580b63d9c022800d01b6037c7678e211cea014c26490612a36060c23f8481241641941f69488801b00e473a80cb00b63d9c04280551e6600340128e210306027c9748160804b009402285812631003601280450b0200e473a805b1ece14c4006936726323882006c045004a160401c8e7500a611fc240857120ca06bc0064039835a0112012c4bd00a6011402c906d0882016c7b381451b1600e408984a5004a272420580551e661564167842729a900e625e8053008a016402a8f3320da04bc02d8f67007e0c9c01c8037035e15640d689ff20be39d426c80cb20ca4624917952b20c241bc0508fe50696411caeb824321e900e618d80390755014e029922500a6418427390651b160d9426a80551e66131c19f9047025a016c7b380ed02361f9442794b480b7068c0224053899241b402984bd09aa011402a8f33059e068c7b34053888241aa022c0551e663eb402e805b09aa41ac0229061099241b48f4844104c605547b3856101ce02242f681bb27a608b2022d06b00b63eb402980551e6604ac022906d09ce41942bc83ef00bd016e7d6805b00c20162022c5011f5a014c02e80551e6604ac1fe8045204a038403f8081208e051c041852b20ca47a426c83ef27d1020e837823d046e3f9426e9000810301740708d8b048608ec11a906f1fca400414c81e3059a165c87840459f5a034c03f823f008a411a03fc0611f5a15dc02a8f331f5a04ac01f943d110a1fec21e807e808b090411c82331fca40041a5804523f9017602e85071406018683585870992418428a85211f5a014c2b980551e6604ac02f83ed07de41942ac842680bf10ec1ff884f290501560d4805500bb3eb402dc57920d501560da8f6700ba3b9c0758fad00b60154a21405da7c213ac83684f920ca3eb402d80550aee41b421b8fad02721354655405b818e06fc73a40559f5a06d4479405381aa41aa026c8031655012e1a5921e808b41bc4b781e30496362c07380f91e66011425b8d331b1a4bec9d085b520da015483240459b1625bc25b8490807b19ac2079166806300c464f803d197603a40228cf11af603542bc94448063012c6c0803105b501160258d81006235cc0d3803d1976014c66b80ed009a00b40bf8107008a1f5a029c04b1b02016c63380530a2a4c6202dc04b1b0200c46b9803d1976132464f80e9009a06cc0cf8c7e80a7012c6c080311ae6130c2648c9f005a11346bd803d197600fc0268c5b03aa067ca68822f18fe101406580531aee10d4a5780c080a7113405b826d01fa4c3a025c05319e200f465d804b01da016a025cd7b0aea110401e8cbb02aa014c67884d50096016202dc1a319ad014e6bd80d50af6014c64f803d290a32ea029cd7b00b615ec06a8441006235cc01e8cbb00a6135426c8d770ab248ba02dc57b0b1a280c02c81790012063c2b08cd7021e319cac2950f16221f7a02bc56100b10156a2a87ed00bd00c66bd80310b1e162c8ff4031806210ec6bd403180b633c402a8083193e00c4424805d1b0200f465d803f009a018402b8d3b047e08cc12082391aa634846c18d090e7a32741a5838880af00f465d803f009a21240188061045e01746c08083193e05244278d7b00ae31fc6b484511b06162411e8d211a120b2c980405780ba36040418c9f0292016c67888510f86213442c8031018235dc02b80e118ce02040c794908183163c2c684810831020e02d8cf110921f8401e8cbb01d2062c358405f89b22a6202ec031109a212402d8cf100ba335c1fe805f18ce02242808d9f09960194a3582750145017e02d8cf1109e1fdc026805e80ff14340e784d50029017e0668577031e073a02ec7e3007a32ec01f804d0b22163c4ee80ed09aa13643d08d7700fe02140418c7f18ce123406c80c1038635b408c8d21059643cc69d8d8301a6090403040579092215401e8cbb007e01342c6858b0892339c11780610196035c63f8d3b15f2091c0bb824d1b0634846a980571a11016e01880451099012e2c18d86808b00f465d803f0b22163c0d181ad19ae31fc076804a807b06a40228d73006216442c78cf100b6327c0df81b518fe335c01e80c7010a03ac0b987a10f8d016e0228d730b1e16342c593e109aa13ac27c8d811aee10f49114045836a016c6c080451a7635ec06b804d19ae06a40df81c119e231fc6b6857b128633ca02dc1b519ae069c02d808501dd016e0d48cf101de) (q (ReplayFast.packedGroup 6 0x1b2008c06d064e0024379871f01020c4c05f827b04ba0ec42b7809b0022044c4fe89ff0e02141400d8a070e2e3b5c2fd83d90ace0e340a08841094e21e44538a13247e01ec394401b81021c7c008811300da0c4c3a8832700121bcc081801b1401004619380090102280c193800900da15bc04d815f002227fc37989fd0a0a484c5034011817e057c32c809b00da09ec2b783b104ba0c4c3a886f3064e02042da86930e2e159c02a8ba512ca259c5c98ba30cf6124c22a80a504222e9cb2485d924d62314461909f0706218c1c9858f0b22120c0ae815b0022106a02ac08100da057c2b383270012280c02a832702810156282870100da1c5c34985b50136000c05f865904f615bc1d883130ea21bcc19384a700aa22d4316858f0b22189c315815d02b6055496a84df082254942eb85d927b2444468a88e3005e22e43d1926b0d52216c24c841882ab21ec43a886711b61c8c2ec85cf2c921044b168b9880ab129c282870106261d4437988cd10fa4b5420895250bb20152081c4a70e0216349158b0a817f0c9c00480811406026c193806d001227144ff80bf2baa282205fc5050e020c4c1c5832700121bcc05f89fd146a058450280d111ba209c0eb40bf8ade01b204dc56d00db026c37e806d064e0024379871f0102280c32382a113b6005c0b181030ea65964af7914922de27f450489cb140e2bd43318271044602fa04dc327072901b62b0832700121c7c1b08155064e002404089ff0a0a1c7c50786f302d61594a468d7913fa18ec3ce86850c8e276c04d8d4d00d90556193800902a905869d58723272228120afc1171411040e47d8829114e1c9c280850522ca0ebc4ff926313b6040cab241558102280a0a0c00914010206040918a81a30ebc9898286819f19ec33c8ba081031e440aa808111a20342040c0cf0f1e156c149850f0cf205840a0866929ca0ebc3b588fb040e002450588a7105258c4aa7808082831e3c0b08381019e15540aa855b0526143c0bb88fd11f623e40b988831052229c89e897717a225e403d8ae9174e050439287270be614046d78179176a48d474e83fd0206057a0bcc8a70e4e1424392874d0ae6129c63c862d278a160c6768d5f02f23dea0bbc55b0f1e143c33c82930ed505ce0b080cf0f1e23ec453800913a254a4505416191a20552067c1550f1e156c149850f0f222cac59680cf28ae0f1ca63831b18be182c1ec841f164d057e0af8ae926fe2bba0afc15f17a24264539415f862205041b6937f1c7e0cda0aac5550f1e156c2b9803706c105263a98538828726243cb41418de21bcc5744125843e049209fc31d2a6607ec1a782492a6904e60048646826b0d1c93381ec820f524c00f92690951021e34886c129fa021c08341338e261752095c33b1a6501e6301807900ea1a5c49e8283083a088c014404f8d3a013a094c989230504265589147155259ac94b876f229e2aac5568707153e1094550407780ee0c6c079812b075501de094837121fa01dc0dd8108825301dc0848607025204ae0dd90fc82530c6c3ac8133051617041a7410986361d641d581090c8a0dc42e0842b05160d3a051c31b0eb214e203bc13906361d641b2807702720c6c09482e1145e028a03bc135027201dc18d812901460c6c3ac836501e2193c13b8275145e0dc40148075096a04ac69985c30ab210b203bc139026a0c6c0948759074e0eac262821d00ee0d3c14592cb09d21df438e41398636161c7188a030272558c1d5819904ee4f5a09cce310b0e280c18d81290a0e31cca9a413586360d541a88129026a558c1d5864504e20a2cab48138826b0c6c1aa8351025204d492590fd2a7655a4322828b027310ac1c3407780ee34ca09ac3a30636028a074c0e913b504be2b881c91f9904b6327827704ea0802095c10f09920802094c2531a2d04961e9800c8237057c50741198782283a089cbc70226046430e8b828233280c30e8d390011044e5e38bc90c3a2e0c6d29371176504363a2871306d1024e139809305aa0b7a085c10b030605fc6ec410b9d4206546f741078c6a3a2a07fc251027d03f638990be81f334cc262874481df15542b9828f0bba1d8a074ca0f0a6e272a073c795001901ae8a180c0808f2714500806b042a5aec20290a7033616fc4e581b902d638e42b08565008e462c332856702a656cc97c94cf0d8601cc345822b06f627c406490ef141d011e50196bb080a159c853846109661d5c2b285611c7253040b5816902ca06e40da819b245e16fc4e580472b664be4a6780e705c2063430d87b90e760ddc2fb8456808f56cc97c825f1b720afc02340e7889e039c39682e081cf13a4227406b9402154450085672472429c0a98a0901ce543c035800d0f2a4dc40748a3d13ea020c4f240e98cb21d5c07c853901d2277c33c80ef01ba27b207cc659061e03e452689fb0dea1ec207cc30f01de276412e839322fe1584480810c81df19e4384961101ba27e2035d37100d5039e5048a0126e2039c50040eb8a720d0c63240e9949a28f44f789fb0dea0c543d840e7875e159c0618a0e81bb19747004025875e543c01240d987fa459a06ad659225a12ba069c7110e7d00661828018819b0b4418240c393b658444f840c1860a095c00040b796d6298c5f140a18ea2149a04fc5731b89020e1ee8d2e804b00941dc40818de6) (ReplayFast.packedGroup 6 0x597c04d875305b2088c4458273015e002c211851921a100f66c685388037004400b801a805b01bc0409622804306a4011401f804601e485d8081002e15c400f931908e1007e00f8081004624349948145029e01e485d80170165007e0118081002206a403c81af2176005c2b881ad03460164037890d00ae597c994875300ba524c06f9245007a19bc010801f009e4cc4234910b15a2072c016807b8a8a086a016cf5d1e463b2c7f68e65204e40a480a802d046a3784065828c80bb008c0408011035e068c02c80b50136008c0408079035e42ec00b8571035a01bc48680572cbe1d4c568869d05b21f544d582df0126356413785cd08420194005403d81be02c2011c07903e201e400b80232caa015c3a9918b00ba516c97c94cf038e01cc389872d045201ec01e405d8022008c00b805d010606ec7d7801b8a8a006a03dc1bb05b10176011805d0cde01ea02ec017013601e404087530c6a1d9c1a1805d0a7215c202ed18b00f218d43b380d90d3a00f6041802315a2097a011d50f01020044002803d00ae020403780230c260c1400880170ea607c48c582810ebe4f5c07088b7009e01743118570807b00f40f880a4807b008c0408011000a026c1a1814927c2462c3af805700de020418280170ea615c46b7845d0199008e03780110046000405f803d2a1e3a5c06c8db90046543c03780bf007a026c040875301d6016205fc023017e030c067c56d0005030e0408db90c39008e01180bf802201bc00b8081177215145e2404d87a22972011c01101a2008c02b806f002e086c5b1801100ae005c3698a6928b6462c0268783020501368c5806f002202043ce83e900a200143b340238226008c037801100ae005c0268d95019e29c2026c011017e0564067808100ae013453540bf817e0044b5b83af00ae005c53480c30207040c5df41138102005c5b1804d16c9030e04d834901860296052801081b31d4c39685ac8047004402b80170106589c06c87830022020401140d9802201bc02b801701b22d8c5df8bb90da6040eb088b2281b30044068c545010701bc0088057002e020430e8a6b16ca2f145d98bcb076e05640418b24819f026c00896b71a620d3413f40c3810200ec68540bf9a620042058c0570ea6430433784a880f7005c3a980b080df01bc38f807980220204002950e80eb1c5428c822080e301c403a83d915a21a4410681d280df1ee40408bc7002e2eec026c5450023004403c89ff0ada283a008c01100f61da403c808113fe27442589045009a01ba03dc6a10ed201e4040875313fe0044103918b0f3a03aca87403d810200f203cc07b0022274403c950f078e046a03dd18b010200444e88a030f0a1e0c5048a0b0e0214143378265140a4bac63e80d913f901e603c801113a201eca6389f080f701ecaea838b23161e341b0407b80f201ec02b89c50022274412e825b13e23fd44e583c723f501ee0408a0900ae271400889d11406276ca8783af078e27c406182b3141e2104453918b04ca1e0c5028a2d141501e602b8079002227444e2866f2a1e435c1d789f12a22276a03cca0f0ef2462a036c61f0011015ea2b809a809b1d4c1ef402584162d9200bc561004a005c4ff402580f6009400b80090ac219bca87945721ae0ebc13e8a66804b005c03685611755005e03d804d00f2015c0368017004a1a145388b6b2bf62caa03cc07928ae002203cc06d002e282202bc01700da28240b58284809b005c03685651735005e05f950f08c2013403d80570e0e455c47e88b909aa15943a98011002e081c5af945714ba196408f926b05ce176454984b3214e454c0b4816500f23afa026c09b019e01342b2945714c9033e026950f075e01ec2b29511163d013605f950f075e118403d80570e0e455c47c909f11fa22e40368753092612cc853915302a6020c067825d0cb20e4cab7830f009a34cc3898b28819f543c1d7807b214e054c041809b28ae295a05fc08100da01ec3b4962280db1ee403686630ece02941c58d1f00f50296040800481370044103406d8102004404d87b915ba198ca2b806d0ecd026e0a6820680f7020403d861d0135015e0408056813702045e5807b80f6159c507407b8012159404087530cde15848c5950f21ae515c1d7856717422ec45b88a7704ba12cc853923900da054c0b4816517aa1e34598865d17c622ac0678493108645ec45c9669023e1aa45ee8c4d0bb201e638986972b4601e409b83f880df34e41b0406d8a620014023406b9436291420a8a2280ab16cc1a8403d8f3a0002019cb5f153e0f6c58f401b8b922efa00bc011078e081a008c01100aa045c0198531002e36bc02340178066543c8c5878d022e282400b961b003500ce0198081022e280c00b8a0f1402462c3c68a090cf20c9c3a981ef2a1e27c41e680d100360c4c17485351396276c279884513fa15c4434849303e6120a019c117010228048c5878d1412005c507875302a6543c1d7801b1b5e0e7c4e2853913fe15c4019862900de00f4318881304ae477c502401b875e283c4f8808313b5005e00b8011064e006c3c183b480ab0c9c00dc0091415005e008832700120f9c50587111f9a1e0c302806a80230c9c04086f3001201b4008801b0c3a28244f885670ade28044fe8455002e054ca87839f0ac627fc3808505278a48140b0401babaa)))) (q (q (ReplayFast.packedGroup 6 0x4c01b40178d42005a0b0c161006d01c6038803680eb01d401b4087810e00da080c101006d04be097803680ef01dc01b40118d420042094c6a10251030635080c083f3579401b41f787ee00da0a6c14d006d07d64768036803b007401b4007800e00da0f9c2ed006d07c6780803683df57e401b41ed90de00da0f5c6db006d07a675d803683cb16ec01b41d7858e00da0eac20d006d0746b5d8036839f074401b41b7836e00da0e5c4e3006d07262608036837f3f3401b41b3859200da0d3d193006d033635080cc81971a8406541a58c0200da0cfc5ff006d067617e803683371aec01b41998d6e00da0cac6b3006d063e348803682f71a3c01b415f8d1600da0a8c667006d052e3328036821f183c01b41098d420c12079c2f9006d03be360803681c71af401b408b81164dbc052408b939601b408780ef154901b608789cb00da2ac4009c013001101b64e5814902120f6403687691396002418d810f01a2052c1d2807701e6038c045414b800a272a084c06d139602943b48aad149e1bbc1609121021101b603689ca826f492c2e5410f81f600dc4e58ab1014a043c16b8aa0821f272c05285610a8e2a8a07dd37101a7156c05a40c9a7a6493c19181fc816b047c0c940618aa20542016d58d0059010e25a8060801f010c00740af87b20322055c137056102062a18da480f31d2c84b93af11d5015e1df8206806f00dc02b8547141100de01b9371177100de03c8047006e152402b40798ac22ee2033c0b509a1018e84e81ff00ce4db425b806280cf42740ff810f00c7019c8a9402786360d3a00fc0270ada156c00f8ba4804f009c3888567230615b43c086991f0a000c280808100be01e43108fcd01562e6c20a90091772085c2a18062815757c493387408103460c7e6856d02f6009e01387110e86017c03c856d0c423f348c18755193203ec055808100020aec0a5408182be38c2013c0790ada1c443c086990c423f348c19449085e10b499680270e8e553498b812080f315b40c780030e22156c03c86210f0218d4321808123062b0c34c8ab5015e313c45688a501a6454c56040d38dea55449bc40af8bb2034a055d1dd20e101e60c787110f021a6431085670156124c559854300f102ae2b3856d031e000c38887810d3218848c180ab015e150c55940afa47a24d4463911f0a860d8a055c0ab00f202bc22a923d092d063e38886211f9a2aaa01ec3af24de00f2096c12d21f9061639e8b008097093c025417f8ae615340a040a7817e12ac01140a18a8e2712023c04713fd027e3399243014e00a2023c18513e2026c50780471396027c6d589c4813f027c5008047139627c40c28a0f096642940a988ef13b5027e02389cb13e2026c0c28a0f0e0e346447c909f11c2274447e888311f609ec34382611222244c3a884a7214628142c5865b0dea18cc64889bf08b611644fe8319062e1e84b4e87ff07fa168c2d4823d03e9011e0c28a0f013627c40238a01094e027c50495ed11f623e43d694cb13a205fc8518a050b161bd405089da82ff061404f80471402283c50495ed11f21eb484f88fd0cf2026c4f88025017e2714018962f18ad027e0c2809f140604041b0409f813e011e0c2804709f605fa023c185031e1d5c065804700361a742338462831f06542a78047941206142988a0f013627c44fe91f311f21eb4a6589d1008e47cc47e917b2752281c6809669031d0656080818506c1064e04f8a02830f061c02f418faaf228120c3c567013d06162ad817c8307156c507417f941e00944f889db2a2227120beca030136159c4f44179881e16ac0f484ca82ef1a84066800c816b0c7c18e818d07e6023a058c18503223d42045c0f306120dc2031c063016a02c404584a7073a27820b9d24b0011007e2b98567003d0596011811b00190586345956b133a174c91789c882bf038c999415d8e8a013c39f415b8c22492a0acc15901be3d3a0acc58127e905565018543008d00ce249803282a3159c2b081e681cf14f4095404f809e1cec397843f067e3a72037c07b014a02cc48e806e802300440734129802204a204fc011013d05360088150823b004408e414980220d6a0a1c01103ed05060088524824b0044604411f80220aa208dc01110b9045e008847c822700447714103802239aa075c01118090386008968081b300443b940d180221e62066c0110285032e008879a818700445e940bf80220f4a05bc01114e902d60088b568167004459740b180222d1a057c011157d02ae0088acc814b0044557409b80222832049c01117b5022e0088b34810700445b7408180222b1a03dc011173d01e60088ab680df00445d7406380222d6202ec01117d1015e0088be0809f1d5c397873b04263a7201ec01105fe217495589f0805b0044055829d01162502012c011043d008e00883d6804300445de401f80220ef4031894480370044092401980222d841dd8bae802f00443cd80188023026c4688023035e008403780110102008c48680572cbe007c2b681a3002e006c05b8d951eb9006e010806f00220204011890d00ae597c00f856d010615ac00b801b205215149034021803e020403780250046007c040856d005a06b4037890d00ae597c3a9804f05b2008401e404f802201bc02b801700f5008600f8023010215b40168715035a0084037890d00ae) (ReplayFast.packedGroup 6 0x5140049329121a053c19f87550e220b4c23a401f800605140ee80db265224340a78009220a00ac3aa871101ea010400f859b07d23c6c0288223041100ae0018009019605643dd87430e8e25bc1a7401f8e8a03f466f40038006002402a803d0012011c0ad8055003e000c994890d00ae0774882814f01b6159c06580e1035e055c015405780120df41a886eb214901560d1804680a703ec0124047803e3a740208052803f007c02380fb00a7032c113404780a6000c00f80470061014e001801f008e002436f86dd00aa089a023c7550196340c0c48cb2803f068c00f403d802e49bc012401f801206bc9378c65000600940de806b22a213341a884b5096e269c04f40038006021407d87550e2200dc2b38031034606bc0d680bb003e527405487772662011422f82048007021407d80370e221d542b3856d000600c4994890d034602ec06f933106ae0a6c3bb8106806306040e382ea805f36742b68014804707940ea81e8801f026c007815500a6018c0238769007a008c2b281eb005e03a2011c8cb001f00f4011810100c6011c00789c48047276c01e810114160854029865f00c6011c4ff84a7004600c41d795531396452447e85591396018c02987690e9600f44fe80e908aa44340f78a048063014ca6485590d0a27f2011c6ef04f6274402b8023006201e2031c0630ac22802031c5430aaa280a029c187141d00f6034804701f6283c034804700a600f41f180c10c3e01a4023803d13b627fc1ec83e31396277c95288f90f5a026c4e886f706223b6c1d78231140202d409e806d140d00f604d8069008e03ec4ff8a0f0cf21c1c031924b13a201f43b5816b11f200f408a407d80d2011c031924b13a21bdc00789ff01f6283c383881f016a0ebc01e8523013a059c03e406380d227fc02380fb141e014c06081652a760c6cad283af2b9e054c500862911d6018a04ec069008e014c92791fb0181018e76d910f00c62742034c0690aaa02d2034c0690aba1534501875700a627f491c8a05017a035450540698abe283a029c05301f6011c2af80d300a7283c0508053008e01a4aa9861f0232272c06680530142011c18d875901363a940994069819a032c050804700a60ebc1e289c50a464e1c04e405380a600dc07d81830195014e4e8805301363b6c0e288ea80a702dc029818300d2026a029c053006d02de01b80fb014315540654069806e03ec065806926e201b64ff8707006e046c135806d0cf21d341d7875913a228043b58523094e23ec47c913d0ce605e48718a0513fa204422a830f252901a64e889ff0e0e046c01b80fb00da032c37b8679140e01a4500876b0a4604f447e832b110605e4a9c8a0480d3281c07d80cb075e153c027806913fa04142bf816f02da34042de85d90bb6083cad08a0510ae06aa04ec9df0cf2026c06e8a0480c7018c5024095819a141a042c0cb001901b601b800f019a0592035c0030195017e05f835080a703ec065400f8c3e0024007402d88125312007c02d0ae6187c1c581390702014c007805f02320ae40dd81af0382070c7b28fa31e5a39bc0768291010a031c8b1405f805a187c09c838100a6003c2ac855513a20f8c32081f100be01ac34b87590ce6032415781df0189017e016861f02720e04029800f0ab207c42aa89d100be01ae339820320a601ac50586f304324b5a02fc64107c64d7434b81fc801f00b4029861f0272274413580cd00be063c07983e3001d017e0c1837500da046494388fb105e025402f820f2d7a276a04ac6871cda282a02fc183023201b40668a0b0bb2276c94388fb114e1bcc1ba87270a0220bc3ac82a7140e07240b040538ae6017a016c02d0ade1d64016805309e6272a029c02d08fe187c1c582b702720e040688119057206ec0d781c103863d947d18f2d1cde03b406380851a0a4b22016c02d02fa0342016c61f070204e413d80fb012a3e8c0d181af035a2434955904f1cde046415b8053013a00b470d409581f6187c4fe8a0313a2276c505850f2cb223ec453857708f500be0af84e0801f187c00480d102720e0405080952d1a02dc398800f037207ca007c24b001257c408c81a50b8e412c80a8fd903b2412406b802f04723e6c00781270262437c76c40b7ad1a09ac0f181f5026e046480a81b9127502860a880ee812b187c1c08139001202540fb826b014207e405b864103f902de91081370232405449d845d161d028615194e308e90256064826b03ee06ec04a83aa809b1c440208742806f002402385610aaa064a00bc037016e005c0bf83eb009a02840458109019a0c6c3ac857307b204cc2aa81408267195c4e28a0f13b614e412d87090dc2426c2ec820f042e281c38981332aaa51bcaad41098142033418d808b0eb215cc173853902822712050c08b0212000417381fb0a9a0284b5a41fb8ae60504060404d8212032c0009159009a022c173854913890136084804d000105fe1f1803703fe0f8c05b85730aaa05044f84017816e005c1f18082802f00dc00b857302fe050404d417f8aaa005a05bc037071607fc0fd803700ba02dc12e865903f60e2c1ec867902fe00842ac807b08aa00943b6417f871605fc2a68046816f02dc0fdc03703f507fe065801a83f707ec33c83d904f20e2c00d80cb0142274a0fdc38b0036032c0a48a0e806f03ec3bc801a8027)) (q (ReplayFast.packedGroup 6 0x9400684ab0026002c1d08015839204ba005c00327a6002a009c0a3000500360018001002600140b587150e5a000c00280110292079c1d08759000207242b8400b896a00a2001c0050346002c00280030bda006c0a480010ac200340f384c903a100360a480050016000c2f6856100021d5c05f853f039600542a4801b000a054c052805d010623bc0594003800a002c078800d006e000400b875702d200642b0801d017e05341a1834d28d20544001832900b6023a00ec005002e14fc00d81490ac2068c005800103ce13240eb40198aca005e002800b01e205c404b8001029611e2005c00d0036052400c80050002068c0dd800b002e052c00e801f031e05ec568857111221c540e3401f801a001400085930b4e15f439980e2803b000401b800d0036052400c8017000a06e40dd81a30dca06cc04c83550e722b440568086802f006c00281b90376068c00080bf034e2b4400b8ca5031633da00bc01b029200140dd81b9000202fc0d38ad10032005c0d1800d003a1cbc38a853b0029007600d8005037606e400080bf034e2b4400581a3038e3eba00bc00b0036052400c800d000a000439d87350366127c0b88017017e146400e8570802f00140058001001a006c0a480190e7606cc39a81a30061002e00d8149000a06ec0d18037001a006400b80010eae05a429e853f003e1cd40c2812b0016065c8e6802315a1007e0a4801b0ac2005400c800d009e00140d18e30803700340028001037606fa00cc00d0002006c00f80190f76066cad04019806e006402f401f800a06e400d8011003e00540108005015e097a012c1bb0009008600680370002008408782452b420d4a010c00d006e00041b4819f0219007e00b800d000a0004b30819f039e01c40dd8001006e0034b3087150e86066c0ca819f0672005c0e78199000a074c00f80f703620394ac2875709720734046804501d60d5a00fc001001a598438a87430336005c0e780050372003438a800501ca0a242b081c6803700140d1800d003614640028001017e05440928037003e022408b930b052a1b9436f86eb063e06340db81cd239a0dac0af842d0085007e00d80bf000a00040dd81b91f5e069c568401b800a076c01b83510dd60014044806680330d4c14b8350802f00342948011001a00dc1be8005036a0442006c00d0023068c002400d8002052400340058292429c08f4003833e1c4c07c4001829200040028003035e00040bb80170166004400680fb006e000c00080cd2b7a243409f81a9025208a401c40178002003407d8549005d0046029800d801a002400181a3035e0004002926f002206b441a890d003604fc08e80e10a3e1bf416c8121015e2a4c3de8142801b000400181a3000a20d488281450379000e0008019002e000c07d88351c61000e00080050032018400680030bda089c41a87550eea071a00cc00303760004002800d0112002400c822701e21324485812d0bda14fc2b080908033033c41a401780060004016802e801b000400280010129000e0008003019a02c40064003800a000600b802b0012000400180cb0dd600643bf94e7098a05d408580ff06a500661a481752ba2042a00bc001214a047a000c003001200640008735023e1d5c0734001816a007c3b480cb0006005c01081a32d6e56340048059037600040dc9171036a0c9c38f816b017e09ec024963b163235fa00cc1a3003e1da406580190043005c632401f803e15b4001801f01960174004803501022efa00fc01f00ba007c38880fb000602fc01d81530ade1874012807b014a040c421854522f622e4010806f02ba024c2ec85fd022649aa00fc5490029005e001801f073605cc00f80170a9215140134017800651a400b801f01f6032ca7380a70e2a0052013c16b0041007e00b800328d21c7c01b8327069a02fc13d801f004e032c2ef8ad1007e1d0c3a39079209e3f9c389813b2be200e480381e10aa5009e00180bf28d21c4402687770ce6169200fc003017e007c012c69b0e221d54133856707d206e42d3829f05bd007e0019469002e032c8e981a3019600667188058802f000c01684c9017e11d404485ed01521184a614003803e000c00b801901f6051c01287150e6a079a012c07f067a12c40f340198006005c01b833f00320214388843f023d006600b8019009e047a00cc191004a005c0018037067e012c00f8f81004e1c4438a87130e6a1ccc07093e100323f1c9398fc91e1e135c01983bb1d7d00ce04180b3062a024c091859d0185009e681821d05a648d408f4017823e009c0158085002e0384065801f0ac201642a480d91c723ed2013c02b0322021200bc009000600ac065803f2aa6009c98080330072187c00b40338056021400480b30786295cb32811e805b05ac08f402b8ace047a00fc003028a4414994890d001207740a780db003e00ac01e875501f61c442b7861d00820b64016802503520bd40198258805b1d540a281dd01b64ca4486814f220a17ac0558065034600b2020c1a1002e17ac0168065015500f6015801f000605140ee80db220a032c01f81af00720b640908a888057007c001814503ba036c994890d029e0024882804b00560aac04280cb002e009409082d90115007e9948003028a24340a78009220a007c02582ab002e00ac042802521fa554c746402b8006) (q (ReplayFast.packedGroup 1 0x34156807523a6146403981ed026a063c0ce80b8801b000c00080050022002c03b83a1029205ac3ac80148017000c0008149000a05ac0b181670eb2) (ReplayFast.packedGroup 0 0x3c0048011000205240038003000a059c18d80110002002c03b83a10736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35151 : (runProg 6 (evenMask 217) (s35151,get4 s35151 0) p35151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h102 h104 h106 h110 h111 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35151 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R Z7596 u64 64),(R u1 Z8 1)⟩,⟨Z901,(R (R (R Z4830 u32 32) u78 78) u96 96),Z901,Z901⟩,⟨(R Z1736 u42 42),Z5792,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2698,(R Z6792 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z176 1),Z3726,(R Z7821 u104 104),(R u1 Z176 1)⟩,⟨Z1093,Z5188,Z1093,Z1093⟩,⟨Z1984,Z6062,Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R (R Z7026 u64 64) u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z436,Z3886,Z436,Z436⟩,⟨Z1224,Z5395,Z1224,Z1224⟩,⟨Z2242,(R Z6346 u64 64),Z2242,Z2242⟩,⟨(R u57 Z3002 57),Z7177,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z660,(R (R Z4453 u32 32) u96 96),Z660,Z660⟩,⟨(R (R Z1442 u91 91) u96 96),Z5564,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u111 Z2487 111),Z6549,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3259,(R Z7410 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R Z7646 u104 104),(R u65 Z30 65)⟩,⟨Z944,(R Z4874 u78 78),Z944,Z944⟩,⟨Z1803,Z5825,Z1803,Z1803⟩,⟨(R u53 Z2723 53),(R Z6847 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z251 u38 38),Z3763,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1118,(R (R Z5238 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2055,Z6130,Z2055,Z2055⟩,⟨Z2859,(R Z7067 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z526 79),(R Z4044 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u121 Z1279 121),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2279 106),Z6409,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3072,Z7228,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z734 79),Z4552,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1481,(R (R Z5607 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2577,(R Z6652 u64 64),Z2577,Z2577⟩,⟨Z3317,Z7442,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,Z7688,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4895 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),Z5854,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z6900 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,⟨Z1146,Z5292,Z1146,Z1146⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2908 u104 104),Z7096,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z580 68),Z4303,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1319,(R Z5481 u91 91),Z1319,Z1319⟩,⟨(R Z2346 u110 110),Z6460,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3100 u122 122),(R Z7286 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4708,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1519,(R (R Z5632 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2646,Z6731,Z2646,Z2646⟩,⟨Z3373,(R Z7477 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R Z7747 u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z5111,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5966,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2780 117),(R Z6958 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3861,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1180,(R (R Z5341 u32 32) u96 96),Z1180,Z1180⟩,⟨(R Z2215 u47 47),Z6274,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2939 121),Z7128,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4427 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1363,(R (R Z5512 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6510 u104 104),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7341,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4805 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,(R (R Z5648 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2671,Z6753,Z2671,Z2671⟩,⟨Z3420,(R Z7525 u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3496,(R Z7617 u64 64),(R u1 Z13 1)⟩,⟨Z914,(R (R (R Z4834 u32 32) u78 78) u96 96),Z914,Z914⟩,⟨(R u106 Z1746 106),Z5798,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2704,Z6819,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z206 65),Z3733,(R (R Z7842 u64 64) u104 104),(R u65 Z206 65)⟩,⟨Z1101,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1101,Z1101⟩,⟨(R Z2003 u47 47),Z6082,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2822 53),Z7039,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3954,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1232 u96 96),Z5404,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2252,Z6361,Z2252,Z2252⟩,⟨(R u57 Z3012 57),Z7191,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z664,(R (R Z4458 u32 32) u96 96),Z664,Z664⟩,⟨(R Z1446 u96 96),Z5570,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2507,(R Z6566 u64 64),Z2507,Z2507⟩,⟨Z3295,Z7423,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R Z7654 u104 104),(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R Z4880 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1814,Z5835,Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z6868 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u102 Z270 102),Z3780,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1122,(R (R Z5242 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u57 Z2097 57),(R Z6146 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2880 u64 64),Z7072,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4175,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1290,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1290,Z1290⟩,⟨(R u106 Z2284 106),Z6422,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3076,(R Z7242 u104 104),Z3076,Z3076⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4624,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1497,(R (R Z5620 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2585,(R (R Z6672 u64 64) u104 104),Z2585,Z2585⟩,⟨Z3325,Z7448,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,Z7698,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4899 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z5859,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z6906,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3829,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1160,Z5297,Z1160,Z1160⟩,⟨(R u106 Z2177 106),Z6226,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2914 57),Z7108,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4336 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1326,(R Z5487 u91 91),Z1326,Z1326⟩,⟨(R u46 Z2364 46),Z6486,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3105,Z7297,Z3105,Z3105⟩⟩,⟨⟨Z771,(R Z4764 u78 78),Z771,Z771⟩,⟨Z1535,(R (R Z5636 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2657,Z6735,Z2657,Z2657⟩,⟨Z3380,(R Z7488 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3686,(R Z7757 u104 104),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z6010,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),(R Z6981 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1192,(R (R Z5346 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u111 Z2221 111),Z6298,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2943 121),(R Z7139 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4437 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1396,(R (R Z5516 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u111 Z2444 111),(R Z6530 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3211,(R Z7364 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4809 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1599 79),(R (R Z5652 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2677,Z6768,Z2677,Z2677⟩,⟨Z3427,(R Z7566 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7632 u64 64),(R u1 Z18 1)⟩,⟨Z922,(R Z4853 u78 78),Z922,Z922⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨Z2713,(R Z6828 u64 64),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z213 65),Z3739,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1107,(R Z5221 u91 91),Z1107,Z1107⟩,⟨Z2036,Z6102,Z2036,Z2036⟩,⟨(R u117 Z2836 117),Z7051,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u106 Z482 106),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1239 57),Z5409,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2267,(R Z6378 u104 104),Z2267,Z2267⟩,⟨(R u121 Z3026 121),Z7202,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u46 Z668 46),(R (R Z4465 u32 32) u96 96),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1471,Z5585,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6598 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3304,(R Z7428 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3577,(R Z7666 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z4887 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z5839,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6886,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3789,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1126,(R (R Z5246 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6166 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2885 u64 64),Z7080,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4220,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1302,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1302,Z1302⟩,⟨Z2295,Z6442,Z2295,Z2295⟩,⟨Z3086,(R Z7251 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z742 79),Z4644,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1505,(R (R Z5624 u32 32) u96 96),Z1505,Z1505⟩,⟨(R Z2610 u122 122),(R Z6710 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3341,(R Z7455 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3635,Z7710,(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),Z5066,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z5864,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),(R Z6931 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3837,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1164,Z5311,Z1164,Z1164⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6242,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u57 Z2922 57),Z7113,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z595,(R Z4356 u91 91),Z595,Z595⟩,⟨(R Z1337 u122 122),(R Z5493 u91 91),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z6492 u64 64),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7306 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z4786 u32 32) u78 78) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5640 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2661,Z6739,Z2661,Z2661⟩,⟨Z3386,Z7502,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3694,(R Z7781 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R (R Z5123 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1969 102),Z6034,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2788 117),Z6992,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3876,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),(R (R Z5350 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2226 111),Z6309,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2948 57),Z7150,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4442 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1404,(R (R Z5520 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u111 Z2448 111),Z6536,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7386 u104 104),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z873,(R (R (R Z4813 u32 32) u78 78) u96 96),Z873,Z873⟩,⟨(R u1 Z1668 1),Z5730,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2683,Z6781,Z2683,Z2683⟩,⟨Z3443,(R Z7577 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,Z7638,(R u65 Z25 65)⟩,⟨Z938,(R Z4857 u78 78),Z938,Z938⟩,⟨Z1788,Z5821,Z1788,Z1788⟩,⟨Z2717,Z6837,Z2717,Z2717⟩⟩,⟨⟨Z225,Z3758,Z225,Z225⟩,⟨Z1114,Z5232,Z1114,Z1114⟩,⟨Z2047,Z6118,Z2047,Z2047⟩,⟨(R u117 Z2846 117),Z7057,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4016 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u57 Z1254 57),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2271 106),Z6394,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3037 121),Z7213,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u46 Z672 46),Z4520,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1475,(R (R Z5602 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6630 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3313 u96 96),Z7434,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,(R Z7676 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R Z4891 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5846,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z6890,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3799,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1132,Z5278,Z1132,Z1132⟩,⟨(R u121 Z2121 121),Z6178,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2900,Z7085,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4264 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1313,(R Z5473 u91 91),Z1313,Z1313⟩,⟨(R Z2321 u47 47),Z6450,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3096,(R Z7264 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4676,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1509,(R (R Z5628 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2634,Z6719,Z2634,Z2634⟩,⟨Z3355,(R Z7462 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,Z7725,(R u4 Z154 4)⟩,⟨Z1023,(R Z5095 u91 91),Z1023,Z1023⟩,⟨(R u53 Z1888 53),Z5868,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),Z6941,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3854,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1176,(R Z5320 u91 91),Z1176,Z1176⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨(R u121 Z2935 121),Z7119,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z609,(R (R Z4371 u32 32) u96 96),Z609,Z609⟩,⟨Z1346,(R Z5504 u91 91),Z1346,Z1346⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6498,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7332,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4799 u78 78) u91 91),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1553,(R (R Z5644 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2666,(R Z6747 u64 64),Z2666,Z2666⟩,⟨Z3413,Z7513,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3719,(R Z7790 u64 64),(R u68 Z172 68)⟩,⟨Z1070,Z5157,Z1070,Z1070⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6050,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u53 Z2808 53),(R Z7008 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z5388,Z1212,Z1212⟩,⟨(R u111 Z2233 111),Z6322,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2955 57),(R Z7161 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4447 u32 32) u96 96),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1420 u32 32),Z5556,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2469 46),Z6542,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u111 Z3247 111),Z7400,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z888,(R Z4824 u78 78),Z888,Z888⟩,⟨(R u65 Z1700 65),Z5746,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2692,Z6786,Z2692,Z2692⟩,⟨Z3471,Z7586,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R Z7599 u104 104),(R u1 Z9 1)⟩,⟨Z908,(R (R (R Z4831 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨(R (R Z1738 u38 38) u42 42),Z5793,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2700,Z6796,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z180 1),Z3727,(R (R Z7822 u64 64) u104 104),(R u1 Z180 1)⟩,⟨Z1094,Z5191,Z1094,Z1094⟩,⟨(R Z1998 u47 47),Z6068,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),(R Z7030 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,(R Z3914 u91 91),Z440,Z440⟩,⟨(R Z1229 u96 96),Z5397,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2247,(R Z6348 u64 64),Z2247,Z2247⟩,⟨(R u57 Z3003 57),(R Z7187 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4455 u32 32) u96 96),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5565,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u111 Z2490 111),Z6561,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3291,Z7412,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,Z7650,(R u65 Z31 65)⟩,⟨Z956,(R Z4875 u78 78),Z956,Z956⟩,⟨Z1805,Z5826,Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R Z6850 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z254 u38 38),Z3775,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1119,(R (R Z5239 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z2056 u38 38),Z6134,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2871,Z7068,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z532 79),(R Z4048 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u121 Z1280 121),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2280 106),Z6410,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3073 u64 64),Z7229,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4596,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1487,(R (R Z5617 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2581,(R Z6654 u104 104),Z2581,Z2581⟩,⟨Z3319,(R Z7443 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R Z7691 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4896 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z5855,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z6902,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3826,Z334,Z334⟩,⟨Z1151,Z5293,Z1151,Z1151⟩,⟨(R u106 Z2164 106),(R Z6210 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2909 u104 104),Z7097,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z581 68),Z4309,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1320,(R Z5482 u91 91),Z1320,Z1320⟩,⟨(R u46 Z2351 46),Z6466,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3101 u122 122),(R Z7292 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4732,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1520,(R (R Z5633 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2647,Z6732,Z2647,Z2647⟩,⟨Z3375,(R (R Z7478 u64 64) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3680,(R Z7748 u104 104),(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),Z5114,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5970,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2781 117),(R Z6970 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3862,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1181,(R (R Z5343 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u111 Z2216 111),Z6286,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2940 121),(R Z7131 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4428 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1364,(R (R Z5513 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u111 Z2441 111),(R Z6512 u104 104),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R Z3206 u122 122),(R Z7342 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4806 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u79 Z1593 79),(R (R Z5649 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2672,(R Z6763 u64 64),Z2672,Z2672⟩,⟨Z3422,Z7529,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R Z7618 u104 104),(R u1 Z14 1)⟩,⟨Z915,(R (R (R Z4835 u32 32) u78 78) u96 96),Z915,Z915⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5800,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2707,Z6820,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z207 65),Z3735,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1103,(R Z5215 u91 91),Z1103,Z1103⟩,⟨(R u111 Z2014 111),Z6094,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2833 117),Z7040,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3958,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1233 u96 96),Z5405,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2259,Z6362,Z2259,Z2259⟩,⟨(R u57 Z3013 57),(R Z7196 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4461 u32 32) u96 96),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1447,Z5571,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6568 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3298,Z7424,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3568,Z7655,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),(R Z4883 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1815,Z5836,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z6869 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3784,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1123,(R (R Z5243 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R Z6148 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2881 u64 64),Z7073,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4201 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1293,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1293,Z1293⟩,⟨Z2285,(R Z6426 u104 104),Z2285,Z2285⟩,⟨Z3083,Z7246,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z739 79),Z4632,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1498,(R (R Z5621 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2602,Z6682,Z2602,Z2602⟩,⟨Z3327,Z7451,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,(R Z7699 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4901 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z5860,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6910,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3830,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1161,Z5303,Z1161,Z1161⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6232 u64 64),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u57 Z2917 57),Z7109,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4340 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1328,(R Z5488 u91 91),Z1328,Z1328⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6489 u64 64),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7301 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z773,(R (R (R Z4771 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨Z1544,(R (R Z5637 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2658,Z6736,Z2658,Z2658⟩,⟨Z3382,Z7489,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3689,(R (R Z7758 u64 64) u104 104),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R (R Z5120 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z6022,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6983,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3873,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,(R (R Z5347 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u111 Z2222 111),Z6302,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2944 121),Z7140,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4439 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1397,(R (R Z5517 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6532 u64 64),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7365,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4810 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5725,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2678,Z6769,Z2678,Z2678⟩,⟨Z3428,Z7567,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7633,(R u65 Z20 65)⟩,⟨Z928,(R Z4854 u78 78),Z928,Z928⟩,⟨Z1770,Z5817,Z1770,Z1770⟩,⟨Z2714,Z6830,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z214 65),Z3741,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1108,(R (R Z5222 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2038,Z6106,Z2038,Z2038⟩,⟨(R u117 Z2843 117),(R Z7052 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1242 57),Z5410,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u42 42),(R Z6380 u104 104),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3027 121),Z7203,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z669,(R (R Z4466 u32 32) u96 96),Z669,Z669⟩,⟨Z1472,(R (R Z5599 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6600 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3307,Z7429,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,Z7671,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R Z4888 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5841,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6887,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z304,Z3793,Z304,Z304⟩,⟨Z1127,Z5260,Z1127,Z1127⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6168 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2890,(R Z7081 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z560 4),Z4224,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1305,(R Z5456 u91 91),Z1305,Z1305⟩,⟨(R u46 Z2302 46),(R Z6446 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3087,(R Z7256 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z743 79),Z4648,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1506,(R (R Z5625 u32 32) u96 96),Z1506,Z1506⟩,⟨(R Z2611 u122 122),(R Z6712 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3351,Z7456,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3637,(R Z7717 u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z1013 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨Z2753,Z6934,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3839,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1172,Z5312,Z1172,Z1172⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6246,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u57 Z2927 57),Z7116,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z599,(R Z4364 u91 91),Z599,Z599⟩,⟨(R Z1338 u122 122),(R Z5497 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u111 Z2432 111),Z6493,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7310,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4788 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5641 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2662,Z6741,Z2662,Z2662⟩,⟨Z3388,Z7510,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3696,(R Z7782 u104 104),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R (R Z5124 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6038,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6995 u104 104),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3877,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1208 u32 32),(R (R Z5351 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2228 111),Z6310,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2950 57),(R Z7152 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z653,(R (R Z4443 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1415 u32 32),Z5534,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2454,Z6537,Z2454,Z2454⟩,⟨(R Z3237 u47 47),(R (R Z7387 u64 64) u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z882,(R Z4819 u78 78),Z882,Z882⟩,⟨(R u65 Z1689 65),Z5734,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,Z6782,Z2684,Z2684⟩,⟨Z3452,Z7578,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,Z7641,(R u65 Z26 65)⟩,⟨Z940,(R Z4858 u78 78),Z940,Z940⟩,⟨Z1789,Z5822,Z1789,Z1789⟩,⟨Z2718,(R Z6838 u64 64),Z2718,Z2718⟩⟩,⟨⟨Z228,Z3759,Z228,Z228⟩,⟨Z1115,Z5233,Z1115,Z1115⟩,⟨Z2050,Z6122,Z2050,Z2050⟩,⟨(R u117 Z2847 117),Z7058,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4024 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1268 121),(R Z5424 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2272 106),(R Z6398 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3039 121),Z7220,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z673,Z4528,Z673,Z673⟩,⟨Z1476,(R (R Z5604 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,⟨(R Z3314 u96 96),Z7435,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z3586,(R (R Z7677 u64 64) u104 104),Z88⟩,⟨(R u4 Z984 4),(R Z4892 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z5848,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6893,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3801,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1134,Z5287,Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z6193,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2903,Z7087,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z566 4),Z4272,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1315,(R Z5474 u91 91),Z1315,Z1315⟩,⟨(R u111 Z2332 111),Z6453,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3097,(R Z7277 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4679,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1510,(R (R Z5629 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2635,(R Z6725 u104 104),Z2635,Z2635⟩,⟨Z3357,Z7466,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3644,(R Z7726 u64 64),(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),(R Z5101 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1891 53),Z5914,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R Z6945 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3858,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1177,(R Z5325 u91 91),Z1177,Z1177⟩,⟨Z2199,Z6258,Z2199,Z2199⟩,⟨(R u121 Z2936 121),(R Z7122 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z618,(R (R Z4372 u32 32) u96 96),Z618,Z618⟩,⟨Z1347,(R Z5507 u91 91),Z1347,Z1347⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6500,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3158,Z7333,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1564,(R (R Z5645 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2667,Z6749,Z2667,Z2667⟩,⟨Z3415,(R Z7516 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3721,(R Z7796 u64 64),(R u68 Z173 68)⟩,⟨Z1076,Z5165,Z1076,Z1076⟩,⟨(R (R u102 Z1975 102) u110 110),Z6054,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2809 53),(R Z7015 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1215,Z5390,Z1215,Z1215⟩,⟨(R u111 Z2234 111),(R Z6326 u104 104),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z2999,(R (R Z7162 u64 64) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z657,(R (R Z4448 u32 32) u96 96),Z657,Z657⟩,⟨Z1435,Z5559,Z1435,Z1435⟩,⟨Z2472,(R Z6545 u104 104),Z2472,Z2472⟩,⟨(R u111 Z3254 111),Z7401,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z895,(R Z4825 u78 78),Z895,Z895⟩,⟨Z1706,Z5751,Z1706,Z1706⟩,⟨Z2693,(R Z6787 u104 104),Z2693,Z2693⟩,⟨Z3472,(R Z7587 u64 64),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3493,Z7600,(R u1 Z11 1)⟩,⟨Z911,(R (R (R Z4832 u32 32) u78 78) u96 96),Z911,Z911⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5794,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2701,Z6804,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z186 1),Z3729,(R Z7835 u104 104),(R u1 Z186 1)⟩,⟨Z1098,(R (R Z5195 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z2001 u47 47),Z6074,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),(R Z7036 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z461,Z3930,Z461,Z461⟩,⟨(R Z1230 u96 96),Z5401,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2248,Z6350,Z2248,Z2248⟩,⟨(R u57 Z3010 57),Z7189,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 Z662 46),(R (R Z4456 u32 32) u96 96),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R Z1444 u91 91),Z5566,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2499,Z6562,Z2499,Z2499⟩,⟨Z3292,(R Z7417 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R Z7651 u64 64),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R Z4876 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1808,Z5828,Z1808,Z1808⟩,⟨(R u53 Z2725 53),Z6851,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u102 Z258 102),Z3776,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1120,(R (R Z5240 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨Z2875,Z7070,Z2875,Z2875⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4137 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1282 u91 91),(R (R (R Z5436 u32 32) u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2281 106),Z6414,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3074 u64 64),(R Z7237 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4616,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1495,(R (R Z5618 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2582,(R Z6666 u104 104),Z2582,Z2582⟩,⟨Z3321,Z7444,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,Z7695,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4897 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z5856,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6903,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3827,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1157,Z5294,Z1157,Z1157⟩,⟨(R u106 Z2166 106),(R Z6212 u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2910 u104 104),(R Z7106 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u68 Z583 68),Z4310,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1322,(R Z5483 u91 91),Z1322,Z1322⟩,⟨(R u46 Z2352 46),(R Z6470 u104 104),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R Z3102 u122 122),Z7295,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1531,(R (R Z5634 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2648,Z6733,Z2648,Z2648⟩,⟨Z3376,Z7481,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,(R Z7753 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),(R (R Z5116 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1909 117),Z5986,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6973,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R Z384 u104 104),Z3864,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1182,(R (R Z5344 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2219,(R Z6292 u64 64),Z2219,Z2219⟩,⟨(R u121 Z2941 121),Z7135,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4433 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1367,(R (R Z5514 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6514,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7352 u64 64),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4807 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,(R (R Z5650 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2673,Z6764,Z2673,Z2673⟩,⟨Z3424,(R Z7530 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R (R Z7622 u64 64) u104 104),(R u1 Z15 1)⟩,⟨Z916,(R (R (R Z4836 u32 32) u78 78) u96 96),Z916,Z916⟩,⟨(R u102 Z1750 102),Z5801,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2709,(R Z6823 u104 104),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z208 65),Z3737,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1104,(R Z5219 u91 91),Z1104,Z1104⟩,⟨(R u111 Z2021 111),(R Z6098 u64 64),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2834 117),Z7042,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3963,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1234 u96 96),Z5407,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2264 u42 42),Z6366,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3014 57),Z7200,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z666,(R (R Z4463 u32 32) u96 96),Z666,Z666⟩,⟨Z1469,Z5575,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6578 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3301,Z7425,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3570,(R Z7659 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),(R Z4884 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1816,Z5837,Z1816,Z1816⟩,⟨(R u53 Z2731 53),(R (R Z6873 u64 64) u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3786,Z281,Z281⟩,⟨Z1124,(R (R Z5244 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z6150,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2883 u64 64),Z7075,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4203 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1299,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1299,Z1299⟩,⟨Z2287,(R Z6428 u104 104),Z2287,Z2287⟩,⟨Z3084,(R Z7247 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4636,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1499,(R (R Z5622 u32 32) u96 96),Z1499,Z1499⟩,⟨(R Z2607 u122 122),(R Z6686 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3331,(R Z7452 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3632,Z7700,(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R Z4903 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z5861,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),(R Z6916 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3833,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1162,Z5305,Z1162,Z1162⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6234,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u57 Z2918 57),Z7111,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4344 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1331,(R Z5490 u91 91),Z1331,Z1331⟩,⟨(R u111 Z2428 111),(R Z6490 u64 64),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7302,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4773 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2659,Z6737,Z2659,Z2659⟩,⟨Z3384,Z7491,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3691,(R Z7762 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z6028 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2786 117),Z6990,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R (R Z5348 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z6305,Z2224,Z2224⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7144 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z644,(R (R Z4440 u32 32) u96 96),Z644,Z644⟩,⟨Z1398,(R (R Z5518 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6533,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R Z3233 u64 64),(R Z7369 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,(R (R Z4811 u78 78) u91 91),Z859,Z859⟩,⟨Z1659,Z5728,Z1659,Z1659⟩,⟨Z2679,Z6774,Z2679,Z2679⟩,⟨Z3430,Z7569,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7634,(R u65 Z21 65)⟩,⟨Z930,(R Z4855 u78 78),Z930,Z930⟩,⟨Z1782,Z5818,Z1782,Z1782⟩,⟨Z2715,(R Z6833 u104 104),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z218 65),Z3743,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1110,Z5227,Z1110,Z1110⟩,⟨Z2039,Z6110,Z2039,Z2039⟩,⟨(R u117 Z2844 117),Z7053,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R (R (R Z4000 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨(R u57 Z1248 57),Z5411,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2269 106),Z6381,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3028 121),Z7204,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4467 u32 32) u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1473,(R (R Z5600 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3311,Z7432,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3582,(R Z7672 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R Z4889 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5842,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z6888,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3794,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1128,Z5261,Z1128,Z1128⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6170,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2894,Z7083,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z561 4),Z4252,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1310,(R Z5462 u91 91),Z1310,Z1310⟩,⟨(R u46 Z2304 46),(R Z6448 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3088,(R Z7259 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4669,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1507,(R (R Z5626 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,⟨Z3352,(R Z7460 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3639,(R Z7721 u104 104),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z5081,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),Z5866,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),Z6937,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3840,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1174,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1174,Z1174⟩,⟨Z2189,Z6250,Z2189,Z2189⟩,⟨(R u57 Z2928 57),(R Z7117 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z605,(R Z4368 u91 91),Z605,Z605⟩,⟨(R Z1339 u122 122),(R Z5500 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6494,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7319 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4792 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1551 u78 78),(R (R Z5642 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2663,(R Z6742 u104 104),Z2663,Z2663⟩,⟨Z3390,(R Z7511 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3716,(R Z7785 u104 104),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6042,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2806,(R Z7000 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1209,Z5368,Z1209,Z1209⟩,⟨Z2230,Z6314,Z2230,Z2230⟩,⟨(R u57 Z2951 57),Z7156,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,(R (R Z4444 u32 32) u96 96),Z654,Z654⟩,⟨Z1418,Z5551,Z1418,Z1418⟩,⟨(R u46 Z2465 46),Z6538,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u111 Z3243 111),(R Z7391 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z885,(R Z4820 u78 78),Z885,Z885⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2690,Z6783,Z2690,Z2690⟩,⟨Z3469,Z7579,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7642 u64 64),(R u65 Z28 65)⟩,⟨Z941,(R Z4868 u78 78),Z941,Z941⟩,⟨Z1794,Z5823,Z1794,Z1794⟩,⟨(R u53 Z2721 53),Z6839,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z249,Z3761,Z249,Z249⟩,⟨Z1116,Z5234,Z1116,Z1116⟩,⟨(R Z2052 u38 38),Z6126,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2848 117),(R Z7062 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z517,(R Z4028 u78 78),Z517,Z517⟩,⟨(R u121 Z1270 121),(R Z5428 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,(R Z6400 u64 64),Z2274,Z2274⟩,⟨(R Z3050 u91 91),(R Z7221 u104 104),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u79 Z732 79),Z4532,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1478,(R (R Z5605 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2575,Z6646,Z2575,Z2575⟩,⟨(R Z3315 u96 96),(R Z7438 u104 104),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,(R Z7681 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R Z4893 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5849,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z6896,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z323,Z3803,Z323,Z323⟩,⟨Z1135,Z5288,Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z6194,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2906 u104 104),(R Z7089 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z574 68),Z4284,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1316,(R Z5478 u91 91),Z1316,Z1316⟩,⟨(R u111 Z2334 111),Z6454,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3098,(R Z7281 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u79 Z748 79),Z4695,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1517,(R (R Z5630 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2639,Z6726,Z2639,Z2639⟩,⟨Z3359,(R Z7468 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3645,(R Z7732 u64 64),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5958,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2760 53),Z6948,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3859,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1178,(R (R Z5327 u32 32) u96 96),Z1178,Z1178⟩,⟨(R Z2210 u47 47),Z6266,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2937 121),Z7126,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z619,Z4396,Z619,Z619⟩,⟨Z1349,(R Z5508 u91 91),Z1349,Z1349⟩,⟨(R u111 Z2438 111),Z6506,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R Z3180 u64 64),Z7334,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4802 u78 78) u91 91),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1566,(R (R Z5646 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2668,Z6750,Z2668,Z2668⟩,⟨Z3417,Z7520,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3722,Z7801,(R u68 Z174 68)⟩,⟨Z1077,Z5167,Z1077,Z1077⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6058,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u53 Z2810 53),(R Z7021 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1218,Z5391,Z1218,Z1218⟩,⟨Z2235,Z6330,Z2235,Z2235⟩,⟨(R u57 Z3000 57),(R Z7172 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z658,(R (R Z4449 u32 32) u96 96),Z658,Z658⟩,⟨Z1436,Z5560,Z1436,Z1436⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6546 u104 104),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u111 Z3256 111),(R Z7405 u104 104),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z897,(R (R (R Z4827 u32 32) u78 78) u96 96),Z897,Z897⟩,⟨Z1712,Z5789,Z1712,Z1712⟩,⟨Z2694,Z6788,Z2694,Z2694⟩,⟨Z3475,Z7588,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R Z7604 u64 64),(R u1 Z12 1)⟩,⟨Z913,(R (R (R Z4833 u32 32) u78 78) u96 96),Z913,Z913⟩,⟨(R u102 Z1744 102),Z5797,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2703,Z6818,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z202 65),Z3732,(R (R Z7836 u64 64) u104 104),(R u65 Z202 65)⟩,⟨Z1100,Z5201,Z1100,Z1100⟩,⟨(R Z2002 u47 47),(R Z6078 u104 104),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2821 53),Z7038,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3950,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1231,Z5402,Z1231,Z1231⟩,⟨Z2249,Z6358,Z2249,Z2249⟩,⟨(R u57 Z3011 57),Z7190,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z663,(R (R Z4457 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1445 u91 91) u96 96),Z5568,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6565 u64 64),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3293,Z7418,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,Z7653,(R u65 Z33 65)⟩,⟨Z966,(R Z4878 u78 78),Z966,Z966⟩,⟨Z1813,Z5829,Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R Z6855 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u102 Z264 102),Z3778,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1121,(R (R Z5241 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z6142,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z7071,Z2878,Z2878⟩⟩,⟨⟨Z546,(R (R Z4140 u32 32) u96 96),Z546,Z546⟩,⟨Z1288,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1288,Z1288⟩,⟨(R u106 Z2282 106),Z6416,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3075 u64 64),Z7238,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4620,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1496,(R (R Z5619 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2583,(R (R Z6670 u64 64) u104 104),Z2583,Z2583⟩,⟨Z3323,(R Z7447 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R Z7696 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4898 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5858,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),Z6904,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3828,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1158,Z5296,Z1158,Z1158⟩,⟨(R u106 Z2171 106),Z6214,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2911 u104 104),Z7107,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4328 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1325,(R Z5486 u91 91),Z1325,Z1325⟩,⟨(R u46 Z2358 46),Z6474,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R Z3104 u122 122),Z7296,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z758,(R Z4761 u78 78),Z758,Z758⟩,⟨Z1533,(R (R Z5635 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2649,Z6734,Z2649,Z2649⟩,⟨Z3378,(R Z7482 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,(R Z7754 u104 104),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),Z5989,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2783 117),(R Z6976 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨Z1186,(R (R Z5345 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u111 Z2220 111),Z6294,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2942 121),(R Z7136 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4435 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1394,(R (R Z5515 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6526,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7361 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4808 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u79 Z1595 79),(R (R Z5651 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2675,Z6767,Z2675,Z2675⟩,⟨Z3425,(R Z7538 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R Z7626 u64 64),(R u1 Z16 1)⟩,⟨Z917,(R (R (R Z4837 u32 32) u78 78) u96 96),Z917,Z917⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5815,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2710,Z6824,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z212 65),Z3738,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1105,(R Z5220 u91 91),Z1105,Z1105⟩,⟨(R Z2026 u104 104),(R Z6100 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2835 117),Z7043,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z3992 u78 78) u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1235,Z5408,Z1235,Z1235⟩,⟨(R Z2266 u42 42),Z6374,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3015 57),(R Z7201 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4464 u32 32) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1470,Z5582,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6594,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3302,Z7427,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,Z7665,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z4885 u78 78),Z970,Z970⟩,⟨Z1817,Z5838,Z1817,Z1817⟩,⟨(R u53 Z2732 53),(R Z6883 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3787,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1125,(R (R Z5245 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z6162,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2884 u64 64),(R Z7076 u104 104),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4204 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1300,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1300,Z1300⟩,⟨Z2293,Z6430,Z2293,Z2293⟩,⟨Z3085,Z7248,Z3085,Z3085⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4640,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1500,(R (R Z5623 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2608 u122 122),(R Z6688 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3337,Z7454,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3633,(R Z7704 u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z5862,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6927,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3835,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1163,Z5310,Z1163,Z1163⟩,⟨(R (R u106 Z2186 106) u122 122),Z6238,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2920 57),(R Z7112 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4352 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1336 u122 122),(R Z5492 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u111 Z2429 111),(R Z6491 u64 64),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7305,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4784 u78 78) u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1548 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2660,Z6738,Z2660,Z2660⟩,⟨Z3385,Z7501,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3692,(R Z7768 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1957 102),Z6030,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6991 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3875,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R (R Z5349 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2225,Z6306,Z2225,Z2225⟩,⟨(R u57 Z2947 57),(R Z7146 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z645,(R (R Z4441 u32 32) u96 96),Z645,Z645⟩,⟨Z1403,(R (R Z5519 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6534,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7382 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z864,(R (R Z4812 u78 78) u91 91),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5729,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2681,(R Z6778 u64 64),Z2681,Z2681⟩,⟨Z3441,Z7576,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,Z7635,(R u65 Z24 65)⟩,⟨Z935,(R Z4856 u78 78),Z935,Z935⟩,⟨Z1787,Z5819,Z1787,Z1787⟩,⟨Z2716,Z6834,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z219 65),Z3756,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1113,Z5228,Z1113,Z1113⟩,⟨Z2040,Z6114,Z2040,Z2040⟩,⟨(R u117 Z2845 117),Z7056,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z503,(R Z4008 u78 78),Z503,Z503⟩,⟨(R u57 Z1253 57),Z5412,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2270 106),Z6382,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3036 121),Z7205,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4468 u32 32) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1474,(R (R Z5601 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6628 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3312 u96 96),(R Z7433 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3583,(R Z7673 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4890 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5845,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6889,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z310,Z3797,Z310,Z310⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6174,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2896,Z7084,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4261 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1311,(R Z5463 u91 91),Z1311,Z1311⟩,⟨Z2313,Z6449,Z2313,Z2313⟩,⟨Z3095,Z7260,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z745 79),Z4672,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1508,(R (R Z5627 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2623,Z6716,Z2623,Z2623⟩,⟨Z3353,Z7461,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,(R (R Z7722 u64 64) u104 104),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1887 53),Z5867,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2755 53),(R Z6940 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3841,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1175,(R Z5319 u91 91),Z1175,Z1175⟩,⟨Z2193,Z6253,Z2193,Z2193⟩,⟨(R u57 Z2929 57),Z7118,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z607,(R (R Z4369 u32 32) u96 96),Z607,Z607⟩,⟨(R Z1340 u122 122),(R Z5501 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u111 Z2435 111),Z6496,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7321,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4797 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5643 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2665,Z6746,Z2665,Z2665⟩,⟨Z3412,Z7512,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3718,(R (R Z7786 u64 64) u104 104),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R (R Z5126 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6046,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u53 Z2807 53),Z7004,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1211,Z5371,Z1211,Z1211⟩,⟨(R u111 Z2232 111),Z6316,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2953 57),(R Z7157 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z655,(R (R Z4445 u32 32) u96 96),Z655,Z655⟩,⟨(R Z1419 u32 32),Z5552,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2467 46),Z6541,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u111 Z3245 111),(R Z7397 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z887,(R Z4822 u78 78),Z887,Z887⟩,⟨(R u65 Z1698 65),Z5737,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2691,Z6784,Z2691,Z2691⟩,⟨Z3470,(R Z7582 u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3546,Z7643,(R u65 Z29 65)⟩,⟨Z942,(R Z4869 u78 78),Z942,Z942⟩,⟨Z1799,Z5824,Z1799,Z1799⟩,⟨(R u53 Z2722 53),(R Z6842 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z250 u38 38),Z3762,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1117,(R (R Z5236 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z2053 u38 38),Z6129,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2857,Z7066,Z2857,Z2857⟩⟩,⟨⟨(R Z518 u15 15),(R Z4032 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u121 Z1271 121),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2278,Z6402,Z2278,Z2278⟩,⟨Z3052,(R Z7226 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z733 79),Z4548,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1479,(R (R Z5606 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2576,(R Z6650 u64 64),Z2576,Z2576⟩,⟨(R Z3316 u96 96),Z7439,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R Z7687 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4894 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5852,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z6899,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3806,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1137,Z5290,Z1137,Z1137⟩,⟨(R u121 Z2126 121),Z6200,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2907,Z7093,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z577 68),Z4296,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1317,(R Z5480 u91 91),Z1317,Z1317⟩,⟨(R u111 Z2336 111),Z6458,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R Z3099 u122 122),(R (R Z7282 u64 64) u104 104),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4704,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1518,(R (R Z5631 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2645,(R Z6730 u64 64),Z2645,Z2645⟩,⟨Z3372,Z7472,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3647,(R Z7740 u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1036 53),Z5108,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5962,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2762 53),Z6957,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3860,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1179,Z5333,Z1179,Z1179⟩,⟨Z2213,(R Z6270 u104 104),Z2213,Z2213⟩,⟨(R u121 Z2938 121),(R Z7127 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4416,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1358,(R (R Z5510 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u111 Z2439 111),(R Z6509 u104 104),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3199,Z7338,Z3199,Z3199⟩⟩,⟨⟨Z811,(R (R Z4804 u78 78) u91 91),Z811,Z811⟩,⟨Z1568,(R (R Z5647 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2669,Z6751,Z2669,Z2669⟩,⟨Z3418,(R Z7521 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z175,Z3725,(R Z7806 u104 104),Z175⟩,⟨Z1088,Z5176,Z1088,Z1088⟩,⟨Z1977,Z6061,Z1977,Z1977⟩,⟨(R u53 Z2817 53),(R Z7022 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1221,Z5392,Z1221,Z1221⟩,⟨Z2239,Z6342,Z2239,Z2239⟩,⟨(R u57 Z3001 57),Z7173,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4452 u32 32) u96 96),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5562,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2486 111),(R Z6548 u104 104),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R u111 Z3257 111),Z7409,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z899,(R (R (R Z4829 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨(R (R Z1734 u38 38) u42 42),Z5790,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2697,Z6791,Z2697,Z2697⟩,⟨Z3488,(R Z7591 u104 104),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35151 ok35151)
