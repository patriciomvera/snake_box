import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s34408 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 99517413499043) (lf 16643981340) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 138554572243056) (lf 13624713411) (lf 13624713411)) (node (lf 9150666052578913616040) (lf 891795195900248086) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1646761) (lf 3441021) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 8855355976573503766558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 5903597691702104670220) (lf 14698504387) (lf 14698504387)) (node (lf 62129454063665) (lf 8560118003799113007142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 1080958476085460999) (lf 14027202705) (lf 14027202705)) (node (lf 97318524526737) (lf 9297996778346138517550) (lf 97318524526737) (lf 97318524526737)) (node (lf 745555) (lf 5903633721598635327502) (lf 745555) (lf 745555)) (node (lf 16712114409) (lf 1044939574134685758) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698143883) (lf 1026932874152804428) (lf 14698143883) (lf 14698143883)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 990879888884105236) (lf 69825364451407) (lf 69825364451407)) (lf 3293455))) (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 981902372551442460) (lf 11745435815) (lf 11745435815)) (node (lf 1026932878649892996) (lf 8855401038958056620110) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958091) (lf 7674638256163890004000) (lf 1958091) (lf 1958091))) (node (node (lf 42333143965709) (lf 98964972404764) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 8855419026968287068190) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 6936651388628737638412) (lf 121509793800333) (lf 121509793800333)) (node (lf 8892402629997261095088) (lf 990896383437815856) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1946361877) (lf 963869285229969460) (lf 1946361877) (lf 1946361877)) (node (lf 12550840499) (lf 7896134300734210031662) (lf 12550840499) (lf 12550840499)) (node (lf 1531287650886516756) (lf 990879888481452046) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2056379) (lf 990910679236673616) (lf 2056379) (lf 2056379))) (node (node (lf 1279055281468375052) (lf 1080981565829988359) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11585104750433446281258) (lf 9150512904345811009594) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1777825) (lf 828743701605318676) (lf 1777825) (lf 1777825)) (lf 3211553))) (node (node (node (lf 1220741) (lf 3506533) (lf 1220741) (lf 1220741)) (node (lf 7046897705) (lf 1144052852273938460) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 9372026971011221946454) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 990896382364074016) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723237347941498886) (lf 10603446277) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770743823) (lf 102266124582956) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644899552838074382) (lf 7674638245168773726220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056403) (lf 990906279579484216) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 1026922978682372154) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 9372062977818008420398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118761685827734) (lf 846754801579950094) (lf 118761685827734) (lf 118761685827734)) (lf 14093884496544902529118)) (node (node (lf 12819112095) (lf 963857187447488540) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810925) (lf 9372080998813587701818) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474179749) (lf 990910675210141716) (lf 128108474179749) (lf 128108474179749)) (lf 3359023))) (node (node (node (lf 335897) (lf 3424627) (lf 335897) (lf 335897)) (node (lf 11611234467) (lf 7896017198347805163550) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 138003474464790) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 6936804524210208047140) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 1080950781048127518) (lf 5435957263) (lf 5435957263)) (node (lf 131404458746023) (lf 8855401020266358947884) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396576851988690042896) (lf 7969876222341210996748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712114357) (lf 891816086621175868) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972959257) (lf 15301910628) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 8043708256622689763380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558312547588464722) (lf 1044913185855619086) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 3416479)) (node (node (lf 88521290481808) (lf 1026919677798285340) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216705567) (lf 119861129461846) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642341) (lf 990883187553255446) (lf 66528037642341) (lf 66528037642341)) (lf 3473723)))) (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 963882476215304220) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 139654889193596) (lf 14161633475) (lf 14161633475)) (node (lf 892971) (lf 972859989193064470) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 8043708244528061857822) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 990869992742436876) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194345) (lf 855775194974240806) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 11677319173) (lf 3422724115) (lf 3422724115)) (node (lf 797232803100295312) (lf 119858445107246) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 6936651389728249266190) (lf 14698602707) (lf 14698602707)) (node (lf 136905641107641) (lf 990906280384790596) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 102265185779850) (lf 1135019265344110668) (lf 102265185779850) (lf 102265185779850)) (node (lf 1405189058262794264) (lf 138550948364346) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 52232641437727) (lf 7231862348601457147924) (lf 52232641437727) (lf 52232641437727)) (lf 3227925))) (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 1135024762163740700) (lf 1368227) (lf 1368227)) (node (lf 12027664485213765386246) (lf 8412697195586731589710) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1663147) (lf 7674674284960909033504) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017446539126980612) (lf 1105948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 9298239963929923944478) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 6493974566855176880140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 936845485825196080) (lf 958515) (lf 958515))) (node (node (lf 83572884127876) (lf 1116991672560844852) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466531) (lf 9371873826633658515502) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 990882087504740366) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756220) (lf 120960775340120) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 52229017165847) (lf 1144031962157006934) (lf 52229017165847) (lf 52229017165847)) (node (lf 12685107371) (lf 8412679170193105797178) (lf 12685107371) (lf 12685107371)) (node (lf 811043) (lf 7969840197942238478356) (lf 811043) (lf 811043)) (lf 3195173))) (node (node (node (lf 122887) (lf 3457387) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 8043555122140730982430) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 9372026973210245202010) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 990906277968871456) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938911371) (lf 918821194328277022) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 117659287601196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 6936804511016068513804) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 1044956072177893432) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 13691297868) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 112162266251316) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 7674728318260832927758) (lf 5973401625) (lf 5973401625)) (lf 115457101795695841518534718)) (node (node (lf 10671546511) (lf 1134993975837704220) (lf 10671546511) (lf 10671546511)) (node (lf 103916399665325) (lf 125358016593996) (lf 103916399665325) (lf 103916399665325)) (node (lf 1062977070777794724) (lf 1044916484390502420) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3244337))) (node (node (node (lf 1253511) (lf 3252619) (lf 1253511) (lf 1253511)) (node (lf 12550791339) (lf 102265185058846) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 936839988602601510) (lf 5302231115) (lf 5302231115)) (node (lf 16175194319) (lf 990895283120865316) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288604689) (lf 1134993976442454046) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 9298140892434703007788) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595533) (lf 936825694615896076) (lf 132505178595533) (lf 132505178595533)) (node (lf 1135043461982748852) (lf 990910677894496316) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416393367) (lf 16643981317) (lf 12416393367) (lf 12416393367)) (node (lf 12819308711) (lf 8855401024664405458996) (lf 12819308711) (lf 12819308711)) (node (lf 14832853203) (lf 7010438369321756573716) (lf 14832853203) (lf 14832853203)) (lf 3178761)) (node (node (lf 11208532131) (lf 927843783054671900) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 138552827412566) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738601) (lf 792716004097916950) (lf 66527500738601) (lf 66527500738601)) (lf 3309887)))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 1135019264605519900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6778593349) (lf 9298086866831360507980) (lf 6778593349) (lf 6778593349)) (node (lf 811083) (lf 6789140497428692369440) (lf 811083) (lf 811083))) (node (node (lf 1171595) (lf 3473791) (lf 1171595) (lf 1171595)) (node (lf 103915460059301) (lf 9298086841542593069086) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124496039062568972) (lf 6789068428839538032652) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057856721) (lf 8560118009296671146032) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161191059) (lf 927837185984806919) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026295952) (lf 138550143057966) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569875) (lf 675618015739559950) (lf 14698569875) (lf 14698569875)) (node (lf 1121530463204868280) (lf 972885277960503364) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 119859250872458) (lf 981897977390645326) (lf 119859250872458) (lf 119859250872458)) (node (lf 16711622825) (lf 8043699252721969889338) (lf 16711622825) (lf 16711622825)) (node (lf 12913288357382577569822) (lf 990883187419037716) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227927))) (node (node (node (lf 1597603) (lf 3244383) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1117012562409111580) (lf 3288670247) (lf 3288670247)) (node (lf 14430052551) (lf 9372062995410194464846) (lf 14430052551) (lf 14430052551)) (node (lf 8389533805) (lf 8560118000500578123808) (lf 8389533805) (lf 8389533805))) (node (node (lf 918813498284261508) (lf 131948911755271) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 95669054717996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 7674566187574735667212) (lf 52232238784583) (lf 52232238784583)) (node (lf 974899) (lf 1044931877553291312) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 12482723845) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8412697177994545545262) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 6936768483318561112078) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16980549853)) (node (node (lf 34636696838159) (lf 1080989262411497479) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 9371909862027747311674) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 990896381558767636) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227943))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 7527055295275178770462) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 792710506875322380) (lf 13490512069) (lf 13490512069)) (node (lf 16980484269) (lf 1044956070567280672) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600770206283894702214) (lf 963857190602063902) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 136350985551916) (lf 105015240155303) (lf 105015240155303)) (node (lf 936862535504150670) (lf 7231970430594467725324) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131061) (lf 990896384243122236) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 13825531982) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 125356405981236) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 990900779202691086) (lf 14564384969) (lf 14564384969)) (lf 2089209)) (node (node (lf 1318945) (lf 11677319196) (lf 1318945) (lf 1318945)) (node (lf 103916332548268) (lf 139651667968076) (lf 103916332548268) (lf 103916332548268)) (node (lf 16040927399) (lf 7305631311597431685142) (lf 16040927399) (lf 16040927399)) (lf 3424565))) (node (node (node (lf 1253509) (lf 3449251) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 119857371365406) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 138003474677808) (lf 6107553867) (lf 6107553867)) (node (lf 1958063) (lf 120957285679140) (lf 1958063) (lf 1958063))) (node (node (lf 10805715087) (lf 1144001175831429150) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688749) (lf 9372080991117006307372) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432137) (lf 1044956069225103372) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 1044956072446328892) (lf 2039929) (lf 2039929))) (node (node (lf 14563877013) (lf 16912523388) (lf 14563877013) (lf 14563877013)) (node (lf 12819259543) (lf 9150566944242804670516) (lf 12819259543) (lf 12819259543)) (node (lf 14832853197) (lf 8559964871516177481748) (lf 14832853197) (lf 14832853197)) (lf 3293449)) (node (node (lf 801734203301724323) (lf 1135009369000722460) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 140200551866527) (lf 136354072559706) (lf 140200551866527) (lf 140200551866527)) (node (lf 16175145189) (lf 7969840199041750106134) (lf 16175145189) (lf 16175145189)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324080283297005574) (lf 1080977167783411740) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 918844288368394372) (lf 9150566957436944203852) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958125) (lf 990883188224344096) (lf 1958125) (lf 1958125))) (node (node (lf 1663115) (lf 1089543) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 8855401012569777553438) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 7674512144379207122956) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 7969840213335401267248) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1466515) (lf 12080685108) (lf 1466515) (lf 1466515)) (node (lf 3959840803) (lf 8043699246124900122670) (lf 3959840803) (lf 3959840803)) (node (lf 1531287650886631492) (lf 6936696425724523053070) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1007675) (lf 990906280519008326) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477261) (lf 1144027563976278094) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638710399027) (lf 7896134307331279798330) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810641) (lf 6936804515414115024916) (lf 1810641) (lf 1810641)) (lf 3375389))) (node (node (node (lf 172037) (lf 3375461) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 1135039055815114780) (lf 3825541157) (lf 3825541157)) (node (lf 14430101703) (lf 9298140915524447191126) (lf 14430101703) (lf 14430101703)) (node (lf 7315693645) (lf 7969840204539308245024) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 139646432673799) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 98967589650476) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 738667311011233804) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395718072385586) (lf 990896383974686776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777027746147745798) (lf 918836587625283642) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286629) (lf 9371927869829187059758) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 7305739393590442262542) (lf 118211661586583) (lf 118211661586583)) (lf 16980353213)) (node (node (lf 10551960982613844549646) (lf 1144052852743716988) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 33539064438813) (lf 9150611983537613340730) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307766132933) (lf 8560172037099036901396) (lf 130307766132933) (lf 130307766132933)) (lf 3440941))) (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 9297942726354516951070) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 855765299705135124) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 6936768495413189017636) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 1026907583170199557) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 9298077842039919706156) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 846753702068322316) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 990899682778054716) (lf 958565) (lf 958565))) (node (node (lf 2214797333) (lf 14630821978) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711884953) (lf 990910674807488526) (lf 16711884953) (lf 16711884953)) (lf 2040049)) (node (node (lf 1297054836638023696) (lf 12080021532) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 138551150149804) (lf 131955220676686) (lf 138551150149804) (lf 138551150149804)) (node (lf 15973810342) (lf 720658410059857942) (lf 15973810342) (lf 15973810342)) (lf 3309881))) (node (node (node (lf 1384593) (lf 3219847) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 138549069316126) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 103360737558588) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 990888686185218086) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 918828887084204039) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 9371756733043346669614) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948497) (lf 6936642382528994508814) (lf 16174948497) (lf 16174948497)) (node (lf 13872496543863466164280) (lf 990906279982137406) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969822190145161576596) (lf 17046741118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104465954128022) (lf 9372080995515052818484) (lf 104465954128022) (lf 104465954128022)) (node (lf 138553297944780) (lf 6936696429023057936404) (lf 138553297944780) (lf 138553297944780)) (lf 3293453)) (node (node (lf 55528894308389) (lf 14362001436) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551768223) (lf 136354743648356) (lf 140200551768223) (lf 140200551768223)) (node (lf 16175145129) (lf 855766398881218582) (lf 16175145129) (lf 16175145129)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 16912449564) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 139654083887216) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 990906277297782806) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767374980) (lf 3473789) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 9150503881753393463326) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504331) (lf 6493893502061884063756) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992464) (lf 990895283255083046) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850316) (lf 1116987274514333740) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030849709) (lf 112161863598126) (lf 132503030849709) (lf 132503030849709)) (node (lf 680003) (lf 6124994650483552600078) (lf 680003) (lf 680003)) (node (lf 16712114393) (lf 7674737355146901635140) (lf 16712114393) (lf 16712114393))) (node (node (lf 14698373279) (lf 1026932871938015239) (lf 14698373279) (lf 14698373279)) (node (lf 66524279119897) (lf 125356808634426) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232909873183) (lf 720657310548230164) (lf 52232909873183) (lf 52232909873183)) (lf 3326223))) (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 1384615) (lf 1026938369496236060) (lf 1384615) (lf 1384615)) (node (lf 1630279) (lf 9150548944137946316878) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 990888685782564896) (lf 1958059) (lf 1958059))) (node (node (lf 42334217805837) (lf 98965106622492) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 9298140884738121613342) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 990874390789013516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 855780692532379696) (lf 974965) (lf 974965))) (node (node (lf 3557007381) (lf 981883683739484212) (lf 3557007381) (lf 3557007381)) (node (lf 12148170915) (lf 8043708253324154880046) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 720654012013346830) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 972891875030270032) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1117010364258517078) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909034) (lf 9298086856935755857978) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1712289) (lf 7010609506107596963860) (lf 1712289) (lf 1712289)) (lf 3244321))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 94568603549726) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 9372062999808240975958) (lf 7047028807) (lf 7047028807)) (node (lf 16175177957) (lf 855771896439357472) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590043142) (lf 10604290078) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637770711055) (lf 9371783753541599313964) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 7969786150348663422988) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 936849883871707192) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 1080966174076698682) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025196665124454420) (lf 102266661453876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211594469526) (lf 990896381156114446) (lf 118211594469526) (lf 118211594469526)) (lf 14093884496544902529086)) (node (node (lf 88521357582479) (lf 981871586225405980) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810909) (lf 113263388508236) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705543946405) (lf 972858889681436692) (lf 134705543946405) (lf 134705543946405)) (lf 3408175))) (node (node (node (lf 598057) (lf 3473779) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 8855247890182446678046) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 137998776385558) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 7674674287159932289060) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 1116979577932939294) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 9298122878036193493036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901283135817486237712) (lf 990899679556829196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549861) (lf 7969930291925018607676) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155865) (lf 16107217008) (lf 5973155865) (lf 5973155865)) (node (lf 12819308723) (lf 8855364995867386429492) (lf 12819308723) (lf 12819308723)) (node (lf 1558312547588464714) (lf 5903633724897170210836) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3449251)) (node (node (lf 2617548835) (lf 1080962874132037660) (lf 2617548835) (lf 2617548835)) (node (lf 69823216607263) (lf 125358687682646) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454227529) (lf 747680007824130070) (lf 62129454227529) (lf 62129454227529)) (lf 3506491)))) (node (node (node (node (lf 286727) (lf 3391829) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 1026932871938015260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 945866985711370435) (lf 8412643151291691417676) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 909411) (lf 120956346155030) (lf 909411) (lf 909411))) (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8412643126002923978782) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 639588119208902668) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194321) (lf 6936804530807277813808) (lf 16175194321) (lf 16175194321))) (node (node (lf 10134659219) (lf 11678031918) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 125356003328046) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134467) (lf 7305586271203111387150) (lf 14430134467) (lf 14430134467)) (node (lf 16712016057) (lf 936856480941473860) (lf 16712016057) (lf 16712016057))) (node (node (lf 119857371824266) (lf 1144026464464650316) (lf 119857371824266) (lf 119857371824266)) (node (lf 12416622761) (lf 139650460008506) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 7674584206371291693076) (lf 69825364418591) (lf 69825364418591)) (lf 3293461))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 1433767) (lf 1144031961552699420) (lf 1433767) (lf 1433767)) (node (lf 12027664488512367419398) (lf 9150566958536455831630) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1126030764565676202) (lf 7969822190140798730272) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 112711552835723) (lf 113258623778844) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 9372026940224896368670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 6789122472035066576908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007735) (lf 990910677089189936) (lf 1007735) (lf 1007735))) (node (node (lf 810731505810817156) (lf 1144013269854748677) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 8043744282121173909550) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 6936723447322287325198) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065690684) (lf 1044956074325377112) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 34636831121423) (lf 1026940570734198874) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325107) (lf 8855401027962940342330) (lf 12819325107) (lf 12819325107)) (node (lf 1876069) (lf 990895282047123476) (lf 1876069) (lf 1876069)) (lf 3260709))) (node (node (node (lf 188423) (lf 3506539) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 9150359766565317345310) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 9372063002007264231514) (lf 5973352521) (lf 5973352521)) (node (lf 15906676941) (lf 936836689732173856) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124955787) (lf 927828393583034398) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943849737030778894) (lf 119858310889516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 990893082486964236) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 1044936275599802424) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708439) (lf 13691314252) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447573) (lf 113261777895476) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901705) (lf 990899679691046926) (lf 8120901705) (lf 8120901705)) (lf 17114718399)) (node (node (lf 12819095703) (lf 1144001175226662940) (lf 12819095703) (lf 12819095703)) (node (lf 139100906021045) (lf 131955086458956) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099005867796758692) (lf 6493974572352735019030) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3309873))) (node (node (node (lf 1384583) (lf 3375481) (lf 1384583) (lf 1384583)) (node (lf 11745452171) (lf 112160789856286) (lf 11745452171) (lf 11745452171)) (node (lf 5167996995) (lf 138003474595878) (lf 5167996995) (lf 5167996995)) (node (lf 16175194287) (lf 846766896207855652) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 1134993975837704199) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 9371927868729675431980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448521) (lf 990910674673270796) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 972880879913992252) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877015) (lf 16644087928) (lf 14563877015) (lf 14563877015)) (node (lf 12819308695) (lf 9150548929844295155764) (lf 12819308695) (lf 12819308695)) (node (lf 14832853195) (lf 7969669061156398088212) (lf 14832853195) (lf 14832853195)) (lf 3211529)) (node (node (lf 11476967587) (lf 1026922976333217820) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 139652339056726) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642313) (lf 990893083158052886) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3359063) (lf 548875) (lf 548875)) (node (lf 8412526040113757855876) (lf 1144026463994478620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6778626117) (lf 8855401037858544992332) (lf 6778626117) (lf 6778626117)) (node (lf 811051) (lf 6936714450018637217824) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 9371873817837565493278) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 6936642381429482881036) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057856689) (lf 7231970450385677025328) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237139) (lf 963865983540641799) (lf 1237139) (lf 1237139)) (node (lf 1080961228892078224) (lf 139649654702126) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 981902380672499858) (lf 8559964868217642598414) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1024123) (lf 8560262135479863541828) (lf 1024123) (lf 1024123))) (node (node (lf 981886983952547978) (lf 1026933973664432206) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 16711622809) (lf 8412634134196832010298) (lf 16711622809) (lf 16711622809)) (node (lf 14832836817) (lf 6936768486617095995412) (lf 14832836817) (lf 14832836817)) (lf 3277079))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1135026961187029020) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 9372081009808703979598) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194637) (lf 7010609512704666730528) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046280383705464964) (lf 136348368306204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 7600842279266732589100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 990879888347234316) (lf 44535523106831) (lf 44535523106831)) (node (lf 811091) (lf 7674692312553558081592) (lf 811091) (lf 811091))) (node (node (lf 47830836371475) (lf 12483338298) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638579237) (lf 8855419035764380090414) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 7674638246268285353998) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980549821)) (node (node (lf 52228882882575) (lf 1117018060839911524) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504365) (lf 8412697184591615311930) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280612) (lf 855765299369590804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260711))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 7600842271570151194654) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 666610816820346894) (lf 14027399367) (lf 14027399367)) (node (lf 15906480301) (lf 1044923081460269088) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842263877932630150) (lf 963857187447488519) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 138550008840236) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656526) (lf 7674692288364302270476) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566565) (lf 855787289602146364) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 14362386518) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 131953475846196) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711885015) (lf 891790797853736974) (lf 16711885015) (lf 16711885015)) (lf 2089201)) (node (node (lf 18144022470673) (lf 927837185984806940) (lf 18144022470673) (lf 18144022470673)) (node (lf 1135011022429913260) (lf 117661569302606) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15637995687) (lf 7674566193072293806102) (lf 15637995687) (lf 15637995687)) (lf 3506485))) (node (node (node (lf 1384581) (lf 3473785) (lf 1384581) (lf 1384581)) (node (lf 26941055131685) (lf 125354929586206) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 936849884207251512) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 1044956070835716132) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456911) (lf 810742499852582956) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688745) (lf 98967723868206) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948557) (lf 5534689832924518449166) (lf 16174948557) (lf 16174948557)) (node (lf 66528440164409) (lf 1044938474623057980) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12416458905) (lf 16912449543) (lf 12416458905) (lf 12416458905)) (node (lf 12013854871) (lf 9371972909123995729972) (lf 12013854871) (lf 12013854871)) (node (lf 16980353243) (lf 6051252713483388846100) (lf 16980353243) (lf 16980353243)) (lf 3326217)) (node (node (lf 1351717) (lf 1144016568389681180) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 138553095848026) (lf 12819226783) (lf 12819226783)) (node (lf 16712016101) (lf 990895282181341206) (lf 16712016101) (lf 16712016101)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1138821) (lf 1138821)) (node (lf 1324083581899038726) (lf 1117005965339246620) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 8412634141899923931268) (lf 8855464088253328293964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941707) (lf 6789194540624220913696) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 131950321729543) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 9150548917749667250206) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 990873291277369356) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145137) (lf 990895283926171696) (lf 16175145137) (lf 16175145137))) (node (node (lf 1728659) (lf 12080021511) (lf 1728659) (lf 1728659)) (node (lf 3959840787) (lf 8412634127599762243630) (lf 3959840787) (lf 3959840787)) (node (lf 1531287650886631444) (lf 7010483402019495477262) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 2072827) (lf 990910678565584966) (lf 2072827) (lf 2072827))) (node (node (lf 33537050976269) (lf 1144027564110495822) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 8043708259921224646714) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832771233) (lf 7674674278363839266836) (lf 14832771233) (lf 14832771233)) (lf 3490077))) (node (node (node (lf 303109) (lf 3391845) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 1144046255204073500) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 9371927891819419615318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693613) (lf 990895282852429856) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863667727) (lf 774706006252159006) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994343) (lf 8043591158634331406380) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 6936723446222775697420) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056437) (lf 855785090578890808) (lf 2056437) (lf 2056437))) (node (node (lf 10256777031044749778950) (lf 927843786745823290) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 33538930286613) (lf 9150611976940543574062) (lf 33538930286613) (lf 33538930286613)) (node (lf 118761685926086) (lf 990893082621181966) (lf 118761685926086) (lf 118761685926086)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777367054) (lf 10603446300) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570860077) (lf 9298239979323086733370) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132901) (lf 891794096388620308) (lf 130307766132901) (lf 130307766132901)) (lf 3457325))) (node (node (node (lf 139271) (lf 3539313) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 98966650126366) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 936830092997951508) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 990888686051000356) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 1026907585385365534) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 9298086849239174463532) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 8560136003903971360780) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564533) (lf 882808887366418492) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 14630469639) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 8043699249423435006004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117012018962432152) (lf 972855591146553358) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 139654890193136)) (node (node (lf 1297054836503805968) (lf 918833285130780700) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1564735) (lf 136353267253326) (lf 1564735) (lf 1564735)) (node (lf 15570878630) (lf 8560009908611962896406) (lf 15570878630) (lf 15570878630)) (lf 3359035))) (node (node (node (lf 1646737) (lf 3375485) (lf 1646737) (lf 1646737)) (node (lf 33538393350157) (lf 139648580960286) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 936853182742134846) (lf 13893198019) (lf 13893198019)) (node (lf 62129856913489) (lf 792724800190939174) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940557) (lf 981879285692973100) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 102266258800686) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855378520966094717072) (lf 7010429358823966933006) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13872496543863466033208) (lf 990910678028714046) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550660243) (lf 17046683655) (lf 12550660243) (lf 12550660243)) (node (lf 101167016493206) (lf 112162668904506) (lf 101167016493206) (lf 101167016493206)) (node (lf 52232909938767) (lf 7010483405318030360596) (lf 52232909938767) (lf 52232909938767)) (lf 3162383)) (node (node (lf 55528894341157) (lf 14630469660) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196232862) (lf 138553766936676) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16712016073) (lf 990899680227917846) (lf 16712016073) (lf 16712016073)) (lf 3490125))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 17046683676) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 138555109113976) (lf 13624729795) (lf 13624729795)) (node (lf 893027) (lf 936831192174034966) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 9298077834343338311710) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8043708269824413548682) (lf 6936615359831718608908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510992432) (lf 846767995719483430) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 1135001673023848492) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 113261375242286) (lf 132503030833321) (lf 132503030833321)) (node (lf 679955) (lf 6493929531958414721038) (lf 679955) (lf 679955)) (node (lf 16712114361) (lf 891820484667686980) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698373267) (lf 1026932874287022156) (lf 14698373267) (lf 14698373267)) (node (lf 1405154423310975000) (lf 131953878499386) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825364451359) (lf 8560009907512451268628) (lf 69825364451359) (lf 69825364451359)) (lf 3178773))) (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1080981565829988380) (lf 11745419427) (lf 11745419427)) (node (lf 47834058006599) (lf 9298122896727891165262) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056395) (lf 792721501656055840) (lf 2056395) (lf 2056395))) (node (node (lf 80999653353768227677749252) (lf 1089564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 9371927861033094037534) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 675616916227932172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 990899681972748336) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 1026919680013271092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 8855364992568851546158) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 8560009904213916385294) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711436586065756268) (lf 8560262142076933308496) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 18144022421519) (lf 1135024762902249558) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819341499) (lf 9371873833230728282170) (lf 12819341499) (lf 12819341499)) (node (lf 120960776274080) (lf 7231970434992514236436) (lf 120960776274080) (lf 120960776274080)) (lf 3277089))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 7600833264370896437278) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 9372081014206750490710) (lf 5436416069) (lf 5436416069)) (node (lf 16175177933) (lf 990899680899006496) (lf 16175177933) (lf 16175177933))) (node (node (lf 113810124972175) (lf 10603446279) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122169894) (lf 112161729380396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 990888684440387596) (lf 114912858300559) (lf 114912858300559)) (node (lf 1728691) (lf 990910677626060856) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 1080966172666970119) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593222676) (lf 7600896326860307644468) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 855762000834707470) (lf 1777753) (lf 1777753)) (lf 14093884496544902398014)) (node (node (lf 105014166282391) (lf 1026907583170199580) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570745373) (lf 117661435084876) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008067021611204) (lf 120956211937300) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3457327))) (node (node (node (lf 79791760605869320014184452) (lf 3506547) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 9297969747952281223198) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 138003474546720) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974511) (lf 990893084097576996) (lf 1974511) (lf 1974511))) (node (node (lf 3288473613) (lf 1116979578067157022) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 9371909854331165917228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540187664) (lf 882782499087351820) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980549813) (lf 990906279847919676) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 16107044871) (lf 10268893333) (lf 10268893333)) (node (lf 12416606375) (lf 9371873829932193398836) (lf 12416606375) (lf 12416606375)) (node (lf 1558312547387064394) (lf 6789077440436839301140) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3514795)) (node (node (lf 2885984291) (lf 1144013269854748700) (lf 2885984291) (lf 2885984291)) (node (lf 1432179320012783646) (lf 131955757547606) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 62129454227497) (lf 6936768487716607623190) (lf 62129454227497) (lf 62129454227497)) (lf 3522875)))) (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 1080976068271767580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8855365009061525962828) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 1044956069896192022) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511147) (lf 8855364983772758523934) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827885064449117683724) (lf 6051198665889813790732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194289) (lf 990893084902883376) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220755) (lf 11677319175) (lf 1220755) (lf 1220755)) (node (lf 8855234388183685070992) (lf 131953073193006) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 7969669057857863204878) (lf 14430134419) (lf 14430134419)) (node (lf 16711884985) (lf 8560226106682844512324) (lf 16711884985) (lf 16711884985))) (node (node (lf 119859250970770) (lf 963883578881130574) (lf 119859250970770) (lf 119859250970770)) (node (lf 12416622745) (lf 7600977394952135344186) (lf 12416622745) (lf 12416622745)) (node (lf 69825364353055) (lf 990882087907393556) (lf 69825364353055) (lf 69825364353055)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1026940568519524380) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 9298140911126400680014) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 990893083829141536) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 119855693643804) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 9298275992726942973982) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 6936696424625011425292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 120958090985520) (lf 974947) (lf 974947))) (node (node (lf 98966046916740) (lf 1144013270325116980) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550824099) (lf 9298122879135705120814) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 990883187016384526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347516) (lf 127558113624158) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 52229017165839) (lf 1080983766262743130) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325099) (lf 9150548933142830039098) (lf 12819325099) (lf 12819325099)) (node (lf 59930430971941) (lf 846758100114833428) (lf 59930430971941) (lf 59930430971941)) (lf 3326245))) (node (node (node (lf 319495) (lf 3539307) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 9371720695450234617886) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 9372081016405773746266) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 972865486751203360) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198828687) (lf 927828389891653639) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155307) (lf 125355869110316) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 828739303558807564) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131109) (lf 7231979464182001549372) (lf 8121131109) (lf 8121131109))) (node (node (lf 7895918115861830975622) (lf 13825515598) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859493557) (lf 117659824472116) (lf 134702859493557) (lf 134702859493557)) (node (lf 8120901657) (lf 882783598598979598) (lf 8120901657) (lf 8120901657)) (lf 140204511707326)) (node (node (lf 12819095695) (lf 11543085084) (lf 12819095695) (lf 12819095695)) (node (lf 139100906021037) (lf 136353133035596) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008066820014244) (lf 6789122477532624715798) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195187))) (node (node (node (lf 1646727) (lf 3408249) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 113260301500446) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 846773493613166640) (lf 6107537483) (lf 6107537483)) (node (lf 2089199) (lf 855774095462613028) (lf 2089199) (lf 2089199))) (node (node (lf 5436219409) (lf 1134993976576671774) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 9298239971626505338924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948559) (lf 972854491634925580) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 8560262131081817030716) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 16643981319) (lf 10805780629) (lf 10805780629)) (node (lf 12416508055) (lf 8412697181293080428596) (lf 12416508055) (lf 12416508055)) (node (lf 14698569931) (lf 990874391325884436) (lf 14698569931) (lf 14698569931)) (lf 3227913)) (node (node (lf 12013838499) (lf 1080966172666970140) (lf 12013838499) (lf 12013838499)) (node (lf 105015911243935) (lf 125358956118106) (lf 105015911243935) (lf 105015911243935)) (node (lf 13282196222757233557544) (lf 828744801116946454) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 963883575726948380) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 9298122895628379537484) (lf 125907840311491) (lf 125907840311491)) (node (lf 614443) (lf 990882088712699936) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059277) (lf 8043744273325080887326) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 7010429357724455305228) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177937) (lf 7305757426680649449520) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013723795) (lf 1080959575597105159) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7600977388355065577518) (lf 1466419) (lf 1466419)) (node (lf 5973368901) (lf 6493974567954688507918) (lf 5973368901) (lf 5973368901)) (node (lf 1040507) (lf 120959433162820) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 1117005966212005966) (lf 18143888187405) (lf 18143888187405)) (node (lf 1116994424494424216) (lf 9150503897146556252218) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1810649) (lf 990888684977258516) (lf 1810649) (lf 1810649)) (lf 3293463))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 1144034160575987740) (lf 7046766631) (lf 7046766631)) (node (lf 13893165251) (lf 8855419057754612645974) (lf 13893165251) (lf 13893165251)) (node (lf 7584194605) (lf 7231970441589584003104) (lf 7584194605) (lf 7584194605))) (node (node (lf 918828891447050372) (lf 138547391594524) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 7895990184446622285868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271347279) (lf 720652912501719052) (lf 61029271347279) (lf 61029271347279)) (node (lf 811059) (lf 990895284463042616) (lf 811059) (lf 811059))) (node (node (lf 10256524826167014998022) (lf 12482723847) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 31339638579221) (lf 9150566940944269787182) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 990888684574605326) (lf 119311441748167) (lf 119311441748167)) (lf 16980484317)) (node (node (lf 52231030431767) (lf 1117018059967332359) (lf 52231030431767) (lf 52231030431767)) (node (lf 33539064504349) (lf 8855419042361449857082) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076771388835266596) (lf 990899680093700116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 8412499010814847860766) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 138003474399246) (lf 14564270279) (lf 14564270279)) (node (lf 9298240007367613317292) (lf 8560036937906308562980) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7600842271574581174406) (lf 963857190736281630) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221927) (lf 139649520484396) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416623758) (lf 7969840193544191967244) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1024117) (lf 7674728343549600366652) (lf 1024117) (lf 1024117))) (node (node (lf 3825410071) (lf 14362402902) (lf 3825410071) (lf 3825410071)) (node (lf 134702322458773) (lf 136351522422836) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 8560181040999756775438) (lf 14564384921) (lf 14564384921)) (lf 2072825)) (node (node (lf 10625473221738958618640) (lf 963865983540641820) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 138551150198964) (lf 119860592590926) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040648871) (lf 7969714098252183502870) (lf 16040648871) (lf 16040648871)) (lf 3178809))) (node (node (node (lf 1646725) (lf 3506553) (lf 1646725) (lf 1646725)) (node (lf 24741897609229) (lf 131951999451166) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 972880880249536572) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 6789194543922755797030) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 11543814188) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688721) (lf 7600869301964008489006) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432081) (lf 5903624714399380570126) (lf 14027432081) (lf 14027432081)) (node (lf 66527500640313) (lf 990899682912272446) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 16912539772) (lf 14563942553) (lf 14563942553)) (node (lf 12819161239) (lf 9298239976024551850036) (lf 12819161239) (lf 12819161239)) (node (lf 139103053766861) (lf 6493974571253223391252) (lf 139103053766861) (lf 139103053766861)) (lf 3195149)) (node (node (lf 55528357404707) (lf 13690830876) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325167) (lf 139652607492186) (lf 17114325167) (lf 17114325167)) (node (lf 16712081641) (lf 846759199626461206) (lf 16712081641) (lf 16712081641)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 1135020364117164060) (lf 11342766243) (lf 11342766243)) (node (lf 1026930679425286276) (lf 9298185946023162839116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941675) (lf 6936768493214165762080) (lf 1941675) (lf 1941675))) (node (node (lf 42333143932939) (lf 86870344319004) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915728511117) (lf 9298122870339612098590) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 666609716973174796) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789224625) (lf 846773493277622320) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 918833288956182580) (lf 1220629) (lf 1220629)) (node (lf 11289668610479358230546) (lf 9298077843139431333934) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 12544308436063285182484) (lf 7674566188674247294990) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2089211) (lf 972886377472131142) (lf 2089211) (lf 2089211))) (node (node (lf 1279055281669775380) (lf 981902375571374166) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 11585104751533025091634) (lf 8412643141396086767674) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1810593) (lf 7969822183543728963604) (lf 1810593) (lf 1810593)) (lf 3490079))) (node (node (node (lf 565253) (lf 3424613) (lf 565253) (lf 565253)) (node (lf 3825606697) (lf 1135043453861691420) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 8855464093750886432854) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 846764697184600096) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 810734803271188510) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 8855247897879028072492) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 990883186882166796) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007251) (lf 990899682509619256) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 927843786880041018) (lf 10268893331) (lf 10268893331)) (node (lf 31339638464533) (lf 9371972905825460846638) (lf 31339638464533) (lf 31339638464533)) (node (lf 118761685926038) (lf 828740403070435342) (lf 118761685926038) (lf 118761685926038)) (lf 2089087)) (node (node (lf 10805829783) (lf 918821190502694940) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860061) (lf 9372026955618059157562) (lf 68723570860061) (lf 68723570860061)) (node (lf 134705812644037) (lf 990906277163565076) (lf 134705812644037) (lf 134705812644037)) (lf 3506477))) (node (node (node (lf 204807) (lf 3359091) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 7527082316872943042590) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 120956211978260) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 792723700679311396) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 1080950780913909790) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 9371873825534146887724) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434513) (lf 990896381021896716) (lf 62127843434513) (lf 62127843434513)) (node (lf 958517) (lf 7969885255928744820796) (lf 958517) (lf 958517))) (node (node (lf 5972893717) (lf 14630838362) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 9371864822732938641460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 120955809284110) (lf 1794139) (lf 1794139)) (lf 3162371)) (node (node (lf 10805829785) (lf 927840484519739420) (lf 10805829785) (lf 10805829785)) (node (lf 34638576082975) (lf 138552290541646) (lf 34638576082975) (lf 34638576082975)) (node (lf 15973531814) (lf 990882088041611286) (lf 15973531814) (lf 15973531814)) (lf 3391803))) (node (node (node (lf 1384601) (lf 3391869) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 7600977379558972555294) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698537163) (lf 120960775381080) (lf 14698537163) (lf 14698537163)) (node (lf 62129856716849) (lf 8560081975002093977638) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879587985) (lf 1026915281966759980) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 7600896323561772761134) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728595) (lf 990873291411587086) (lf 1728595) (lf 1728595)) (node (lf 113643491687329514818043960) (lf 972881979425620030) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698143891) (lf 17046757502) (lf 14698143891) (lf 14698143891)) (node (lf 104465954029718) (lf 113262180548666) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825364451415) (lf 7674566191972782178324) (lf 69825364451415) (lf 69825364451415)) (lf 3244303)) (node (node (lf 88253503491431971867082756) (lf 15301640220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 139653278580836) (lf 4765294659) (lf 4765294659)) (node (lf 16712016041) (lf 882787996645490710) (lf 16712016041) (lf 16712016041)) (lf 3457359))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 927853678659469340) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 139654620758136) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 990910675344359446) (lf 893003) (lf 893003))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 7896134291938117009438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 7674485122781442850828) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 990896382766727206) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 810743599498428462) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 117659421818926) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 6789077437138304417806) (lf 6107619411) (lf 6107619411)) (node (lf 136905641238745) (lf 7969930296323065118788) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698373259) (lf 1080976068271767559) (lf 14698373259) (lf 14698373259)) (node (lf 11511308765289616048152) (lf 136351925076026) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 6936714443421567451156) (lf 69825364418639) (lf 69825364418639)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 1117010363385823260) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 9371909873022863589454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056363) (lf 6936804522011184791584) (lf 2056363) (lf 2056363))) (node (node (lf 81000833945388945089052676) (lf 229383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 8855464062964560855070) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 8559964867118130970636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 990906279042613296) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 1080962875541815348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532083) (lf 9298086850338686091310) (lf 1532083) (lf 1532083)) (node (lf 52232775720983) (lf 7305649321597894688782) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675347516) (lf 120960238469200) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636831121431) (lf 1144031962022789206) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685107379) (lf 8043744288718243676218) (lf 12685107379) (lf 12685107379)) (node (lf 827491) (lf 7674692292762348781588) (lf 827491) (lf 827491)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 12416524455) (lf 7895981169550786134046) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 9150612001129799385178) (lf 5973286981) (lf 5973286981)) (node (lf 16175177901) (lf 882793494203629600) (lf 16175177901) (lf 16175177901))) (node (node (lf 113811198713999) (lf 10604306462) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169870) (lf 113261241024556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 792710506539778060) (lf 131405666967751) (lf 131405666967751)) (node (lf 137455329755314) (lf 120958627856440) (lf 137455329755314) (lf 137455329755314))) (node (node (lf 118208171532435) (lf 1080966174210916410) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740197) (lf 8855274923874838855732) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901719) (lf 7305793436785970806798) (lf 8120901719) (lf 8120901719)) (lf 14093884496544365527102)) (node (node (lf 105014166282383) (lf 1080950779503951900) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658617006051033448476) (lf 119860458373196) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1099008067021611172) (lf 1044956069761974292) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211569))) (node (node (node (lf 1187975) (lf 3539315) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 9371756724247253647390) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 936838889090973732) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 7674692301558441803812) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957261) (lf 1134993975837704197) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 9150566939844758159404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448525) (lf 990906276626694156) (lf 14027448525) (lf 14027448525)) (node (lf 16443547829) (lf 936852082894962748) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780631) (lf 16107233392) (lf 10805780631) (lf 10805780631)) (node (lf 12416606359) (lf 8043744285419708792884) (lf 12416606359) (lf 12416606359)) (node (lf 12765696389844703002698) (lf 6936651393026784149524) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3383707)) (node (node (lf 3422855203) (lf 12482723868) (lf 3422855203) (lf 3422855203)) (node (lf 12819325103) (lf 136353804124246) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738633) (lf 990888685111476246) (lf 66527500738633) (lf 66527500738633)) (lf 3309885)))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 1117004865827602460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167980613) (lf 9150512914241415659596) (lf 5167980613) (lf 5167980613)) (node (lf 909355) (lf 1044917583902130198) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 9150512888952648220702) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 6493920523659648335884) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177961) (lf 828759094768107568) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013707411) (lf 11678048302) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 136351119769646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569923) (lf 990874390923231246) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 990910678431367236) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119859250970762) (lf 963883579015348302) (lf 119859250970762) (lf 119859250970762)) (node (lf 16711622837) (lf 7896125300132025040954) (lf 16711622837) (lf 16711622837)) (node (lf 12913148743045081579550) (lf 6936723450620822208532) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211543))) (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1080983764853276700) (lf 2751782949) (lf 2751782949)) (node (lf 13893181639) (lf 9371927887421373104206) (lf 13893181639) (lf 13893181639)) (node (lf 7584194661) (lf 828750298675085344) (lf 7584194661) (lf 7584194661))) (node (node (lf 774698310208405636) (lf 125353251864604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 9372080983420424912926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 7010483400919983849484) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1044956071641022512) (lf 974931) (lf 974931))) (node (node (lf 98966248267908) (lf 1144013269854748679) (lf 98966248267908) (lf 98966248267908)) (node (lf 12550824083) (lf 9371909855430677545006) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 747675609777618958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1711436585663037500)) (node (node (lf 52231030448159) (lf 1117012563281772634) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227824150620029098) (lf 9298122885732774887482) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731139018789) (lf 8560136008302017871892) (lf 57731139018789) (lf 57731139018789)) (lf 3162407))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 95668115193886) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 9372081028500401651824) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 120957017243680) (lf 16980484301) (lf 16980484301))) (node (node (lf 6420178585566483398790) (lf 927828393717252126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 131952938975276) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 7010609501709550452748) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 991349) (lf 7969849227131725791292) (lf 991349) (lf 991349))) (node (node (lf 1253401) (lf 13825064967) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 7969885230639977381902) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2089213)) (node (node (lf 855771900802154638) (lf 1144008871808172060) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100905971885) (lf 138552156323916) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040927431) (lf 6936696430122569564182) (lf 16040927431) (lf 16040927431)) (lf 3375413))) (node (node (node (lf 1187973) (lf 3424633) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 117658348077086) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 1130506872374657072) (lf 5167996939) (lf 5167996939)) (node (lf 1958095) (lf 990899681167441956) (lf 1958095) (lf 1958095))) (node (node (lf 9731956877) (lf 1144001175697211422) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 9372062976718496792620) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 120955675066380) (lf 14027448465) (lf 14027448465)) (node (lf 8523800663) (lf 120958896291900) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 16912449541) (lf 12416393365) (lf 12416393365)) (node (lf 12819259559) (lf 8855419039062914973748) (lf 12819259559) (lf 12819259559)) (node (lf 1126020867820241098) (lf 675621314274443284) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3260681)) (node (node (lf 11476983971) (lf 1116994970222805020) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 131956025983066) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282196226605859799080) (lf 7305757412386998288406) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 981897974504865820) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 125907840344261) (lf 8855419052257054507084) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133264657432618) (lf 6936723457217891975200) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1400971) (lf 86870344318983) (lf 1400971) (lf 1400971)) (node (lf 103915728511141) (lf 8412679154799943008286) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 7231790286609372577804) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177905) (lf 7674692308155511570480) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161207443) (lf 837768495663366196) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 7896125293534955274286) (lf 3959857203) (lf 3959857203)) (node (lf 5973254165) (lf 6789122473134578204686) (lf 5973254165) (lf 5973254165)) (node (lf 1007707) (lf 1044956072983199812) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477269) (lf 1135020364721520718) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 9298077849736501100602) (lf 1531963) (lf 1531963)) (node (lf 14832836769) (lf 792714904586289172) (lf 14832836769) (lf 14832836769)) (lf 3326231))) (node (node (node (lf 106501) (lf 3514795) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 1135032458745249820) (lf 3288670245) (lf 3288670245)) (node (lf 14430036163) (lf 9150566962934502342742) (lf 14430036163) (lf 14430036163)) (node (lf 8389501029) (lf 7674692299359418548256) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401540) (lf 139646903238684) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 9371729710346070769708) (lf 1433647) (lf 1433647)) (node (lf 52232238784527) (lf 8560009903114404757516) (lf 52232238784527) (lf 52232238784527)) (node (lf 679987) (lf 846777891324133432) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 918836587491065914) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 9298140893534214635566) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 792711606051405838) (lf 119311441649815) (lf 119311441649815)) (lf 16980484285)) (node (node (lf 52231030431759) (lf 1144039658604183652) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860085) (lf 9371927876426256826426) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081112293) (lf 882786897133862932) (lf 134706081112293) (lf 134706081112293)) (lf 3375405))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 9150368773764572102686) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 846758100450377748) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 6789194542823244169252) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574514024582) (lf 981871589111578654) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 8855355984270085161004) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071970524325265550) (lf 990895281510252556) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566517) (lf 7969876248729490063420) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 14630469637) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885001) (lf 990906276760911886) (lf 16711885001) (lf 16711885001)) (lf 2072817)) (node (node (lf 10625473221738958618640) (lf 1026916379263352860) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 138551150198956) (lf 125358150811726) (lf 138551150198956) (lf 138551150198956)) (node (lf 15973810374) (lf 990879889018322966) (lf 15973810374) (lf 15973810374)) (lf 3277113))) (node (node (node (lf 1253521) (lf 3187075) (lf 1253521) (lf 1253521)) (node (lf 33538393350181) (lf 136350046027806) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 138003474776124) (lf 14698520779) (lf 14698520779)) (node (lf 16040714415) (lf 6936768496512700645414) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 918828890909671468) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 8043591159733843034158) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948553) (lf 6493920524759159963662) (lf 16174948553) (lf 16174948553)) (node (lf 13872496543863466164312) (lf 882809986878046270) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139161) (lf 17046683653) (lf 14564139161) (lf 14564139161)) (node (lf 104465954128038) (lf 9372062981116543303732) (lf 104465954128038) (lf 104465954128038)) (node (lf 16980353229) (lf 6789122476433113088020) (lf 16980353229) (lf 16980353229)) (lf 3244301)) (node (node (lf 55528894275619) (lf 13825064988) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325151) (lf 131956697071716) (lf 17114325151) (lf 17114325151)) (node (lf 16175145161) (lf 990896381692985366) (lf 16175145161) (lf 16175145161)) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 1144027563506122780) (lf 11745435815) (lf 11745435815)) (node (lf 1026932878448541828) (lf 8043744299713359953998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056431) (lf 7010555469509138186272) (lf 2056431) (lf 2056431))) (node (node (lf 24740957921293) (lf 94566925828124) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812916909) (lf 9371909846634584522782) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 8559955859918876213260) (lf 130306155323533) (lf 130306155323533)) (node (lf 16174948529) (lf 8560136023695180660784) (lf 16174948529) (lf 16174948529))) (node (node (lf 1677893651) (lf 927840488210939956) (lf 1677893651) (lf 1677893651)) (node (lf 1482931) (lf 9371864819434403758126) (lf 1482931) (lf 1482931)) (node (lf 1531287650483863572) (lf 7969714093854136991758) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2056411) (lf 120959567380550) (lf 2056411) (lf 2056411))) (node (node (lf 1279055281669775372) (lf 1026938371710943318) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 11585104751533025091626) (lf 8855364999165921312826) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1777873) (lf 990893083023835156) (lf 1777873) (lf 1777873)) (lf 3178785))) (node (node (node (lf 1155205) (lf 3457381) (lf 1155205) (lf 1155205)) (node (lf 7046832169) (lf 1144050653250650140) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 9298239994716249522262) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 8560136014899087638560) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370651179753903570950) (lf 837756401035460638) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 9371756731943835041836) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 6936768482219049484300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007219) (lf 882806688343162936) (lf 2007219) (lf 2007219))) (node (node (lf 118207768879251) (lf 1026922978548154426) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661720085) (lf 9298276001523035996206) (lf 33538661720085) (lf 33538661720085)) (node (lf 972895731106496662) (lf 990895281644470286) (lf 972895731106496662) (lf 972895731106496662)) (lf 69826438225983)) (node (node (lf 10805829775) (lf 927828389891653660) (lf 10805829775) (lf 10805829775)) (node (lf 33538661785629) (lf 9372062984415078187066) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705812644005) (lf 936830092662407188) (lf 134705812644005) (lf 134705812644005)) (lf 3522861))) (node (node (node (lf 598033) (lf 3391859) (lf 598033) (lf 598033)) (node (lf 11745468587) (lf 7600869293167915466782) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 138003474448404) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 8560081973902582349860) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 1080950779503951879) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 8043744281021662281772) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 855760901323079692) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114405) (lf 990900782289698876) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 15301640197) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 7896134304032744914996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696389844703002698) (lf 1044956069359321102) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227907)) (node (node (lf 10805829777) (lf 981883680853491740) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705583) (lf 139651802185806) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 738672808569372694) (lf 1908841) (lf 1908841)) (lf 3440955))) (node (node (node (lf 1646745) (lf 3416479) (lf 1646745) (lf 1646745)) (node (lf 90671650296583557193433100) (lf 7896125284738862252062) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893197963) (lf 14764761182) (lf 13893197963) (lf 13893197963)) (node (lf 62129722499121) (lf 990893084231794726) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14027071633) (lf 1026915279751708679) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526761) (lf 7896044228741662457902) (lf 97318524526761) (lf 97318524526761)) (node (lf 712787) (lf 666610816484802574) (lf 712787) (lf 712787)) (node (lf 13872496542763149099064) (lf 120959030509630) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550660235) (lf 927853682350473292) (lf 12550660235) (lf 12550660235)) (node (lf 104465551376534) (lf 117660227125306) (lf 104465551376534) (lf 104465551376534)) (node (lf 52232909938719) (lf 7969714097152671875092) (lf 52232909938719) (lf 52232909938719)) (lf 3260687)) (node (node (lf 88255274414891845003001860) (lf 16107044892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 136355548954736) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803301) (lf 990900779739562006) (lf 136905372803301) (lf 136905372803301)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p34408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62a847c39302820de23edc7130fb542367998838a11709741ef86611f5b1c4c7d6508982b60e22843c6d30c6e1c9e38987268f7721643dd508588e23cda841c3810221420633484ed09a91ca638987289e8709747a1507f851a18aa83ec5070afa15827d6c72711133eb444447fd90b21ff27b9c57d0e811f6e7b987da8a6b14d4363507b807e010c181825f055d41e641e88710f7141d63709074a0ef1f143f04f6b9ed61ae283ac04100860c7c1c7835ca0e701bc0398308a0e319942ec45ff8dbe17fc2e2483f90b220fa3b6c8690eda0192837c4e5208f411c032506d949e0f7c534504b80ca412c0fe506b86ae0dea834c83d10e22202833c537039d419640d878d90ee1e32831c5590105413e0b9904e90bf21fc42f86b8a08341043c8478790f21e1a830c7a303b5417e0af8388a0bb1f2c4198780a0b7041c09b44f989f2020a82ccc0920af0f7c588505580a601541bf486190e2218435c481d90d220723bdc8770ef5410643487a2985b30b48208c38985b15f42c38c2c8eeb21e43ba505382960dea828c175209f03f4041504d9012146a825c7a90ed5411e823876ca0932074823c8691001411607a8082a08705dc041418f8d82410a0c6c18f004e0632821c5530a7941062c08c24a07f096c1dd839ea07b0c0c33582e8a07705540b1852e8acf0e7c8188566a0731424203843aa06f0dfc1bb811302d2053281ac71f0ce61d32819c32f065a3faa818c7e50fda20b240bc871102d1ffe41b87fe9edf1c647b7502f8fda1f92816c4390bad222644487db0e871c543a186b1073540ae7af887aa0531a1417782e4a04f08ac173502581e603422b1d0070ac5408e1288394a043028c2098490a03f11cc251501d8f4a1dbe3b780648fb320cc3ec47678cb21d9a80dc6590e8121264248616a033191c23e8ffe90fb143c01947618ec221f280bc4db0d0d40561938fc4a02709a43155011819a134a3b3c717200e1d9c2b1500f84c63ee2411c72107de19d43a6476790461d043b386a310f61c927f0c88b1045158e38b85630ac218347f047478e2a1d1a806c4391e61402e32f8746a01319a47c750078e26222444687670ec221ec41286a69e831c847a046a78ac6158430386a70e493ee639083271f711f0639083f10e990c3e7d687c086170c3c03c830aa00b1c841f5874ca007052c1bf5001829615027ffc6690c553ff623f847b00653fee33784390bb93fe62398fd29fef18f4397c6d50e5d21163b388450c2d1cb6396882b8c2e21ec44588448f7b1fec41b87bc8ecb1d944154ff58c7a3fce2c087151fe21c9443d8767104622247aa4ff18b0211c432f87150d461a9c3a08f5d0abd3fbe43f88249fdb02640c2848100653fae23c847500653fa63a08f5d9eba20927f3c02f0315102604c8409023600ca7f2c3cd0ca20ab27f1c2d106213f8635787409fbf1bbc2c387409fbb220c3fcc8590ff13f6e31a84db08d2028c2474fd98d0a3f5e43e887f10a53f5679988509fa7194c7c74fd18cb23f3e38a87429f9b1b8c32485c69f97033413483ed05d13f2613482e89f8f19347c74fc582960de27e1cfad11113f0636285429f270f347c94fbf84b20bc41624fbd81f20c427d4c7491f520b127ddc617105221644244fb987d20eba7dbc5090296150a3a0c7150e813ece2af848f1f66208a7dac8891f67222c3fa4fb182ee0e527d7c8231f5b222c43d47c590b21f127d5c71504ba0f7c16587491f531f1442c889087130e247d3c0650fae1dbe427876e86c30cac363811706f10d5e021824303d2083a088c3570d7e0d82087c111021e1b1a7d2c321075d3e8e18f83789f430104370812e9f3f1b1429d4f9d808205bc0414f9b8baa18aa7ccc6e706b53e5e0f4820c9f2b015c202847308753e4e122824305593e46228845309453e3e39082630c553e363378f8b88e618aa059c03f054e127c0594f8980aa091c0414f87847a0e12093c10d02de049a7c2c25f0ca63e0e23b862a9f0305cc0f04f7f80ae115c0414f7d823600fc0944f7b821a0d3c0934f79815e02c432982ac9eef0e940c440af807e02ba3d4c8790f511fbe43b87ee9eeb13c40414f738ece21ec3964f718e261f6c3f187670eca21ec41585610ac61a9c303872c9edf0e8435b85648ec707ec1df87629edb3db4396887b0ece1f6c42e839b0c261ae27b6c6050c121ae41cd8f6b90c221c43ef4f69821604b27a6c71f1e993d9e38a83e11ea63d1c3a4476388261b6405185a70b6a20f43b187b90fee3d9614386150921212e3fd86170eca212a7b1c67709ad3d860be818100653d7e44587da9ebb1d8444642878c820a1a7adc71507be198412e87471e8e0e7a79fc5a70db618ec79f4f59829614f27abc32106bd3d5638a865f08e21d04357855e9ea71c541f083b904b60e7a7a8c3270d8d1cae395860907353d3e38f85091e9b11f42b74f4b8dae18fc1e087269e931c8419383ae9e8b1c547a2876710f61ca435186a90e8a0e747a3c88d0fbb21fc3ee4f458e2a1f6c444839d0d621d12143c0a3050d3d0e18b839a9e830c9c13483ae9e7f07ec2da4f3d8e2a208c41287670ec221ec44687250c061d0279dc25d0ac21adc1d14f398e2a198412c8743108f185c446887f108d3cde38b85010abd3cd61ff84510dbe1072799c88b11113cc6338822b0bb93cbe03b807d0625) (ReplayFast.packedGroup 6 0x455e8038744a2ab177c2ec515387861b5c39451518176198c163514f8c0a1c9280ec77110f5075680e81d4977718a41584b7588e202ec33184be968f2d1c5ba83b517752d1e1e183bd168d2bb62ef85c6957b2af41e183bf15d92af65ba83c5157945361d6862aa29714a478f5149886a00ca8a3c32106b545161d2818c9c1338240d28d5aa2870a9431551038786440a870c4ff21c14506104913f8c9a173289ec64b083944ee3038724a2730f2c39d5137862e0e8289ac25b073d44ce33b862aa26315141c086faa25f13fc28c512d84c60eba823c3210d8d0cd6406883d10c2146c19a86fa89c71134120904709c544ae3b288930e8944a637586cb2211449e3b08724a24b18dc3698724a247024c06b512184c63e9288fc08d015d447610082aca2371404888503788ee40da88cc439099d445e33786bd0872175c383853aa22b100c20c51139f861d02888c6d522131a9c79e855f111a4422887cf470e89443639286030e81442e799855f221318343a051078db213fc28c880f101220fc40185b10a5a44162ef84230bad440e091819ca203177c2a286f6a1ff3f0c39350fd83da082a87dc1230786147c39390f99022221287bc3ff087543d6393902b073943ce36685070a8e436a878c66d08aa43be23185d6a1db17742eb82490c0143ae31b8ff2a1d3221439250e78a1210b42a8853aa1cb0f0c39350e38daa42ca870c5470a59217e42f888ca1bf09a417650dd87020d6285fc649217d436e2098faaa1b3024406750d78ec221b2396c4690e591f2e3e5876aa1ab05bc09550d384d20eba868d0c91e6d1f961f087e52159433e04880d685f71dac3e582fa9ef718e47bd4fab9f563d52866c20906b1432e4468fef1ea943267d78726a18f18fc39346a79fde1d8435350c58dc20d6a861c13921831e343af50bf8dc6171285ec09101a142ee0898188a173139c23984cea16f16c485ac51910222102859c63d0e4942ae12e90aaa1633ebc39250af88fa15cc2b750ab877a1c9c83ed02b073d416e07a80d4a09f1ff4414503f8a0e11b42af50378ae215ba396c71304ba0ef43964fbf847a0e227d9c4710abd3eae28c8fa9901a209a17ec76b0f960bf27c9c5090add3dee20985b09ef309741d14f7781e60352268c62109a13dbe3ae875e9edb151c37b4f5588da3cda2b3c7190acd3d0e38a8fa89e771c5c7d9488b87ba3cea43fc7131ed91cae389872a90f30144855487788da3dba438d055206d1a9e38986a690df00fc7bc48698cc23eaa433c5811ea9219638c8f4290c7012c82d485d84a2413a42cc71520f9215e38c903e909f19747df484d8ca23e4a41dc16f1ef520de0458f76873f1c641cf45b18b4e16c2092c039024907fe01d81fe83fb00ec0fe40a9806e02a2052c0370149029e01b80a68273012c09c4137809604da09dc04b027504d60258134817b012405e40c18092030205fc049017d030e02480c28433013410c4217809a085a10dc04d043510a60278428884f013c213442b809e10aa3a2c7150e89202e43f880a902721fc41d477191161dc2401c88b10251ece42787b28f57213c3d5477f909e1dfa3f8c84f10051fb642787f0803321a400c47b190d21ec23c8c8690f211e2643487888f7f1fb43df4811906e20423fdc8370ff51e7641b879c8f3720dc3cd484990b22122421c85910ad20f6438886e8fa321c43e8480d90e2203241ac87110791fae3f5883490431fac41048078fd6201a3f9c7eb0fe520ce41988428fd320cc3f447e790661f9a3e5c8330f951ed641987b4863b21e418e475d90ee1d72417c877105d1ebe43b87ae8d73219c35c47cd90ca1ae23b9c8630d711dc642e86b88c2f213430b431d8f9a0c72032c77300c91dae3b880648ed31dac032475f8ed2019200cc75f0031225620986390db2124404d82b303e616d23f2c7e50fda22543a450ad8b0a0f841ce86b70e2a0e7c30a86b10c1e1d24412c88d10fe20942af500b8e2a402a1cdc71907350e8e38c83a2873b1c641ce43a18e320e82392c7130e491d2638a87488abf1c5c2af45618e2e15822b2c7170ac916ce2d385b28b6b169c2da47638c821d8a812c0512049425e2749096a073015c81c503d84be40f27f2c2631fc93f2e33b8fca9fbf197c7ef4fa58e423e927cbc2431f2d049e0208126816703ec059443b80ae10ea3a6c71d0e990836021820c8adf1c7c2b740b5807e02d2058c03f016104b6020812c8253010409440d380a2034a06bc05101ad3da60208f68829b014c0a640d580a20352067c051019d034602880d0816f00fc05b412b808204aa097c041025d082e021820a8427010c109420f8086083a108c0430421106e022841a8833011420c441f808a107a20ec045083910860228420875f1c841d74f4b8e263d2a39dc71b0e75131602884c48bff190c2ff507b8c8e41ea79ac0451e691d763ae8018a157033c04990a9812a18aa853cc0116220bc456950a584de09b436390a38a16143401944c581ea131404a80d0a14309a41f382e8a13f162c612509d8c7607ec140509b864e0fa480150998cd217d4816509580ae1502738c393212939067968e710b5e3c5270ace450b5e385266eccdd1b620654720506388aa116c20545578aae418a84bc66908e6134a84ac3910105424e6e2819519dd36ee6df8cff096636ea848c023004a)) (q (ReplayFast.packedGroup 6 0x4ab607492aca49b18bc92641c582ce07140f052d382da04ba968c10d02594b3e5a8841316914b367af87cea597054c09b52c98c2a159285bc24f055d228e31c8413216d20ce419876a914322844518082a58f22343ee839ca58b116c20e52ad8eda4ab23e5c7cb05f14b0e0bb808304a2093415752c18dc61cea95fc6590dd63f3a8acc6e722b14af63b587d91f0d4aee30c861d05d14ae632685c4a56f05ac29b92b588aa156a4dac6f50b5e26d2959c3ff08394ac623e84d2a55f14e436347878f421e1c09252ad8f460762955c1e904154aa61078357049e1762953c32d04da0eba952c5cd049e1712951c653056549663669258a543336473582791d394a7e07c8101094d376638286c69a47348c6ec81b11c854a7666781b7035e3214656929b81e2436294cc62904da21f42b752978a0e157a933c41324cd48d612a81732469444628085812221444e32f9112a2b71d944498fdea07f456c81f5295a1fe1d02949c7251f5e3eca948c72521ae1bda874c7650c6243a2947c6730e994a3644188430d054a2e284853aa513080492e5287887214ea7b9c6ef1ee54a16114837aa0c31db483052838c9a0ac2940c5e10ded49fe1f59230a4fb08a4019527b881a16c293cc47d099d495e92b85b2a4ef1ddc05247c781ca0be405287750f8d49d692b86f6a4e70c94087835ea4e33f3c307839aa4df1bd428c526d908a1eda3b9c8490ee549ae88a841907fe14ea934c83f10511fee3fd8490a4cf16c424587fb8ff62102932c45d0841498e2f98710a4c31c7490b524d8cb21bac2f0924d1f9d407e273901ea1bb2244447883f107a16cc37c81f321b9497e3188706a4ab4954448525d86423d5c1ac816f0251204e4098852a4b7471c44752598bc216c292bc81310d9464e41f919290b71efc42d525590861a12929c38f1f4549467998740a49f1b5c1db87269fab3f543a051598c9a45628b6c72122d949367ea86828e0f1b543924115822a045c38386c6827f00b4013813f2399492e21d8f95235d492608b81150d8d491e04480ef015e02c48fd80cf248b11cc33b922ca48719c4172524181e206fc0f0523f8c32188425344ad895a186c252523d824a0e143ec878aa47705b40944f8b883a10643258f8a8f5f1e343d78135042e068c15b80cea47300dc073875ea46f187431484a8a46b1c2c1ca47f38dce173226ac7f30f2d134626884d4a467013c0258e00a46319b43a651a380fa468a00ac135002a085a917c6190c4212a2916c65322e948ae0858128a3db18c48f6522988861db2913c31f06ed3f060a58fc120054896338822b0bb1488e30d86290559127e32886e50e75125624a849f0c55488612a84630e1e180290fc15d020e14a409c521d8232022c1d38190a437046436352198cde176290bc31f0d8d48560f6820e86ab093c016810f06aa484e2df820ea4231704300520f821a04a21b3c3670d8d48361b986c6a417170420e5209892e1062903c08b0161481604b818aa4071e3409c5201865600ca8ffc085018147f62de841ca3f7022407780d08e873ccc7af8742a3f31c648fb88490fc222443a151f78d5a1ad48facfcf23e73d1c1cd51f1811a03ec05851ef8496083a8f6cfd90e4947ae7fe91aea3cf093410640178ede01943c987f30272005c21351d9889603ac83742dd8cd213a43228473099e134c8ec86a108ae0b74390871d086a17c48f391eb083a129c04480aea3d7031406383faa3cf09543138473237247ac1c691e71efe03bc15851eb8e421c7c313871b07aa0ac41568089041e47a60168190a3cf09541c683491efe03bc15751e58a1214f28e3c83d0df10b7633484e908e6134c322862b05ba024c26791d90d42115c21a85f1238e03bc0e680cea3c715f489451e18c063f3a8efcf6b10c947763b8886aa3b741a42d851d98d36475e1b49070a3ab037c06e8e20a3a703ac0708d14a3a31e4409a4d89807200f401d8d88900b20cc4024b778d9e1b745bb51cf8fd61e5a8e6d0a30a7943ee36b90faa3971b1429e51c984ba0b1a8e3c41d094d4716130862aa38720f444751c1877227628dfd1bf07660ed44e651bf95820efc4f351bd8e621b8c20e84a2a3770f0c4e651b9808a00fc2534533884614ca7a8c7211ea146de0b8812ea36b03c406a51b38cde46c611485dca35f19bc31551ad8116062a8d5c6610e9146a61938378a34f1b2c39451a5878a431e36a90c6a2e318e48b851a380ee0c4218ec31d0ed146862368490a33f048c28f47999fc21e628cec6eb0e89144e08d85130056062a8cdc22b06fd0b2610a82c8a333044c0a6519784b24542862c38f218946563759166a31720b43b2902f1126462a7a1c6611e85464e0f985b2a05b19bc816519188c618028c7c1fb0db616ca8c6c3e30e89462e1f087470e8a183c35883a2a3130f8c8c25187876e21928c2c6610e8d431618f90c4a3071b54394518187020de28bfc3dd1ef145f63048726a2f70c7c1c78358a2f3097c17451778dce1b1a8bac25f0c552b5e31e8ad6a2e714042b05171882616d28b7c20906bd45b619090a51f4945ae1d386c6a2d33ff431550cd8dce43328b3c7251f861d12405c80b11194596273916388e644663379118a2c31b9c2e250e58dae43927b8c3bd1ee242b28afc5470a5d45762a38518a2b718f486451598412171a56bc63f15ad) (q (ReplayFast.packedGroup 6 0x86e017843b0096017c74f81d51d32113c0598d93007201840138025003a1e4c3cb876f104203640418e9d0a4e086c74b84c91a62036c65f80b1093a3a6a10dc44f01d638742a781730dea3a2a0eac0b300be3a7c6c9803900c204149a48e1d04363a5c075844d03aa044c0ca8de5197e012c98e82aa83ab017c74f821b1d2e11349a48e1d0166364c997803900c23a74075804b0352075210dc21b1d2a017c013843f01ea132491280d2887f4d2410d8e950166017c74f8e1d1a6203749988049005e009c6c9842b08aa018474d843f08924824749443f8072075210dc21b0b3e3a5a215c195197e3a6c07d92e087fb1c0c924421b80c2017c74f80b31b2600e49a48e1d01d648a43d1811323fa379209ec487083102ce6c9815902ba02cc70e405f9b2600bc637805f1d32145c749845d083a16f4031c11b2435017e09e805f1cb2364c74d932f00c204140a880630de21c3c745833d024a1e2c3ec838680c70544082821b024a0cc419e80631d15086e23181050f0a1e349a785971c3a156c291930f1d3904f602f8d9304363a6c08d8119027a4cd40178c6f0a2e0d56749841d0b7a1b1a10dc12100720184013802f1c3a065465f8e9b0226086c6f2804b266a4c4c74983551d2e11143b787a523f90d5607d849d23e221ba15ac517265a128474942ab8ede1e4c09a421b81b203ac903849d1d2d04f62cb8e98822b0aac30e82b480bf364c02f8e1d005e482c749851701674d2474c405f805e4d4402f8de5004a007408a80b31d2e118409e80828167017c6f28d9301d6145c74c816b08c602ca08acd9300f601dc06c81d71d2e4cec059cd9302b2017c6f28c6f022a02cc6c9803900c24adc2ad8e950a46013c74e875f09621fbc21541d78a2e3a642c98e9a8167017c6f2802f087a10fc74a83551d26111c2228e991d2e05ac29b931509de10ea02fcd9300c2009c00e815107fa3a5422b83551d26135422384451d323a5c74e8f991c3a017c7bf934f0f2a1ed40598d310992034c2e982b7043639da059c151088e3a6400e84451d2e3a7422b8f991c3a017c7bf934f0f1e009c0168c6f03ae32fc05987a10986131c315829302360464105917704191e8600e8f7f08ae00bc98c41d7810a49ca02fc1a9088a3a5c02f815101ea03ec6988cbf032a021493987a103ad49ce0ca805f0eea103c0534f9982ea03fc98a44d587fa3a541aa8e9308ae364c0a8804b00720184012802d09aa4d0403b80d90ebe1db43c6877724e64d3470e930101fe03c465f8e971a6202a4138820b041a0c947cc534182a2012c01c8061003a00bc7bf934f0f264d043b7534f82ea38749a6c1051d3a06a409a534182ea387422b80eb01ba3a5c69884c92633155421d44d59d320d549a58e9287fb0ff421fc43f06aa3a4a1fecd9302a20d5474983fd0a563a721fec3fd020a1352939c463009601840828177262a4d0406c85232185135609c84d508510d56017920a80c3018474582411d3e08e472c8c6f06aa49ca965c175260149ce01780611d1608e472c82411d3e482c7498d930a2e3a642ca8e9a8f0f06fc92341db8f0e076a8fec1db03b2065498e8cbea0834b2c1a9d04103b101869a68e59045e08ec73b8e9f0ba60182031c1772631018674a934d1cb208ec74f832b022637940318061020a009c012801d005a00bc637835308c64d0429190a302721b1c3c991fd0fda3a4c1fe842886a73a649a68e5904763a7c195835324e63a4c28b934ea4e700bc637845d083a16f408d86c686a74d3472c823b1d3e00bc63792730dce0d4c6c985171d264d4e22e841ca6a3482c749534f824e364a9a6cc6f0656046c363802d045a0d1c10786df1f623a64016822d041e170c74992f12697145c6c953498b2e3a6a9a3c20b2572083a9a2ccbf1d3603dc9a1c4a101614d060bb870f08c6156a99fc139267b149c74e533b8a2e3a6299cc0f701614cde07b80aea66b118c22e8e992667145c7495331834a4cbe0898de4a65b145c20c8e92a6570c7c8bb532987fe114420c5327837a4662992c08501b602fa991d24902994c861b886c6a63f115421d531d98de068c0d292471a614c6e04480ef016123c61b186c691df23c44778082a63309541ca5317811621ba97dc10d25f548a60279228a62b007401280829f43006c011808286a3043c094434786a20d1c363412b82563e84087531389421062988c347041d4c3e0d492caa61b13bc2ab434b8696049a985c08d011e18aa905c45d24154aae12192aa93c327ac4f083b7146d4c260e690d88153021424480a8a60f05ac8cc5305937e270c2c089caa60703bc0575301807e03dc04152ff8dda13fc36786fb10d6200c298449f879e127a16dc403083d0b3e26584cd0c550a2616782db0c5509fe13f86090511484622e9210a5fb16fc1ab476b8ed6110e3ec838484330134221876b0f6a086297dc17102514be612a824d0b8d00163f6876f000a109a97bc093059e034a97ac03d088e1dba979c45924114bc61a98126a5df0ab415980f901610d3e0968129069e05c438852ed82a2041c09a52eb81de022406752e9808600fc15952e782520d6a915c16524554b961fc874ca5c71bd45ff52e1893a02c2825c1e320954b7e0b7920e85fb1a0417e52dd8046019c05852db8112034a96cc793026d4b5e03c807707294b5603f80810729) (ReplayFast.packedGroup 6 0x4dc612a84570c014476130911ca6df05a40a6536d845648941bb85df07021be29b5c5df0d094da61348fa4a6cf0314268410b821605329b2c267044a07c29b1c6370da616ca9b0c435099d4d7e2418032a6bb08a40f8535b8a1e12042b7535988ee3f4a9abc14b087244642a191b30a1a3ff27c1c6451f053dd627a8f74a5eb495495f82f305ea224497a87c5009a012416552f5a57e224441f9259111e20f492a85e10dd64d3437b816325ea1f5c7c353558b0a158a9a9c66909a54d46323934f84c60ab29a6c5e124b64afa9a5c2550c01495632c862f257e178492a534984b24272814c671244a08ac2ef9028a5ef21ec30792f6a68b154c9a1c5091eb14d061318f48a67f097c323862a8acf16143a387450c1e18343578566a67b3cc4912933b88ae10ea804c64708fa40223c2c6610b1a02ec3c28748a66b142481b51ef8ca64a8c8f782b0a66700a4016818aa1a311b4868526d85e209649368284a66300a413092eea65f470c95f50ff878209641788f4b213a1efe3df888689f343fc7e744f789ee13e2996d24f2056461a261c31709854a760d1929ca29b1c848a640058882001210cc23504314a661379298a47b056c91e51bd8c9e46f28ecc16123b1429639090a49e7711b479d488b8e32222a250c6e709414bfe03b920ea25f1b5489744618dd611828fbc54725fd04fe038813e8c17182c8fb47e58b0a1f927d5c5011f55436e36c90da8153038405451c1876647028ddc3c1237548a607c92288b83093c2e047a387961e8a909c24f24254c461269310a423093c90852598c5e4962913c38f244d47fe06d91fea3ab03848ea51d381da474a56bc63115ad218e0a88862909b098c426483b808220ea8fec0ef23f94c0e0449302a63b05b490752b388a24aca96dc0ef25b54c661fb928ea2831b9c8a050f788a243da7cbc0431f2d4c4e33b80cd05d934f60d281a91a792a7e1f58f48864b0c9454f4d99832a3662250c209228212849514b758b062dd2987d02f110e1ca297bcf5f07354bce99485d6a5e340c41d052e19eba1d22960c6030c1247d2939c0bb0cc60f8c2c6874911221f143fe82cb0c2a1302821c251208548a612582990625487e1298600a40705bc90141e38832078c20e520b81f602da904c64f0e75480e9788350a3fb02248fd81d78cee033a00bc67721b100160278529002e001400181d6a3e3020403d8310a2ef012c0ab876ca27b082c8b0820ca15303cc06992f72151430e02a927ca08f186c2694f998aa615022e0c5c1041d3c7632386a09d3f03e42324e9381e64362745c6230c52135a73bc67909f5396630c8623055931be04c80970c55127607d849c953f0c8c0194a938cd211cc322862a90df061401948338e42411a40fc64508e6425c144c28901e621e23f7c46909151f667eb86868d571aac54f8a930af62a92355c6ab184e160c61d46ab8b1215fc61742eb8ef61e3405f800f02690b8e175862305c50b1e32e82c68c2f1ab435586168f6b17cc91247ab8d7a1cea3d2c64925811e8e7d286e50c3a1cea214c42909451e860b3814d0a2215ba3cbc20303e11e3e89e84a8894b1294254864b25651e163c281b88f1703c485e47858f3a224a2f6c02b005e062226ac6bf06f1130e1da839c892f03dc232c08b015d118636592948857356c79184b31e3910a632980af09590d5633285d684373ccc7ef40a78ede207c2a7406189a24ca47ca866f09a5017e99780610a46029c74c805f010201f42ad8c6f0e06018a0ffc8330bd9075690c843a814f4cf4030c061014e168c70e40619d2e01840a881d483c7192c2e3406180c207560868d9282730a4c31540618072012c02f8061005e04e43d581d504361dbc749844d1d3e092412782551cee396474581e3067a07fc2d5935283ab029c70e8c6f01ce038465f87871a6104e63c981050271029e0258061020a00bc0a9811b023204346c9803903aa3a5c07580a72185075e3c9813883ab04346c981d703aa3a4a15ac4950161086e01e84450edd017e086805e83ab00bc9798e9a8167115404140a7887a113474f8c6f088a0d5202fc11303aa3a646c993330436379402f8e9f03aa3a640598d93267a10ac70e844f056a4cf402580a708c10ad699e804b0072018408284591d2e03ac86140a79d36113c01c8061005e4cb415a8487092e32fc74b80e3247248a43f78777014e004c21444619d36113c99e804b00c204140178e9508a24ca415a8497197e118474b442b804e4d142158de500be3a7c0ea8e990166364c74a8451089e0184082802f265a119474b84971d35119602584608857086c6f2804b00be3a7c0ea8e99089e02cc6c98061004e00bc215921f0f1a3a6c9a18cbf24723a5c22c8497265910ae01c8061005e01ec06c80f701e248a465f8d310eee4cb40428487014d086e6f2804b00be3a7c0ea8e99089e02cc6c9803900c2041410d8e950a5210ac70e84c31d26119406c90c2898707549a58e9888cb119474b859b1d35127624d80b088cb009c2328cbf26863a6a232c05f1d3e075474c804b089e02cc030810508c3480c91c443f83460782215ce99004e0654215843f197e3a6c232807b2685086e0ea8e991b26086c2289332843707540138025003a00b48e6821a887f00bc0ca8cbf056a3a6a10dcde50436075474c80b3020a4cfa155c2df21b1)))) (q (q (ReplayFast.packedGroup 6 0x530632c863109f152fe3b08728a97b1c7c3358f84a9771ce46c652719eba3eca35cc60b0d722184817888f24e1182e309860aa9733d748b954b7a3164f12a5ac1cf0122034a987d30f10c952ce3359012a963161488d533f8cd64cfa184c2450611521e41e9486a16342c49e2547d89d251f2a57c3a90c554dce2749372a95b17c43504d5b817616246ad515d881a4572a55c4e9295311cc25354a38262528aa53c3f70e9952961e69340a9470e047d150c1a18204daa50c35924060d7aa4fcc6f280d527620691408943098c250549b879a44b2a4cc66d0bad45d63289174a107146c37f811d2105525e22d84209097212c3f754958dc619242e65493808a010c2e65381a7024f6a85ac6cf082642d4a0d549187ee48c2972c67525c9436e28090daa7e707cc1a14e3589fe4fca656ccad1c6e122471a515f89fe457aa47d025044a3fb2a46c1e9055d522e27986450ae2522623b84a8a90f177c7b6526f9ef6104c937548589da4042a41c5f1244952062a38f6d28b21462a06c2090fe650348b7547f8d822a4aa3ec4730cd2191426790972566129c05580ad019d51ee98580b4a8f350ac43d51618c864582a3bccd704f239a2a3acfaf224913c625484f1095551a67af9468a8e7113c053547189ce16929ebd3d7074151be2b89402a8db19bc2eb546b864a1b1aa34c6130d6a0e6aa33c55323c95196370838f0e21518e35e8710a8c311343b6545f88261fbaa2ec1231259516e2b48f50a8b3177c20685c4a8af111c05353ab89ce4eaaa2ac15b0a35514e35f8710a8a315ec842544f88d22122396c63d0cc61cb2a26c6631091512e37b851524b151267af8fe10a0250923d9c05500ae17723c9c629055d085e10b87b30f25511e0f4837aa88b139c26754438c9a1722a20d4410b3a166472554419e4e168c72742c98cda48c42ec83db05912bfe32585c895fb2bf48168afea6ff0fac9bf4a9f84c62a7aa1fc203083950f6087812ca8770ca49b247d390221f4aa1cc4db0fdd50de0318188a86b11f480853af8db218cc9d78f7a8cf7104c36c85a708da18cc41f87f910923dec33d848aa2f71b848bd543387e6466aa18c63b0b6150be0968d92a06340c41cf542d8a121b1aa15cfe1277d50a6018841525493db63678f6ca84f3fbc3ee94258aca18541cf53958d9e4e52a11c4ff22b9508632d9400a83f18541d0541d8cee11f4315541b88264962a0cc08b0321505e20e84aca82b08ac1bb541384560dea9b8d22526e23cc26d2ce35032a3692a08c1c103c1503e2448dbca81b103408e851ea81719dc267540988ee12ac9c884a29edb1bb47b6485b90b61a1aa03c0630321501603f807d0c01500e9ad8f608f334efc3cc81a0a803136c34153ff8cb61784317841309b64964409c8130d054bc697893bea7fb15943088860a7f74b446cf515584124f7401592ee858b1f1442182c50d0a08548aa53f9a56e13429fbc5010cba097438c8633277e4f3c35686b527d94fd633685d8a7e7151c28d53f184ae21229f7c67327854fb638c8827105a2184817861307454fae22d8418a7d314042388564a79f11b49e74d259ca634940d98ddaa78711cc9e153e788064f72252c4ad08a212929f2c043007e04529f1c67507ea1d329f0c54d00c94f6e3f993db0b8d4cae8a0915926564f7e20193daa2bf1bb48af44f189e210729eed14122b24f6e22e8418983b18cc3178c1ca7b3139c23984a8832700bc0c9516f8dce45ba9ebc6b510914f5696b8f80a7a7028c3208284a7a301f403b8308a79f3eec9df53cd9b56335c0ca8e3a8f8745449e28fef0f854f2e32088489a3f37540d98d1ea79334646e781b31c7937b60cd8e3a9a7b34846eb81b31c9d345e68b8df5035a342268bc1a9034a3502683cd071c5e37340d98d169a0f34f46f681ad1a0d4f1e6b18d83036633d2890c3c922414f1628085831f65405e32d9016a787139c26953c18ce640129d6c6d908264eb49dfc50127714ef68d1938aa77720fc3fc8894993f065c0cc8c9ea77311b42b253b7a61602c2648c197033232429dad33503154ece977808b05654ec61e6900ea75f204c34253ada4d216d29d5c47320214ea605c81cea74f186431084a2a74b100420f53a38c9e407a9d0c6d90c5e1784280841308da16c49348564a73f1974342539d9a7e38ec0d28df2a70308140194f4187ce3d029b4d2a5270210627f3c02b1fcd201e1f6936880cb019440384e0a737028c66253998b8e172c22883ff0c9610629cbc07b00fe07829cac6ed0a8e1bea0ffc44d03fd4e4e02b8437006543be2ad92b521dd4e4607d8464a6f73e5c17282ed04964dea9c7c70b06ed4e360b5814ca71703f40f052438456490a9c4c099011612a29c3cec51b3e145c75e53858a0215928bcc2b1263645e29c1c05300a2073a621cc4b186215ec621487d8e421b1c031818710f94096172902505d94e06952808108ba082c2e3537f9e92188c3a6537d895a12a40228feaa6f703cc18952a58b9a4a941055379864e14240c3850f10e2089401953779d56365428b8ea4a6eb19143348473212e133c98192b3094d404633b9010a6e711cc3229097260612a2412cf730a0e15f441252e7811602d2904c5772411464e2f086cd0c5e495495f82ef1122464c15651e786424b9c0868f5723ce0d6a973c32124ba083403e824d25cd) (ReplayFast.packedGroup 6 0x3d62adfc6e7161556f63738bfca9472b345fb8bed297a2f22297c6c9102e20f429794a30df556ee07880ceab73197c2c08740a5c315f49708858ab4311c4ad055b78dca1b9c5fd525b8dd6496ca9355b58cb6197459446f381da1bcaad9cbf10bc22fb2ad8c4131e2156be13a8490ab5b0ccca9355ab9eaa49a48b855a98ce6133a85dc0912175569e32c858b0dde1d02ad2c0910311568e2c6900aab43197c412559f8cb220927b1c47d1ec53cee32080a31e75406e377901aa89b1bac3a0500184ce50727e0d0070e8d21767e190e2885b052c33b80cd07e6073ca268fc1044a087cacf91cd200214f404b842d0d8a0ba442e8378ab3f05d4041845508be13427e0c3f31f82400c989843304d64802a26c0cd0cee03fc07e944cab3b07cc7e653f3a65240028f4c12327e5412e01491e88f633db48e18f728f231424857422f845e412a00ac7910f620052acdc0850179566614e8e9eab2f1b1c03185690321565632284f30d41564e2ef85c8a26709a48994f658146190c37385f10b8a171c20681f31ec956469b1958fa0d24492ac6c303055d49ee2548e9f24f5552e335825f0606552c158558b88da21222b3c3e10acd52ce39094b2a9cf1b54a734ded832a37b2a14c64b2851507638f941cab1313b49a9413f80d204faa56c64329595536377954cab0f1c7ca1651718db245c2a55c645295545d638d91749ef71b647bd4c1d8c6230729aec32926b9463e31d918ea62307b498855859efe020c02884d0a1bb1b3486e43358da20cd2ac1c0790c0156068498e4eaaff114c21d47ff8ffe1f8aabec827105a218481786130741493e27484ce8c0b1814927556980fe55a2abdc75313fd55e63a78753180155de3719480aaeb013c0258530aae7203441e9480aae31b8cab7c649290155b63249492aad7142423e8f4f250e164c88c4f63819a3d8a425c469109555a603b84faaacf10342ef90bea3bb169c8ee9280aacb2ff42f08c02a02f18cc80b5563877a27321ffc3ff083555860628102aabf196434153cb8cbe4f2a7c2c71f0ce23e12a56c665295949ee35084a30bbe49ea8f0c86d10d61d8479991e0a2d319a48b4555d832e35b2a27c63d289d556e2d386391041553e31084aa90431c64330825d10911eb641087aca5031b3494055398e3654e2865d0cb0e9149c6aa7858124e142b623f84d28acf42b47a385669873162c61c555984be19ac18182e4aaaf19ac1735555872e0f42aa9c4390a8555462c38be0aa9f197c2c08748aa9b197c2c38748aa974c6c173554985160a6c31555478bee199421885d6a32f0bc48cb55418c963facaa08032a507098c941553d901a54f2aa2c6e72901202e4058e34aa8702ec2c68d44aa83105425154818d9e5202a9fc25905e24f4a83ec3bd20fa539aa9ec1971c694e063739380aa774b0427c55398cee45d2a9bcfc3224954d6367841324e954ce2c294b90e8138d63678e34aa6318c4392525d86420d7c086925caa5f169c80e9124aa5b048c6e254cb88ee15d4a8894caa897512c95f552b805a0622882c4690d06441425d5127a24e21b2a94c25d1ed54b2696483a2a4eb178493a9258a79711a49e555278dd6406aa92c8592a473d747b9516d8dca0f2c8b655218cb23dcaa8fcc6f032154761d8839ea6eb13a49ba53d78772096c31a93d6aa370f6c95f55199e8e4afa83cc62f05e2463c83c909ca90313fca40533981164ce2a8bc7b9050d54561ef92be8a7f428c29f551387c63f3aa65c64f29954b1e32f83e10b1a4b1c3a452cd862e096c0fd83a1259a0d0aa88c6bd0add543e33294e2a09b1bb482654598a8e13fc367880d107a516428e550d862e1bac8fac3df0cc209748fa5459a8b23db2887c3e11ea6162c887550b8a123d42a84cc6f0311541e1f092c71f9d413636784ff0a8e1dc4826550585e21a12199c5e10c5e1bac3678891111e512c41f883d0b660ccc37c55038cc216147f447f18fe21f5aa80c3df27ed512e2f085a70dd61c543678891111e20fc41e944b10c15136808862905d148f63a686211f253dae33184691089215e1dd8857218d1846238944c8683140409186cf062e0ed41a085650c2a18447b583a0826714741208133247953fe31182b0a9fb190c2e254fb8c8e0abaa7cc881101a146a8f0d1e10e490e0e367854d07061bea9afd35b26be15baa7bcf41248a0f62a7ac65f0b1a1d02880d02d22024a1aa79c647056153c69688daaa2773fbc3b0913b270953be1ef94c6a9db02ec67f54eba9c6209aa74c88522a54af618b87cd84ba0e82379c23d25790d0618b86cf104e20b43b2880d0fa240bc28d834107421bcc30987cca9cf0ef439454e588ee3e4aa71c6ed0a8e13fc40b883d0a5a44147b654e18c9a083aa6fc3bb218d4c3e1db930ea9bb0c5c80e924ea9b70f7499654d9848a0c32900c3292401535e284871f0e6645aa42bd02b10ad4e06a499380a9ab203444090b2a9a7116426754d1808601041af41658cbe11a48fc410b82ca042a9f8c76511263f3a3d3c6650f4d22563fc883f0b4e18e49f888949fd33fa47aa540d8c9a5032846d2bf211a506a979c57d21e51e9e2f892f30b891d7618d83190eba1e9c0fe54cf8b0a462c2b0517984be191c1819178a99b160484254cb8aea1cea35cc7150d7153262be911aa98f19847e754c587e64db2a61c6e31ea1)) (q (ReplayFast.packedGroup 6 0x260437383310d92280c1d18bcf08261cb458883fb0eba540cae38be917e62f7487384211ded1cb620986390c8e1aec99f830304be119c91182b103e6026c3fd9170874729e435e86bb074652f49228bf30e5a2f721d1ca7907c22c4412e83a3206e2fca875c2750dd626043648637077a459c1f089ba9ff31baca9391c325013a0e77f81ab1ab933862119272983748945964a278dca29e244ac6ef144d20167e187468f5b0f741cf42758dc2574413a8c068bdf160cae642758bde20143d682750dce1b849ba8bda8f5b4a4ca12898121d61eb2402c5ef2bca26043d6863704ea1b844028bdb18360f6c8908b8707be2c3ca5e889498371b844028bdb13021eb431b954d17ce4cd444acff317e1201637089810f5a18dc13a86c90d7619a49228ff914022c3c5c383df21550a1674d8d3f057a3a0a08fc493050a113407684e520de200400c8505023e147a2f7c9810f5a17bc60d47c1831a481c13182b08bdf1b845e687ad04ea260437085ef0f8220fc8b881f308261fe431b87130b4e2f6c568865f08d2191ca278491100a095c04d958d161d1f0641f89811ef6177c3d687c50c6e1c4c13a86e10cd213b456886471e3a0bbc1818b0f100a119c3e048058cc2169caf588948f8319847c784d3170e02e41ef91c88bdf1eb487188850f3620fc4c091711ef608ec01d84130ff218dc38982750cf2169c37386e10d7a56bc3e085ef09da19a433c8ce08bdf1fe42458491089a039c2f7880509c933864b6827108ce11b45f88f4d14024b9c2ca84cf078a028c959819f0926476467047c193021eb431b8413107e45c42d387132b5e1f02af5c3c910422e1aad7c7f908d256bc9e555e98c2a56baa3cc0f9240d3ea62098637234251e4393819b277e3ea4adf55e787c20e7aaf2c88d0ec2260489287acabc710e4aa99119236605247fe4a8f8b022a3aaf0c0a319c5577e13195d8abbb191c7c784672709576e31484cb05d9212e209884aabb3191c1e493b2abaf097430846678cce1d32aeac4131bf557463a98274ab9b432484253eda7da157aa3ed47d26e93d9e13183c91f710e8e2c29173105a1d94817889307461ac48c6475d8cc21c542d386ef09fe162c8c68f671122223c41f955b10c245c47bd846f08d608ec3ae55c788d21634aad95c191224622adfc5010826147aadec6bd0a8556de1de84f90d6243d2a64c4df0926039434354b785ea137c343427584ea528e39e94758dc21b943ad54258dc22fc2541c62f08262a0c87152c9a31229da8bec6ef299143b633786e70dc21af494384390aa243b25c9c3df1f9e1ac496447c18dc22f6a396c581296d0fbe32c874684eb1b843968bdb172609d48be87ad13021b849478673278602e41ed8bff0a024494441887b0f8a3f847af87c1170e3fe41f78ad1161e096417882c68f831f04a124b938dc251d45f8472d8e5a1b845c98a76a8eb09d4949c6bd206d42c62809292972726043d6863704ea1b8436490b10d7a2e4a7eec58325251eb637086e5180909d637286e104ea3012164d1f1020213ea13ac9810dc21b2413a87ad1fba0b245f84fdd8c6e2f345ed841321662a0e7ee943885931eb44c0863722fa1b8435e8673251e3d341ed9125110620fc3fc87c50b322f3495884131ef602e42ef85d9042a0b7c587865d05920b2c340861509151eb63708bfe84eb1cb43708bff13021b84a3a82752b922a0a13ad17313021b8489283310d9215fc5e68881101a220c3fc883f0a0218dc38984130cf645c47bd91a10a3e14640f285e50bc609d40ae81fd0f5a153a8bec6e1180d45267bd90690e4d1cb63708c0725ca1b845ff8b0f0e5a4c645ed47c1877a2802396c9810c5e1b943708c050b4e1b2435e866d0f822e1c12e910117e240dc500872d1799440638985a70c22306e4419124972740dc5f84a2d8cde08a426984cf01964522505c7dd0ec245f41cf49eba34a40ac7a949818dc21b9c4c08bf891173f847af888a93af435c9b64981930221ec7998881107a56f437595b70dce275c33087411f9e0f8c1ef8a731706060c5f691110afa2f5c4c28be293af528cadf49858d921af48804981ab6e1b244c295d51301261637395d92b6d2606a5195bd0dd656dc37386c913022614ae089eb13ae28b433083df2b8d2616adb86e70d9244841ed87250c063f3c446913b17d92606adb90e30dce1b245059121172626144c087250c5a18c48a6866518352e4e37395b714161b249ac86650e4a18c45fb4a0bab6e56f487194a30dce1af481b8b931416222458d54a3ab7a1bacadb86e72b9a09a4ae895d707da438c36495d904e21c943188a732962528aaecc9fd234a2b32aebd5b70d921afc1d795d587621ca2ae9c3e71e820d34a0a55d1ab9a56f437586c90d7e220441e83e726d9573e7ef858729c7538c44755cdab7a1bacadb86e70dc21b2435f8b83045657349b6941510da4dc43b0955929be2b32ae6d2250bbe1bac36486bd07b60fcc53994b117da40dc5e4863d23c2459c7b6858d17c655ac5eb55cb88ae093c30055bdab961b9c5c186e72b6e56f491883db0d924f8c585825d20fa27f2ae5d27f2b7945361d6914d276608047f655c9a77e3ebc87154158d7e505295bd19b256e3cc2444c66104ba0f7c1de888929cd571e7e7913b1119571686b90e2ab871914a5955c1a9ce2e0a898cfc52262) (q (ReplayFast.packedGroup 6 0x2b6656d87f11602047c2c086e515b2574c5934ad9965a140456c8980965b2b6c3f88b01023e15f437295d316592c0608f857d0b0214044c086e516022e8c5d793ab172e2b6636486bd205a4a1c2ef854511451fc608f82750dd626043f88ad90b0215f48928881107a2df44c28b7e95b32e043f8c27515b6047c37589810d921fc475f880707da0ec48438883110220fc406883d15b2161c27f939517aa49bc9d58bc69d7f2b6c58487f193021b2489288830ff23c443f88fa913a11fc6373811f0b0209d44c0912510f63f8478886c90662220c41f8843110220f437c8b0d16063afc582413b82760e1237cc6370dd619642f08ce124b21a14341928126c61be4208823701da153427087f107093c464c0912510f63f8408f85810e7a1b8437293852b92119c78886790eb53c4678893ab2b862f62788cbcb290a2f0a75fd3750cd25772670d41b183741a48714adb983609d42a5811f0dd6260437386c915b6151c2be858709fe2f541f49121224a2204406883d0a324a042098bef26ea2f1a56dc54b19c209d44c09125110220f444188430ff2198459b83db2242047c2c086370dd61b9c3648adb13f22f4c5648fa9178a4dd45f285e12a09338613a854b13023384892454b823e1b9435e8e470b0215f42a58bdc9c8f1b945f94ce18cc21bac440887b107a3ccc7e783db15b1306e3728b891836047c13a86eb13022e042be8b7f224a435c4c44c1b8cc209d44c083db23862cde3758ae9aa6e3f3a571d5370f2b1984a89452f8bc250021d1c4732b8504ee2f4823926c5047e08f813b04ea1bac1d18ae30e8a0f6c3a086610cbe446c4c090e70d7a40dc13a883d0a5e262460f93ab1655110e221879495c72604a9b83a295b70fa44c44ad997c2262636486bf0d7a44c23f2c6c90d7e53123aecfe122150e8e372827502760e8c5f489810eba2fcc08f87e517ba4eac58886612a491f962a38ff918021bacadc950f111d1d76949813a874704ec35e9037074511be7ae95b88747047c0a5813b04ea260437386e50d7a3d64ade854525663fe460086450746165480f43a38dca09d435e811f1eb2052cade84230aaa11545f9850112e21bac35f8bdd08e2197c0a592710abe0f6c4148fc520061ff47c484c103be4ea209dc11f04ea260437286bd07462f3c09d8bf321b64bcc2a28f5917d104ee37283a31302047c13a86e708de2f7409d8be90a8e3fe460083538cca573a09dcbcf0826068c291934302963edc9598dfd1e2a165c2c98e471e1603ac0a98353027511be37283a3023e1af4237854b97d2052caa9446f8dca0e8c4c08bcf082618e413a86eb0a8e3fe46008669220d11ae2a28f5887470e8c08f81830d9209d408f86eb0d7e11ac1f9846f13ae438a237c3f30d7e5054115919b1e620e048018131084647dc5e2446b88d62c0c5bd888913e911ae364898104ea0e8c31b86eb21c6459c440887b07b614bc79987410cbe1984582956b160d0e8e1d18275130218dc37586c90d7e446c5e38b8121c6459c44083db07be20f49b68b08874709d4375839722362f1c87187e510f6198492841f58e2a2f3c5888ad317ba09649e5411f823e52e423583a2823f528c1d1846b03ea1d74372811f2ba62cda235c75d04ea1bac37287410cc2574c58841f584ea1d741d18891107e1994447950f08d61af44c086e703ea104c7bd85df20e2175c959846f1e2a1654788853d0dea0db475f446f84ea223ca8783a30eba1b9408f8c1a88d7260437286c90c8a13cc2b8933508ee4d6493d863b15c507d61d1875d0dca047cae98b1c823f047c1e4811f0eba1b945f98275112220fc447875d13021b940fa848723b107d6323826325d24484aec81f322e22624332914c823f223c3ae82750dd626043728a79023e2ba40fa85df2a1e2b8cab58ce115b507d6447883d112220fc7bd8f6d15b24cd4571411f8eba1b945f989810b4e09d437583e30c763ce412c8679111e203444887bb0ff220fc3ae87150dca1b24501896f12e63d0c2f4854b23b2104c8b880a3279611bc23581f5023d3d0e447883d112220fc7bd8f6d1e8549367a18bf2a3b3543c7a143a38eba0e8c8e1c6e5171143ae59391651659338633290710bae0854670475d84ea1bac4c086370d921d741ed91668ebb26043ae90e7910244923f2cb812ba62c223aec6bf04ea1bac88d89810d9220f4297936d0e5a54dc3a0472d8cbe19845828b072ad62c221d1c2750dd6260436486bf07461cb431b90872116220443d883d1e661d141ed83e126da293a396c6e504ea0e8c3ae8817072e1bac39e872d07f63cc421190e121ce29e45f48bf3201a1f9432f8bdca1cf09d437586e50eba205c39e83970e5a0fec798842321c220d44c092250bbe3dec7a1cbcf266a2fa23fdc6bd0a751cb613a86eb0dca1fec1d1875d107a3d0c3968749111a1f74588825d073d3d0e13a86eb0d921afc9b647fb8dca09d41d1872d0c1e467444687dd073d1d76396888f23391bce23e958887470e8c37983bb2ac51cb61f08a788de71b941d18ad30772280a2a5c6eb0bbe19948389225042a2c448c68f4311220bbc13b883f2b2a45c45e743a384ea260437283310d9243ac1d186eb14f225bc4b98c0107c23fe492a934d249a152c2a686f28a5f09d42a384ff0a5d0e8e37290eb14f20f844b9896f07620e5c13a86eb0e7a) (ReplayFast.packedGroup 6 0xc2437cc275023e1b9cab245e98dda4382184c6e7256611dc2ef86bb0c8a19948388f9b09e61a84253822b253e0a3c18444938dca047c604438581e60b4c1844355837e1e2a0edc4691302104c243863704ea0cc4364912527fe152c4418881107e1fe44068f7b22e21244a2f85df03e6039c1c283550a8a16542d085190a423854282819502b2076a1aac98128be1364234811f13022814810811f06aa1af44bc8c0317d62b5429e866520e210dc2188f1d060e050c0a482231f42430a1c2c11f0dce1af495993a5083e108483183558ff60d54620413b823e09d438984ff0dda151c4c086e706621b2435d91252a5e220c440883f101a205c41e8e351eda4e540ad81090bbe559409d86652a1e1f54aca85d70f1a108c29881350346162440f8bde8633047c5e881d393020c6431b81d30d9248c41ed8b7b27c62c0c85589f486331b945e741f58bc2197417891ec83a7047c93f8bd0823f09d44c086c90d7e1bac37c81d3023e0f6c4eb9124823f0e1408f83190d7a07d481b858d0926281c249838503a609d437c811f06321af40fa90370b1a1bac4c086c9224a21ec7998fcf0c1e41f4ae98b8c89270e140e982750df2047c18c86bd03ea40dc2c586eb13021b24ab58a09224a21ec7998fcf0c1e41f4ae98b8e870b1be44c090e3110620fc7bd85df244a074e13a86f9023e07d42c683190dd6074c23e838521c621ec799879516090e1618c81d308fa09d437c8981023e1af40fa90370b1a1bac5718b1483a709d437c8981023e0c6435e81f5206e16342c586eb224a21ec799879503a62c5cab58b1483a709d437581f50df2260408f86bd063215bc892887b1e661e54440883d101a220c3fc883f0c6e40dc2c6858b06621b242098ce11ef645c42ef85e70bd200ec3d787e50fe2074c249848b01460284306876f1f9e1f5c1ed83e1070a2bf437d91210a8a2ad49438ab283a7068c83780d903a60284070920721b2167464047f1922655ac48847e58a9a048429047af93a655ac4ea473f9b4a334237cc11f063207d42c6858b0dca2f74ab58be88dc308a483843998dd60e620fac6f903ea260435e83190dc24494440883d110620fc81b847d04ea19bcab5873f0f5e177c2ec866f0f661bac3f281830e5a08a47b047af9ef63db45e2473f8cde1b9c35e8435081649942eb472d9266242c44488a48dc30c6435e903702fa11f413a86eb13021b94364897112ea2f3cab58be90a8e13fca9a88a31802177c2768a2d20e107d637c811f06321af481b827513021b940fa86e10e5a2f4c2a58bc28e5b09d4372811f03ea1b844c083190d7a40dc892887b1e66220c41f86eb0cbe161c7e78bc51ef6060c2ef8b7f244a2cb2370cbdd0b0e2fa20fac6e506321af481b82750dd626040fa8bcf1786449432f888110f620f47998fcf07b626220fac5230dca0c6435e90370aba09d437589810dc21afc39f81f50e5a438c5888ad926851cb6441887b107e3ccc7bd8fcf0bbe489439641f58c721bac2d382b70cc23f3c448888d107e1d848b8941b21c607cc6008bdd03ea11a4aef882117111cfe18c82750dd61b8437286bf07b6060c9a18989256e21b43b090e320ae2e2237cc319023e09d437587151302169c37286c90d7e1af43d783db0e7e289c31b86f92ad629b481b8a6b0826438c67084691106220453a8849107e20f412b917126da07ccad78a4f14860f7caec8a688df31be453747af8f5e09d437586c9144e1fc44c08a2704ea1bac32f8ae88fe347844c28a6c8f5f29bc18c827513021b9435e86f9a06e29ac2a3831b14f10c6608f83190df216042c2857d118e230c536834d14dd1be618c811f12ba2564538858b0b1a2f841a68bd48a97151c18d434d8d7a43b427695e286331be42a5834d06320ef44fd4319869a152c4c0863704ea0c6437c86c90d7a052c3f88bd50cbe14f437586e10d7e422c27c8b0907b64ada37cc31904ea152c4c0834d0dd64494440883d0df20fcc4c446f9930209d48928881107a1bac4c289810a02449443d8fe11e663d7c517811f0b022c1218cc11f06321be43d7858117a528be3308b928f5f0c645f086f9823e15f42c38bd48637104c87190f9225d0c6618c80cd063613b480884d10cee0fcc11595da86370c6413a854b13024eac18d8bc519c22f9218dd3ab095e09d42a5834d023e1bac4c083310d92151c2be831b17de0e66997928086371c54375831b09fe0e648438883110220fc421880d107a1be49ca926f182d0c6e27f952e863309d42a5834d023e1bac38a898106621b2458e85470afa13fc18c831b1666196494091dd10da21ac3b08f33210e0e647e7431b8cc2222412e83df25ea28ba18cc27509fe151c2a589810c6e0d3437587150b4e0cc4364866909da2cdc330825d07be3f3c448888f0f8a208440b883d10c2119c7b6939506360c6426784d30bd2108c05c80cb018a14c416591c902aa1ebc3ea8f86966f047c2be8b08963b09d42a5834d13022c74596c3df160d2c7658e8b2b1112288258ecb37224a1834580c87b15b73f849c24ad987e64ada3f8c14b0d7a554a1a6c6e50fe22fcc3f88adb023e1b942c0857d16022b641a690eb16390d3608f857d0b021b9c37086e50d7e1af440383ed069a2cb49d58fc518492cb61f68269182230540668fcb262640b49438439048a118c300869d09a1))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea602980570a853e1e2c6956b17b114862908a749edf445ca854f438a4233e46018be50b1629d279ccf390b16161c5464f39953216346104f118ae2139c256452183062e12281c41321f507de18f805d07ae0d6a04ec1230ede22143cd81a1013a02840ce8881101a220c41f86d50c7a104c8a4917121f6148411d844f03ee140c28281611edd3afe329901e9c8f104caf04e15883e4acc27393d9260613426d2c3290d8d33e693f8b8499a31c7c02e86c70a1e4a240194ccf824633e23c2c3e30f0902de05880b70c8e4c2a059c0570165313e328873a98670ee489a4c1b83920bb260bced91b56145c77442058402081260ac3bb04b60f7c4ebc66113ad2ebe27585a4972f18fc1e2872697274d742df85d8966f048c6da4b2d877a3d1258ec37703960dea58ad00320492c060ca8cce95fb19cc26b4aed8a0e3eca574c1231b81216e319865d05e2216c9e947498dde162c3a44ae380ba1c7c241946a95b313fc37786b888ff11fc06584d6956b0ed489b4ab385e2405a552c0f3062128be38c8727110621eca3495d687431f6c1d0487f8d661a9435686b510fd1eb612e87ac944f438c834917093af3eb44eb86a923e5275e7e786a31f59274e1779016931318c439349858dba47a24c0c3bb0c7e096c3f188850e4e1aa41d0495d8c721b4c393494f8bba1764202933a9227093c10649118e6e2bb4342478b8902102a3c4c5070afa1bbc88443438dba048c1a1476f8c7a439237fc3c9064245bc96f90cc8dcb44ac79b41258792049235dc1f322e11ade960953b25ee1c9a2a6c091039d0d3602e804300820d7213ac05d294108161028f970bba572c2ec412580ba0c84a68876e823f3a6439c8eaa811b0ef4a24405d9302023413a811f069a1bb42a3805d024a4494440887b107a3f8494081d30a5b1d4c53a41d38afe45ca092c27513021b9409281d30bc230020e9c05d04ea047c1a6808d13021b9436484ff0a8e1bb437b886b100621cc41f8f7b10da3fbc53c8bcf0afe14b421193c50abe2f742338673288904963a9808c80bb017413a811f0a8e1bb404689812526074ca9a831b2af101764c08275023e151c7238637011a1bb4364912725021d4c5f740198f12006402e8124869b5244046413b88e6493a08fc13b069a023435d83f507ee0fac13a89810d921af437f878b011a0fdc1f5811f011a1d4c4c086370d9229d45c281db13fd047e04683f704ea260435e8ce1023e29c481b8a6a823f0f6c04683eb0cc602ec13a89810bc218dc19886c9224a07d48f6888311020bd441f880d107a1adc92c85b3007a2444117854d023e1abc94049118f8a260413a8ce1011a1af4165825d03a640dc5c0422f809a08ba3c5c78b0ea6338458646ff8c6e140437f8fdd149d1bfe28086370dfe3f7453446ff8c6e0974880413b93020d3431b808d0d760fd41fb83eb0d9204ec5bf8a6f160e076c4fc413b84ea260436486bd0dfe17846708911129e2c145e1865d206e2f5428091251106220441f8843101a20f408f813a922302343a990ec8f172c0c81b8b088dff02343a989810c6e1b2453a8b0d170a076cabd434d811a1aec1fa83f707d609d44c085a70dca25d45c4897117d229e45888753069a30045ee862f27fe4934274c71909d11aee918808c8d6f10442f385b08a5f40ac84344e98b0614ba18cc5a706322144274452f88e2575c3f0882922fe1adc2af44e98cb614ba249d15120ee0e7a18cc7192a5104ee31b86850d0603b49b182370b62104401d87d500c9047e2a694550dfd0236a3a813b1302124c3ea8319011a047c184c40d0fe1047e08f86e5181204ec4c086c91221023608f8bf50612047c4c086c9011a0ec427484930c6e29ec2f78bde811b244c04684e989d21e2c3148645061204ec4c086c90d76124c31b9125110620fc2d8840d094e491c84b49138612047c4c086c91226124c31b90b09227160c53d408d8a021e2c3148645061204ec08f827513021b943648c330c6e44942798883110220fc406883d26c616c47b681f3081a309c253808d2106266435e85450a7a14ec0a4933327251e2e322811f13021aec549929309261e2c617912510f63f849c284670fad1e2e4c08493023e0c24949878b154a44942388b008f1726042499293224a21ec7f093c50f15244631b958f0b611fc632284f308d51f5e332862a8f5f0e948d4446b88ee15c4251430989261ebc09d811f04ea260436486bf0d7a18dc3f890370c8a2fd48928883110220fc41e85b11eda10345f5846b02963d643eb86ff2b7a16545c58381203e0dec5ef85d306111fc608f8bd1027626043eacc1b1ef51ebe3d7811f17d6052c35e827508d604ec08f86c90faa220441e86ff07023e8c3f883f316251fc63ea88810296047c7d183e91716097409d814b1f460f6c13a84930d7a11ac08f86c9107a1bdc35887d510f63d7c1cd87e5877a28123eac7d509251f5e36486bf0d7a11ac0a583e923021bfa3d7c9810dca09d408f813b1eda21b43b087af0c5e1c1c60447d5a24a26023d7d125189d1e2e08f8bf483b70f74855413b892604ec18c898104ea177c08f81db0a962fac8168bde8edf453489046f98c52128a184c6370e26169c8928883244a575c589413b8612260424985df023e2fd4892813b10f62fac7f0902d27d22f7a184c5df0612175c33286f88613) (ReplayFast.packedGroup 6 0xd6005808327c63e8498a805b01a223bc38a8035012640340a688d10dde13fc1ff88c90932236c91284cb0bbe22f47bd831f20ea0d3441f88e3070221cc2a386fc8997169c04992250456177c7bd88390ee20c5418b837f07ce22fa24cc8d1051a23a491287b50bbe238c169d5c51ed900d6465803511d206242c388d129ae3d0201ac0930b0e234499a88c90e3e18f40c48f41074e0ec444e872711062214421879b006a16ec45e403584d2225c01f80350086048c04e81a111b6028c45d907b0c9a0abc4e988dc81a3016c005808327c63e8498a82d301a2132c99a849912fe16344c544cb899616342c489a6899726642c5898c8933132c2c685b9132e126449d83e10536133448f4499899616342dc89970c7a1b54455871f00823d041d383b10e4e22143cd84990246247c2ddc05d285916e6265858d008a15cc14689930312104c1f38d4b036e3bd214dc3170dba18f414d44cb899a010402293e3208a132c4dc8573051a36d420989b6899b017418f958689974f8c45b8041125a41143b783c3110a1e6c24cc189033a0f9c0d681af19f50b4e806800b01060b4c04a43ff807e0114788438587ce0622186c1a9033d0b4e2c5895285370edc87a428d8dc655b2145c05d063e534213cc25f0ca24ba204ad3e312f1024e36786dd11c641d445e405b8016020c9f1895912f21614461404780aa0144314862105d9006600688d50b0e233a006c58b0b1a263a005c0571e61001e02680492466378c6888007154a00346528047001619143258f970ba6377c70780191bd209e448088ff05a616bc70284991bf9006607994d88017001c91980190c86002c02d8e05009a378c02380070032190c7cb8ddf001a329424488f9130609e42d78de90d26383a02dc04d1bc6011c00380190c863e5c6ef800d194a48cc22986990d220ffc6f48e0f1bfa09e42d788fe8033012468892330032381402cc0f52151006600c8e0f05a6016200cc019008e00346528aa5000e0124688804d1bc609242dc85bb1bfa377c24488f904f237a4079830c80b3011c0068ca51202261c05188b08033011c0068ca5009a378c9198f970ba6377c70782d31362261c2d7801907fe37f2023c00d194a001c0268de32466194c32385d31c1e011c22980191c0a0b4c4c34047800e193432386530092344491983ff1bfa011c70280f50535011e919804d1bc6001c32385d31c1e194c0068ca505a612244c3400d954a001c0248d11009a378c91992db099238140238653054e191c3268ddf0ba6383c169800d1361011e02493031a21006622984511c0a12246fe400d8b5e002e6fe800988a20ffa003c0491a22001c07a8e0501e601346f192330baa174c70786a105a62592003c0491a2201346f19233008e318c5528095099213342658e0510f2174c21c8e0f05a6478c00389151136268451686ef10d205ec4a24007809a378c9198c63009234445528095059e478421a85d3085e133426486a1000e4c246fc4007809a378c91980491a22024c0238c6307b600246b7838504e20a2c147828d1bbe32940038df4801301047ce920106f1001e02c800d00160024003805b067e066c00c9276a3c748cc0248d1118c601346f18aa5012a133443c931912f50b4e16986811bd1478602682231bc502560698093012a3e6a552c04d1bc648cc2e9922485a719e40268de3009234441698245154942a6229829b899213ea145c28b05360b4c16785d521514766340844d05f5472658991c787c22bea8e1d1b700ba0d428dcc71b0e420f52782c63924cd085e10b8f0b09663c1210bc4b9096e3c0a09ac21702690b5e07982d68f8f08c413d82bd0f8d460607f81e0a2ff0eec393516f89fe147a8a8c167264d453603f812885af0b5c984514981ee44de0b99410a26b03c47c0513182e64e2a897c961231e23d2895c6851fae2622893c07d03c1446e88d83c3076a2f0288dca41076e27ca88bd09b18051f965c587e51811442e36c86372291442653d8bf5278a2f7a850c16703c1426e58982f115a941e619d833d1cd14116a2e88b6a02b096483c47098cd6428229fc17f0e12438484d83e9202a091c1939055045214fc8518fad072914fe870832707d2415480a909b029605dc0bf817b0a7d117e22f9044a20f26242f091c7110144063188ff28a7f08a49c9853ea1db026c0d050eb96120bc456550e787b23ee2823c619208d1c261f490150296439c35e8708a1cf0c9c1f490e1213641547a8850b0a1a05fc93e50e19132052c1f48327233522661f4909b202a091c9188071064e060c44c839500ba534489083cb11ea25644bc89710c7e57247f9894922ca253244cc3e921c24d041d894a504c6052c929923103061c844ac88a512f224644b890e70d7a22644b0864d2925226644c8035013a18dc4a490e50ca621ec7c68fe1299a2532873c3e9029640547a887098e1214f2870c755114a0fa40a592531232048c47a83bf07b253c41f4814b24a601bc0c183d90af23ee48b2861d0c5252d42cd91b8a1af480436350cd8a0e478a845cac10146279a841c6bd1f5141de7938d5d09663c7a831c4e709a1415e2848542a05714247d44afd88fa2bf27eec65f28993f2e33687b29f0f01a4036855a9e8719c4115894f22e917d62fa85d699f3193410193308a4333e46018f431f0e14827d6c05d1065)) (q (ReplayFast.packedGroup 6 0xfc43986310cb2227c17886d52a62220c421868709b248fc349801f00de006c0d191890b1a033c2c293c31321214e44f88730cb20bc4281857110a522664398659113e0bc42818853113215c4491489990e61b54349872d003e45f44908899113622f2429c631007e011425684d90d0e214c3b08f4b1231227e43986790a061cb435788f4913716148c446af803e01bc01f804300e6194c1318311055d140e459850307c6230c44f90e112a6060c8be89588a072524281889f10e6007c871887b1e664afc1f78fd10dde268c44c88e30b0a16344d7956b1329140e4a4885d10e60fbc7e886af0dde254c44f832710e6007c44c85031156235c7fa889b205a177c2f987d511b522ae3908f6f285a232c36f8a8311b5140e2c2858d0a06264481685df0be61f544d54503913e41d4193872110e618c47b7942d123e1b7c4c98503115522ce00f890a913f007c48588b3113d22ee0918e349167438c43d8f5f116621cc318828b076224cc45bc3df116d227e4398631126e0f7c45b932d0762227a2fac6650be922de12e89d6916b1b542c095cc90e7258c439872c916724cc45089188e5b007c39648738eb20c9c439828b069a0f24457c3b107021b5400f896b121623d437586610c7e431c27c888107c620f446193951132254a439c96b123222bc8718f4b11ea21cc13192e90762460a457c6eb003e242c0218045110221ec41e8f330f2a230c44c8953115e3db43219592915f00fc02288b712c2254ca55917d12922564010900911e922861ef918690e7191432388f68d273f0ca9844ab8bbe557a010c4130955007e0109075003d16eea55894c8a2b010c022864b0b9909e632c8684812b09a41f39242803f008402180451232007c04a89610dbe17cc2e5409584f202544b8427991ea16ac1e09087110620fc456912e812b1d54010401f9232008404a803f003e010c12f907b12c614544b082791292194c8f782af07620bbc2dd875512e116ee3178659007e0114843888310861a1c26c84a708e611dc4a68ff312b1145602180450d2509e602080450826132c4b88279114a048c39c8db4899722b43ea44ab9e9641a479f40358c824082010c8ad012a00d44b5807300e201bc03a80210dd616ec43d8f330e8a0f6c440883d110620fc26586cb0b4e12ac38a94310dee1454430831526d9132e2dd887b1e66132ca41896b012a01cc038806f00ea00842dd887b1e6648942ef8fdd110220f44c98f6d201a267a2ddc035095618fc4b586cb0e4e0ec47a0828b1175132e039807100de01d4010809512d6549c4b144ab91ea41ec4b1825f012a00d44b5807100de01cc03a86590c62132c97483b10955132e01a896b0ca619344b08ce1129112ae0108460876719643189294806b25ac04a86eb12e200d44398715076624644a488f50956132c4ac88a5068224ca1d9c971051a00d4439828b079e23dc45788fc806b25c4439894910e616ec45081fb066209c401a839707660f44039807106620e5402080431cc2361c2bb9078806b21cc2dd88a103f600d40208043114a048ca5d48a1914225aa255c64f007e011425548a191420a2c48c48a1929222cc48c83cb012a01c4037807300ea00844508ff90eae250a459c2712aaa22be18f834d07021b3404a86eb00e201bc01f804500e601d401088a11ff21bec4b1886b29563ccc7ee894c914315dc46844ab88ee15d4255489f85162472439c8b500e601c4037807500420a3404a8715113e22fc45986eb0d9e2284039807100de01d4010889f117e22cc1468041008a22bc49189ab02461d8c20988fb20f621cc3008db8915f0254375807300e201bc03a8021051a1c5400e801b1eaa209c40688af124a0d04091893f1c6a062c474d0e1133d22be039807100de01d40108f55105220fc36784130c7216c4456c5df24492286038806f00e601d445788ad1142169c20985011eaa56ac413880d10c20cdc28f48b3851a26cc49489af0db2104c2808f55104e203428f8123116522fe14583cb003a006c0c8489f8ae60a34020803f008a227c4d988b3082636d4671819b0246028c76c8929079e240a44fc89f00e601c40378075004201c403a84cd0ab62344794489f851a121c0378075113e097c83d8651283a13ec45f88e902462292474c925124e4ffc48f489f80e201bc01f804500e601d444f88f3124a391c450489f8082010c02288e9082639bc6da81fb0246227a474c041007e23f445788dd8146048c64d48bf808200fc0228c9b281e36d245ac8bf012a1cf445a80a3120a41ec3ad48d1808201146e288c98a2e3c5245fc07300e201bc03a8021008200fc02288bf193a145c67248bf80e601c40378075004222fc01f8cee917f00fc2ca8cec91773d2c39383bb122d22de4a68fdf12a522c62be903e914711b4412489d83f6564244dd0e11195225e1348327201a08ac989887090e726b42f089aa90d309ec72e47718c621cba37ec63d21a11a76708833f1c4d1a661df92cc8d271b7c89f469182be36722ddc28d12c116e618f834c89970f3413c44998c6e18fc47e43ff8b4e21143db909c806b3d044994021806a00841f9814b0126016c2a9822b20060c7c1ca40d18db2228a049c22b06f9016e0a5853d0d8a50ca010c0350016020c1f98021244a19c4798822b267a576c066931320220b8c12f869d0625) (q (ReplayFast.packedGroup 6 0x6e00d845e98d3006c6684ae380362b8a059c01b0165319e00d90d698c7006caf14a2d803628b262dc01b2b092dd600d9168966f006caa04aff80364802552c01b1ec12a5600d935e93af006c8b649d3803651ba4dcc01b272526de00d93789367006ca0149b180363dd243ec01b10f926be00d935689ef006c27b49ad8036430a192c01b064921be00d886e9357006c82149a780364c324d1c01b2531268600d92c2933f006c8f54999803647324cbc01b2145265600d90a48813006c2044993803639c22abc01b0aad264600d9050931f006c7fe498d80363fb24c5c01b1fd5261e00d8f8892ff006c7bf4033803600ca041c01b010525e6390871f031925c6330894c89673a5c74a84b31a6125ae158826504c606224b1c3a507a9121604c848492c30adc0d1905b11e910b600d842c92b320144c449538daa41f2481c65d12051a6636d8698845f00ec117494f8c72517a2f7c6d50bdd182630495e88f6319643d8494d8dde4b824a4c6d521612516323954a92031b4c48041db8daa076a31dc0970c750a3626d828c92871c84899493f87c6471a49dc63f22fd24de310894e92671b3ca11492d8db256fa494c6d52275249e31c93ac912f0f9c44b49258aee4e8a491c6592b69248606d959a923f01748a3435980ba0d621afc05d06bd0d6e02e835a8dd3017437440078096001a48ec1bf2535246602e9212922f017486e49158e324f5a485c6cd24dd241602e91e6920718d493649018e2654ba47fc717279d23f62b8940891f719348aa481f8cd2207a47cc713289d23de02e925c91eb0f8caa148f38d9a49d246bc6d7261d0d0638b834091a31bbc88747a78c861e9a33dc7170cf51b9e37393da91971c7c31548c38e3e3e0a002c157000922fe3199438916708f495648af80ba4bf2009c1b302a2041c295801325b122ae53c88a594d20eec52143c1878a0f044f24427884e0f141e18ab891373d44a1b4899879a1e9208bc37f06ee045c9b7488787963d0241bc64f1f1920ce00d81870c4211f4a4747f3996639242448e448fdb0f2c3d2477f82c2057c37d46af9c0212cc7024455a06e11dc99a90f72072114c22a8f91095a169432984968ccf139c85c84d123fa48ba331cf5524d23dea31dc01b04da21ba167c2a505220b3a1aec05d06b9184600d92012005109e8dd89d880271dfc3f680bf0026109a2ddc03701b61d7a2dcc113039620da297c0cd0cee0fb486f45158b0e163454a44998e0a018a1cdc17123850bde2c38ff88573196c42187fd09b64412146c4690cb612ea145c2bf057a3a1a0facd351a5a0aec6a141eb8c6a09641788280813f027c17b827e826f006c3619033202501d6015802f032101ce04593b5240d01c60ab813680df1f8c8178765110e1594303872e808b194408a82b103d6083a021c43b03aa173c26940418daa43249c2403f96ea413c9e2401d8c32188c159401b80e616e41468979003a1ac400d801f87b648c200ec38100ea01cc14583b112d622bc00e86d3117e441c4b1401b80e60a2c1d8801b1266007c485825d115e0074297839a803b006c4998073008a00748a08960803b01cc0218045003a1fcc4b0401d91ea00740399075115e0eec45988af00e601744b0896b0c861b2c4b187270cba0bc444c8882803b22bc0398043008a18b43f9849880370a344bc8073003e017402080431eae0f24839806f00360fac331890b114a00fc4ac928f0306034c4a688c3003a02ec31d403f915e01cc83a896b0d96007c485805d0082010c7ab83c911ea096431f88a50cc60ec4389803f008a1c9c44187bb27a6252428a89610b4e07d430885bb12c50076039806f00e2017402080431eae0784331801f079241cc00e801b0571198e1f5807300ba01040218f570792007c48588f505e2199c4b1463b808200fc641819519ed0ae6419818b0ad2388a03ad07500e718ec4b88075129201cc47a801f1216246415c85df1156235c87f8960857322fc4b188b300ea246431d865d12e2252436b863100e623d41e082f1225501ce00f806f00e622fc188863b0d5e232a03ac8d1129a22cc46b88af0c66246438986d70e4a136c319866308d201bc03a88bf11a2121c27d889b1232220c43d87fd10861a1c34185df057212f421194988573136c319804100860afc15c82bd1ed631a463d8c5b18ce0da419e8c7291d318a425348e385e24d22468c8d11135236e31894da91af22fc4b148d1917e258c457928f1232007c485863107b64cb41f5893291970f549f248bf851a1d4c4bc48bd8a0e1592457c63b12e10c663178318913f0c9c1bf489b851a25e2143c25903f60efc1434217842e35246a684b11a8d214e02e92608c770a343a7897887ff18ec1ff45038cd213b493c434d88262cda146c34d0eaa25ac375889b1122210c00f806f00e6214c188834d051a22cc330804312c6258431785e10d0a0bc447a850327ca3f9448c8933076221ca44dc8b30cc21e54a6388c307be24cc87089531ee6060c4ac48999086010c02294930b9618b49b54873862e47d2429c757069b0d344b8472d8ad60642281c01f00de01cc1e7831127c90d36459872d064e21cc33c85030d5e214c1459075115e0d32429c72d0a061b544398659113e0bc48f685df113243fc429889b115626ac46d917d11d122ae021804515fd226e4298503008a) (ReplayFast.packedGroup 6 0x366c19f8eb281cb00e401e8037192d038e07180e482ab013c7c1415182a2358c0aa8d769c3f263c26740e381d2038a072c0e301da03946584c8d807200ec01b8c8c9b97387c71281b51b95064e01581929ccb293c1788a429a2b024426942399a2a08e41208e729ba737ec70685af1bb934766e98d1c8df3187437c4e5f87ee073a044d3e301124c64975408981de022474891fa9a07012c6814e2181d611348304d3381d234ca6f4ce211af9359672f8d3282a705640a94cc1998235940d68de89cbf03b47c44e318472090472f4e219aea1a046c24e1b9c361a047184e13880a10ea6e6c5bb0ef647fa681c04d0092340a68ace6504763b22643c04b190d341602a824501051a7634e833b067a384a680c0491a1d33066b28d04990f012468046919cba1a420a8c15b02b205446e64c838496094408840e39906038c0758cc0990732a40738e2081b7320c68a80db1951037606e8c8701ce03846404c879962036c68e40dd81c603ac06e8c869ba7374c0d98e4a9acb06940d48d3682a7057c0a98d649ffb014407780829a6747548e98d329fdb092c128835c9cdf149c7374feb9a2a372c0d98e249907038c06e8c829f4329dc2f08a728da7421c36991da9f3b0bc45874dd582b237527c4c0df1a39114602b845101053e0e0248d0a9eff037c0728c809d234b940694e0f835a06947074d6f835a06946b74ca5834a32926eac15d02a237526b5c15302c235aa1fec3fd0299171632686df0b891b0e36183789d03059c0ba853c9cfb261c8014e759cea3a3411b8e649ceb08e411e8e5a846b39f411a823f04623a0211ace7d1cea08d47484e7d8466090411e8e7c9d870904a30444382a2110c9764995864e2652747ce8f1d861a047654f7589b63daa7b7cf31267a43dc01892a4801f0af400740138882004a0e3c1c72369004e25c801290670974419478b83221e2c01947aba15e15cc3d54f6b91223d8631988430ff2122cab386829eaf1b748cf4f1180ba485a780c98b1fa53bd612f8e978c9a18aa2b1c585230621ec7f085629d2b19c48ba4c158c7e3052743c10d2359004e06d80129ce3092c14b83129cdf113c12086f5014d39760ae816102c635da723ca6f14f615f4538400180960bac05f80010ebd3916089936e9c7b1c4ca6e4e3380ba44e26c6c7c5232d360e26d8f3a9af7130c7a3874883f7048c0fd8d8c88ff11fc0194c5ba6ce316a48ac54d03210df6029805506f919f6051863504b611b49df8829105a1fe43dd902f091e4f4c33e891499730154124808280130024a6984209167057c459427f8d0209fa5b9c19b0332360a434c4ef09d6020a36cc61b0c32014402b84d684fb1b6436e8b7284ef4a84434827704fa331a434c869197132be98285850b1a285a580c57d0b022852484c909195e38cc0cd8d7a92132c040cb89089b5b33646d681951c79384676d8dad0a2e3baa702c27d1c0316bc5664dfd9f424c540c84de382b6058c6e14db99dee3c042d78e6c8d33048c34c4cab876a21ca580cb011b4532569138f9715b10836191820c873f09741ef839e95c71204571435184ea017403e824d06a20d6a56cc31f071e0d72486c10d031524266bd81991929216e0cd8caa9067197442247cb84b2216a3d8c6dd062e2b623cbc67104d20f9c1158897204a02441764255849e09541ae477f8eba21ea2d8c5f129f9100e1158db885ef09843cb42b588061072149c0fb05264c2c15a407182ae153c832807084e7178431786cd0b4e2434484877f0cb61d3c58987150dd60bdc58484712b7216044488ff924b620fc421884902c616c42d9955f04f2111c11b827309ba1f2a17bc74f16261dfc9ff8b03266a2c1c2a382f68eff1dfc3a78b128eff2c143bf8b090bc21ec4583883327422c0a419c6eb0b5615dc49284e71a9a103495988f309a21514a3881c30a811dfe3758791160e151c4799535081a249458146fb88da567a271c0eb0df61bdc3bf84e2808f09a41f380471065377e2c2856086b31b7c3634135905220b405ed02f1229005618f8358802308fc8ec400f846200543be80bd001e004409a4db98cde177421a80cd07e60bb4135826715fe00cc0a294329b3b0f7c8d54d8780120b6ca4b853a9a9b24946a4d2b30ccd28be81893e8914b4f8c3369231294e40141ed8a2f1a9235342bf8a4f14d21d4412e8a770d9641f44dd430f94d218c49968a5b0d96177c2f085d914e608548ac8a43114a213c18789889a9b3f2c9188d4d07b619b480293e3160e2dfc12e895313f135367fd84390036143411483750a82263c2cf91189a9328bc33694a71a9215fc3a7866d24620f6c80293e316222e245f487512af245946028bcf0d9e4fda517c66d294e28bc6a485830e9e2f726a4c74f14f128be91883db0cda4014a5393e31a9235345368a4f0ea21d4c53b8a750d9618c451783bd1375353633694a7200a48c46a483db27c6160c582825d12a627da6a4cb7d0b0629a2631c54d15fd17e611185f920e1006e8168ffb049208a421c866f0f66318c29d9553029205ac4c7801b09ad34c6178939e99f71c5cac54cf78116062222fc63708be421a246c037007a11a431984db0919338e0ee81df010533461de87ac8437086c4044c7b8dde49c2639c72f1f5e514222fd06908bd16d6329871f08ee15c48e289b288bf00ec01e86d30b69)))) (q (q (ReplayFast.packedGroup 6 0x345e68b93c89fc709147f1469182b21a42369c6370da51cb604c872c9a6318d469844558ae211522ddc0490b7514562c085149cf3046473c4d6b82b235aa09dc669027543262a9928a858b19741624f658c823d92488c6e31221027622f809ca1870f84adb50b78c665322858c6cd23b926de1f389b6802303b40084e839d0634f40d781a91bed42b60d481ad1a1d3a0e7418e4e927f472449f83dd1715204e9858812a153013c0248d50a14b0f3c981505d8e5e1b54a7c40d18a020342061c2bf01be030c82e82f8a1471c6c1e69406a13b1c848b54e5f8b023d6a718c235255638c2409ce5f015d16ce40985b29e2b3c9c67784891e292c0684e8b01142e161c510509d945628d42bd8a1e9887310c84e85810afa308a84ecc2b0b0e30da754d31b1d7e4c0a673cce70d0233c2712ce531c4a1a047254e2995fe0dda074ce2901d603a47544e299c4a03b47254e1b9c3638a272dca0513f615f44fc43018206396a17fc30105fe020a6e4cd971b921a046df50899d3a3bcc3408ee6a0ff39246de819519cd41f601c90889fab3f54343507b8c5e18d4566420d841a084a78cc1f303d5394607a90d8897312e478c4e059d5e38146624e2384061732692ce231ca1054e0a98d24a0f318c43198a109fd715a44294e0f839a433a660ccc11fd5036e70780daa0a311b40205045ab0234f40d49042897312e46ab4fbd940627644e8932d13cd3a9626d89f69cb742dc0414e059d36396c7028ea49eff0ee41de8ad29cf3022c1d3818891af293c5348a7911ae296a72fc653052a18aa707c0e91efd35d632982b09acb194c13082ae9ac31864aa74d339a66359268ac0df001d32a614c94428c03136c50e43f9849a43f2145c5fd010507d614581f507f23a82231c43515fd034e2cf859508c6034c3008ca901220634689c18902363d32654c67325620632647d3332122062c4c78d149047174c1bd4601a782034a231d31901a505c60b88e79191e06646c941719c3a32a40cd8d7481a71d447c3907320ea034c0b8846281a71d448398f8720ea034c0b58463a1e2020a0a9ce0f1ac2344a069c75120ea054c72f809127c6034a0a9c1530ea241d4232867920e61d3c2d0859f0b2a177c2318601246219b44658cb320ca12b43c7864b0b7a52244114e5f8b2a397c7de9005a6b63f9a72fc5a11cbd3ef698f94989cf306540cb8cbe91d31874474478f895a00ac23c878e9c47371c0ca8cf0996f39e47114c9f993e32da6f2ce9d1c3a06a46f24f839f0633f273cccc5032a3652106c20d06b538fe8028e3e841b083408848cb874a0f5a2dfc9cd05e227421fcc2c31cf10aae18f835a83274aac87e837682a70aac82290510ea2167c2ca90731f0e411432982ab0156064c38e867902a64644336923107f216fc0318823166e11dc1308e968b7f16f42df92230851208e38e8063293e0fc40c543f98ca60a3c7de882307f2063423b88ca82a7411432985950b3e52640a990f70df1411683c87510b3e41d4155931b0ce6411283cd2310e961d4433c907320ea0aac38e80b100560994047931f1d2e4644a4c4e13a446134a22dc13902210aae0c986790b2a167c3a882ab0ca64f6425692370566116c9088e1285571d44155817120f90aae0c987510e9e16842cf8595196641a48398f8720ea19e450089f5140641942f095c913fa27ec9fa923119f24d6c4d98fe317760aaa834c5df20cb28044fa8a0305a627e23a6d0c50b87279c4e889d911ae280a168ca8316a1064e3a7875120ea4bec0c982950552481c918874b12c6017483241938ea23e1c2cf85950cf2064c3298f8927b212b422d85c320d248c416889368b8712b47c48475083a194c91b871d055e170c10180631315064e3a890730e9e165433c874d08c6464491883a5032645044b14193a46210641fb8192855719b4a4c93f524624c7c15584d282ab012c0aa474d8ea219e43a693e320d11d36878874c9ac306a46b0474da0f61d443a785950ab605dc83c907f0e9a15bc0c68e91874a48c23a6c6c506ba258c1ea874d04c63a4283fd0790e3a19b47ce5079a0f61d44839874f0c3618a43c9907920fe11f40a9507fa66606341e4820ea0f71d4483d907da1e2156a83dc5a10ea241d40b5907b294d41ce0409072a0f719d43a58673296941e6310915912c61d3283ac07b00ee156a839c07d0ab541a68f891a30ab5419638e874d0c5611dc8184193a6b6064a14fc29f20fd35f67c7949e996335f40cd8cb09b5f29a41de8a7899b73c441ea4c9f993e336c0ca8dae9933065c0cc8c98a0a302249f7504f86ea0752822d0ad0161410e65181951ad90a46152829103d2267a145c28b03e940fe1da83c3171140ce045889a885302ac0568428a063018c1d2951ea0430a3c150862aa027214c96b50059c3a1a0471b4bbb8c362eea6f6c61929fd32ce6f68cb31b0137b69e68199032e326a659cded196536161f881ce996f38fc6c2819b196d054e8788e1282a3054c0a84f9d8522450a709c71d27ea52647098f9a9f13194c2544f83832a3222759c31f06b93a4630c82ae9ce718bc36692572501399e1398b0a9b173e7456842a78d023bc209cc2a702711e4e30d87929ae718c43178bfa8d3b1a746b98d77067235e264bcd8b192e369c19e8e669b17325c19d83391b15398e318928d1b371b5c4c44c979cc6) (ReplayFast.packedGroup 6 0x19ac38f864508ee15c427988c3267e12a4133911f00ce274a64ec6ef077a327432f85871da63b7631e917e9da7161c1de8e3d179932765e183bd1fee220441e880d17b6152c71a812317ae32745a54e3d9fba3f0c8d347a78f4e2c1c4448bea9bdf1baca634c9d8c86551263cc3df193931ce18b8fba8f4f19943ac83bd174e1e9c5898b0f160a2c0c32f858722d92e9e3d984552362274a3d3c759174e2224a738881101a38d44998123081a2d643f8805d0f4e2f442a58bfc974f22246034121a92204825b1d4510eca22148d3498989fe38f247dcee11dba149c6f746a9aa46514226ecf5d2a4d0ae6a9288891665048609082b909ba2ec461d8c2708e231141de8c410c62010226ecbe909ba30d45d58c210c170ef443344dd8c6213745d38ff3173113761de8bd310ce2f82255c22916390ae65f58be917ca2dfc31883bd116e47444418843160e0ae4798845517890ae65838bd3244a136c2554121857230245c587e50c1625ec4bb8c0317be301c32d86cb13122204406883d272a3db471a82410bbe17ac0908123244a1dac26e8b128c171f946018bdf0c62182c6398bf48c1718c45ef86d523a2220c43d87f91ebe182c5e88fdb09b622fc56a894f081a441c5fe460b92fa274c22a860b16261f34855831707b608a49138b5885731aa45c486ef18022f7432c85870e8222347f782b916c5182e33882270bb90ae638f8c0117ba25d42c38fdf112222343ee8c790c160ec47bf83b516ae0ae481b89d30d8a3aea15cc7f9179e136c15c894f0c4623ec5fd4c7997ba0f7c58886711e620ae422a8bce8c17182c7698bcf0c6631e2769c39f18662c447c28ad298f311a415c88210ce22c425b1cbdd28a22fca354c6a9170a2df4395d1fb1fbd1aa63ad8b63077a1bbc3958c790d522fbc592c6310cb21b5427c472b87b60f7c9008ed316091aa637786a924021c7c4448f11164a143c99e46a9877a18c432c8fd109f2223435487dd0ec21caa769c22b244d31e6377857d22ad2d8e1ea86ef16c60f6c63c901d2a9931e61de8c7896c71bbc5b18ed324033f7c80ec88d0ec2539a769cb4b0f6a13fc18b890117ad31e636a86b7062e2d2a5b1c3bd0dde2d8c1ef8b0515e6161c18b8c7920392d8e1de86ef1da647fc2c38b6282cb18cc0b251ff9fa247ee446876124bd479e43d8fe111021c4c28393fca1f3141c2bd91e715d941360f9809e8fb343e471a44dd89ba0bd43ec4fbb824641325b1cb6319562c92636c7170e7231b47dd4dff8a4e14946ff4fb38a0e15ec8fd8fb2a3fb0f7c65a51fb8eca53a27ddc4711f76514237ec6d70df947de677873919b114ce0988532a3eb0f2c80751f3877e40528c7c5e1231d315e36e812318ae21828f6c6d70f1147ae33882b98c660ae28f4c50723c621628f3c3170da2478e38c957ca3c3141c9dc4a2d828a28b28eec3df2a320e7a71ec6d71c79407638986d509fe4074a7351db885e51b28ecd21928da08a421a8aa4a3ab1b7c93151d3863e0dfa231c66f0d8e118c26751d1877a1dc28e6c3cd189d327664e954c9e8f3d1c8e64f9187aa0f5c191820106b939ee04590a308c9392e6748dbf032a392a6d6d5810e722dce5b98dac996b531c64ecf47073d2dce5b98cb5032e3272136c26d065a07c2631d38318c537360248dcc85870afc1618e7a9d97088c90c46258c4a134a758c24108853a7638f861b0c4211dc9db4dd18a4e14946e84e8586fa435a3e3c0850f8d324e6b58dd51afd1b4e01c80371925179e126820a8823179c20886d288b3116488a4e579d96395c7584d53809e01246a94017899e005c2684d6982ae05746b44e239d3a350415e8e849bf31a7c8d14cff8e0a05a49914ca59ade33fa645ccb5194a322a0d2cd451bf2069472149179f2201823afc5e1122d0bae3268e2280071354627400185d600043af877d0006474207dc0fb2416447c24a4d7d9bda35f28e6c3df1ef1472672781971b89471e3279488968f29041e089ce93db1c0436349e3968e278c51c83b713d9471607d9206a38701ecac151c195fe4a128ddc32906f546d67a089d0a35b1ba403151ab844e0b9a8cac6cb2329467e56684131589464632c9524a30f46fc8e08ab8a2ff1b5494a51758216345a8b6c63d08c1109e2138a0315a60efc5ab43bb87763dfc56083c517110eee4f389cd0776280a8b5c70511e145a61308032a28f514ca32906a86cf0d9c3885019821a54227ffc71f20313aee10082749cdb36cc75d833d1cd939563459146816b191c7ff408fa60602d4905808f09a5365e6cb8195198d38668218dd69b233e0c6904cbd997a36440ca8e18846f08fc11b82311ca94566254868b0c55227e193889f06f145560bb9022913f05dc96b92d5130e227a8a3c6950c55450e33484d69d9708fc11e8ecaa277014402b84d0a27308a40195133860a0c1c0414c6398c60de2897c6370bdd44ae1f08b88a21f18f427c4433886604ea433cff10e5221ec7f08f3310cd441e2f985c4a20b2e141ef8b0ca1ff46948438acca1fb00a4a9550f19e2a27d2856c4a908ea505a7ecc6311fb21dc23b3c6310ecd0b3616682d90c5534f669e90ad1c1606946ae47d98c621f643b850e18a7e0f4272bc23b048208d41ab8e56a1bf11ccad450dd822646b286bcaff06f1434636591ec92c312bc4b049598cb2256208bc6c5022d)) (q (ReplayFast.packedGroup 6 0xb4324938116b204b4639812318b909ce5e88bdf17fa136c2d3884a82cb15cc491816529961d5481b83b10d8a0c64139439f870212aa139cb0f121e2c1458389b31fbe223c41e822904e64e5218cc3df23ba32d43778be684e70e0458e41658ae61d5418c8165161e2c0c5828b0704e611a426d8fdf1ed62c2a18cc57307620ed418c87a500ba2d445a48b5527fe2d2a0b2c165093e0e7a0b2c3df04ba13242c886eb195605945a445918e322f345aa8be709fe18cc23483170dba1bbc2c38c7f0ee513265a587b117a50e7e1cf87e10f76132463c8ac92a7e2f12264cbc32a7e2b1a23fc3b10772313c567440ba20a1bac65a8b0c817b2f7c5f58bf5081611c4a28849f105220b405e8ad4885f2c2458286a9160d102e5f58bf516b21bb487c431987620ee43d28c4f158a2b1c5688ab106322b321cdcc431eb5031612e83df23f101be03780c517110486377857d2195031609093190189087613391aa8277174c1bb40c58242002c090813b018a13b43ad413b843a01bc09d42b98cd202dc98d8624843b0314090821d0eb606fc379421d824203140bb85a508fa1c7c89d866f2562133c0658435154a2bfc3ad822920e217c4374959682ef11f489d866f21de4ac4267814102ee032c21a91c115490316090806f018a04ea0bec42f0bf651b2062c66f0f660314275821d19c605f210ec66f0f6608742cc89b282fb031427784e709d60ae423e866f0f66264c20191d5010610840a0817902fa13248d989b3154a15a4205417d88fa1c7c33787b309ae10d40be818125a22bfc1cd42b98cde1ecc2c989a7136608762fe821d24310316337847d099e10bc21a92b1018a032c3d9899315fe100c2ab808302820ae41bd85d328c5100e2fe8eca844308842fe85d8827730245f48b1117e60f7c4b8406f82424c642018b8b024201bc2018beb0eb216443ac8727180e04ec21184ff03462fd42a3847f0dda0ef48d3892911022054436880d0a624e547b68eb11c691c9e1de8c070d962f4431e872710f63f848f08bf48b230ef425781a30aba140c59f8423180e1bb43658bd10c7a13fc2a387271102203440b8e350bd214c42c891cf25d9100e090806f08061d643974009a74a0022397c72f0f4f1e9c5bf472f8daa26040d18503167e108c5bd90b31102203440b883d16fe13fc5c393950a8e0b4c3978e34880701bc09084ed2276100c4c28889160d26164c28759145a2cfe276913b0cd215c446189d304c24dca4c2c759130a28b64448b0f219a2c224c2c3bd0eb21bbc0d18503084622244c28ff71102203440b883d161e151c1698e35272a13fc397c72f0a6126164448b028bef17dc8ed44438246110a0fbd14103ed1cbe0918eb080df01bc090872f0eb5260637586ef175921de35f8315130a44fa397cb8b170a1cbc3778b7e8e5f196431888770e5e22f644687610e0d21de92f887b1e663f441ed866f0f660ae4362856913664764114938e8f4f2e048668b868e5f2dfc7b98b8080df01bc3ad447f8d961bb418b91e722a5118e27f8b8e874315a4788406f824201bc1de8beb17ca18c445b800b160d01be0378120873719bc3d9838f13020e6c915946506f6174c114847e80df01bc005c00b080501be1de87130cde01bc5868b130cb2497c3779525110247fc58483db0e3e11f427f82b90d8a1444847812913022bcc1ea8b3e857311f438f866f0f663d340c091d90b321c04231406f80de0f6c12e895280df09741de806f0f4e1a8c35886ef180618c41d0406f877a01bc45b86610c620ae2037c25d0cde1ecc1de8c0317ea18c4283872f00de21ec3e68fe1062e21dc45e8b5917a2119c929922709ce28b23d3c66f077a1c4c38f847d09fe2224a73888110f63d7c3d386c50a22423c094898107aa2d6459fc31718ad26068628ad91f3a0f5a3d3c71f1e224af45ac412182421d4c09087a713022cfc60445339e6214cc8cd4b3f97e62bb65f48c2d17ba456c57649818f4e260459f8bb717622e943f28b630eb22efa59fcb8116fe43343ac8b8693032ea459f8beb0eb226025d4cba9167f2cfc1de8ed310ce2f4a769c3bd219a219c3ac8bda967f1e9c5f087a717aa0ef43ac8b3e993b1acc35686b523c615924c0c3bd0a0e2f7ca2888270eca20344428981210e301c37686cb21f22d6456a8bfd22ba45025d4c7a717e92cfe2c38e3d17e11e9e3d38c090f4e2fa43d38b3f0eb22f742c383f31fbe223c40b883d180a457c9ca81310702024a59fc7a717121e9c6048be90eb22cfc5ee8b111fbe223c41e880d11221bbc2348cab2ab631e47bf8b57180a2fec3239544967f2fa45ee86ef0b0e3f7c447888d0fba2f3c5d4950f167d2ea681b86c50e3e32ac1cf83b11efe25d45ab8ebb13a52e3e38c83170dba477a3d3c7a71dc22e2c769875907e63fcc64e8b8f244a520c2ef910b175132763778fbb0c7a327432f858722fd3fce33583b122f20eea7ddcb95171a3d762c38e3c9dc31e9c5bf8b8b1dc22dec5be885d1fbd3b8632284770ae2115427984a925b62df42c39076993b18f45d085470a9613fc871905d173a22040918643101a20f4aa28b448f4f32743d38ed3077a2f1491294830bbe442c5f14c9d8f4e3b4c64e8759077a1b545e8863d0e4e2204406883d180e24cc71a8f6d0a96103409185df17fa45845ac4c9d8f4e3b4c3ac8c9c9da7) (q (ReplayFast.packedGroup 6 0x15cc7a686bd0eae1d545ff847f0dd647f436284ab161904d6a9c8b0c823f04d408f839980ba193c239857709ce24949ec9209214a245c831411f801604d421283990eaa2fc45f08547099219e4875830b073e165408f44c987722b2a1ccc755026a10945fa83cf00162f8437784ff0cb22fc458486cf0a8e0c7c1ef83991f9e2fb4447880d2819109633c85731e9a127c36284c9084a1d542558beb160e184c26e459185e22c1a212c573093e132497381811e9a1b1433c8755095619e42b9849f061614449ad8425222e2b549cd8bd0884b127c37784dd084912ae33b8f6300ae12ac4d944dd87be531c8fe889107620ee441f87a515a2467c92c8acc899315cc24f935b0c9e139c49293d92996385420b90a500c1109618c890f0c924e0218cce67161d04d609a8be10ae611f47a687550d7a109416d953917d60c64583440b8ec62fb209ac40b0eaa04d2205c5731e9a1af421292d10eaa11f427f871905b61944a9c840b180e2d6458986ed0a8e0c5c09187cd21621f7ca2c8bfc85b74b442b983d129961e9497382db1966168460b440b8ae63d3418c86ef08fa13fca9c8b0f0a8e132427389252276103420588f31615132635e8b03216a2c2c2648dc10246241c4d982eb04064f7c7e644c9a6b63e1c9f582eb136505de2cf8176895708149b244258762313c8c3439f8cf22f1c565800b0cde028c18590eb011e331209ac1350dda2fd45a78cab00162c2209acc4b16e21bbc655800b166902f6037874f00de04d41398135017a01bc3aa8425073e2e645d6848d8b0253343b288931fb90e7e03780bd026a1d5421295a1073d10962128757175510961cf87570b0e251c5da8bff0ae64d6c4d9802915fe3f7c4478817107a457c9ca813107024a121cfc757173d04d605e8b8b00de02f43aa813523222e645d6858109ba533209ac0bd00de1d5409a8b7f16fa2e047ef888f073e2e1ca658733107a20343279480873f40dc362883d084a2ee44a09395073e274a212c83d170e17847b6440ba06e1b144e985b504060bdc2e88fcc826b01bc05e875508162dfc2c386591fbe224444787f90ffa210c09a8817107a12ac146804f084a405c24684db08d218cc0d1848f013651040cc88b321263bbc1a58ec6895724e45c88b95272a457c4d98381026208a48dd440b973224f45c68ba1173613fc2a3857326b642d44d98b9d005200b432486e30f4a4e0409683d1168a0bac09193eb1b8104d63fc8573172211a426d840b129e2eca05ec06f0e9e01bc09a871b099202f20b2c62527a504d609a82730bfa1d540b2859117c214049f485810eca224c2558fdd16d512ae25586138dd62f9a255c3b5062e1b748f14165817a17f43aa8165169e15f442c8827102e2d542f484231e61059609a85fd076a0c5c36e81650eae2fba0b2c6ef23d104d605e81650bfa1d542558c271876196c9f48471026a3d0c57244ab96ee12ac5ac865b0e320ed45fa93e908e2327409a8c731e862bba2fec0bd0ae64d6c99e4165817a05943aa85fd0c262f849f485810eca224c33ed52717cd184e3aa86592a4a161c5f89527111e20f47b68f4307a2184c3d295b28c2719642bb95250b0e19f455d8b5b0c262dc233ec587024619f440595268cfb30645738763188e19243718f6e8c27549c7da8fda8bfb02f40b287550cb21644a928bd48b232d7c611839b183d10be1dc867c82cb15cc3aa81651e860f448c394cb0f4a10bc2fe8591178917f62c38eee8b234ffc5f1442f8cb21c645aa8be70b220c5c36e86ef1fbe13fc309885e82cb15cc3aa816507a2532c3d28b4b158e2f0c3b18bd682cb15cc2fe86510ae6532c23b935b02ca10bc15184f08bfb2f6c5e986eb02ca2f0c5eb85472a691326798933d080e3c42217c951287626ca205c4db1ec105964a889b3040650ea05ec165017a2c4c582865f085d02f605e840b04e512ae6138c2f18622d9437683408817059405e875508160f7c3ab8bff0dd6531c4468fef27d22fba205c75717b10e6e375834082cb02f40b282738eae300a0b2c57302ca0ed43ab847f00ba2d4a0b2c7550eae102c5ff40bd9246059413980bd1626248c21740bd873602f41d883b5241201745ac40bd8aee1d5405e8c0687371d541ef839b129a13241d883b5241201745a6439b8eaa193c1cd83b1076a482402e8b4e87370f7c12e8743101221ac1cd86eb19562f845a78f6d00ba5204ad9427382ca1d5413984ab16522cbc58f8b411672136c37684ff0af61b3c2a38f3b068243cc7d58ab715f2527459e44ab924612ac2fe846d277e20a43b287f911261aa426d8581129e549c7b08b3a8d53548459045fd966a2cac59193ff0b0e11a426d8fdd1ed62cc2139c9230e3209742fe8bd10c662f7c5fa827308d2136c9f48f61105118963de8fda8bfb097449183df0bfa18cc35483df17e22f5431292bf08d23dd2354d3f70d4a23fa312c63307be189423486a9257e553461b46a987be224444688210fba1ad47bc46259856423461445fd87be2f1c5e18bc50a0231ea264d1dd07be09744b88a2f184512ae58c9525162d05962b981650956532c3aa8733206e1b1422a8679180e2fac4be86ed1366151c5d382290c4607c458e85db03e60d242ef92111ce60f441758bfc895705944918755162615cc12e935b0e32301c5e88beb12fa18cc4d982730052) (ReplayFast.packedGroup 6 0x385c0078e1c8eff06546694773a3923bba39dce2f032a3332397c73b19661afc04583af03211c5e02780491a7104fe097812d236e04fa342c3d50322022c659467d8896153a2fec1dd0a7a16ce36287268af7098c3288ded177618aa297ceeb0a5237d2283ce490e7238da047c5fd011d128e3308b04886b46fc8c38b42881743ac5f743c1a07e2d0c1de8b5685b70b6c1e083c3157d100e292852b1be10df631785b2828b01d41be8191028a435a1ffc05100ae450a0bec17d18110ba63758fe882ef2f2ca938bcc82d32f1c565840b169d02565ea84db178d023e08f8169011e02549d881830eaa1d5c0bb840305d2100c3bf834b27623d041ff434baa4e0d2c5f843ff911a3fbc44888430efe1e9483d865908060c641ff868522e656ca1ffc2f10a5e43aa174c5770b3a4b9c9688b7282ef2f7c5ac8beb17ea2b546018fb91e82196c23883bf0e2e18d412b830b222e31b41ff87a517f902560b48755023e02540ef81dd074a0e9c0de8726812b141c08f8169011e060c39c93b1074a0ea4201809505d210d46d693031d3e05da21ac16908061d5c1858eac8697548433e42e9874a3da41a591a8812b047c177809505d1100e397843485d3141c04781690eae047c0c1877f0cb20e940bf817b0e721cdc39987552762068c8758d8b05d21cbc968877326064e4423284a325ae100c2bd823d05de37246a98e250072056c95685eb1e5915ee37586590e5e1d044468fef111e20f42bd47738eae1dcc3bfcbe517de56845ec4773a1d636b4397c5810afa2f4a2bdc52f05e24e54583452fa99a2b1a174c2e90a5d128e87b84a308f23e5403d80ae8a0f047c0b4808f03061ccc3aa87572762141a201c067238650a42018b368abf367c71681951995141e1d88bdf16b225f45f58bf515aa300c60384710cb6141c2bd863507d205fc6c18bd102f60ea42af8829107e1eec421918f17fa50a4814803316263c649ae4435aaa22f52047c169023e023c8fa843485d343ac17882e8886b0f2c02e920907d205fc7dc817b254e1e8c30e86230c521664482913b099e10d49c0408f823e023c0b4472786fe0de496a89868d3733246cc8e268bef4b44659421f874a3372047c7550cde060c390875707d20c9c0059055294a087c393808f0a5e1dcc397866105d21a6c33085f7178a2f342be94e31ee51cbe38b8b5917a22b546019117077e1cba3b9cb4f17de2b2c5e383bf21d6028c65f873919891c9e337864f0aee139c9e18f8d260648da34dcbe511462f2a2fbc2f10e2e028c6288cc70d3615f41df8b4c8a5f2c4c5868b0716121bec58142e995aa2b244518ac482d304ec98c82e882770ba408f81690bee04ea10fc30b02f614bc10f82250e4d04ee09d875a8e5f028c628869b814611b448145f787d244842fb86258cd24c0c84b808e8bef13b489d83e90bf217dc3128ce30d365584041838d02823e8a393cf2f10d2263c80844ab878a2b42201c2291c510b3e27f90fa82d3047c174813b0eb613b489d866f07d205fc25585f90bee338c0bd86130d3605a41ec8fb9254e18a49b0803282d317dc193866f0e42098c9a08b7526ba08a48d882a3059e0ddc1bf8169060105f61e18b58827719bc3d9817d07d20c9c84784030c4a21a4385813b18b51aa64348e1e8c4b05fc0bd8613a8da486421a91388bfb0fc408f42e9823e0fc41744533878a2b2a1f8c3f12461137619385328957187432390e688ff0f0c5a643eda24a2fb21ccc63d15890ba617484dd05d2047c1cc83ed17be2faca288765110a44945fe86ff234a2b521f6c2e9023e0e641f6847f158e2f4c1e284aa88ff11c4433865f078a209456443eda2420f6c1f6847f0b02401c805447f97a625c458242e9823e11fc08f82e903062fd2174c11f0bfa0ba4309818317c1184e7ef888d0ec2060c8d28aca8bfb0e647b3811e8957431c28386ef0afa1dfa1ccc11f09560e6426ec55d15da3022255c11f073212ac1e18b4b16b22d347f887888957047c1cc84ab17be2d647d98bea8957219c5a591ed17a50e661cc847f0786060c5a74399873211fe0c18bf2884b19c42eb439fa2a61dc45b7439983062fd4174818317c23f7c44686d5297d0ba60c18bd485b72de41df8af082ef19c4174411f817a4c64037c11f16fe047c5c5806f0eae02f408f82db073205dc1cf87550eae15cc7a686c5095505de03780bd023e0b6c1cc8757073e0b6c1cc875702ee15cc973830b15822bec5c28b7b05e2422c662439f970a2e0437d8b7a8683039c03242db82ee0d049d58677011e2b045a18b7b077e422c16d91f70afa2e021a0c7550eae0d0216dc57305b63d321a0c30b07a22e1c5608afb16862e142a383bf02460bc474c91b71b2505de5bf875502ee1d5c5c586510afa2e145c395270a8e223c7fc880d107a55dc5c141778eaa05dc1a0849e82ef2e045c38b430ae6151c09192d102ee37021a0c5731701047e05e9319073e2fac03780bd023e141c1cf875504e6301c36786ed06822d641cc831f17a24efc21793a1104e2b545fe880d079e50321cfc06f0eae01bc05e839f023e1d545f386cf0dd60d045f28b4d07322f140059501160d0e7e08f88590eca224c2be86ef2a4a1d1432c800b220904d618c8b0c823f1d5c09a811f17dd04d608f8757180615cc7a686bd0eae11fc23e875517fe1bac8fe813505b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150213bcef31cd63b6c13b8e0085f732ec6c781951c2d0a56024829485531c84a5742998a7e527a0abcd6b02ad0a5615f82fa851f063c37a869a820b145c6bc4001811e00041548001011e0a3c0c192d105320bf41ea87550e660f447c9862126b64cd41b785510aaa4fac1808105052e073489f921f05290c06000808f051e060c968829905fa0f543998f9309064d6c284871f06020144633430185320004047828f03064b4417e83d11f260f541b7859f0aaa154439986210c52186c14a87b306010a5614a8fb686df00049a1808e85fb32cc154c5a1037a479214cc001011e0a3c7c986290c364cd48e2933925ba4b9c74e85a5136601e403b8553072a0a649d98cf906ae07b48294299a922023c000828f266a4ce48e285a50aa61d6c7c992dd26b61424241871f0e66319a14ac71f20ce14d41b785d8851f0004047828b8b2a4d0a001c295055218aa000c00125a6000a121cd8b17fd08b6411871083c7150402b899882f312b49d38ea92785003e35e853c8007003c0008179011e148c00186f10eaa078c29f83c083c716842d18ee51b563ba40ae81e3103619f20f1c1a30f1a218c0de8df282a337144648f28829f3c846de85171e11036e6e38f2b0a2e3c5a057c0570862088c671400f811e000c3aa85fa800700040de808f0b4207040ef85fc80034b4400180010b3e05e40478cb30a0e1ef2001d2d1237200042cf808f0006258c0e587330e6e150400784c72061003e0bc808f0002167c00183a50396150402b872d07a2114c03a89630e6e1ccc3aa81cd2372068c0a3949f0a7a02642e785d50d8a0dec96b84fb1ac213c40f192f9052e26c465b80db029e38646c8800f1979000e000859f011e141c224400182f2524404781a30b4a46dc2a985510aaa000c6599581015e0bbc811855f0eb61ccc87083cd052e01d408283db039607340a8820d00461e3c20c913f243e3494120822d135e41fc22680dd0eb61ec425387f31f06410c0248000845b41fc25b8d90820b408c38b808e815f05e404785a5000646dc65985550aa2212c38d87330e6e02bc0e683a502060f446fe806b020a2684311949e820b072c0a88cb3074a07340818dfd045a01ac1e8827100ea1cdc0718cb720fe083404b878f055e0c0420c82431a4a039468182fc815f023c0bc85a5236e000c659884b029614fc2a6820c8007023c0bc85a5236e524400185a50aa2155407c8d050aa63a7cacc9207051e0a8414c875b189e1e9435f9083243e07c4057872f1316072c21492b32b7902be01792c50f99000e425808f02f216942a885530116000c96b8fb10a7e1194903824d00ea083414540038116000c425808f02f216948db8523034602bc0e581cd02a234cc29f9419020a08348208814841b1ccc85183d0828b12c425c40af8116023c29f81448007000c425808f02f216942a885532922022c308820d25ae3ec429f80af240e093403a828b989e488c8de420d811e16948db8e4f0f4a072c0e6820d189e1afc82983570d3a20b414547cda74e1762106c5a5236e393c3d292e7041a482434e95bd2566249414546118006022c425871b011e1ccc1d2941900ea00942868c668007023c9c1884b02f216942aa85510aa6022c42d800325ae14fc4c380750c21000e3e681cf00064c0a42dc08f02f216942aa85510aa6487442d92d71cf9216e90e8fc5011d212e04781790b4a154ca48875a902b55746f944b1896212dc6a847178296318a224d3830296205217ec44d05f9084671f8e1b067637a2106c20d042201e401480ae82af375464981571ac51116222885b1e4a1124783404f809e012438b8d4f1a4e351c4da8d548d23329c0ca8d70888b112c222415f8d2239740af482d9cb2384a40ac54d028d1dfe3bf8dce8f9b052c04742378f9a42220bcc595011e05e411b92dd10bd1ec65ef827309b62f42396c08b028d141e29f808e846f023c29f8236894f30346059255181d08de2ca8179011e4fcc047814b292220b43ad82370b2a023c2a087310e6a1ce438d8f590a1a1cb4a8f904b1afa007412585cf268d08de21a9491105a165404785410eb61cc439a87390e3616642ce852303463d6409f86c50a0e03940b0818f2b2e412c40a80910a9a4a9406e884b07e608441858171094e2c743d892d5269608dc95644a78ba60da464f869b0dea129a416c1790eaa15e20bcd491011e20b43aa85fb02f1057e715815b02be35fa222c445089a3c4a220c441088e3c0a42fc08b0a7e051a42dc447089e3c32270c44b09c2412433e4859a4523f8c0f84179811e4594047853f02f100f601c803d1b6d1f366e481971c4905e60479491105a154c0bc87bd811606440128146894f08fca39418f8f7a38e20a3d04b1332051c0c841798b3216740479491105a04fc5b987550782412c2a9814b1eb2063c7cc86bd09fa1b1428695970e5a024404b854d02f2194c95191ef094e07cc8ea840d07021f34145cb4b16b216045a7417987e6015c047814b0616040c21889930e2205e4145484b80960124684482d8aee1d6a2fdc53f07a90a2e2fd828a9043052c8e58fc482c305846bc815d1c71205622584451dad202e02680491a5505860b081591b51141e2838c9919611f4e42d8d768eff359c0ca8ca08a0f369c3bf85068f9b1b740918f570fa60d123decda9032a33523d8cd191b9e) (ReplayFast.packedGroup 6 0x1bbc54d445788fa134c82386230c21060600190690af2251c00181410af21c7c1e085690ad60f543ad93e3030248c43ad93e30bda0f541ed874b11ae0bfc68b80911c1e2bfc41195a885ff4c8408986e90b6e54220c0c75b25ae391486c8d1724620f6c46b4141a4fe1d6a088ca770a8e29ba001c57900064d0c2bc80031342060c3a8813b140a0444a1a8923286a04ec3a641118af2000c3a8813b140a26840c1870b0e021c7c08883db116615a40c0806313da27442ef83290f16115c2f9822b012625340e4814105c60bfc1dd8e110b87161c4fb411188b615e40c1870b0bbe170c08881f30be625343778fcf13fa564446c45c38b860fcc4c283bb04be08ac049867118352686001857903060f542bc871f063e15a44f6499993760f844f3494d941228a43ea8a22921f1f4c1b94601921e2234300876114221dc4506490f8cc21d244fc4601911a1d847fb8a028b9b19bc2674373938227244e386ef1649000e2bc80030e0215a47a8871f00c6062404b809101db411c308400380061d4438587010af21c7c4a680ed0a124a2ca339587121e2814a8593210b9a0dcc44d8097012217cc2e788c905da24fa2e6c45b0bbe26143e983bb0b9a04448a081f313fa56445088a1d0c02568a2e6c45b0bbe278c2e685f32b4627f450e87d5140d26166d18ecd0a2e3b3a487c71f0e02519c924928b0e160dbc291815f0de2542c0c485d30122037411982fb899a0f02119c0e50e7e063c17d880b0466515a076c94d0ea2177c0768a05130a43144cc87d31302243a4ccce11132726ec4c3c58b13f12616380945b0af103b64a680030ea21c2c38085790e3e2dcc2b4806301da2f445ef89850fca062439f80af0122122425b8c84930b0e5c48f852109b605f405740ed8e3e1c04031870b06de2dcc0af87510de2177c79c8f51031202448628b7301ca0f040c780af01da24244c2858b0b1a0f845cc4985920a136c53640ed87b64c8468b80ec930316342c58a1492e31d1c7e786ef1382163450a494d8af21c044a083d5128f1c7c1d045fb8bf6337a4a0c569213903b6076893d9522136c54240ed8cb2112c3188771110621ec4218f3304f23f3c076823d0dde234c053490f8fca116c4f185cd0e821bbc4fc45cd911a1d8492f88d888b7196432f8a188007177c2bc871f0b9a186430d890f0e16000c973864d08b600044fa89fd0faa280a001c61b0c321c7c00192e6921f15e438f8701121d24e653c89258786296a46cc6011421232646489bc8b9b15e42b5857911b24d0c46c87510e161c042bc871f027615a403194790b9a27b2491c9d111670f7c4f345cd83064b9c0c085cd124639640f688b292473e44459c5cf0f1517360c192e70bbe1c7c31580031166116c12f85cd13ea170c4fe87d520b227c248bc3db0b8518063008a38921f15a481946018c66224444688430ec21a0c8718600920f162c481c58d17a523662f985790e02236448186230e021c7c2b4808b240e018c97389ed00f233dc9778fad242924165e88a7f14fa161c70849038e3e51ec9858f8f286d23662bc871f0ad239e44f648c9938a27244e38a83137d22ce09c947a82f3139c0bc40c58cc20312139c74f04e5212e11e884a843b19c410e45758aea471a110c6710441228e08a8e0490db0c84634429180aa0a42431c5771a99216e28889b690970e04718482d87c235ea3e9cdaf13751ef6512858714311e361f189ba8e77044c67b472f804a01a4094472d98be31940cb8c768e2f33d40cd8c808473323411c876c8883112c220461d8c46189c30e90188d37399453a46919bda04545dd8fc7041d1a16344868f055119f60148023004e09945ba429f8d1a0a7a153c2a71d35117e46c845f11cd184638f847d235d0a9e1538ee4828f2f7c5898bf5028e2e2a2fec6911bb517ee6d981951c8517e604585f7829614fc9a1904b03c517562bb864f27b10c161828eb68abf0e941e8454d9ed246dc8f245079dca12dc69f43059c5e065c6d0420d84c6447a0a3c25d145d02be6d38cd3032a38da047c0a3198500060478147015e052c05980010d2e1a3425840b38e1a4552057c08f015e00040a386970d1a023c283853f016617dc8dc83d518de1ccc106850926b63ea463340b3811e14fc0a585070002051c07c8e9f240e022c18294e50322412c28681e30a8615540594507811e052c2ca8001028e1a5c346808f0963003c29f93431eb21b04a4f4301848208ec7304247a8a60de20a3c001011e0c040a3871f0a124d0c7c9935b1f52120c4d985f915fe319c11487031f622c720a3c08f029600040a384b10a0e16840b9853d0d8a400c12387590729141e04781470962168441044c783de5232258c08f0002051c057923523ad02be0a585a11eb2150436280af20a5051e263808f0a7e0c0400081470bee46e41e883d50c8e1ccc25841478a7e50640458025028e1c342fc8fb0898f023c29f8001098e1d5c1ea44c7860217dc047853f02960c040008757027e412c342808b03c60464286859f20a6150c2e986651e3a565497344b99b8a066c677426f8c8a1c8423c826f22b10c06000808f06021d5c14544b18cca0a62145c28b0af10dbe34d8c9106dd0c06047814b060110a639d8da08603000418086890c8a023c99a8595001e3d64360829886df1f4c713430180021994aca42fd8b2a)) (q (ReplayFast.packedGroup 6 0x120c4d685d8803b038c4ff80030ea2038c50285790e3e007428490c928ce3d640a483670d7e1b2436f870503960ddc07483b11376057c0a940e981d2073c4cc81870711073e8169079039e28742c6827e839f2564a6083890b1a1ac40c390f513d1072e1ed89bb02a740b40a98a11143a28dc209858d09b63c2a0a9d25f10f63cccad189f681d340b4464401d8006519407190790ea228142bc871f0ad200741b386df0e0a03a40a9818313ce072c4f085a713f2280c4ec86ef1311072e0c182de82a715e438f80030ea2038c5028569003a0d9c36f94650d7e1c14074837706ae054c4dd81cb133227844c38db883970ec4896842682bf26643c691b482a7054c3c6922513a1054e1b992250c022742074c15f0226519422281cb06ea053403e8077240e0394912896326120c4406e8235114e27648308210803b519438f8153030603a40e782df048e0eec98d83d51bb21c141c8832906ca4d1c00e85d885bf0f544c28e1111662744a1a85c313f103a6a3280e882a7054c12394651bb21c141c883270652226c4cc83d5121e4d1c04b8091130a06941dd858d0b164ecc8238a1482a7055ca3286f1088a0f6c4b1916b28a60dec1ac83571b12054c1b98d1705be0c120a9c9631376054c92382d7022a109a0a9c1531a0e09041c388a713b2388464b43879a0e321c68e869d13b60e1c26f8fa6860b0f6c1b98d17248e0b5c7088de5022a162c2c840e987e6245a071c0030af203a4864946701c651941824385877a2e12182c001022615e428485230de2111438f83670dbe1c140af82d1070a0c1429083970782251c0c4873b06ea117a1c2c71f0a120d9c35f811307aa258c0c3842885a3000446f8aa915022494531809d154d038e00194650006038c074875118122f440be800114f615e4284871f124608dc4a689b481c7000ca3283850af203a48649467000615e40d185090a461bc438f84f9046e16341688947064e3d048968dd925ce109c185815f253a1cfc0c780af01c6122427042d18226068c2bc85090a461bc438f932106d60dd436f815f05a20f040c4873b08bf024430942d1846e16347a0845f205a0b445ee445f846e163481681a3219e202c5ee8bc317ae02745a543858af203a4a3390c9000651942bc85230de211142ae800112720e1425784f9046e05842c78831103a153c771818f1dda51e43408e98870b044c00089390af2142429186f1088a1c7c2ae84f9046e05841c288cd03121cec048818f015e153c40d882f0b1e136c25b8ccf14b90e1608986f126420dac1ba86df08be433c048838488bf057c222845f10161714309c36f01ba08ca2e2d20728f2036411a80a71dc63a643408eec89f3044c284871f07aa258c0c383271bb210a61bb8389886e26b2074c00328ca000c3a880e9180615e427c813b088a1c7c1c485690c260c142c5852116d230fc60983e105350c1601e8304871315e400180e90ea204ec222871f1e7200f42b48429060b2dcc903947925ce03642e28b7301161bc444d870502be0c1472b838888533ce4222871f07aa258c1ec83a7030e06142e28dd902be00f4378922506f2433c0a68077234602c46998e5708520e264b2838889f31d4409d8a7481d3000ca32874d01d2000c3a8813b0af215a427c8bd11812248c11b817d0ea22f444b989b591b232b40d78b8b05362d624b9c7510e3e253619383590f15248e3a88c0907620f642e2878b92f61e2c5ac44f98af21d4409d8613046e162c5f4858b08fe11f427c88d9193e02bc3408171124624241f08b7e92470fec16b82d909a51d3607480030ea204ec53d94650e9924161908dd9123d1d363a68a7891a71a040b8474d8af224948c1887b1e6615a432c847d0e3e184c3a683db119a234ca29837906ee044c0a6818900ee025c0488017208e3e6a469cdd906ca4862466d3411e824b9c1858e6502e11d367e786ef11a648641ac836523a9184e1ea84f9830a061c30940e980065194074427f92463bf2074c0030ea204ec22285790ad209fc074823709f22f446048bdf05a2136c6d38ee30a2e3b5227cc4f9129908de5b99479046d13e616884f90e9a23645b989090b1a0f845be474d9e821d3227cc3db09f10b4621383c30b8a2d241688b4a81d31d4409d871f07620f544b183d9074e06142e28dd901d22f446048bdf0ee2220c3fc88bf259e25ec3c5c09d17f903a61d886f10f1625340749225234605341bc40e99b923a3c72b80e912e641f23c5d2250e9b1dc443d8f3309f20f8c583878b203509fe3a8813b14f60e844929183110621ec3dd8f33119a1b7c2e585c503e64b9c1ec8b730e7e327c05789050e9a122413f48cd91a63f7c4668a7d14be027454548d394c229fc469809d152d25362c6909e89f31b54483895887432a445328a9d127a048c2c38dbe8303196436a84f90dde29ba001c003074206022c8c59115910e862bc82ff9fd64b420c0c75b0af21c7c0018701074250f2001c579000606049a185790306177c08f90648303000c2bc871f030214244a691e5136a4dfc918874b05fd26d62bc84cd134f3a441ea49a19fae50824a6c0030eb5251e29e81490e7606245b9890901221c5e0d781b70e2d248e6d985171ded225637588948e2f1c5c68c48d9a6361cec68b4823834a491c2fd478b8b1a162c590474d948e161c52245b78dd6) (q (ReplayFast.packedGroup 6 0x48c5ee83870b1a53b204ec509013a0bec1e183b1035613347a08b4915e6438c1f18fc31bdd06ae1e184cd16a902760be8fad0fc900d601a8a790af200d4003800314f6142453581ab0cca4a2c21b809d14d222242668a4f07aa520c115894506e50276462871f1f5a15ac31d8a5b013a18ac3218a72835712bc23e8236806b001c1c4800304ee15e40d58bcf2ad630143758bdd08d253d4448888d0ff21f7401a83012256117a01ac6470c862b4c01a8bfa88bf2e2426184cd16ad0c065ee858d0ad652cc8678b1111ea02ec1d28d4083570e240038579230621ec799827703561baca7a87950a120c04ab58b050f2e2df41f0829b099a2d2a0d5d183110a1e6c43d8f3311061ff45e681ab033a133409c41ab8a124a1c9458bdb0846163432f84692b4606ac260415f8b0a057a13bc003000e15e46048bd10a12133429e814916b2048c7fb88850f361e2c0d0864301462b54332871f0ad63f1ca84415f8dd61b2c79e9354800f0e242bc800702be09dc53d819f05130ec43e98939030e0614436427782be001c0018389051209dc25186eb08c22f4c5e2845f17d111862c586eb0af211845ee94f50a8e223ca9e8e4c88c30f0c36586eb0e3e15ac99f90cf09c253d444687612166118458144e197862d2c2a5914117ad128e5f386ef17b62f34602845f90ba53d213bc0030712001c0af828904ee128c48185790e3e15ac99f845f17d1128e2bc871f0ad64cfc867858b08be2f7458884618a8e356a22fce3d09461182144c64717be30245e88c070d9642cc234888317d6162414483b102fa1f948a0826327762ff2144cbd118121b2c859887b1ebe15e422f871f0ad6481c99f92ff0512384222fcc090af21c7c2b5933f219e2f4436590b310f63d7c22f828989c20f2427c415f800e0e240af8a7b061a067e5368a7914de3d7453b415f800e000c1c485790e3e15a42b592e7033e0f5c1dd854f0512057c2e1858b1c7a3b9c76d8cd909122f3a0cfc4ab219e42f4a5980770c86483c2a785c50762067c2c58b728b8b0a242e186eb0b1a53d471e8891111e2fa45e78bfb107e203441e84ff12164e52255c5c5033e0ec42a7858b16e648ac0278547095630122a7c54f180d1716144854f0b86163422f8f1107b1170e5638bc317a6028c01ec58b0079153e5ef8bd115aa2fac2a380a30b1233b2144cc0704ef2f6c5f38bcd180a163432f86ef1db9001e00183890af21c7c23e86690de609dc1c48007000615e4379830d263615e423e809105120f5c0c4810d0222063a186ca43078a29e2144d31b0cd20a2453b42e58bbe0b4a144ca4314f229ac53780a30a96151c5398cd50c860aa201ec54719d9001e00183890af21bcc334847d0e3e15a401e800704ef191c80482892a121a842f891ac800f024498d800707ae06240868b730b16057e5bf8ac913d62fa2003c579263611f438f818502be0ec4003858b033f2b241e28be8800f12bc7a0800682bf15e40af86eb08fa09dc2c58bc515922fa48c180a3110621ec44287f91e661e6c3ca819f160e06bc4a18fcf0c86183401a8be284ef15e40c2815f263619a423e84af0e3e001c4a1862d0d2e190c34786e904ee2fa45e78bfb0a8e56c213bc269232a0f6c1728f97128209da0afc09126362f9c2c5815f07ae06240868b7282bf11f438f8185263612bc00389430c862f345688bf90146104c672403d8a06108c379931b08fa1c7c6048bd1007a40247ff933f07f624fc30e8cdb121100f660386cb216622143cd8881102e2b545f5803d01461bb427f85470a620f14186403d8bd22faa003c67921b23a4c03b80d9241e053401e8b7302ae392c00388cb0d0a208c222815f20de08fc6cb8dca89f32c4c3d68b8a88c3118471e863d178513865e88beb16b2048c3ec8ff689bf31142bf8c4c89072a742be8aa288ff307c2c58a8888bf45d45b94429877a1e9a1c4c75900050e1e98d91231eee53ca1b9ca6d21fe29cc521846911061fe401a4365a50e27da182c659100a1dc2180d28717850bfe7d781d285bf16143b3428fa1d24f1213fca750b0a4d548038765231222148928247961a1ed45fb4237a23229b211ac751027508ce65293c6842307dc515857f146907de2c2858b1441073e2c28c38803b08dc68b858b08fd000e00e80030af20bfc3ad404f809e347c0d681a91a19072e9a1813a809f3824726401fa1c62f2a001c01d00065194968401d809e27fc00e804f003e2804501925f110220f43ad8579099a49fc4fa89f919c24e544fe838103ed007e02789ff003a013c83c875b27c649fc00f8fbc82e3151c6e1404f803a013c00181710eb63fac2bc41718eb648c40008a750eb615e40008bff07d64f8c4f183d511b2327c2b4828f06d6404c9848d16809f15e402781832686047a0b0c71716e5057e2fe81b5034e394a0a9c3d70776345a09cc12316a9041618580e8809f000c00e85790eb6013c29191e5099a05240a1927f07820f5439d818902c2327c074809120460374918836f051e0dd4119404f8eb64f8c93f804f07ae0eec18592e701d302bc4698c9e809f013c918875a809f15e43ad927f27c6111438f874b0ad215ac2f6885307820f5407480e5031e1cfc0578c9f0d0205c416b91a32a9247c406e84d32046510c180843b06de0a3c082804f20bd03a667b813900c6510c37440e38c42) (ReplayFast.packedGroup 6 0x3c8c726886b09c503760e78c0517d21bacad095250c1a19843728b1122560e8c5ee40af8cf202bc5388be10daa2fc437584870b16255c4ad85471e46393406e888110f620f47998fdd09c5037689291a722a62fb41d884290a6612845a740af815e03748668a6e81bb45f454d40af82be45f45f3409d827629ec5f58c09180e1b54040887b1fc2074c5fa4081972e44948d38ad517fa1f9437f817c80e31baca99401f800615c43ac807118122fcc00f8c0080e31d6409d807101022fbc53882fb0c622f8445e901a810309fc16f925f10f63ccca908a6e80e304ec53d8c030c622fac5fa82ff0e0d007e8c88be8800f1c84a7b400380061034003801f0af24ca49458a030ea61d4450080710e0e2204406893313f1007e001857926524a2c00180070af22814994840d003e0204281809d145228f450e821b1265027604e888f111a20343b090e3141224cc507409d846e27e2040c081142228a451e8a391266203c40887f910ea22fc7b68a1d0bbe51b2040c89500e21c1c441888110f61fe44068f3304ee02043de80af12663f7c50d408188b602743a0401f8006001c2bc801f140a4ca4206875914060204441887b0ff23ccc13b845b01ba22cc07487410dde3cc44ea40e98f7a27d445f89f681bb116c3a38fcf0f7a1bbc057409d912222343fc87610102284450e88bf147102060388706803f000c9948579051215e40c1801f0102001c44a8003081a02745148a3d1392151c499858b1c9a202479988030e8a069c8af409d800e007c040809d0eb502be50488bf1429020600f8003265215e4003840d142602041448a2a810328fc3678a4129aa24ca00fc759000e280c0018007140a4ca42bc90c9030615e42b4857900e21c7c99483271ea237641ac86c9274a1084392807b00fe21ec00b801f1e66116c8d483db12e101c6318863d141900d61088035139500763a086a32a61001e001857926524a2c0038183023d001e00385790ea21d4c00193290ad615a4ad4801d00e217b420c807b00fe117490390bd003e03740ab8155010203a41ea83c125aa2dcc64f836f031e1b4c737877e81030f5c1dd8153010229d2038c0070ea61d440a0401d90a600ba003c579039601c400193290af2001c00e875b1b5e29ec281928b033d01c62bc818300064ca42bc8007003a0a2453d875b0a0606ac0cf4007803a000c37887590af24ca4864823514f604146d7800701d20f5401793290af210342b585ed083201ec03f843d240e005c00f80af031e2dcc3bf82cf1e72149c038863114c2141487d40e98bda4f7420f4007a652432411a8daf0eb210341eb8007005e0584040d2e70bda106403d808108ba0c4c074400787ae431402e871f000d041600193290af2432411a801d020a0c341738938820b15e400e8003020a15a42bc82e7005e4ca486482350e3e15ac0c28181074e0e946ec8f5106f21b7c0a6807f084106060c290c9046a29ec38f875906020c9c9a0835907b60b4460e818107410c0626784d10c3219dc98d8e9312d50b9e38f86ff079215a40c28421229a2412082c5790ad2007400193290af2432411a871f0eb21034173830107b2058497383271e8227b408243018e3e3c42173c5790e3e3c4401742cf927a2aa20b0caa914c62a6456b82ce803b15e400e80032652140c38f81a30ad60c0417385ed0832107c03d807f240e42f400f8153267e4f741fd83d502c10b9e001801d0af215ac38f82e70c8e098c3eb42e78af215ac2b493290a061c7c3ac81a325ce0d94335826929661a5c321842100f642f42558fc905ce0d9e1ba854086cb4b9c2bc85692652140c38f87590346433c14484aa860315e42b493290a061c7c3ac81a324560c04968920f0a8201fc03b8421240e42f437f84aa85f7162c5f0416182c22422017c12d025e00bc17d401d800600742bc9329081a30045e78c090eb619648648be90dde162c3a088910ff222fc13b8bdc839f073c26f41f7989215fc620401d803a1d6a00fc1132516053200ec01f000615e499490c9003a300c5c2838517ca0f842c58f44803b15e499490c903ee10341b285790e3e4ca40d185690ad617b420c841f00f6117436f8017217a3c441b383d500390d963188bd10fca2e2c7fb81db11062c4c3fc88bf17be11f4a0541f78af21c7c0fb43018bda483c17dc07f0831007e00f875a85131feca85401f800615e499481a321920a24601801f17ca21ec3778f330f2a0a2e3cb8b0c851315e499490c9081a18c4144945b00ba0a2c5a482cf17890a2e99481a3081a1b2436f9531274a1084441887b00f61fe47998017117e569c5e9428997a2438c44187f9117e2f7c13bc47d0b9907de968805d000f3c449ef92030e21000e00387530005001e00180070af207dc3ac8a050516280c13b89f521c621ec7998a01137627dc37594f484ef12bc284836483ef15e40038003140a280c3ac809d03ee27d44fc90e310f63ccc11bcfdf13ed07dea1a89f5112a438c43d8f3313a2531c0c188b2813b1d6404e81f7046e22343b090e3137a1634503423793f2162c7ef89be83ef22544fa90e3222627da04ec759132622544fa86d50c7a459c3c68999112e274201ac1f7138215f44e14007800e0a2c09d400780060e2400380350af202740d5c2890619027604e8c0905f60ec42668f410a9a109c5ab8b112012)))) (q (q (ReplayFast.packedGroup 6 0x249c32b8bf903c62ff210dc03d039601bc000805d000615dc2b9871b03df1cd439c814b063e15041a882752652412ca4f85cf2279078e3758f59089213f41ed93f12771073e3aa80028397000c01e87550eae00041e588f7277e07cc4138765124e203441e88930396073c0f1820922422fdca8d8bfc83c700041e58807277e209c406883d039620a43dd88f703e614fc7dc8ac917ca095c32080a30b220a0a0e7c53f17cd072e0e593951c6a0e0408e891e83972ffc8c88c0682cb2c2412e8bef08162b2c2648164807b000c3a7803c83571bac5004171a31a0964423403d807a1d5c00141699fce4ccc9b4403d800600f42b9818c807b000c2bb8573007a28143aa89f5137627fc4fd8a010cb21614174403d800615dc2b9803d0eaa2f445e38a6b17962f3404ac65900e100f600185770ae606ac39887350b321d5439c81cb14e22fbc5f8803d02d22d3c968812302e22f840f18bd5012a16346df41718b1605c20b4c26322421bfc1ed919317d900f69998acb014600f410d8168807b2fc45f78a7125ce00f45f081cf0a8210e45ea80950b1a33a20e7d22b123e0dac4ca8f4883971ce439a8731039611b40e78a7514ee1964246882514da29bc0f1c4390e3613447cf924729360b5c2bd41cf8b0a3cdc3b2889323120844a938797161d072e99981cf14ea29dc0f1848d1c8e29b421c854103de072c10dcfe726d107be915891f06d623320e7c46d0b0a3cdc3b2889323120844a93834b03de073c7a8850b26d108467a08b0c83df0fbc1a583db13ad078e32c863308da1c547f48f550d5a1bac414884914961e5c12c8a5683a701e412587c0839f2fe4568876316a9072e5398a430ec6296a0d5c0030aee15cc39887350e722fd4999875504e61c6c23693bf180e20a44138f412742203441e8b1317fa520432e8beb1ec226543d88063133d067e47d84030a5d057e28a847e81d32fac2c48bde81bb03d485e40038b32000a065c6312abd007e5358ff514d9000e001801f019615c44fd40cb803e280c065801f000615c406e80e92af627dc3188155914a2522074d31903190376065801f27820fc44dd957b13ee18c42c189488197007c501801f000615c4074850102aa057c3ad819f0a02057c06e917d13f210cc84b89bb01963d64224814b15fe265ca3f82dd03de0dea0aac003003e03a40af8154833f28044fb8581225105568be89f914021baca58815482bf1d640af816193fe44044fb415fa2fa458c4fc41558a7e26ea082d17d13f103a600f8a0481bb1614a67912913dd02362c0846f210902064e78f4b13c9007e0018571003e02040468bf301ba1b54394887b1ebe03a40828a7081d32e0466893e31611020600f80030ae203a40408155020a29e20aac3f114f1041608f83f7089103a6001857103460634046d27f003d020600f927f0ea61404040887b1fc222942b04081a4be0e148c1401f800615c400f808d17e5007e0468081003e000c2b880e902aa45940af888d1fde04120afcbdd14f216040cf900a82ab16148b2912b22e61d94449918b2b462e8a082d4cd17b903a6074801f011a14fc53c40e9811a02040d1858522e61d9444991890f2e2c42046c081003e000c2b8808d020a057c36a80e901ba1ca443d8f3317e21bac0b08154833f0f6c2244161a9ea2f52074c0030ae20204046815f003e04140b080e8831f05240f140e98ae203a20b0cbf10dd62f542c694f51c7a22341e185330ec22d3c37f83ec82bf000c00f8081011a04142b8815702be063c0b086eb22222df4444844907e62c120c7cdaf10ce29b20b0cbdb0c162e1a0afc15702be14fc0b0888d0ec244948a991a714e6296c0c0c6ff0619058637595b914d9057e0ab853f14ed055e0d1858502be3dc480392c9161e054e3cb8b86820b007c8b28002813b43b4a54408d8102007c00185710eb2023404e810502a605565c08a711112050458441538eb202340a9800100ba052c1c7831f045a3e620a9c581015d041607485810a7e02be8b28a6c813b000c2b8801f01021d6404680af013a03740828aa1176a2224599814187e61122082c30507b61124538409d8ece0e14433809c815f000c2b8801f01021d6404680af01d314fc53840af8e42000c2b8801f01021d640468767015e0ec41e283c3159e2d4c53a83211f5a3aec0bf8996815f219c8b2853f151902768b28bd8811b02340578585013902be057809d97de1b5404e40dd877a2e02057cf7105be2e12046c08d0b0a16348b28bd4811b023405783c3169e0b7c5a940af8346158c1cf887b0f2e3ccc8c48b08811b1c840d1805d06423eb4286808d07624ccc13a89971316022c5b9922b069e3e642f989130b9e3f4a046c1a30ac651943cb85df17de0c1404683db2242102a04ec6310cb2430c5c0408d8cb23f62040cc09003e000c2b8808d17ea301c36a808110f63f8404e8a7b015e2f7c2388f5909fa1592057c75b212e032c2fb409d980e1b54040887b1fc21d6c0d193c517be0634334909708e6191439089431526207c923947d11d226542de86a0811b007c001857117ea1d6460186310e0e21ec04e8a7b000214fc0a5838f17163e8c1ed808c813b1d6460186310e0e21ec7f093c522ca2f7a00fc0030ae204ec00f875b013a02bc5f98679090e037455685b711d6239c54e84830a02151c36795a10eba) (ReplayFast.packedGroup 6 0x102202bc00d0aad0156006899080a700344c64051801a262a019c00d00650096006808280470eb446140198c6a0bc2006c00d0e9e006405889548033006402880570046115200cc01912fa01547ef88910ffa014402b80530046161c1b988a90002017400684d101621d5405e8191079610ac9048529051a252a00cc05100ae008c26880b1004a01a4033806b00da23bc00c800d0046009402b80510eaa23940c88547085506460588f86801b014402b802309a202c401288a900d2019c035806d001a3f2c09d88d5119e23b439588ee801b0034454802511c2000405883f7027502c602b80530a8200940c880b1119e008c02b80510b2a0512058d13b0047065401185a32705008e0ca81d7001a22a4034806700d601b4000805d05fa37f424183a5004613ec904845f0275008e2cc80231152019c02b805120c602c424442fd801a22a4033806d0306047c1a793350a12164c7a684fa83af01a40339410832b00944634055801a259a012c02505fa44ec02b81a300ce008c0eb80b10e5e168c0ca402585fa015c02881a3004a008c02a8afd0315015602b82fd0db20144745805300aa15041f589a90b0a18444ce43eb80ae0bf489d805500a60fac2cd8dff1e3614ac70343eb80aa015c0288053009e37442928527035a342a17ec06900ce0094011847f01620fac21f82fc87d7015c02980550a820ffc1f58023004a068c0c4447f8346008c012818b034601a4033857103c2014c0288d3c80ab11fc251806900ae0154029806d206e4cd4362855b0bb61c3c1bd43ff83460ffa251c1a3212111fe23f843f80d2019c21f447f80d2009409488a90046014c02880670162165482243ff8032266c2c489a8801b00343a9847f0e4622a4034806700ae014c0f085a10a8204ea006c8a9001a008c012818b0ea611fc39184a6801b015c0299057001a1d4c23f8723115204ec463400d894601440298d3d0ad60ffc00642fd82520652006c06700ae008c029857101621cbc0ca82fd0019065645480250046068c0c4805100a6322c1198b73032a0e9469144a7827606464548001004a008c29f84cd0321128e3a9897c894306a468d44898e5e32ca241c06900ce0094011805100a601ac036818b1b0a37f223fc75712e911be225906e88c319647ea445f8b3e0d3a22ec6eb0d6d0fde02a805307ee474a22dcd8d11210fae1f5832720a9115626889508893192ca4444338cca17720a2c14520ed03465448a7d01a22a2a124d02d1ff6092433787b32366006c28685550d51078e8168ffb04920d3c0a1886903c510a69f3914087a7017419286c68597194c9254219873208641ea85990b3a1654167805300ae40ac0cf89a484331d4c3a8935b07321c7c6028c0116ae25d45c48719062e4f8c588821908fa3d347a78673206a13f42888be901a60f6c3768547171e42c463a8bfb08520f4a10cd3e316222e2410c8bcf266a11545f492bd0fbe19b4a4385d684332f749f18b110cba2e2412e871912de18cc26d84690cda48c4a5383db14f2219405d87e10fbe40bc3e287fd10860b14424883d0c2e0b2c25e868305ea16a41c1821888530bec74b439987820e6450144218cc21d221fcd21513d90e661e0839907f1107e32d846909b612fa1a5c58d0cbe02ec1a54403895e035c47a43f9878227621a0c48906810fc650289fb0ace279a154c2a92a110fb631e9050879f112c91c43c5995e4c1451a8583143d0e8e00089d0874306f4850439f80c650621ccc3b713cd0e2619d89d8870f191c33e43738d5e3442178c25905e20b121b7c00113b10d961d2939c842f085c6dd851708550d661ef8a0486a3154c388434f80a642521a3c3590dbe172c95c9453068e0fe21a5c4bf0ffa5702190c6cb0dd65302167c08f0b4901be000806f063e414a001c7390b2a000a0fbc2cf03ee2aaa182c89514561bb451f430183e6244217fc3e90f450bee132916885d31b2c94842e78b06161461842dd8506391a158c63f0731007e00f8a7083af418c0eb90b8820b281408289fa82c328140b089fa85070a0c17d8bf483ef0ac40fb42d18b2a023a167c2b11532162c2be8aa0856316142c58c34850716142bf8bea81d3241c074415f8d56057c35585150afa1614543427f8c8e3e3a010cbc715962d3c0108bec84ef1bfc5b4423787c62c220f1c66f22324a1c21c91b10a1a263a0e5c58503963d520e7c3e31605072e3b2889307dd05964cb8fac82830cd4440408f80061d3c01ec0030eae072c001857313f6072c01e80030aee15cc000808f00de3d640a584490282142c2a083db0eaa2fd45e38bef17022fc48468bed27ba10e40b28bd4811f000418f87550a7e0fa41e5949b25ce434c1858bc717e22b2c2058be10a8e023a0e5c0030e9e000c3ab81cb03c6073c4ff80030aee072c4fa8659007a072c236882513f21664500848d135e27da10dc00b1edd07be2ef902c83c728140e5c0030e9e00f400080030aee15cc38d81cb03c619441e785990eaa1d5c5e891f500de3d64224831f0282143428583db1d764f74019826510be0ac417791a3241e36b42c089af094d078e01e800100ba000c2bb85730e36078c0f7806e83c7072c01e80030aee1d5c5e88bcb232214fc5e241cb807a072c0378001000615dc2b9871b043619441e787551eb20c7c285827527ba07cc037814b0962)) (q (ReplayFast.packedGroup 6 0x16b401d831705fa09c436d846d0a0246847ab892d04e6146424580e7067e113c45c87690eea029404392f0873b0794a158f5f1fc2284c55a861527090d0e1ce861515b60d0a1cec39d0687079441c91710f9e0c5c50983b506850e760f28f5f156a50ac50942fd940a07945e8876315a907f65e881e51ef6210440884130a023d5c50241e596ba07947bd942b107107965ae81e510524efa0f2c5ab04fa18e4209846d125624bc41f87f922e2122c8d0823b01ce11340fe81e50f521da413982e7a85620220fec4130c721fe48d0846d0916039c0fe85ab04fa24ac49785a719f619ec25a906f04e62b6c40442738a02104c496815d0a3107f631c841308da24ac4978f550cc6436cad58829104e1d9411d844f0ff22034442848b234224b4073815d0ed21ea40f2867b04e644945bc41e583ca18240fe42ada7a24e2a0e9c26327664ccc0e9820e844711cc4a1420389723bba0a4c11f13a102b60c380b08107087c03acd91036e5602038c577029e1d54243839d00e20b9c10194cb0f4a01d428a800102be4b443b94075840601d42cf84f524121af42bb87a52996053c29e8f59029201cc999920523dd01d610192090d7e15dc3d294cb05ce053c3aa8487073a194416782fd0aa2155485680ad004a118c29f814b00ea412c96286f9274e4aa411182ad01060dea231c487073a1d542bb82e70406532c90486bf0cf20b3c0a782fd0f4a15442aa86510aee42b405680251fce063403992c5109a044c1bd92210f990bf63d280710cf2194483a90730a2a00041cd93331e82083c188934e8407194438d820305fa31bc39990a285fb080c1e6814f07360bf410183cd0762121c1ce807109ee18841e683b108c6167c02d89d113ee279c72f89fa88c715dc32884a90e6602b473d439b8002063217ec203079a0ec40a78487073a01c40c680011602118c7a189d084070f341d882e70aee053c243839d00e2194438d84770ade53949ad873325a2144417d839b093e13c410182fd1f0a133c1fd84fb137627444c089611eb627a2271cd3d1375080e101935c893f0bec282439b88ee15dc2b7851126b60bec32885752712138a173c577029e1d5432882e708ee127c2b794e5079a168c9c491510d8a14442ba8189015a07040ee872685cf15dc0a78755090e0e74038839b24121e942d185a105ce13e428acb010a2913e635e8f5909f1145632c83050e8222347f785151462421450d45158a4a277424689de85cf0e6c2d085a3029e4b4c2bb87a524121d54243839d00e2000417386eb09f2057ca93888d1fde1454a96865900025334a998a5e8a2b54b45b68b670a8e3fe227cc6bd001e14ec0a192b303c202b425642e780022d545f882e72a590e6e1e6814f09f20ec43aa8487073a01c428a8533076200042a786eb0cb20e6ca998a688a9f00045a1856714b514ce0008b4f0dd619645c08a710a5f0c5ca83451580022d545f8852905ce1452294ca7707c22e1a28ac3ef111a1f742618b8685cf0b9c54744f9879a0ec40a78755090e0e74038851507b613e41f792bf1462160450d44f987b613e44e883f309ed1496ad689fc8a2b053c3aa848700e2168428a8b01078a3d640a581dd03be16ca28ac5a1079a15dc0a78487073a01c477f88b31332274491283cd1166274491a88211e85141605584e385464d7401944639eb6279a1cec39d171615dc038839d08c6281433c814f00020f34131933325a222648f78bf514f62f7c05680ab0b06062c0898773079a3d041938f8103c20dec8d183571fc9118e5c583cd29950e761ce814f16b10e765028755073a3e141988001076a138c1cb83fb266a4b440918c59180e2c4c5f586ed08c50e760388a05066200041da83170a0a138c1ce450580e228141988001076a0c5c12f822b1d2a19c423c902507b60e761ce87e30eca4422271c397099d01c6271807089f717b466e80ab07d61b1c288818889c711cc38d86510baa02b4271866f102513e644687dd13ce21944ec44f787e226ea271c577029e1e9427c84e309ee281227cc71b04c620da271c5770f4a053c3aa871b248a138c27bc00110c5138e4f389d113b20f7c18b8a01289627f224fd511189d01c60388b49029f0f4c24f407197a21964328814f079a098c3aa87ab1f722f1c5e6807114d5053e0a789f5076a2dea0a7cbd1029e1d545e6414f8662196437589f516f6000418b950714d500561b4801481b7036c0a7868126ed13865f7858514e9137e0348f10899f24fc8368a7a899309841949447055913062a982ce897f052ca1941e3887209240f1854082c305845014249887209221fec55302d60ff225ec7ed07a716642ce8595059d05e66a48178821f043c86a400d801a0f4a167c00d059d000e006800285f7003417d4165801a059201ec00d0079023e006808e85a3003416844b1801a338a255c00d2265129e006937c894700347804489801a21a2241c00d0b6911fe006863a826f003409b445f801a4b2a22ac00d10d910fe0068ae2885b0034633442b801a26ca092c00d02491026006842c87ff00345ba43f7801a2cda1f5c00d15fd0dce0068aa4869f003454a4325801a265217ec00d13a50a36006885a83af00344d84195801a21f20c8c00d09ed02f60068324816300344374083801a26aa036c00d260101ae00689a280d300344cb4067801a) (q (ReplayFast.packedGroup 6 0x27d44fe89ff003a0024aea43679bd637cc6b6891f07110d866f9827b1946125c0c189bb260634f219fcde71be6029413d8ca308ca01dc24b8dd7241e2052052cdf31a1e379c1cb8187014a375c1b089cd25be2052052c0df263a4cdc6b68ca3033602143e380a51bc21de43f383c706620cfc9558ddc86c3061c6f98deb06c24c7499b8d6d123e328c19d819b13b10d866eb89cd1be620540cc8ca325fe119215ec3e706d2274415e8de08697379c68780df009600e46f980f722924ce46f5815b067608f4893876b087a117c703844b088e380c24d8dfa84774e5c1ec8427182e3f9c20c41c39da237cc0d88d3e8097012c68040e79cd23b947788ee91be6335c07384e50476070a159c64705650d1e5fe8bf521b62f42016c59705a1009e013802d031d00f601e856e8687052c7d1800086730ce41a185850b162b7a1a1caeb0afe2b9219cca4d149215f45234313881227da181c01f14f10aae02e88f10555035606a866910f10bf67448ea3057a3512179c71910650bbe2c88be484331d3c10c421f843e32ca173c9792a110a761e4845481930fcc064427d863e09f2149c73d099d094e000893884a31c842bd41c9839242ea124cffb087209241b3424b87ce1372122c0f910b108be4bc889a81f70a4c07d40bd817a003475d8068838745dc40040eb8d8214f2070c0f10386428203cc079224d01f61258ddd04e209146f082511bd60a746f9833904a6383403e808b241e35b4641815b01c2380c1288deb0496377414e8df30672094c24e8ca91ba62d42070c44d045e03840758d0f1bae06fc975407381ee01ca16dcfed0625032e2df89fe803b27dc06282db003a280c5028ff513f500760628a0313ee0bcc00e885d0dd64afca7a89bb030622cc17788ad13a1007650082db140a0b6c062867902c200744fb8ea50c660b9c54182ef21c63f7c2ef888313f21fe43f7840d0e3e14242a9834713f9007606289f71d4a224444687f91fde1d8487180cb003a142438f8633129e1fbc51b840d0aa617cc1a340cba99a28ca00ec88d0ec2224442187fd003a03144fb84690cb63a94319868321c6177c51485870976108c1e985db045210aa00ec0c5140627dc06289bb05e619e416d80cb0aa616342348ea5003a0582179c2db1409032e4dd89f705b60bd406284691d4a28141a589d101960bcc51440cb9d4a27dc16d8a0508d2196c17e88910ffa210c25d80cb0846177c21242fda03627e217ac58d0b1228aa179c4691fbe0d2c44891eb13a1007632d82f31106224400e42f38cb61ff425d842325150b6e1e982da85df18cc4d090e285db55a48c042db85b61d4450042db93ee031416d8633140605544fd42e7818a280a16dc9f7018a1b3c75282db08d2196c319935b140642cc44187f9108622fc24786830d0e103404d85df05de27f491893f529320b9c7c985090c3610fc4b185c917764aaa173c0d313f210ec2a384531e410b6e2f086cd08d23c12062c755140203144fb83d30f4a0b9a062c0c513ee0b6c37182e7a7fe27f216dc7551401031639c8ea513ee1d541d8874f0e36281406285810b0e16344fd89f9137610ac2848da4818b280450286eb08d218cc7ee84611122031442188ad2abd03162df89d1239a03144f3403d8b2600f2064c67104563cc425f82ed086e03241f5427d9e22489479884bf0016101c99d42738e9e2812111c511006507f61ee84710b0613a435986a50d5a1ad49f64125a6b204920a6c18708a900f62cd803c826f0c0c12f94fa8077157401d805f8736281201dca05000e1d5c2d5803b000e04dc9ba800100bd04de00387210076098c54980010eae017e0be805e81034ccc107405f981229ec8978bde808300f42d2400780762d640038041180618bc2808a051812000409183c321ca43ec53d8885081a17bc3cd819d17be07441688ebe80831d54020400780821d5456a800716b2020409182db0616445c1ec805f285d02064e88a3b14822d1c09b80808083300c01d848716b2001c020814c83cb0f4c6d5414d8c5e14045898c0912f62814603897702fa197400081230bc243442088e6314f6417417a82f30bde4f8209bc7bf11c502769688d94808328140038b59007616ac09a8c03180e01c42f091f315a9001e01d80070c9e010411182690e3619c409b862b08f211d4338826907ce08ac58a933c810f48949b88093201a002ca02941506c20532020c0871715001e5ac80870a0200ec0038bbd178218bc0f2865313e6446c09190e521f60104442840d08e21e6c5d284e7013907965e081fd1585001e5ac85ab04fa00ec0038c090c6e07942808273143e048c87283c321f622044428041081a20343cd84670a3606840ce8fd30a8a026c0e8808f1ac109ce23881f883cb302431b800716b207f40f28adc83fb22b444e41e5a7d21d9444281e483f33d041d8804083cb43940404007800e00ea043c03b03ca28140008a6715560c5c1da8699010e293443d908700e22aba0f2c3970aba068c0c640879fc23d7ca0f938480772f4420985010076079404389f305ce3d5a043cbd1082611b428082fd03ca1b6c13181fd1052209c3b2883f101a22148b880870a3e0cfc4ae81f9148107f69df8bd083f30f3432893ba807707f40f283430b5e0e74404803b1426021e2808f5680770e7440487f503fa0d0c2d781e503f2) (ReplayFast.packedGroup 6 0x409a05fc0bf1b3e332c0cd8eb4817f000480280d9049202fc33c875701521b4c74d8ee51a7e3ba411e804908dd02fe12480d90eb61e9402291c30426212c073841d047602140248445114608e46e6877d056e02fc88b83fb03660c9c2c283ad08160024056837503e1039600081e101fe03c406c939700f201b406f938b0b4216743a792d3200a0394124923112c602a41018e9b19ae3b9469f8ee90da608f402484b708960d04032813d1db1039e6628ceb19e2339c97140e5934e02a475a40d1823640da053c751014d02a621380590781029e3aa812f01be16848ea80010b3a40143ac85a12716037c0f0939700f201b408a89790de203fc07880d908360394073812903ea4ccc0c68485041e0c9c73a80a90bbe1c0403e83250a4618ac32a805912c60de495790a9028a029c77d8f291ab206dc06840a78882029c0b1815d27f502a600080792666083c2ce85a1272e401420d80e50eb225e43788445043a148c013818b18de195413881ff01524fec7608d3b1d7a332c76284b7009205741a040a9888a039411d8049049202a40538f208493058c0ad8dc08477356467e85171a9502a60728239014e1ddc7878d59015233aa0ffc0e51d8e39046f18f2d1e2a3c9c4c181fe843b00040c683270b3a16848a8815f06f212e44b18c1683eb00049c580df03c24e5c03c806d022a04a407880ff0b4216740739005083625e40fa945328c615bc10e9151228e0de43c98963084e305a10ec02701c507d6380806303ea14246d2834e83eb454421d933d236202b41a783fb0d8a0de2094c0010b3a168431081291f261e842b786c528c617441bd41298c46186400080792666083c157823a81cf0004802841b01ca19bc82384af000240144bc84d318de4ac431483eb2666323c107806702260abc4f683d9084e111415380e6822b03fc000811512f21b7c32580630b3a522499984a6822b000407f93970b3a12b4802841c81bf000403c839501be08740f080ff272e01b40948001266604541d38979272e16743aa8dd907b2019c7c491148253000410e80df00f20e549c581e101fe03c49cb806d00024ccc08a83a507520e5c3ac80790e0a1d442ce92350eaa4d1c1ec82af28864aec823812903ea0db4124803b97fa00ec5fa4249895a0c0c1f182339bee3bfc0d98d42825312b4000823304f604a4582858d0b062fd2119c4ad1e2a390458d421d81be000403c8395022a0e941d38705032a542c1148870825329645288a531506295208ac75507a9037e969800112f201e41ca81e101fe4e5c036938b022a0d8c06f859d09321c343aa8dd903120f043c79115182d037e000938b00f20e549cb806d03c21c2c07f80df0b3a1d5402c8427054d037e7a080f101fe04541b4836b25a600043ac93970b3a1c343aa8059200a109c10e812924d6037a094c1d509a204a210ed22f0bb104a60cf82ef0966308208ac001022a3d244bc84990b3a01ac90241158e0a00042f6939725a61c2c4bc875900f2018c08a8189086a1c342ce87550f1e106415380de822b04549a0896b21fa538206fcabd182d02060c683550122344a002d34100b203dc131872101164ce43c39317229207040e281e1272e05d42ce85a3200a2a7c040818b004e0b2c831815f1d8e3ab411e8d5d06963ca40a28f1f01be0012040c653010250fc2354081816240da02cc11525062eec1198059010206140c381830e420f4c38687030aa615642b79323053a1b148354081a01e4a0c1318d7500b208cca4b85530102151454f825107a6167c78a8347178a2f1c8be8bce81032a7c11980590aa60b7202cc12904c64a0c08a9311075e08740e0823300b20e3c0404059843a098c941811502524c441d781c1272e08cc3908dd900b22eec6f6913701e2134c058903903d2177210ec059059d04a602c8233043a04a4167421d822a4a9c890821d225904a60e08128843b1a441279452825304a498e891e825304549418bbb0252020603c808082530f4c1ab8f93075645441bd405980b208cc6f69283022a1764a32835680b30454131823325060af436283af07d21c841199283022a098ca798d750e020af43628063075e1c2c02c8201123e02c428982492ad204a202cc72104664a0c08a824f04c653cc6ba8a9f0b46023c38082bd0d8a1c2c6f683570d22177402c821d06f64abc0858cb313b226ec4e88a05050a261c166cdc506763b1a15ec24f0e423eb41fc42a197e21d7c5f6427b9806148427041f78a4207da058c187016215a49ad4233953e098ca7982510eb503e60488d3c814b4f1c6b78cf3035208ca03ec18d0a263d42004c07d014a0b5c004407d80fa02960c38185254e4d6c019407d830637cc05280f91ada01f474f8ca3033626ec1b391311a7901f605280f9030637cc63082a11bae4e2c07e817306ce09ec03e8ca2854303e40c181d1102a138a07cc0a51be6318415e827b19463a7c07c807d85423a74166833f01f201f4188433f9d3e31843329020857b4c740c184e2814b379c15e833f06c2029215ecde71a1e0e2419f82bd06cd0e261c4818502590e260c3818505390cfe6f9818304f6328c1a58dd7067e061c0c2829d25a220521a5d31d069635b2004c1831be631849238ca3001209ee0cd81991ada4c746eb40099be6379c0c18c61248e328c13d83ad139a35d494194f31bda))))) (q (q (q (ReplayFast.packedGroup 6 0x29ac37f89bb14860c345cb88830ff21eec0508a4f2a7e3d9453a40a1803629c402e80c080db006c53880a10dbe01b405780c1851a3d42057c6df14b6006c538871f009a0e644dd83d5024650f40f2406d9376293c36f806d14f6296c00d8a71009a29e436a804914d61dbc09182531106220443d87bb101a1f447af88a114d2542c537916f081a17fc53a953f148621dc1758194814301b453d8a5b003629c40268a790daa01245358a77008a1bac8598883110221ec442883d1e661e6c1c180af149e19846f787410526061409689bb0246094c0d081e5033a02840e881d90f3e20bc2c784af219e000c67e8c5d058223e2057c04d14f21b54036801b14e201145378a5b13761534091825303ca1e5c1ea406da7c6006c5388a5b009a29e436a804914d6293c1e987530ea242cc9ad8a751106210c036923d1e9e0f6c53688d7156602b41d28cf9148501b6024804d14f229ac36a90b3110229dc3898a6f01a6044427f86ed18fa0cd200dc04914d6013453c90e300360124535887b1fc222947aa401b809229ac236804d14f218f43898a7b00da293c33080af14d2133c12e801b148622ac863887f1055006e024804d14f202bc534806d149e29ac31e84cf265a296c53d8661024229bc2ae84290036007a057c04914d6013453c89bb015e0fb2036c04914d611b40268a790c7a07e403640af8302094a036c04d0fa6013453c8a7b009229ac31e88b514da1b54458900d14dd01360248a6b018220d40368a731ef61d547d0804c80db02bc25e89bb00da02bc3aa8a770d9e03040618a710a02203452d81230a36151406f859d011d037e03680af01861b8c3248049239a05a206cc17301bd02be036818d0dc61c6c2b985090bda02bc7c940c38dc6542a060c0c3018229ca061c04d009229ac20988270fee01b445f8a6d0f224efc53840c1809229ac0608a710a02209c9dc40c18dc601b438d85730a123e4c9ad80af813210b2036c04914d626ec38d8a6f09fe1d5453b81110dda01b43a7857314f61d5c53a90b514e6192437187a52ae61ee44478fd11fbe29b423e90af015e144433b82a8815f0ec452784cf2a7e0f34521406d8eaa29dc0888a6f009229ac538806d1eaa436c4138a730113203441e957080db1d3c16e4049809229ec93f804914f64f8c527806d14f202243a98a750c621d4453b8a6d0cda48c41ed830f02aa29c499a8a6f02221bb41744089809229ec042c4e721be4fbc239808907a61292024c06d14f21b540248a710f1229bc0579101091a29d43ac8a7680db1d5453b874f14f601240368a71091a02ba036c75514ee193c0248a7114de01b4371875714ea5484ab9888e80db1d5408880490e7a0b7453b8a731ff201363ab8a7480934cd4024804d14da0196030886280934cd4537873d14f21b5402487590089018699a806080934cd453780650092161c0308a6c809329e439e86d5009101960328a790e7a1b5499a8a6f00da29b42c3804880db15c438f866709ce4acc2359047095a1e1c97580ef0b4a088402b406594f21cf436a9335008a29ba026ca6f0b0e1bbc327875514ee0444367875714ea3fe4a938a73111e1b8c40b883d28b2457c9ca86f70482110c4dd404b9102223c886404594ee151c53d8a79219a29c43778523009a012c2c38a6d00c229ac85982d31102177c40680450eb5018623e871f0ae2192c81b901f0cce139c254935b0116046c20b924b07ee018413392ea809b29dc2a38a730c6e152c89282e914d622047d0880d14ea0c24499404b809229ec377852314f21d6453b90cd14e2012c499840d0fe229ac08882e5008b13fc28c8e35081a53f402e804514b5012e404880d1e662204886404994f629e453a86932035011609189ba80731a7c73840378b0616145ef40118002167407280a703c24e5c03c806d01be4e2c01c8ec725a603640e88001288216742d08f290896058c67780371d5a08f40788d5d00921db43e485bb0ef6021407f8203200a039c77f82bf052a004417c8921018219e47968271036212bc0a2875b23860f44705933b0a72530a01cc0010b3a16840f080ff01e2036406f938b008a4b4c0258db11df63ae46a18ef91d4200e40ad8049047a030a025c0012716037c9cb807900da078406c80f101fe029c2d0859d008a4b4c025852312f202a40898107049201940db8d351ab2322467e8d57047a00dc061804d215225b448d8d2d0a721bd419e920d1abe22bc69440c38896048c3b540658002019467e812314b50196083800100ca3a9c15f8a4f04560b8a032c0490492000425b8115198a326c675823d0072112c061806511ba296a08ac4b7009225e401b93250efa1e043c1877b1d861fa43f5858f0aba0634902818b072e3d241d38377022a3aac75783cf0ba239d463782a50325045615f83e4820f367c7608d3b19963b14746819b096e112c0ae82bf1d6a373473a823f0462064c1528ec91cfe131c2e093868153472c1bc404b8002466402580a9017f06dc0da8d0e8153000452d811115d1012e0258db11bee3bec75c8d431df235a47508039020e06cc293844b047a4302022c00101ca029c0f0939700f201b406f938b000216742d080ff01e201e49cb92d3200a039c05f80450eae02a428340458eb61e9402291c3083a084c4519225222e163434d40e7874a157c1fd825f0ce2) (ReplayFast.packedGroup 6 0x210c41f888f029e1d5405880e595a2234450040b189fe20f440b880d00ba0cc4a0d8547272a17a47b695752076108c2f5956f048218cc4af876b1e62039418c403f8eae27fc3ab803f170a0064601875517fe1bac1e980b100360f840888b53062e0ed436892c70ace1ae45ec8bef09fa3d32088c0b100361d5c01f8b850032300c0a78acf077223442b38be5099a2fba058c757007e2e1400c8c030eaa2ffc3758001023e053c2668acf17de0ee48fe808d161a002c5ec403f8eae02c401f87570032006c601875517fe1bac0888bef02421984a9941118eae04a45e5864f0232529456789ff072e006413d801b01622d4c601875517fe1bac38d9335030a11dc47e8be5081a04443a0918d0cae0aa410841118c9e2244447883f1e7e2fdc371811082531d5c08c94a5159e27fc1cb801904f6006c601848701464b9c09083e319bd04863ab828a82330e5c3ab801904f61d545ff8c0307b6467444887bb107e0f9c58680b116a60f4c1d283ad0f4a04645e592090d7a40dc01d41198f4a2fdc4ff8487050e2b3c32886bb276502c6193839700321d5c60187150eaa2ffc37583d30e3601740a783cb0f4638cc25e888724122b3c1f486190c5a2fdc09a8bcb003609ec2d3866102e211b45f78f110162081413a411585ba000472d411182465162043c0012a66006a024c11f1cb500ee3ab80190eaa00ec024836f000227ec4ff89fd140256b472d858103c627da01dc019007501263aa87570036044400c808717de2d3c5f68bf12b5a0ccc95f858d05060f6c1f0823717aa218c5c08677027e0124134937b03f62b2a043c01b0e3614042c28ddf299e1d944499189026a054c2469527233a2f641ed8086822300644fd8a0513b227fc4fe8a010b0a56b2084ce87021a022c7be92d100ee0a74232410780321d6a07fc3e308b6108207ac7ff083d02ae23b85710ca602ac27840ef82462d42073c25904ba2b0206fc6c5065204641a740d3969e276416f83d30032037c5ab875501a5037e2c280191686159c8c583c11eaa01c45a440d386de1d6c038804880ab015429e40c985464b9a042c01917a1013e69e92470fe656040d48e18807f00044ff4019a4fe0f4c3a787512922006c06480df2af230145c48be901a61bb42a384ff007e2fcc9ad821927c62c441ee80ef0b122f74339808501ce2f3c2d18e512a6a2bf40278bfb084604c49ee853115a6006440c40ef8e9e037cabc8751180a03245f4854701a60f4c794403f8d9e00fc2bf8b110cea0fd49478bdd29d64f1206fd3e301be18c40649491003649fc0778b7f160e076c4fc40f18a8e2e1a077c0ef01be0324a48927f07a61d4407a8631003603c45c381db140103c606980f081eb034c58780f18a8e3ca2077d491003615fc2c480df0c6249fc3a8871d01de2f545c08bf1161219cc042825d11b60f745e38b4f21c6152c4418bed058a4cac87540efa922006c2c4927f07a61d440778b0515f62c3c9478f4d010a0f6c58188570a960a6c5588b0b08522bca077d4910036162406f863124fe03bc5be81db13ed03be06f865d07a64d6c31880c901a6524400d927f0ce64a3c04280e709b2168c2758e5115fa03bc5bd81db13e903be31890e31106210c3418d3d0bbe413a073c5a5123a4ac2072c65d296d037e3a9927f170a524400d93e301c903263a8874f07a61d4c93f949101924f8c00d80df2af20396586825d07ba254c4ff40df81924f8c00d80df180a2c44367803f17e6133410c403f87ba09749fb8bcf010a2f740fe87c30cfe00fa06fc6d50192006c06f93e301ca18c40ed89fb2a6221ec452888a81cb2c3c58486cb2b920a3c58180851609037e31893e3247a3e4c266839907b6119c36a877121ea21ec35a831705e62bca064cb8527c62bec5c486310036078c5be80bb02aa2e0426690cf07320f5469f406d80da0bf2061ccb313760c2c0658cc0816702cc2d240af962602bc061801b2b46162c58281e3160d030e05780c3160e15f458481830291030e057814b03c62c142c0865f16123f3ca3386eb161d02be1f7919d0e8a402c5868b0f0dde2c1484c8b0681431a24347862a81371c8426280f529660352039c08f1f2501b61618d2f057634da026c113037a01cc8a840498ca20f3444c81d2808b000400d401f819212fc798826704d60cac4dc401b809229ac0268a790c7a1b54389801b14e6169c209806d14ee1ba46708a750142177c33280af14f6011437590b3144e29bc441887b03e640b4aa387f91e66175c536801f207211a432f884509223f3c12b86090136290c09b82b3213a0a4a057c01b14e601b453b804d14f201245358ce10a5902860268a79003629cc02487d514d501b63ac804914d6006c539804d14f229d40368a8314d901b60368a4f14ea19740248a6b003629cc209804d14f21b5446288c10ea229ec87187d5144e220c440887b0bbe178c2f287f910862034799902d216e29bc27f86ef063645bc4808fd10a92079c084833707be0c72036c01b14e6013453c8049099629aa00dc06d015e1ed403680af00361d64050401b803629c438f80492655028653a8a4f014229a40268a790daa01245358a43115624ec44187bb2a7e26ea057c01b14e21c7c0268a790daa01242668a6f022201149f18753265629d41858e6501a60f4c75540a180da013453c86d50092)) (q (ReplayFast.packedGroup 6 0x19406280b1003602341e9875516aa2f9c41686ef0b162e1c3a08891111e1eec421880d0fa225b44b486330dba13fc091916f0a36103420784130a922fe43d28899217e52541d88ad10bbe07cc13c8345013e3efa06dc04f00ca121c06280b10036023401f83d30eaa3e4c09f85090f22026411786e31b0e036c5ed81390b1a371206dc0db16960d345eb40db8b1a4ffc0778dc4809f0194058803f07a600643aa8c07009e3e4c2848791013208bc5ef93ff0dc62ff2027c019011a2d643aa8c0700ca121c06280b100360f4c38d8beb01b63d3428792d10246151c6e085a10b3e4c1c9f5804e81b700643aa8c0700ca0314058808d007e0f4c5ef80db27fe2ff206dc01b01d22f7c5ac86490dc61e941d880db239a3d0c5c584cf1626130c05d80f481b72f7c26d8ad51ede1f2c5894065818a02c4046803f0eae0f4c00c875501b6301c5ac8bd10c9e01c499a806511fa2b545f58bdf21ee18d41df865b01ce1b8c3d2812328b21ee442a8f31222e2c4c78c891081cf55945fe90151e622c4a06dc0b10036006406d858d0b16039c99a806501d1039e5e287911785036e058808d007e1d5c1e9875501b63e4ca72850901322d245e68177045e0ccc3718bc881b702c400d808d007e0f4c00c875501b62d345f38bc52a4e01c40328891111a2b245e9883f0fba463c08c8be30f4a006c81b828d074a061c2018b0681b700fc32c80b1011a1d54377874101ce01945a480db1799039e01f8659018a02c400d808d00321d540738b55179a2f6c4168071170e2b4407f8b0f051a40da073c03f0162006c046801901ce2d245a5864f00e223f455c90f701fe3cc457940e7807e1964377874101b71b44447883d101a031401f801902460ccc7b684ff0a8e14742ef840d217e2f24327807111f9031601f80e7018a036c4fa40e78eaa280404689d904e602c400d803f07a61c6c7a7847d1e9a27e4288858b2b5a27f4072c6490f4a19bc15440db84e602c400d808d007e1d5c00c8071266a532c81b89f907a2157c146858b13a20c2c065878d1d4502c6046803f00321d54000836f030609cc50089e7062e02c406289f500e20f44a6540b1801627447a39514811b023407280b10032053c01f875707a61d5417f871b1402279c13e89d106b2273495f889110861eec31a89d1019634c492a85df13fa3f343d281f30762039c140408d8eae0f4c05882ff029e017401f87550e36047c78884cd0a1a02345c38ad117e2096c1dc842f01b62f341ed8a2f17b60e7c2ea408d81621d5c1e982ff023e1c6c788850d007e13340728659029e1d540468b811596096c1dc80db07b60fcc3a18b090f6e214469881eb0bbe5674ad940db823e13340a5831f07a6036a046c0e50dd602c43ab83d305fe047c38d8f110a1a00fc266814b063e053c04680f101b724541a185a10b4607740ef923b0716150416d845112fe036a078c71b01620f4c17f811f1e2213f4072814f00ba00fc1ed83f3257e224444688431fde1f740788ac1284e4ee41d89209158903c66198b7d15f607bc69840e587a602c417f8019029e00fc38d8ad51716039478884cd0a1a2fd450283b9085e2f4407883db07e6078c0a340f1829624541a185a10b4607740ef838b0a82119422884ac81cb0f4c05882ff023e09ca058c019029e017401f87570eaa02c460380e5079612f444392092aca2ff418c911717a219749d740e58032053c0588ad50eaa301c00d805d007e1d5c5c5825b01722fac37680e517ea151c078864f241223f42f683b1081a23cc5fe806117be4cf4267911709262c4a078c019016202e45f58755180e151c376814f15aa2e2c12d805d007e0f4c042953517fa19243d283b1140a17b4373957303e6545a072c55d031902e6266818c8163006c00c814f007e0f4c32c80b1017203943758111111a1f7407883b1023213341f881212a662e02090c5671ea62b2a08ccb7f15923d4c4fc40f187a600fc05c8111029e1d5438d87a520f603c2088c6eb1fa2549ca7a83e10b0a2df45bf8f4f170103c6375831f0ebe2e0c5f18f11099a13f4a6782a081cb02c405c801b00ba00fc3aa8b8717ce14a42668bf10ace072c1d89209179902e601f8659029e01741e9875507961e8c71984bd110e48241ed86190c5a0c6405c8be715a22f345fc84cd04b2169c47f8bf081730c7c37592bf11221d7c1788acc816300fc32c801b063e053c02e875707a61d54377858b0e8222443e2884301620f2c3d18e33097a221c90483db0c3218b418c80b90ebe2b348cb884f1a622f5c10a85df243102e637786590b161d0444887c515a22f34121919704b21bec23082c717b62fc426c80b9256102c600d814f0eaa02c40728b86816302c400d80f10dde00fc32c858b0e82223c41e8817101a01740888119241227d208cc019029e0cc41d8873707e227d447e84ff0d9e151c9ca915f1eda103409941118dde00fc32c858b0e8222343ee888f107a205c18f814f00ba3d4c5629209272a457c1d8838102621eb4a098ab081e302c4377803f0cb2006c2c58741111e20f440b88910f76053c02e83310eaa24d44988ac116f6193c90489e7076203c427f93951eda3fe4120903b0bbe17ac5c1876b209a171a058c6ef007e196400d858b0e822244421883f111e1d5408880b1170d044600d86ef007e19642c587411122) (q (ReplayFast.packedGroup 6 0x14fc0994065823e3eb4069405f8e423c4447b820100d101260328070801727e400c89e70222281400589d1009230544e6404993ce006400589d106b2097450286ef0222148c0248e5b0b0e27dc36a84ff298e223406d87dd0ec2276487189f50ae24d6ca8e80cc8093044436a811100322814377800b13a2279c6ce888d0ec203943ee88a113b244944fe9141009227ec859872913ea0ec420a805e81cb1a948a7405f801627444f38111003228143778d9d111a1f7445089d9111e1c6427f8861062a1c7c02f8275001a082405540cd8ca61c7c273938900be0032024c00b13a2279c0888019140a19841ac8fc08017044400c8a05001645f44fd400b8e3e006450286ef022201244ff80cd0cee11f4005922d1dea27d426589fc8017044436a8a0501ca53040058998819b27fc00c8a050222279c4fb80451fbe22343b08f8529be2732024c7590e3e0064502811114020554379847d0092033499f89bb13320ac42c5919482ab00645008a0506a627da0a9c019140901262b8948b0c8a19a402484830c49053e33c810680cb1c841e48064829305247038dff1c1505260a48f290a563c6a0a4cdff2295051e0d984a0827b17ec91581a481df4494a988c3c801b1c7c111800c803b0e3c07781830039001e00381608277001c1cc4139800e05f209bc007046904d600383c08267001c09d412f800e109a096c0071ae504a600388ca824f001c4b14121800e429a083c007020d047e00383d68233001c5884117800e3092088c0071405043e0038a1c81ff001c5ee40f5800e3022078c0071801032e0038c108183001c32a4043800e1ba200ec0ef00860e9438f80ef00861c1484e850919fe0e9c0ca89410e1a006c1c980c1022e03c400c800703d20f641d880cb01b23e04898918101ee28144e887591aca131c82388f5003903c648e8e51059d03be00383d50085030e00383d4813b0a7ca7d4067865e00ca021c00707a6019c02183990e3e1c14386870b021e027406c802f13f245440cf93992566305a04ec0070e3e1c14021810f07321c34167809d07a61c341c98391018502761e9871f01be3762033c75900320f4c38f870500c6010c386809d1bb2561c2b6824d0e3e0e4c033836b01de43f467b83fb0bce083c77a82d91bd903be003935b073200040e089f90082067c244957e80cf001c2b6935b024e09341cc871f00ce0dcc0f4837f037a0104061c1d708b2305a033c24d031243f467b8871012e179c1078e970c9a37b48988067016612240eb82c8813b1b140f6834e80870f4c078824d0eb21c14386818310760e4c7a0937f1ea2542c077850f0ada0dac1b480c301b244c48c09397123a26ec4e88a05008613444c0809c8187010424481d70592416c8e28059018503c638283271ea203bc0c385110a1e0da4019847f03e103be7a88f490a1e11fa073c98105ea287a072c0070775036e18b8713111e223443087610c09034e00383d881970d9474140c9800e2c9c1e18af4816334840c680b11d060d940cb819919fa3a1c64440b1a45602c2062c68d0d2e31ba05ec32707ce0de2058d0dd1b2102a60038bf281473a04008401d940e007450c409f874a0162024c47d009102760038e23000a109a033c2d5044a019c315409580ce2434155408d880a00ca044d333031e062a043c26504c2137a038c17f02c9019601880290179017e1918eba809f1e3450240498ade14441734047805e4e32022c01d13e900fe0b380a8807714fc08a402f81be561a00fc2231e99005e14680470add001e1e9808d002e001c3d2803a800f001c00b808d07a61d543998045003e2b448e6802f170d007e0228733007e001c32c8017011a0f4c375801f239a2b2c04389cc803f001c37580450e6e1ccc1d8803f0cb2005c04687570032007c03880490036034ca99852f1701012632c800106de279c4fd89f510e63fa400e89d10812012200fc6eb15722b2c560856710e6006c558804f2b5a2b3400f821a809f15f42c08ac908122b1a022c08d04e20f443aa808d008a000450082710e6e1ccc00b83d3003214fc72d803b0436017a022c045000e1d5400d804f0b0a01945c391730f2e1d9458788932591019600d8007009e025401f405f800e00fca93889104e200fc0038659002e02343ab83d300762744065825900bd013e00d804504e200fc0038659002e02343ab83d30eaa2e045f8803b0f2e08dc584840b257e096402f8890808b09c40469554800f005c046803f0eae0f4c00c8bf5000e2ff43d2804517a201c4027405f8c6a0ec43dd884306020a02027c01916b20f4c50283d10002048c3cb830b222e0272022c019011a1d5c00b8bf5000e2ff437183d3008a2b548e6805e808b1d5c1e98019011a005c5fa800717fa1e941d88b5904e6028c0918798805f2d545f88a01076a159c0224017811a00fc1e980190e3602c400d80c500ca121c02780db013e02245a68123005e03a49ad847d1e9a144496880171b6a104c0728be2802f4ca420c845900f6005a017c0c501b6023401f80b100360194027809f01122d34091848707a603240178dc481930f4c01f808d0162006c0628065009e027c04480db169a56b45f187a52a4e224442186590c66121c85f94950bbe1a0c26c80c91e290226375858b0a8e549ca9a888f101a22ec0448b50813f036c01f804f0cb2) (ReplayFast.packedGroup 6 0xc14036805113f101b602f811480a3281433080b70c0e45fc088403b80be000429f830504c63ee41d883e903060dbc01d8051028e02544fc80bf0cba01b205fc1f708ce281405bc6610e8222347f780b6812b02540c740b7a52e27ea04ac657060a01b65028741111a1d846cd811080a308ac028403b80be060c01d405180be14fc0c1811502fe098c0bd832703e200cc02f800107d23ee4390814f030206dc0e0814700da566400181ed02e6014420090f080db06dc0fc92db00d90206968815080c7098c0f381ad0e42060407d81a700c607dc04081e9000a010480793330c2207fc49b8537099102063908181035a098c0f380fb034e093c02f81c3041d018e0fb805f04c61c8496b8fb9016e3a7499980630945017e13183c9029e02040f38f67012a247c045826307923e9402e872111e2017c08d829d00f9025604083c9029e098c0f38f67030244741e9810d02120d3c7434081829e06041e48721032e03140fb8125201e098c1e48fa50e424ccc04a406186d648ac48f405b826e002a017c061005e016c00c83fa80b7086c0d8808100b604ec96980d9005e17b40c680c3026a4e5c0088167017e4ce40688cf6817f080c009821d1e9a02fa10ec6c52825015681c80550875004e7748cd71dbe36ac69f80131be506c62ce821a817f14f421d40ab846602fc6ae81b11c15024e8a881130a120d3a030c21b25a6016c06c802f0bda06340618135272e004409d801902ce02ac030841900362614049893e81570f4c061805b043600bc09a801102ce02ac00d421b818600bc4bc805b003604d410d873b248e345a024c37500920fea10dc05b25a2030c10cc3d31965018e48c8062842b0634ad284c50079072666e958100ea06d40e48e1880eb01d466e417182e247120bac167002104ee0ba801080b7016c0df89e713b200bc02d8111076e1b5c0ce83170036281450083e108b9016e005805b0a124cd402283d31e99016e01789e713b2044400c83b709ed00be000800b00b604ec1e9802f08563e4c06d80428277016c00093450015016e09d800100160dbc4fd805b0032154c502811113ce002c500950d13a2219c189405b80320004088813b13ce002c502805b033a18c445b89d10812001a02dc001140a04ec4f3800b06de2804a86805b13a1084e266800a8147028c1d94211829e05a2024d5570091081633c82ec81cb039402440cd819a0122062c0c5009107fe2198048813b027402441fd8cf24ef2050c0a10091026e04d804881ab035402441fba91601220fcd4fb0091001e33c800683ef09fc0244023804601220fad353009107be1c3804883db0a7c02441eb8cf209120f3d4f300910796137804883c3395402441df9ffe012205ac0b500910776255804883b7140c02441d98b6201220ebc709009102de05b804883a717d402441cba10201220e1d4ad009107061ff8048837f1d4c02441bda0e201220dbd559009106be37980488323064402441ada6a201220d4ca930091069e78e8048834319e48d141218cf204820cfd03d009106763ac804883371a5402441998d1e01220cbc68d009106563458048832719a4024418f8cca01220c0c647009105f6322804882f3190c0244177860e01220b9c69f009105c6279804882d313b402440c18cf203020b1c6a10091053686788f4828f44841d140a3828e053408c81631612028c4e8925f10f62214799879b257e006c266858d035e440cab58af48147058c00d858d16122744582847d161e133428480a300e5058e2c2801a828f051c0a6c0191625051e00d858b160d019e196806681573b446f981c3034e0d5471d402b805602aa040c1bf010100f6288803c8097068c02540038b3a000a037c06900dd041e00c8bea820b06d40a3405f8792017a080c3c9029903c638f8062802f060c00b4039820200e2077c3ad08ee1c8431540a9820a0442010c0210151012e15b84028093058c00c8049180603c48be8bee8093041c5f280ef0032041c02481a302d20e5c0fb8c0301e21b5427f86ef0096205c12540ef81de2c320b4cb850032300c083804901e21b541f0816300160ef4505888d0e92183c30187db2bcd03be077825d072e012400c8c0307c6041c0788953001503be00c8c03020e01240d181f702d22eac8c4888d0ec2289407886d5172e2b84077915304ed05a600c8c0300920f8c210888d0ec203c487181690092068c0308bca82d300640248107034607dc5ec80bb00920f4c15b81a302d101862b8806102f105a68678d5c82c72f94083c9ff01e2041c0b4804902c60f0c2b1416382e22d4a083c04902e227fc5f78b530a12048c09f80a3020e4cd40d182d100e613040b18dc5098a47140d68f8282e30064601804901e213345f785010ac616141d8912917fe154c8bd946503e6177c3539591111a46241234049809205a600c8c02809327fc00d800101e21b5439e813300e22fbc0b48bd9299a1d944428b97159e01241c2886682d327fc00d873d026603c40348409170a22245864165a7f216920b1d2d11b010586089811b0d86135490d415d82ba345a039c55300e50576683833b0149056e494888c811b3e6c04c808c82ab0b5c02c40f7849e09b200acf970029039607b82b8814f099c135800c807f036401f80a681b718843148229172503362f886e080e30004266813280d3)))) (q (q (ReplayFast.packedGroup 6 0xb3c1fd80dd06ea46641ed810b00360e9410f8df900c2039c01a89d08053042c00d801f0032044c98391990082023c03b80dd26b600a400b847f015a3d2402780750061013e23282a326b900c600d815313a205344fb40298036002c67b81c8803f007c014814e803f06fc01e801f006206bc04880290e3e013c03b90d9200205e402180510a1210b2028c1af009e01dc86c801f2002066403f803103b6089c0ea401f835e02441e9935b003d013e0d781db02d200a41e992411e9e4ad42d2403d80e2060c109802e805b01c40c1800a805300b402e802925f6156423e804f00e61c7c0199199063e0e3c9298ad9218a03c41bd83a50522047a019c18300b500b6014802d006600a42ac847d009e01cc01781832332006c0c392fb0e3e4d6c22b801d033a491c02880c701e63a141ed8127009a087c09785bf1bc900ce2cf802980ae013c0478f4d003a518c36287510082139c8e2847d007a4d6c0ce80730e3e00a41b980ad00660854005809723aa19bc02f84d70ba60dec08582191f3a2b62014c04f08fa01cc014805b21f900a60148057009e023c00e875108fa010401e84e7033a01ac14e91d500bd018e0a4810680bf03043084057809e023c7a6801d28c61b143a8804109ce11648e2847d007a4d6c0ce8baf005e4b4403580ad00ae005c0d0935d03d20ddc093809f00b304bc60b405789de122465c80f680a3015c11080ce809f01440178751099a002c038804e80a3060c0c2847d0b46167400e8f4f0f4201ac07680bd1239013e8a8931d00ba1d4492990c50b4603c41d281292b4a0fec12f80ec808f00bc8d480bd024e012a01dc175008900d602c812f1c45008e00c801b029e072c01b806d17e900260e78084800b0674001c005006a000c00c803b0036017c1d280090046011c2c2806c808f011c02f803b0032000c1f38035000a0e9470783db0012008c00d804f2016224c3ce8051017606ec0dc813103a201561e98d3c80a304641e1815715ed013e023805f0076006400183e7006a00141d283db0012008c0649185111a3fbc0238005003200d401d805f00060e9400483d325a21dcc9ea82cd22e62d82023c003074a0f4c777402382722fd400d83d3006e3bba004c01b140a280437589fb29620442002c02300764e5c0e88003074a0f9c00489d1029e060401a801900361c841e981530b42168c9ad8005032e05dc0fb80ef276e07142b684190a7a039c1828f150f0a281a011c05f25a20614001803507ce383c1d2805f001227640a780190076006c19383d30046065c0b981f700a60104059804702b9008e0018019074a053c0c7806280130f4c9ad8051029e00d400183e70076006c193805f1c1e0614056800900224b4402780a480230f6c10f8f691a7900261e98003006a0f9c70783a500a2053c0c0803b0036017c390801125a6001403b8167032e008c9db8009040606cc67e405187a600d400183e70076017c02881c7272e01e42d080110b464d6c0b383a5000a0154144807b829205145e9405187a64d6c01a800307ce04741ed821f25b6053c01d801b064e06140568d3d009f011c0b885a4808f0dd402382f70085012e0fe8004806b098c025800307ce00ec390814f030205a41e98035009e014403d80d502c9014600c814f02d200d402081930076000c027816b03ba4514031404f800600ec02683d3007634f400d40358076000c0a782630e4206a40b480e5006a45140f3403580be00ec001814f04c61c8405a81a90b4205a40729397003211ec0f7938b02da02241e9872103263e2c1d2803505ba080a01ac035010101361d28721248e0552001c04d03c6000a025c14f03bd000e025804d003200ec001930704220102001c04b009a098c7a4805f029e000c0b480508097012c01d805f27aa00440b391a8809b013402582631e9200ec02f804f0146026c02f803b0032012c02682b7219e006c1318f49009e028c07483e30006053404a813d16963da472282a31cd9028e00d82b7219e0ec447a80ff0daa055c33083e311ea2f545ed93350dd6443c5e1404f80760c9c02682b7219e012c1318f490032006c02f804f01462f7c05d814f0006401405883272b0e02b4066804281474f54008814306f1013e00c804f01e9026e9ea91512351013e02f8019009600ec02682b7219e301c5f5801b17be02ec3768b590e264b4409191530a8e13fc6298140809b013408c809b009e013402582631e920ec401d801b0daa055c5848b0f03be1bac051409b8076006c027804d0232098c7a483b1160a2c3c2c68e3c80db16345ea404f80322c4c026c03b0f2d012e1318f490762006401d804d030e012c027879713a1013e15b804f01ae077c502811106422802025c019140a053c0cf89d10076013413181df030e006c02589f6809b00ec7f3805f00da4f54026809101c23a12026c03b00da017c9ea8263266627647a483b10032006c390814f000628140c0819f13a205848d488f503160704026809a80db098c01d93330032017c4ec8f490762006c390806d029e000c5028181033e27443c688f5012a044c86e818b0382026e0f283c5142e043c37e8a06812b06940828df680db00ec1318f4900be02440c58113029e000c0c0809b00a3227c2d2403b8032098c7dc83b100be00041f4853f030600ec14b805124862742028c05f0002) (ReplayFast.packedGroup 5 0x167c2d0818107a6052c0058001063e01740d185350c3e058ca0c810d04aa3ff42e98c6518e2317c6308c5518d6056468a402b80520064034811f029e04cc000802b0bf2009c0a5853d0a160bec07581810016017404e8621053100ae014801900d2047c0998027029614f428582fb0a8203ac0a7818100020c7c1a48201011a414a014c00100520174005801900d200ac2d0859519661cb41cf402b800200a4862814f003204cc000831f00520d7c1ad824d071a06440a58541049a00640208431096100a6000805d001600640998069029600a497d802701d648ec167819b032a527a014c14f003204cc0a5800100ba0e3c1a88f990ba601ba00bc00b03190036ac081b51c31001e0888007001600340a98a0113f243344fd4007800e0672006c00d001627ea006c00d0a7e054c003819d0356005c0a9400d82a6001c0ce8a010dd6003400bd4b1003500360a98007033a280437589e7222227dc20489d102b653ba003c00d0032002c0f18006801b0064054800b87a6005c0df803d001a168c00b800d001606740be903703f64e24288849700060622005c01f001a4e5c9ad8017037e1064014802f21fa1334049843b00164ce498e835500361684031801d07b603a478a8b7b165a085c0654029801a4c749cb935b0832005c01485a1000a034c02c4029803e4d6c0069397099a10ec8a883550b4201ea00ec0ab0035005e014800d263a0064015802f002e45440a7871f07a6007478890c51d663e8c06f837b0ada047c7ce82e107f500ae0068029272e00ac00f8205005a061c00b9151029e0f4c00e85a126b6019c21d87af263a4ce48a8835506b605140a48203022e2d7c1e18012805700a40c2800d272e005c8a8802b029d00b60148185001a4e5c00b9151029e007c022802b8b4600ac00e84970202011a014c14f0066005e006814f099a4cd400f803b28cd003638f800d099a14240178327030a005c039848113da038a00bc00d0a12005c1e9856e802f0034266802f2a16010c06d8052801b006401e80290122005c87e85ed001a00ba015d0370ae2112415a84ac802f00f41e9801f0052005c8674029803200f400d805500520064016402980520dc41b5810b003e044c9839199059e023c03f807701ba4d6c00c803107ce00bc0c4835b06ba029c0948039041201240158e7680634c1c047801923324d6c00f82cf01ba1364014837500ee044c1b8836b07b61c7c0188e9d238a119467b820d0b7212542b781e100060404056826d0cae1af40f5871123aa07cc2ef804f006a04444fe86d506f9013e074801a806b04b434188511e6602bc3a381391c4500c6983808f0032)) (q (ReplayFast.packedGroup 4 0x53c005897903ae00141d283ad0012062c04c81e5014207d4101800f00c205d2007c02b074a168400093970032053c00580030036057c007926b006e06f40ec801500410026000933312f2000c08d8027055604bc1058e9b040651dc19c4005800200ac1e9800b064e006c00283af240a044c05540058b46000c24b8001272e00ac1e9800b064e25e400d80d300ba00148a88113255e3c440c580230f1e445477f8f1500110016000801c8007000c00080171e82004402580048023000400b80032682002c026802507a6006c0088029a1ba34f2012c001002e000c9a0804d0036018402a4003804a000c0154025805200940008017074a45441e480d9235100ae00080168053000401483c9002d00a6005802f237200a40958f6902de1eba014c02f2372009400083a50056022c04880288057062c03e811309321352014c3d3000201d400d40258002006c2a98025005e002c09f8089074a022c048803f07a601d2012c001079202e2000c00100ba0c7c00c8133029600942a9838f1f321c442e99052804b00b4014801900d2047c099802b0aa2053c2aa81dd0b3e1684000803103f20d241038343004a073408140318c4e021a016c0190266052c034800b0002017401685430d820e7a016c029003201a408f8133005615440a7855503ba) (q (ReplayFast.packedGroup 3 0x3600083d30006002424b8005002e00641938f41218a2474156813b01b205d40978e9b001a074c009812121361d9c875400d845a3cd460b400987a6000c0008009001a024498190cf003e062c08d810d00ca32ca004c001000a005c00183e71e82034c0329253051a48ac004400d8002006c69e8001002e48ac0058008800b000400d802b00160f4c0028009021a48ac07c818a8013000400d80090052020c65940098006000400d80912606062c10f8113001900160158001000a03840489135017a56ea002c003000200ac1e9801b000a0ab407e83e7074202aa002d31d0b42168c0018497000201e4015801907a6) (ReplayFast.packedGroup 0 0x1c004931d0016000c000800512f200340698129071e325492983fd23a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34408 : (runProg 6 (evenMask 217) (s34408,get4 s34408 0) p34408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h77 h78 h91 h96 h106 h111 h112 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s34408 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z895,(R (R (R Z4835 u32 32) u78 78) u96 96),Z895,Z895⟩,⟨(R u65 Z1692 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2718,(R Z7275 u111 111),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z173 68),Z3876,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1098,Z4998,Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z6716,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,Z7586,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),Z4175,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1211,Z5233,Z1211,Z1211⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6902,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u128 Z3089 128),(R Z7794 u111 111),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u77 Z640 77),Z4490,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1394,(R (R Z5513 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2415,(R Z7078 u46 46),Z2415,Z2415⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z950 115),(R Z4868 u78 78),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R Z1764 u106 106),Z5721,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2744 117),Z7428,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z243,(R Z3986 u78 78),Z243,Z243⟩,⟨Z1118,Z5032,Z1118,Z1118⟩,⟨Z1968,Z6754,Z1968,Z1968⟩,⟨Z2908,(R Z7656 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u42 Z453 42),Z4278,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u121 Z1268 121),Z5259,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z6942 u46 46),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7833 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),Z4607,(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R Z1472 u13 13),Z5539,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7125 u111 111),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3782,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R Z4903 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z5813,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),(R Z7457 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z304,(R (R Z4069 u32 32) u96 96),Z304,Z304⟩,⟨Z1143,(R (R Z5102 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2003,Z6823,Z2003,Z2003⟩,⟨(R u121 Z2940 121),(R Z7719 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4400,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1311,Z5311,Z1311,Z1311⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6998 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u77 Z734 77),(R Z4742 u78 78),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1518,Z5586,Z1518,Z1518⟩,⟨Z2602,(R Z7163 u46 46),Z2602,Z2602⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3837,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),Z4943,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),(R Z6220 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),Z7512,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4108,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1173,Z5161,Z1173,Z1173⟩,⟨(R Z2052 u48 48),Z6858,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2976 121),(R Z7751 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4446 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,Z5365,Z1340,Z1340⟩,⟨(R (R Z2318 u13 13) u46 46),(R Z7034 u111 111),(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,Z3331⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4793 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1569,(R (R Z5617 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2677,(R Z7223 u46 46),Z2677,Z2677⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,(R Z4840 u78 78),Z908,Z908⟩,⟨(R u65 Z1703 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2725 53),(R Z7284 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3880,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1102,Z5004,Z1102,Z1102⟩,⟨Z1937,(R Z6727 u46 46),Z1937,Z1937⟩,⟨(R u128 Z2890 128),(R Z7602 u111 111),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4201 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1229 u96 96),(R (R Z5239 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2121 121),Z6907,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3094,(R Z7804 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4508,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5519 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2419,Z7087,Z2419,Z2419⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u115 (R u91 Z958 91) 115),(R Z4874 u78 78),(R u115 (R u91 Z958 91) 115),(R u115 (R u91 Z958 91) 115)⟩,⟨(R Z1789 u51 51),Z5726,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u117 Z2751 117),Z7438,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z251,(R (R (R Z4000 u32 32) u78 78) u96 96),Z251,Z251⟩,⟨Z1122,Z5052,Z1122,Z1122⟩,⟨Z1974,Z6781,Z1974,Z1974⟩,⟨(R u57 Z2918 57),(R Z7675 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4302,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5267,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,(R Z6955 u46 46),Z2198,Z2198⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7843 u46 46) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z712,Z4620,Z712,Z712⟩,⟨(R u77 Z1481 77),Z5553,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7132,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4913,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5834,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2784 117),(R Z7475 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z321,Z4074,Z321,Z321⟩,⟨Z1154,(R (R Z5118 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2010,Z6829,Z2010,Z2010⟩,⟨Z2946,(R Z7728 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4422 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1325,(R (R Z5340 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u42 Z2246 42),Z7010,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3237⟩,⟨⟨(R u77 Z742 77),(R Z4749 u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1531,(R (R Z5592 u32 32) u96 96),Z1531,Z1531⟩,⟨(R Z2609 u113 113),(R Z7170 u111 111),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R (R Z4966 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z6425,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2835 117),(R Z7527 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4114,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,Z5170,Z1179,Z1179⟩,⟨Z2059,(R Z6871 u111 111),Z2059,Z2059⟩,⟨(R Z2998 u106 106),(R Z7759 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4457 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1372 91),Z5386,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u77 Z2328 77),Z7044,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3351⟩,⟨⟨(R u65 Z840 65),(R Z4815 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1591 91),(R (R Z5623 u32 32) u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2681,(R Z7235 u111 111),Z2681,Z2681⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R Z4847 u78 78),Z915,Z915⟩,⟨(R u42 Z1726 42),Z5661,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2731 53),Z7400,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3884,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1107,Z5010,Z1107,Z1107⟩,⟨(R Z1949 u46 46),Z6737,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2897,Z7641,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),Z4211,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),(R (R Z5245 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2128 121),(R Z6914 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3102 u123 123),(R Z7809 u111 111),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z4522,(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u91 Z1429 91),Z5524,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2425 u48 48),(R Z7103 u46 46),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4880 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u115 Z1799 115),Z5751,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u53 Z2755 53),Z7442,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4035 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1126,(R (R Z5060 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1982,Z6787,Z1982,Z1982⟩,⟨(R u57 Z2922 57),(R Z7685 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z493,(R (R Z4369 u32 32) u96 96),Z493,Z493⟩,⟨Z1288,Z5286,Z1288,Z1288⟩,⟨Z2213,Z6972,Z2213,Z2213⟩,(R u128 Z3196 128)⟩,⟨⟨Z722,Z4679,Z722,Z722⟩,⟨Z1500,Z5558,Z1500,Z1500⟩,⟨Z2581,(R Z7141 u46 46),Z2581,Z2581⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4925,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z5981,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2788 117),(R Z7484 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z329,Z4086,Z329,Z329⟩,⟨Z1160,(R (R Z5124 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2025 u111 111),Z6840,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2950 57),(R Z7737 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4428 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,(R (R Z5346 u32 32) u96 96),Z1329,Z1329⟩,⟨(R u112 Z2273 112),(R Z7018 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z758,(R (R (R Z4771 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5597 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u115 Z2646 115),Z7195,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3861,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R (R Z4983 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u53 Z1885 53),(R Z6480 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u115 Z2845 115) 117),(R (R Z7561 u46 46) u111 111),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4120,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1186,Z5192,Z1186,Z1186⟩,⟨(R u112 Z2067 112),(R Z6879 u46 46),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3052,(R Z7764 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4462 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1379 91),Z5394,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2376 112),Z7051,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3357⟩,⟨⟨(R Z859 u113 113),(R Z4824 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1595,(R (R Z5629 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u115 Z2693 115),Z7252,(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z941 u27 27) u51 51),(R Z4855 u78 78),(R (R Z941 u27 27) u51 51),(R (R Z941 u27 27) u51 51)⟩,⟨(R Z1760 u106 106),Z5684,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2737 117),(R Z7419 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z3923 u32 32) u96 96),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1114,Z5025,Z1114,Z1114⟩,⟨Z1962,Z6742,Z1962,Z1962⟩,⟨Z2901,Z7647,Z2901,Z2901⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4262 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1253 57),Z5250,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6936,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7819 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z666,Z4550,Z666,Z666⟩,⟨Z1448,Z5533,Z1448,Z1448⟩,⟨(R u128 (R u112 Z2494 112) 128),Z7118,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3451⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z4899 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u115 Z1808 115),Z5794,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u53 Z2759 53),Z7448,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R Z4047 u78 78),Z281,Z281⟩,⟨Z1132,(R (R Z5075 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1995,(R Z6803 u111 111),Z1995,Z1995⟩,⟨(R u57 Z2929 57),(R Z7701 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4376,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1299,Z5291,Z1299,Z1299⟩,⟨Z2230,Z6985,Z2230,Z2230⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z729 u13 13),Z4730,(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1508,Z5574,Z1508,Z1508⟩,⟨Z2598,Z7150,Z2598,Z2598⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3830,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u53 Z1027 53),Z4935,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z6133,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),Z7502,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,Z4097,Z334,Z334⟩,⟨Z1164,Z5136,Z1164,Z1164⟩,⟨Z2030,(R Z6845 u111 111),Z2030,Z2030⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7744 u46 46),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4438 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,(R (R Z5351 u32 32) u96 96),Z1336,Z1336⟩,⟨(R u112 Z2287 112),(R Z7027 u46 46),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R (R Z4786 u32 32) u78 78) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5604 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R u115 (R Z2661 u113 113) 115) u123 123),(R Z7199 u111 111),(R (R u115 (R Z2661 u113 113) 115) u123 123),(R (R u115 (R Z2661 u113 113) 115) u123 123)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3868,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,(R (R Z4989 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1907 117),(R Z6557 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2859,(R Z7574 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z372 68),Z4143,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),Z5207,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 Z2076 112),Z6891,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3074 u64 64),(R Z7783 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z595,(R (R Z4466 u32 32) u96 96),Z595,Z595⟩,⟨(R (R u91 Z1390 91) u123 123),Z5417,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7072,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3378⟩,⟨⟨Z879,(R (R (R Z4829 u32 32) u78 78) u96 96),Z879,Z879⟩,⟨Z1599,(R (R Z5640 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u115 Z2699 115),(R Z7262 u111 111),(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R (R (R Z4836 u32 32) u78 78) u96 96),Z897,Z897⟩,⟨(R u65 Z1694 65),(R (R Z5649 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),(R Z7279 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3877,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1099,Z4999,Z1099,Z1099⟩,⟨(R u117 Z1917 117),Z6719,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2880 u64 64),(R Z7593 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z384,Z4178,Z384,Z384⟩,⟨Z1212,(R (R Z5235 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6904,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u128 Z3090 128),Z7797,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u77 Z641 77),Z4491,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1410,(R (R Z5515 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2416,(R Z7079 u111 111),Z2416,Z2416⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u115 (R u91 Z952 91) 115),(R Z4870 u78 78),(R u115 (R u91 Z952 91) 115),(R u115 (R u91 Z952 91) 115)⟩,⟨Z1765,Z5722,Z1765,Z1765⟩,⟨(R u117 Z2745 117),(R Z7430 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z248,(R Z3988 u78 78),Z248,Z248⟩,⟨Z1119,Z5034,Z1119,Z1119⟩,⟨Z1971,(R Z6760 u46 46),Z1971,Z1971⟩,⟨(R u57 Z2914 57),(R Z7657 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u42 Z459 42),Z4282,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u121 Z1270 121),Z5260,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z6943 u111 111),Z2189,Z2189⟩,⟨Z3158,(R Z7834 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z705,Z4610,Z705,Z705⟩,⟨(R Z1473 u13 13),Z5540,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7128,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4908 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z5815,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2780 117),(R Z7458 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z306,(R (R Z4070 u32 32) u96 96),Z306,Z306⟩,⟨Z1146,Z5114,Z1146,Z1146⟩,⟨Z2004,Z6824,Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R Z7720 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4406,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1313,(R (R Z5327 u32 32) u96 96),Z1313,Z1313⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7005 u46 46),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R Z3233 u64 64)⟩,⟨⟨Z736,(R Z4743 u78 78),Z736,Z736⟩,⟨Z1519,(R (R Z5587 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2606,(R Z7164 u111 111),Z2606,Z2606⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3839,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),Z4948,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R Z6224 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),Z7516,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4110,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,Z5163,Z1176,Z1176⟩,⟨Z2053,(R Z6859 u46 46),Z2053,Z2053⟩,⟨(R u121 Z2977 121),Z7754,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4454 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1368 91),Z5369,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2319 u13 13) u46 46),Z7038,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,Z3333⟩,⟨⟨(R u1 Z814 1),(R Z4795 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1573,(R (R Z5619 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2678,(R Z7224 u111 111),Z2678,Z2678⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,(R Z4843 u78 78),Z911,Z911⟩,⟨(R Z1706 u113 113),Z5657,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u53 Z2726 53),(R (R Z7287 u46 46) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3881,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1103,Z5006,Z1103,Z1103⟩,⟨(R Z1945 u46 46),(R Z6728 u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 Z2893 128),Z7633,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4202 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),(R (R Z5241 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2123 121),Z6910,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z3096 128),(R Z7805 u111 111),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),Z4510,(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u91 Z1422 91),(R (R Z5520 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,Z7089,Z2420,Z2420⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u115 (R u91 Z961 91) 115),(R Z4875 u78 78),(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,⟨(R Z1790 u51 51),Z5729,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7439,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z264,(R Z4006 u78 78),Z264,Z264⟩,⟨Z1123,Z5053,Z1123,Z1123⟩,⟨Z1975,Z6782,Z1975,Z1975⟩,⟨(R u57 Z2919 57),(R Z7678 u46 46),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4309,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5277,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,Z6961,Z2207,Z2207⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7844 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z713,Z4626,Z713,Z713⟩,⟨(R u77 Z1485 77),Z5555,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2560,(R Z7133 u46 46),Z2560,Z2560⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3808,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4918,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5836,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2785 117),(R Z7476 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z322,Z4078,Z322,Z322⟩,⟨Z1155,(R (R Z5119 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2016,(R Z6835 u46 46),Z2016,Z2016⟩,⟨(R u57 Z2947 57),(R Z7730 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4424 u32 32) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1326,(R (R Z5341 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u42 Z2256 42),(R Z7012 u46 46),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u77 Z743 77),(R Z4750 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1533,(R (R Z5594 u32 32) u96 96),Z1533,Z1533⟩,⟨(R Z2610 u113 113),Z7190,(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3858,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R (R Z4979 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1877 53),(R Z6436 u46 46),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2836 117),(R Z7528 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4115,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,Z5171,Z1180,Z1180⟩,⟨(R u112 Z2061 112),(R Z6874 u46 46),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3000 57),(R Z7760 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4458 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1373 91),Z5387,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u77 Z2330 77),Z7048,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3352⟩,⟨⟨(R u65 Z843 65),(R Z4820 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1592 91),(R (R Z5624 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2683,(R Z7244 u46 46),Z2683,Z2683⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z916,(R Z4848 u78 78),Z916,Z916⟩,⟨(R u42 Z1729 42),Z5676,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2732 53),Z7401,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1108,Z5011,Z1108,Z1108⟩,⟨(R Z1950 u46 46),Z6738,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2898,Z7644,Z2898,Z2898⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4219,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1234 u96 96),(R (R Z5246 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2131 u106 106),Z6915,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7810,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u77 Z651 77),Z4530,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u91 Z1430 91),Z5526,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2491 112),Z7108,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z4881 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,Z5752,Z1802,Z1802⟩,⟨(R u53 Z2756 53),Z7444,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z277,(R Z4038 u78 78),Z277,Z277⟩,⟨Z1127,Z5062,Z1127,Z1127⟩,⟨Z1984,(R Z6789 u46 46),Z1984,Z1984⟩,⟨(R u57 Z2926 57),Z7691,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z506,(R (R Z4370 u32 32) u96 96),Z506,Z506⟩,⟨Z1290,Z5288,Z1290,Z1290⟩,⟨Z2215,Z6976,Z2215,Z2215⟩,(R u128 Z3197 128)⟩,⟨⟨Z723,Z4682,Z723,Z723⟩,⟨Z1505,Z5560,Z1505,Z1505⟩,⟨Z2582,(R Z7142 u111 111),Z2582,Z2582⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z4926,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),Z6029,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2789 117),(R Z7486 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z330,Z4087,Z330,Z330⟩,⟨Z1161,(R (R Z5125 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z2027 u111 111),Z6842,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2951 57),(R Z7738 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4434 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,(R (R Z5348 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u112 Z2274 112),(R Z7019 u111 111),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨Z760,(R Z4773 u78 78),Z760,Z760⟩,⟨(R Z1548 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u115 Z2649 115),Z7196,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3862,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1077,(R (R Z4985 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u117 Z1900 117),Z6509,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),(R Z7562 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4126,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1189,(R (R Z5195 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u112 Z2070 112),Z6884,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3062,(R Z7766 u111 111),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4463 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1381 91),Z5407,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2377 112),Z7068,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3359⟩,⟨⟨Z864,(R Z4825 u78 78),Z864,Z864⟩,⟨(R u91 Z1596 91),(R (R Z5630 u32 32) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u115 Z2694 115),(R Z7253 u46 46),(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z942 u27 27) u51 51),(R Z4856 u78 78),(R (R Z942 u27 27) u51 51),(R (R Z942 u27 27) u51 51)⟩,⟨Z1761,Z5694,Z1761,Z1761⟩,⟨(R u117 Z2740 117),Z7423,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3959,Z228,Z228⟩,⟨Z1115,Z5026,Z1115,Z1115⟩,⟨Z1963,(R Z6744 u46 46),Z1963,Z1963⟩,⟨(R u128 Z2903 128),(R Z7648 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4263 u32 32) u96 96),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1254 57),Z5252,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6937,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7823 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z669,Z4552,Z669,Z669⟩,⟨Z1469,Z5534,Z1469,Z1469⟩,⟨(R u112 Z2495 112),Z7122,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4900 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,Z5795,Z1813,Z1813⟩,⟨(R u53 Z2760 53),(R Z7449 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z301,Z4050,Z301,Z301⟩,⟨Z1134,Z5080,Z1134,Z1134⟩,⟨Z1998,Z6808,Z1998,Z1998⟩,⟨(R u121 Z2931 121),(R Z7702 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4378,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1300,Z5300,Z1300,Z1300⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6988 u46 46),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3209⟩,⟨⟨(R Z731 u13 13),(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1509,Z5582,Z1509,Z1509⟩,⟨Z2599,(R Z7155 u111 111),Z2599,Z2599⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3832,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R (R Z4939 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z6145,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),(R Z7508 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4098,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1165,Z5146,Z1165,Z1165⟩,⟨Z2033,Z6846,Z2033,Z2033⟩,⟨(R u57 Z2955 57),(R Z7745 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4439 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,Z5355,Z1337,Z1337⟩,⟨(R Z2292 u106 106),(R Z7028 u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4787 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1553,(R (R Z5605 u32 32) u96 96),Z1553,Z1553⟩,⟨(R (R u115 (R Z2663 u113 113) 115) u123 123),Z7200,(R (R u115 (R Z2663 u113 113) 115) u123 123),(R (R u115 (R Z2663 u113 113) 115) u123 123)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3873,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1090,(R (R Z4990 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u117 Z1909 117),Z6577,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2865,(R Z7575 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z373 68),Z4158,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),(R (R Z5222 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2079,Z6892,Z2079,Z2079⟩,⟨(R Z3075 u64 64),(R Z7787 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4467 u32 32) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5509 u32 32) u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2412,Z7073,Z2412,Z2412⟩,Z3382⟩,⟨⟨Z882,(R (R (R Z4830 u32 32) u78 78) u96 96),Z882,Z882⟩,⟨(R Z1603 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u115 Z2700 115),(R Z7268 u46 46),(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,(R (R (R Z4837 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨(R u65 Z1698 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2722 53),(R Z7280 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1100,Z5000,Z1100,Z1100⟩,⟨Z1919,Z6721,Z1919,Z1919⟩,⟨(R Z2881 u64 64),(R Z7594 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z387,Z4182,Z387,Z387⟩,⟨Z1221,(R (R Z5236 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6905,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u128 Z3091 128),(R Z7800 u111 111),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u77 Z644 77),Z4492,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5517 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2417,Z7080,Z2417,Z2417⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R Z4872 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1770,Z5723,Z1770,Z1770⟩,⟨(R u117 Z2749 117),(R Z7431 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z249,(R (R (R Z3998 u32 32) u78 78) u96 96),Z249,Z249⟩,⟨Z1120,Z5035,Z1120,Z1120⟩,⟨Z1972,(R Z6761 u111 111),Z1972,Z1972⟩,⟨(R u57 Z2916 57),(R Z7663 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,Z4290,Z461,Z461⟩,⟨(R u121 Z1271 121),Z5264,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6944,Z2194,Z2194⟩,⟨(R (R Z3179 u46 46) u64 64),Z7835,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z710,Z4616,Z710,Z710⟩,⟨(R u77 Z1476 77),Z5541,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7129,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4910,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5816,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2782 117),(R Z7464 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z316,(R (R Z4071 u32 32) u96 96),Z316,Z316⟩,⟨Z1151,(R (R Z5115 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2007,(R Z6825 u46 46),Z2007,Z2007⟩,⟨(R u121 Z2944 121),(R Z7723 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4407,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1314,Z5329,Z1314,Z1314⟩,⟨Z2242,(R Z7006 u111 111),Z2242,Z2242⟩,(R Z3234 u64 64)⟩,⟨⟨Z737,(R Z4745 u78 78),Z737,Z737⟩,⟨Z1520,(R (R Z5589 u32 32) u96 96),Z1520,Z1520⟩,⟨(R Z2607 u113 113),(R (R Z7167 u46 46) u111 111),(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3840,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z4950,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1865,(R Z6336 u46 46),Z1865,Z1865⟩,⟨(R u117 (R u115 Z2833 115) 117),(R Z7518 u46 46),(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4112,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,Z5164,Z1177,Z1177⟩,⟨(R Z2055 u48 48),(R Z6860 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2979 121),(R Z7755 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4455 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1369 91),Z5372,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2320 u13 13) u46 46),Z7042,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3337⟩,⟨⟨(R u1 Z817 1),(R Z4798 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5621 u32 32) u96 96),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2679,Z7228,Z2679,Z2679⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,(R Z4845 u78 78),Z913,Z913⟩,⟨Z1712,Z5659,Z1712,Z1712⟩,⟨(R u53 Z2728 53),(R Z7288 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3882,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1104,Z5008,Z1104,Z1104⟩,⟨Z1947,Z6734,Z1947,Z1947⟩,⟨(R u128 Z2894 128),(R Z7639 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4203 u32 32) u96 96),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1231,(R (R Z5243 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u121 Z2125 121),Z6912,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z3097 128),Z7806,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),Z4518,(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u91 Z1423 91),Z5521,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2421,(R Z7091 u46 46),Z2421,Z2421⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z4877 u78 78),Z970,Z970⟩,⟨Z1796,Z5730,Z1796,Z1796⟩,⟨Z2753,(R Z7440 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z270,(R Z4018 u78 78),Z270,Z270⟩,⟨Z1124,Z5054,Z1124,Z1124⟩,⟨Z1976,Z6783,Z1976,Z1976⟩,⟨(R u57 Z2920 57),(R (R Z7682 u46 46) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4310,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),Z5283,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z6967 u46 46),Z2210,Z2210⟩,⟨(R Z3183 u46 46),(R (R Z7849 u46 46) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z714,Z4634,Z714,Z714⟩,⟨(R u77 Z1487 77),Z5556,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2573,(R Z7134 u111 111),Z2573,Z2573⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3809,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z4920,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5837,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2786 117),(R Z7480 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z327,Z4079,Z327,Z327⟩,⟨Z1157,(R (R Z5121 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2022,(R Z6836 u111 111),Z2022,Z2022⟩,⟨(R u57 Z2948 57),Z7733,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z541,(R (R Z4426 u32 32) u96 96),Z541,Z541⟩,⟨Z1327,(R (R Z5343 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u42 Z2258 42),(R Z7013 u111 111),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u77 Z745 77),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1535,(R (R Z5595 u32 32) u96 96),Z1535,Z1535⟩,⟨(R Z2611 u113 113),Z7191,(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3859,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R (R Z4980 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z6453,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z7536 u111 111),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4116,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,Z5188,Z1181,Z1181⟩,⟨(R u112 Z2064 112),(R Z6875 u111 111),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3002 57),Z7761,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4459 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1375 91),Z5391,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u77 Z2339 77),(R Z7049 u46 46),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3353⟩,⟨⟨(R u65 Z845 65),(R Z4822 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1593,(R (R Z5626 u32 32) u96 96),Z1593,Z1593⟩,⟨(R Z2690 u51 51),(R Z7245 u111 111),(R Z2690 u51 51),(R Z2690 u51 51)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z4850 u78 78),Z917,Z917⟩,⟨Z1744,Z5678,Z1744,Z1744⟩,⟨(R u53 Z2735 53),(R Z7407 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1110,Z5021,Z1110,Z1110⟩,⟨Z1954,Z6739,Z1954,Z1954⟩,⟨(R u128 Z2899 128),Z7645,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4239,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨(R u42 Z2138 42),Z6934,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7812 u46 46) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z663,Z4542,Z663,Z663⟩,⟨(R Z1446 u96 96),Z5529,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z7114 u46 46),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3428⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨(R u4 Z980 4),(R Z4882 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u115 Z1803 115),Z5792,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u53 Z2757 53),Z7445,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4042 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1128,Z5064,Z1128,Z1128⟩,⟨Z1985,(R Z6790 u111 111),Z1985,Z1985⟩,⟨(R u57 Z2927 57),(R Z7693 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4371 u32 32) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1291,Z5289,Z1291,Z1291⟩,⟨Z2217,(R Z6978 u46 46),Z2217,Z2217⟩,(R u128 Z3198 128)⟩,⟨⟨Z724,Z4683,Z724,Z724⟩,⟨Z1506,Z5562,Z1506,Z1506⟩,⟨Z2585,(R Z7148 u46 46),Z2585,Z2585⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z4931,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R Z6088 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2805,Z7499,Z2805,Z2805⟩⟩,⟨⟨Z332,Z4088,Z332,Z332⟩,⟨Z1162,(R (R Z5126 u32 32) u96 96),Z1162,Z1162⟩,⟨(R Z2028 u111 111),Z6843,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7742,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4436 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1334,(R (R Z5349 u32 32) u96 96),Z1334,Z1334⟩,⟨(R u112 Z2275 112),Z7020,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R Z779 u32 32),(R Z4775 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u115 Z2658 115),Z7197,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3863,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1082,(R (R Z4987 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z6549,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),Z7567,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4138 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1192,Z5197,Z1192,Z1192⟩,⟨(R u112 Z2071 112),Z6886,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3072,(R Z7772 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4464 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1384 91),Z5413,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z7070,Z2382,Z2382⟩,Z3373⟩,⟨⟨Z871,(R (R (R Z4826 u32 32) u78 78) u96 96),Z871,Z871⟩,⟨(R u91 Z1597 91),(R (R Z5631 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u115 Z2697 115),(R Z7254 u111 111),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z947 115),(R Z4857 u78 78),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R Z1762 u106 106),Z5696,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2741 117),Z7424,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z237,(R Z3974 u78 78),Z237,Z237⟩,⟨Z1116,Z5027,Z1116,Z1116⟩,⟨Z1965,(R Z6745 u111 111),Z1965,Z1965⟩,⟨Z2904,(R Z7649 u111 111),Z2904,Z2904⟩⟩,⟨⟨Z440,Z4266,Z440,Z440⟩,⟨(R Z1256 u27 27),Z5256,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u42 Z2160 42),Z6940,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7824 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),Z4592,(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R Z1470 u13 13),Z5536,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z7123,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z4901 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z5803,Z1818,Z1818⟩,⟨(R u53 Z2761 53),(R Z7450 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z302,Z4058,Z302,Z302⟩,⟨Z1135,Z5084,Z1135,Z1135⟩,⟨Z2000,(R Z6814 u46 46),Z2000,Z2000⟩,⟨(R u121 Z2933 121),(R Z7708 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4380,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1302,Z5302,Z1302,Z1302⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6989 u111 111),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3211⟩,⟨⟨(R u77 Z732 77),(R Z4739 u78 78),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1510,Z5583,Z1510,Z1510⟩,⟨Z2600,(R Z7159 u46 46),Z2600,Z2600⟩,Z3533⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),Z4940,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R Z6153 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),(R Z7509 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4106,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,Z5147,Z1169,Z1169⟩,⟨Z2040,(R Z6852 u46 46),Z2040,Z2040⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7749,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4440 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,Z5362,Z1338,Z1338⟩,⟨Z2295,(R (R Z7031 u46 46) u111 111),Z2295,Z2295⟩,Z3317⟩,⟨⟨(R u112 Z791 112),(R Z4788 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1567,(R (R Z5606 u32 32) u96 96),Z1567,Z1567⟩,⟨(R (R u115 (R Z2665 u113 113) 115) u123 123),(R Z7211 u46 46),(R (R u115 (R Z2665 u113 113) 115) u123 123),(R (R u115 (R Z2665 u113 113) 115) u123 123)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3874,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,Z4991,Z1093,Z1093⟩,⟨(R u117 Z1911 117),(R Z6673 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2869,Z7576,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z377 68),Z4166,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),Z5224,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2083,(R Z6897 u46 46),Z2083,Z2083⟩,⟨Z3076,(R Z7788 u111 111),Z3076,Z3076⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z4468 u32 32) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5510 u32 32) u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2413,Z7076,Z2413,Z2413⟩,Z3385⟩,⟨⟨Z885,(R (R (R Z4832 u32 32) u78 78) u96 96),Z885,Z885⟩,⟨(R u1 Z1663 1),(R (R Z5642 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2701 115),(R Z7269 u111 111),(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,(R Z4838 u78 78),Z901,Z901⟩,⟨(R u65 Z1700 65),(R (R Z5651 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R Z7283 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3879,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1101,Z5003,Z1101,Z1101⟩,⟨Z1924,Z6725,Z1924,Z1924⟩,⟨(R Z2883 u64 64),(R Z7601 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4192,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R (R Z5238 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z6906,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3092,Z7803,Z3092,Z3092⟩⟩,⟨⟨(R u77 Z645 77),Z4499,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R Z1418 u27 27),(R (R Z5518 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2418,Z7085,Z2418,Z2418⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u115 Z956 115),(R Z4873 u78 78),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1787,Z5724,Z1787,Z1787⟩,⟨(R u117 Z2750 117),Z7434,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z250,(R (R (R Z3999 u32 32) u78 78) u96 96),Z250,Z250⟩,⟨Z1121,Z5043,Z1121,Z1121⟩,⟨Z1973,Z6762,Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R Z7674 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4298,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5266,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2196,Z6952,Z2196,Z2196⟩,⟨(R Z3180 u64 64),(R (R Z7837 u46 46) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z711,Z4618,Z711,Z711⟩,⟨(R u77 Z1479 77),Z5551,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7131,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨(R u68 Z1004 68),Z4912,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5825,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2783 117),(R Z7465 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z317,(R (R Z4072 u32 32) u96 96),Z317,Z317⟩,⟨Z1153,(R (R Z5116 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2009,(R Z6826 u111 111),Z2009,Z2009⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u123 123),(R (R Z7727 u46 46) u111 111),(R (R u121 (R Z2945 u113 113) 121) u123 123),(R (R u121 (R Z2945 u113 113) 121) u123 123)⟩⟩,⟨⟨Z532,Z4408,Z532,Z532⟩,⟨Z1316,Z5336,Z1316,Z1316⟩,⟨(R u42 Z2245 42),Z7009,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z3235 u64 64)⟩,⟨⟨Z739,(R Z4747 u78 78),Z739,Z739⟩,⟨(R Z1521 u32 32),(R (R Z5590 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2608 u113 113),(R Z7168 u46 46),(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3841,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),Z4951,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,Z6377,Z1871,Z1871⟩,⟨(R u117 Z2834 117),Z7525,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4113,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,Z5169,Z1178,Z1178⟩,⟨(R u112 Z2058 112),(R Z6870 u46 46),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2981 121),(R Z7756 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4456 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1370 91),Z5382,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2321 u13 13),Z7043,(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3341⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u91 Z1590 91),(R (R Z5622 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2680,(R Z7234 u46 46),Z2680,Z2680⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,(R Z4846 u78 78),Z914,Z914⟩,⟨(R u42 Z1723 42),Z5660,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2729 53),(R Z7290 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3883,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1105,Z5009,Z1105,Z1105⟩,⟨(R Z1948 u46 46),Z6736,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 Z2896 128),(R Z7640 u111 111),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4204 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),(R (R Z5244 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2126 121),(R Z6913 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3098,(R Z7808 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),Z4520,(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u91 Z1424 91),Z5523,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2423 u48 48),Z7097,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z4879 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u115 Z1797 115),Z5731,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u53 Z2754 53),(R Z7441 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4026 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1125,Z5056,Z1125,Z1125⟩,⟨Z1977,Z6784,Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R Z7683 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4311,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),Z5284,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z6968 u111 111),Z2212,Z2212⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z715,Z4638,Z715,Z715⟩,⟨Z1495,Z5557,Z1495,Z1495⟩,⟨Z2576,Z7135,Z2576,Z2576⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4924 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z5871,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),(R (R Z7483 u46 46) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z328,Z4080,Z328,Z328⟩,⟨Z1158,(R (R Z5123 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2024 u111 111),Z6839,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7736,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z546,(R (R Z4427 u32 32) u96 96),Z546,Z546⟩,⟨Z1328,(R (R Z5344 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2267 u48 48),Z7017,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R Z756 u111 111),(R Z4767 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1544,(R (R Z5596 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u115 Z2645 115),Z7192,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3860,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z4982 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1881 53),Z6456,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 (R u115 Z2844 115) 117),(R Z7542 u46 46),(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4118,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,Z5191,Z1182,Z1182⟩,⟨(R u112 Z2065 112),(R (R Z6878 u46 46) u111 111),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3011 57),(R (R Z7763 u46 46) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4461 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1378 91),Z5393,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2342 u111 111),(R Z7050 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3355⟩,⟨⟨(R u65 Z849 65),(R Z4823 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,(R (R Z5628 u32 32) u96 96),Z1594,Z1594⟩,⟨(R Z2691 u51 51),Z7250,(R Z2691 u51 51),(R Z2691 u51 51)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R Z4851 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1750,Z5683,Z1750,Z1750⟩,⟨(R u53 Z2736 53),Z7413,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3899,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1113,Z5023,Z1113,Z1113⟩,⟨Z1961,Z6740,Z1961,Z1961⟩,⟨(R u128 Z2900 128),Z7646,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4258,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5249,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2151 42),Z6935,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7813 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z664,Z4546,Z664,Z664⟩,⟨Z1447,Z5530,Z1447,Z1447⟩,⟨(R u112 Z2493 112),(R Z7115 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z4892 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u115 Z1805 115),Z5793,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u53 Z2758 53),Z7447,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4046 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1129,Z5072,Z1129,Z1129⟩,⟨Z1986,Z6791,Z1986,Z1986⟩,⟨(R u57 Z2928 57),(R Z7694 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z515,Z4374,Z515,Z515⟩,⟨Z1296,Z5290,Z1296,Z1296⟩,⟨Z2224,(R Z6979 u111 111),Z2224,Z2224⟩,(R u128 Z3199 128)⟩,⟨⟨Z725,Z4690,Z725,Z725⟩,⟨Z1507,Z5565,Z1507,Z1507⟩,⟨Z2597,(R Z7149 u111 111),Z2597,Z2597⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4934,Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z6129,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,Z7501,Z2806,Z2806⟩⟩,⟨⟨Z333,Z4090,Z333,Z333⟩,⟨Z1163,Z5134,Z1163,Z1163⟩,⟨(R Z2029 u111 111),(R Z6844 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2953 57),Z7743,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4437 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,(R (R Z5350 u32 32) u96 96),Z1335,Z1335⟩,⟨(R u112 Z2285 112),(R Z7023 u46 46),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R Z780 u48 48),(R Z4778 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5602 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R u115 (R Z2660 u113 113) 115) u123 123),(R Z7198 u46 46),(R (R u115 (R Z2660 u113 113) 115) u123 123),(R (R u115 (R Z2660 u113 113) 115) u123 123)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3866,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1087,(R (R Z4988 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1905 117),(R Z6556 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2848 117),Z7568,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4142,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1198,Z5200,Z1198,Z1198⟩,⟨(R u112 Z2073 112),Z6889,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3073 u64 64),(R Z7773 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4465 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5416,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u112 Z2388 112),Z7071,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3375⟩,⟨⟨Z873,(R (R (R Z4827 u32 32) u78 78) u96 96),Z873,Z873⟩,⟨(R u91 Z1598 91),(R (R Z5639 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u115 Z2698 115),(R Z7261 u46 46),(R u115 Z2698 115),(R u115 Z2698 115)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z948 91),(R Z4858 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1763 u106 106),Z5717,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2743 117),Z7425,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z242,(R Z3978 u78 78),Z242,Z242⟩,⟨Z1117,Z5028,Z1117,Z1117⟩,⟨Z1966,Z6746,Z1966,Z1966⟩,⟨(R u128 Z2905 128),Z7650,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u42 Z444 42),Z4270,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5257,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6941,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7827 u46 46) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z4598,(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R Z1471 u13 13),Z5538,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7124 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4902 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),Z5812,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),Z7451,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z303,Z4066,Z303,Z303⟩,⟨Z1137,Z5087,Z1137,Z1137⟩,⟨Z2001,Z6819,Z2001,Z2001⟩,⟨(R u121 Z2934 121),(R Z7709 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z523,Z4398,Z523,Z523⟩,⟨Z1305,Z5310,Z1305,Z1305⟩,⟨(R Z2239 u123 123),(R Z6997 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3231⟩,⟨⟨(R u77 Z733 77),(R Z4740 u78 78),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1517,Z5585,Z1517,Z1517⟩,⟨Z2601,(R Z7160 u111 111),Z2601,Z2601⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3835,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),Z4941,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R Z6156 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),Z7510,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4107,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,Z5157,Z1172,Z1172⟩,⟨Z2046,(R Z6853 u111 111),Z2046,Z2046⟩,⟨(R u121 Z2974 121),(R Z7750 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4445 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,Z5364,Z1339,Z1339⟩,⟨(R Z2316 u46 46),(R Z7032 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3321⟩,⟨⟨(R u112 Z793 112),(R Z4791 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1568,(R (R Z5607 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2666,(R Z7212 u111 111),Z2666,Z2666⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3875,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1097,Z4993,Z1097,Z1097⟩,⟨(R u117 Z1913 117),(R (R Z6689 u46 46) u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2875,(R Z7584 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z378 68),Z4167,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1209,Z5226,Z1209,Z1209⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6898 u111 111),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z3078 u64 64),(R (R Z7791 u46 46) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u77 Z639 77),Z4470,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5512 u32 32) u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2414,Z7077,Z2414,Z2414⟩,Z3386⟩,⟨⟨Z888,(R (R (R Z4834 u32 32) u78 78) u96 96),Z888,Z888⟩,⟨(R u65 Z1689 65),(R (R Z5647 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2703,(R Z7274 u46 46),Z2703,Z2703⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34408 ok34408)
