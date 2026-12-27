import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s33611 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 1044919782924877850) (lf 90117)) (node (lf 127005338427555) (lf 1144046255673950320) (lf 990906280519008326) (lf 127005338427555)) (node (lf 7047094345) (lf 9298194960918998990938) (lf 7047094345) (lf 7047094345)) (node (lf 16980484325) (lf 140754334384208) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253521) (lf 3416479) (lf 936853181466918944) (lf 1253521)) (node (lf 97318524477583) (lf 1144052852273938476) (lf 97318524477583) (lf 97318524477583)) (node (lf 131955422724240) (lf 1130511268542185492) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056403) (lf 140746884055052) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1080959575597105159) (lf 140752253648932) (lf 10403111059)) (node (lf 1098981675319459988) (lf 125356405981236) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956933029609626) (lf 138002668584992) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 140752253468686) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832607387) (lf 1026932871938015239) (lf 1044938474622779448) (lf 14832607387)) (node (lf 12819292335) (lf 126456320278586) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 138002668585016) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 1153049057888632852) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3490135) (lf 1153030366593335322) (lf 1138823)) (node (lf 3825606697) (lf 918833285130780716) (lf 1153043564893814872) (lf 3825606697)) (node (lf 13758980291) (lf 1022398488668962828) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 7674485122781442850828) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403045515) (lf 138547391594503) (lf 1044943972181000224) (lf 10403045515)) (node (lf 62125695688749) (lf 112161863598126) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531287650886631444) (lf 1022413882503069718) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16980549861) (lf 999920072951316492) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517546404981246148614) (lf 1026919677798285319) (lf 7231979452087373643814) (lf 84023517546404981246148614)) (node (lf 1107989974220161190) (lf 9298194940028278063156) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139652943790294) (lf 1022420480512458788) (lf 139652943790294) (lf 139652943790294)) (node (lf 9408965512754617893054) (lf 855765297221861396) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12819030159) (lf 15435874309) (lf 122060555403320) (lf 12819030159)) (node (lf 17248526513) (lf 9372080998813587701818) (lf 17248526513) (lf 17248526513)) (node (lf 16175145189) (lf 1022431477239513148) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 7674593214670058078230) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3457381) (lf 140748494503968) (lf 1155205)) (node (lf 12550791339) (lf 963872580610506796) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 1130517865075179532) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856689) (lf 7674539165976971395084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956875) (lf 119855693643820) (lf 7010510435711887654948) (lf 9731956875)) (node (lf 3557187619) (lf 9298140893534214635566) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415303) (lf 124804904779802) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783927) (lf 78069083930638) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972893717) (lf 963870384741597238) (lf 8560289140584953397286) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 117659958689846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 1022420480646676518) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 8191102047635353419796) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 981902375571374166) (lf 990910677894496316) (lf 12013838499)) (node (lf 5167980613) (lf 126458199326806) (lf 5167980613) (lf 5167980613)) (node (lf 811051) (lf 1022431477373730878) (lf 811051) (lf 811051)) (node (lf 3309873) (lf 8191201127926667378710) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598023) (lf 3408241) (lf 104457765847072) (lf 598023)) (node (lf 1433647) (lf 16912449580) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1022424877082640398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 140746883858444) (lf 974931) (lf 974931))) (node (node (lf 11879456911) (lf 810743599364210734) (lf 8191201135623248773156) (lf 11879456911)) (node (lf 31339638464533) (lf 8855256909476329340980) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 124805710135328) (lf 14564384969) (lf 14564384969)) (node (lf 140753864818904) (lf 1153018271159943182) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1269899) (lf 963872583764852794) (lf 7674737344151785357360) (lf 1269899)) (node (lf 16980091067) (lf 8486529194683838267446) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 936845486160740400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260687) (lf 8560145015501272629268) (lf 3260687) (lf 3260687))) (node (node (lf 8412526037914533249156) (lf 1080989263820882020) (lf 990910678028714046) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 139654083887216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 1130517868967493702) (lf 1663147) (lf 1663147)) (node (lf 3473723) (lf 8560226081394077073430) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286727) (lf 3457357) (lf 6936723453919357091866) (lf 286727)) (node (lf 8486285992611741450374) (lf 1144052852743716988) (lf 1153043563685855302) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 9372081016405773746266) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 124809469722718) (lf 1957999) (lf 1957999))) (node (node (lf 1646745) (lf 3539325) (lf 1044939574134423584) (lf 1646745)) (node (lf 96218744414351) (lf 9371756733043346669614) (lf 96218744414351) (lf 96218744414351)) (node (lf 745555) (lf 1022435872601735188) (lf 745555) (lf 745555)) (node (lf 1728691) (lf 8191210129628363997196) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1144009971319816199) (lf 8560081975002093977638) (lf 14161240211)) (node (lf 65425170178103) (lf 139650057355316) (lf 65425170178103) (lf 65425170178103)) (node (lf 14832853197) (lf 15235514400) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 675621311724306452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832607373) (lf 1135019265209892940) (lf 999903577189630008) (lf 14832607373)) (node (lf 17114325167) (lf 8043744288718243676218) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243913) (lf 124809468690488) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211553) (lf 82467130441750) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3473755) (lf 8191327230915257237530) (lf 1204363)) (node (lf 11879653543) (lf 1026919677798285356) (lf 1153049062854688862) (lf 11879653543)) (node (lf 14698504331) (lf 137998104789004) (lf 14698504331) (lf 14698504331)) (node (lf 62129856913457) (lf 666609712812425228) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 95666571690028) (lf 1044949469739221024) (lf 1155085)) (node (lf 11215841098488869093392) (lf 119858445107246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 1022420479572934678) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 1153049057351761932) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282159251) (lf 1135006071070359604) (lf 1153025969352065062) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9372080995515052818484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973352481) (lf 1022425978070679588) (lf 5973352481) (lf 5973352481)) (node (lf 17249067249) (lf 972858889278324756) (lf 17249067249) (lf 17249067249))) (node (node (lf 104463940632718) (lf 16107217008) (lf 140752387293240) (lf 104463940632718)) (node (lf 17181425840) (lf 126457528238156) (lf 17181425840) (lf 17181425840)) (node (lf 15638241449) (lf 120958896332860) (lf 15638241449) (lf 15638241449)) (node (lf 3375405) (lf 792716001547780118) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3457383) (lf 999890383049900064) (lf 1105927)) (node (lf 837765199679471754) (lf 13690830892) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301381) (lf 1044959917515800588) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419117745) (lf 747674506507845644) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187857) (lf 125353386082348) (lf 1153012775078117412) (lf 1187857)) (node (lf 12550840499) (lf 9298185929530488422446) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 846761398985261082) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001705) (lf 891790796242812942) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268893333) (lf 1035927978779656246) (lf 120958090674224) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 131953610063926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 1022431475763118118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 990888684977258516) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 1135024762768031830) (lf 140752253845564) (lf 1351717)) (node (lf 125907840311491) (lf 125358956118106) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 1044959920871243838) (lf 1941731) (lf 1941731)) (node (lf 3473717) (lf 8191210135125922136086) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598041) (lf 3359091) (lf 122052099375136) (lf 598041)) (node (lf 34637904994319) (lf 1144031961552699436) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1044959917650018318) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 6936723446222775697420) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 837765197128482862) (lf 8191210142822503530532) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 102266661453876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909840411) (lf 15234170912) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007707) (lf 140747018272782) (lf 1007707) (lf 1007707))) (node (node (lf 12550627467) (lf 1026922978682372154) (lf 7969930285327948841008) (lf 12550627467)) (node (lf 16980091061) (lf 9371981917422762115126) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798918) (lf 124809335144496) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195157) (lf 1153029266679037972) (lf 3195157) (lf 3195157))) (node (node (lf 30239724216359) (lf 1144039658604183652) (lf 1044956072580546622) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 9371927891819419615318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 1044959921408114758) (lf 8389533805) (lf 8389533805)) (node (lf 3162431) (lf 1044956069896192022) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 8191147086930162090010) (lf 548875)) (node (lf 1384489) (lf 837765192095219756) (lf 999920077514719312) (lf 1384489)) (node (lf 15638012101) (lf 9372026978707803340900) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 17181728988) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 3441023) (lf 972885277557686304) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 8043600166933097791534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1130531059751780372) (lf 14430134419) (lf 14430134419)) (node (lf 1024117) (lf 1153029266142167052) (lf 1024117) (lf 1024117))) (node (node (lf 10182836929063844724740) (lf 837768495663366196) (lf 120957419585574) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 8855419039062914973748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 127558583386144) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529086) (lf 1153003977911222292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120958896783500) (lf 14362386518) (lf 999907975236206648) (lf 120958896783500)) (node (lf 12819325103) (lf 8855419042361449857082) (lf 12819325103) (lf 12819325103)) (node (lf 13282160193960348811304) (lf 17181925432) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457315) (lf 999881586956828694) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1597587) (lf 3375457) (lf 1153049058291286042) (lf 1597587)) (node (lf 15637815465) (lf 837769590141796396) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 124803965452300) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 990873291277369356) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887797121270329483268) (lf 100064484048940) (lf 140751984590880) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 138550143057966) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151126) (lf 124809334931478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 7305586271203111387150) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 1144013269854748679) (lf 1153030367398641702) (lf 7896026202252887867526)) (node (lf 1405154423445192728) (lf 8043618185729653817398) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1585318751787155488) (lf 124809335046180) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3162371) (lf 140747420729364) (lf 3162371) (lf 3162371))) (node (node (lf 122058542596238) (lf 16912523388) (lf 8191237177614407335996) (lf 122058542596238)) (node (lf 13356277955) (lf 9298185946023162839116) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 1130525564877914172) (lf 909421) (lf 909421)) (node (lf 3522861) (lf 8560081966206000955414) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3228009) (lf 855780690384781344) (lf 581639)) (node (lf 33538393350157) (lf 1080976068271767596) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 124804099473422) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445818464107209818288) (lf 855760899175350284) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957263) (lf 131948911886343) (lf 846766893926121508) (lf 5435957263)) (node (lf 12282388643) (lf 9298239972726016966702) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 1130517866014703642) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985305) (lf 999877188910317582) (lf 17248985305) (lf 17248985305))) (node (node (lf 1269787) (lf 1135007170581987382) (lf 1153024870511509552) (lf 1269787)) (node (lf 68723570860085) (lf 8486466144289054965814) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644005) (lf 1044959919260631078) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 972858889278521364) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 1035947770123173978) (lf 1153029269497610302) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 139652607492186) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958115) (lf 1022435875822960708) (lf 1958115) (lf 1958115)) (node (lf 3211577) (lf 1153029266813255702) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187975) (lf 3506547) (lf 882808885621522464) (lf 1187975)) (node (lf 91277957880799342247591950) (lf 1144034160575987756) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7583965201) (lf 137998641659924) (lf 7583965201) (lf 7583965201)) (node (lf 2007267) (lf 1153012773467504652) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 11677319175) (lf 8191246171619522560036) (lf 1812111379)) (node (lf 99517816152213) (lf 8855274923874838855732) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844702937114) (lf 138001326243872) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056411) (lf 1153029266276384782) (lf 2056411) (lf 2056411))) (node (node (lf 14698111123) (lf 1135009369000722437) (lf 1153035865627951152) (lf 14698111123)) (node (lf 69823216705583) (lf 112162668904506) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288167) (lf 1044959919931719728) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326229) (lf 8191291198819703324692) (lf 3326229) (lf 3326229))) (node (node (lf 88859811084653856798556166) (lf 1144040757645852677) (lf 7674737355146901635140) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 9371981935014948159574) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 1130522267685158992) (lf 7315693645) (lf 7315693645)) (node (lf 3178821) (lf 1153049058022850582) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1153024869035114522) (lf 1138821)) (node (lf 7046766631) (lf 1080959575597105196) (lf 1153049061915164752) (lf 7046766631)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 140753059471464) (lf 17114734831) (lf 17114734831))) (node (node (lf 9597722763) (lf 95666437472263) (lf 140750642249760) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 9371765740242601426990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5570600981) (lf 124804636344342) (lf 5570600981) (lf 5570600981)) (node (lf 958517) (lf 8560226075896518934540) (lf 958517) (lf 958517))) (node (node (lf 810731505810817156) (lf 963869285229969460) (lf 7010609516003201613862) (lf 810731505810817156)) (node (lf 105015642742935) (lf 8855464075059188760628) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 1022408385884373028) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106334) (lf 738671705165398036) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966546583) (lf 14630821978) (lf 140751447654456) (lf 14966546583)) (node (lf 17114325175) (lf 9298185936127558189114) (lf 17114325175) (lf 17114325175)) (node (lf 16175145191) (lf 1022424880169648188) (lf 16175145191) (lf 16175145191)) (node (lf 3260709) (lf 7674584207470803320854) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3514795) (lf 972867685371379744) (lf 106501)) (node (lf 3959791659) (lf 1135007169977434156) (lf 3959791659) (lf 3959791659)) (node (lf 12249124496039062568972) (lf 1022424876948422668) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192074449) (lf 7674521151578461880332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 112159112134700) (lf 1044957166320730144) (lf 1171471)) (node (lf 1080961229026295952) (lf 9371909855430677545006) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748119) (lf 1044959918186889238) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 693632410088325134) (lf 2023639) (lf 2023639))) (node (node (lf 3825410071) (lf 918834388467810358) (lf 8191327237512327004198) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 112162400469046) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811043) (lf 140754334023716) (lf 811043) (lf 811043)) (node (lf 3326211) (lf 990882087907393556) (lf 3326211) (lf 3326211))) (node (node (lf 2617548835) (lf 17046741118) (lf 7969930291925018607676) (lf 2617548835)) (node (lf 14161600707) (lf 9372026965513663807564) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 140752723607612) (lf 909411) (lf 909411)) (node (lf 3522863) (lf 120956345843734) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1630343) (lf 3457387) (lf 120958090608672) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 14630469676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 1022413881966198798) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 972854491231813644) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 138546786959367) (lf 1044925280483213348) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 7527091336166825705524) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 140752723329050) (lf 1777753) (lf 1777753)) (node (lf 140753999134952) (lf 7305658328797149446158) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1270064574753816586) (lf 918836587491065914) (lf 1153025970023153712) (lf 1270064574753816586)) (node (lf 12685107381) (lf 8486484158687564480566) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229124) (lf 846773493613166640) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326221) (lf 140747420925972) (lf 3326221) (lf 3326221))) (node (node (lf 125905424130211) (lf 1135026961187028999) (lf 7969930293024530235454) (lf 125905424130211)) (node (lf 12027664485213765386246) (lf 131956831289446) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859787) (lf 1044959921273897028) (lf 1859787) (lf 1859787)) (node (lf 3326265) (lf 8560181045397803286550) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1187973) (lf 3187075) (lf 999902477677985824) (lf 1187973)) (node (lf 97318524510375) (lf 1135033558256893996) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422757064) (lf 124804502323220) (lf 131955422757064) (lf 131955422757064)) (node (lf 2023651) (lf 8191147079233580695564) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 981880385338818606) (lf 1153035864822644772) (lf 10134659219)) (node (lf 1098981675319574692) (lf 8412634130898297126964) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122610379350171) (lf 138001863180320) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050675347516) (lf 1153035863346249742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684845205) (lf 13691297868) (lf 999920075367235632) (lf 12684845205)) (node (lf 12819325111) (lf 9371864826031473524794) (lf 12819325111) (lf 12819325111)) (node (lf 9076870068535266394310) (lf 124807186710584) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277079) (lf 999920073488187412) (lf 3277079) (lf 3277079))) (node (node (lf 100617059377319) (lf 1135039055815114757) (lf 1153035866970128452) (lf 100617059377319)) (node (lf 5436416069) (lf 8486529214475047567450) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 1130525566220091472) (lf 7315497005) (lf 7315497005)) (node (lf 3342661) (lf 936833390257373210) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 140747823382554) (lf 155653)) (node (lf 127005875298467) (lf 1144046255204073479) (lf 1153035867104346182) (lf 127005875298467)) (node (lf 7047159881) (lf 9371981937213971415130) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 124809335472216) (lf 15906676941) (lf 15906676941))) (node (node (lf 1384593) (lf 3441021) (lf 972881979022753824) (lf 1384593)) (node (lf 105015240155279) (lf 8412526041208705155118) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080978823225868432) (lf 1022425976996937748) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056371) (lf 1153024868095590412) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 1135002772535476270) (lf 1153043561404153892) (lf 12013723795)) (node (lf 1499191) (lf 126455917625396) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 118753900298272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345131228) (lf 1153043559927758862) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684796045) (lf 1035940073407561804) (lf 140750105313336) (lf 12684796045)) (node (lf 1564855) (lf 131953878499386) (lf 1564855) (lf 1564855)) (node (lf 62129454243941) (lf 124809065988152) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244315) (lf 7674539171474529533974) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3359067) (lf 990906277566218266) (lf 1204359)) (node (lf 7046832169) (lf 12080021548) (lf 1044957174105440350) (lf 7046832169)) (node (lf 14698520779) (lf 1022399588180606988) (lf 14698520779) (lf 14698520779)) (node (lf 1144046262788341934) (lf 8190993956846249820172) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11476787339) (lf 139646903238663) (lf 140750776483872) (lf 11476787339)) (node (lf 62125695688745) (lf 8412634127599762243630) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531287650483863572) (lf 1130500273559961622) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 16980549813) (lf 1044956069225103372) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256777044238889312262) (lf 1035926879268028468) (lf 7674701309857208188966) (lf 10256777044238889312262)) (node (lf 1107989974220161174) (lf 9371981916323250487348) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376071249) (lf 1022421580024102948) (lf 6376071249) (lf 6376071249)) (node (lf 17249067261) (lf 882786895388737556) (lf 17249067261) (lf 17249067261))) (node (node (lf 14966513807) (lf 15436128358) (lf 127558113624120) (lf 14966513807)) (node (lf 12752224432) (lf 117661435084876) (lf 12752224432) (lf 12752224432)) (node (lf 132506789388489) (lf 1130517868296405052) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260711) (lf 990883187553255446) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1220741) (lf 3506533) (lf 91263223513120) (lf 1220741)) (node (lf 11745452171) (lf 981886979388424236) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849541) (lf 1022435872064864268) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057660081) (lf 8191048000041778364428) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11745239183) (lf 119855827861548) (lf 7231871364596804927524) (lf 11745239183)) (node (lf 3557187603) (lf 9371927869829187059758) (lf 3557187603) (lf 3557187603)) (node (lf 119311441649815) (lf 137999044313114) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 846754799298019342) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825475609) (lf 981884783251111990) (lf 1153043561538371622) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 119858981978166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1022421580158320678) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8560036929110215540756) (lf 3178761) (lf 3178761))) (node (node (lf 11476983971) (lf 1026938371710943318) (lf 8191327249606954909756) (lf 11476983971)) (node (lf 6778593349) (lf 131955757547606) (lf 6778593349) (lf 6778593349)) (node (lf 614443) (lf 1022435875420307518) (lf 614443) (lf 614443)) (node (lf 3326257) (lf 1153024868766679062) (lf 3326257) (lf 3326257)))) (node (node (node (lf 204817) (lf 3441009) (lf 114354578456608) (lf 204817)) (node (lf 34637904994347) (lf 17046683692) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898132620) (lf 1022425976594284558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 6493992581253686394892) (lf 974899) (lf 974899))) (node (node (lf 14026940559) (lf 819750798618968110) (lf 1153024869706203172) (lf 14026940559)) (node (lf 64325255864341) (lf 9297978767246163886132) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384921) (lf 137999849668640) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 936826793187803150) (lf 2056315) (lf 2056315))) (node (node (lf 1532059) (lf 981886979388424199) (lf 8191246178216592326704) (lf 1532059)) (node (lf 1548469) (lf 8855464076158700388406) (lf 1548469) (lf 1548469)) (node (lf 1892455) (lf 1022431476434206768) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 1153025968144105492) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682161262724) (lf 1080989262411497479) (lf 8191327250706466537534) (lf 1026919682161262724)) (node (lf 127008023044291) (lf 139654889193596) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023323630321834) (lf 1022435875957178438) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506491) (lf 1153035863883120662) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 8191102050933888303130) (lf 548871)) (node (lf 8486322021408760414342) (lf 1144052852273938439) (lf 1153049061244076102) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 9298194966416557129828) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 138003609256030) (lf 7584211047) (lf 7584211047))) (node (node (lf 1646761) (lf 3359103) (lf 140750239547424) (lf 1646761)) (node (lf 105015105872015) (lf 7527091332868290822190) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 1022439171136667668) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 1153025967607234572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 1144009971924451374) (lf 1153018272770555942) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 8043744285419708792884) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 16846127136) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 7674521155976508391444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103364428988556) (lf 1144026463994478597) (lf 140750239547448) (lf 103364428988556)) (node (lf 2089151) (lf 9298122885732774887482) (lf 2089151) (lf 2089151)) (node (lf 62129454227529) (lf 138003608223800) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244321) (lf 855766396733489174) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3490139) (lf 999920073890840602) (lf 1335435)) (node (lf 15637749927) (lf 1035926877187244076) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1022407284762116108) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 6051198665889813790732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887652990688889487364) (lf 98959536521221) (lf 140751447654432) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 125356003328046) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 1022424877619511318) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 8559955861018387841038) (lf 8523800663) (lf 8523800663))) (node (node (lf 14429642899) (lf 1135006070465789959) (lf 8191237165519779430438) (lf 14429642899)) (node (lf 31339772813337) (lf 7527109351664846848054) (lf 31339772813337) (lf 31339772813337)) (node (lf 193520355442768) (lf 1022431475628900388) (lf 193520355442768) (lf 193520355442768)) (node (lf 2105597) (lf 120956211429396) (lf 2105597) (lf 2105597))) (node (node (lf 122056126677134) (lf 16107044871) (lf 140753058463800) (lf 122056126677134)) (node (lf 17181409456) (lf 131955086458956) (lf 17181409456) (lf 17181409456)) (node (lf 16175145161) (lf 124809335242812) (lf 16175145161) (lf 16175145161)) (node (lf 3440941) (lf 7674638250666331865110) (lf 3440941) (lf 3440941)))) (node (node (node (lf 122887) (lf 3539303) (lf 1044926379994693664) (lf 122887)) (node (lf 33538124898317) (lf 963882476215304236) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323589) (lf 140752723214348) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818464107210014928) (lf 792710503452639244) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1140973581) (lf 126452763508780) (lf 792723698129174564) (lf 1140973581)) (node (lf 12148170915) (lf 9371972905825460846638) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 1022420479841370138) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001689) (lf 936826793187606542) (lf 17249001689) (lf 17249001689))) (node (node (lf 14563877015) (lf 1080963973643681797) (lf 999895880608186416) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 138550679928886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076771388835266596) (lf 124809335062566) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293449) (lf 8191147083631627206676) (lf 3293449) (lf 3293449))) (node (node (lf 29140078338083) (lf 1135024762902249558) (lf 8560289152679581302844) (lf 29140078338083)) (node (lf 125907840344261) (lf 126458467762266) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056429) (lf 140752723623998) (lf 2056429) (lf 2056429)) (node (lf 3522869) (lf 1153025968278323222) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3391859) (lf 127550328602656) (lf 598057)) (node (lf 61027123601455) (lf 1035947767908483116) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843418185) (lf 140752723230734) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 7010510422517748121612) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 936845489248256140) (lf 837765192095219719) (lf 1153025969217847332) (lf 936845489248256140)) (node (lf 93091568025198314593222676) (lf 7896044232040197341236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033349713947) (lf 16844783648) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007675) (lf 1153024868229808142) (lf 1007675) (lf 1007675))) (node (node (lf 14698111115) (lf 1035930177802911802) (lf 990906279042613296) (lf 14698111115)) (node (lf 1564735) (lf 9298239977124063477814) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 138003474677808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227925) (lf 8191246162823429537812) (lf 3227925) (lf 3227925))) (node (node (lf 30239724199971) (lf 1144039658738401380) (lf 140752253861950) (lf 30239724199971)) (node (lf 1035945575462789254) (lf 9298185951520720978006) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194637) (lf 140752723689542) (lf 7584194637) (lf 7584194637)) (node (lf 3309887) (lf 140752253534230) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 1153018271965249562) (lf 286739)) (node (lf 2751782949) (lf 11677319212) (lf 1044956073788506192) (lf 2751782949)) (node (lf 14564335817) (lf 9372081021903331885156) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 17181925596) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812045835) (lf 3473791) (lf 120959432949792) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 8486322024702932336686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 140752723279892) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 8191246158425383026700) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268876947) (lf 918833288956182580) (lf 999890383050047526) (lf 10268876947)) (node (lf 105015642841255) (lf 9298140896832749518900) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 138004279394336) (lf 6376087639) (lf 6376087639)) (node (lf 14093884496544902398014) (lf 7674539170375017906196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120958896734348) (lf 14362001415) (lf 972891874627551288) (lf 120958896734348)) (node (lf 17114325179) (lf 9298140900131284402234) (lf 17114325179) (lf 17114325179)) (node (lf 13282160193960214593576) (lf 855787289937690684) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178789) (lf 1044917583901622294) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3408225) (lf 792723697592205344) (lf 1597603)) (node (lf 1044931881915957412) (lf 918834384642424876) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12249124497688531386436) (lf 846753702403866636) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111225344864161882050265136) (lf 8191020978444014092300) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13758472331) (lf 102258474057733) (lf 122060555403296) (lf 13758472331)) (node (lf 16174686383) (lf 139649654702126) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038389123694614) (lf 138003474464790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 7674521152677973508110) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 1144013270459334708) (lf 990906278371524646) (lf 1253401)) (node (lf 1405154423310975000) (lf 8855274924974350483510) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 827491) (lf 1022439172210409508) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 6493992585651732906004) (lf 3195139) (lf 3195139))) (node (node (lf 999903581216882830) (lf 16912449543) (lf 1153029269363392572) (lf 999903581216882830)) (node (lf 13624713411) (lf 9298194953222417596492) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 1044938474623098940) (lf 893027) (lf 893027)) (node (lf 3408175) (lf 1153018271696814102) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1171591) (lf 3309929) (lf 882802288551657504) (lf 1171591)) (node (lf 33538124849165) (lf 1135019264605519916) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 137998239006734) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464106941382832) (lf 882782497342226444) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214731789) (lf 131950455947308) (lf 855774093315080228) (lf 2214731789)) (node (lf 12282388627) (lf 9372026949020989390894) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 1022435873004388378) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580633) (lf 140747018076174) (lf 16443580633) (lf 16443580633))) (node (node (lf 50031738707987) (lf 1144014369836744758) (lf 7674701315354766327856) (lf 50031738707987)) (node (lf 68723570860077) (lf 9298122883533751631926) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 140752723427366) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 120956211626004) (lf 3244301) (lf 3244301))) (node (node (lf 88253503491431971867082756) (lf 1080983766262743130) (lf 990900782423916606) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 126459138850916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056431) (lf 124809335308356) (lf 2056431) (lf 2056431)) (node (lf 3227961) (lf 7674737329858134196246) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3539315) (lf 936852081955274784) (lf 1253511)) (node (lf 91277957943850287122169870) (lf 1080989262411497516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226405969936) (lf 1022407285298987028) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007251) (lf 7231916387398939181068) (lf 2007251) (lf 2007251))) (node (node (lf 3422724115) (lf 11678048302) (lf 1153030367264423972) (lf 3422724115)) (node (lf 103915996881045) (lf 9371783757939645825076) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 124807320944672) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 8191246159524894654478) (lf 2056379) (lf 2056379))) (node (node (lf 14698111115) (lf 1135009369605242938) (lf 990910677089189936) (lf 14698111115)) (node (lf 69823216672815) (lf 8043699252721969889338) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608413863) (lf 140752723509296) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162391) (lf 8560226080294565445652) (lf 3162391) (lf 3162391))) (node (node (lf 88859811120682653817520134) (lf 1144040758115811430) (lf 8560181070686570725444) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 9298239994716249522262) (lf 5436416071) (lf 5436416071)) (node (lf 7315693613) (lf 124809335406672) (lf 7315693613) (lf 7315693613)) (node (lf 3195205) (lf 792718200034033690) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 8191210137324945391642) (lf 1204357)) (node (lf 3288670245) (lf 1135002771930857516) (lf 999920078051590232) (lf 3288670245)) (node (lf 6107537483) (lf 124805710831654) (lf 6107537483) (lf 6107537483)) (node (lf 16175194287) (lf 639588115048153100) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 100064484048903) (lf 936857579513495584) (lf 10403029131)) (node (lf 1450033) (lf 102266258800686) (lf 1450033) (lf 1450033)) (node (lf 5973254165) (lf 137998775877654) (lf 5973254165) (lf 5973254165)) (node (lf 2072821) (lf 1153035863212032012) (lf 2072821) (lf 2072821))) (node (node (lf 1237015) (lf 981883683739484212) (lf 7231970444888118886438) (lf 1237015)) (node (lf 135802505322647) (lf 9298185932829023305780) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070935) (lf 1022413883442593828) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106302) (lf 747678904554356756) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819062927) (lf 14630838362) (lf 120960775290936) (lf 12819062927)) (node (lf 12819341489) (lf 9371972912422530613306) (lf 12819341489) (lf 12819341489)) (node (lf 132506789404873) (lf 891816086956720188) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 8191093041535610290198) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3375461) (lf 120957285204000) (lf 172037)) (node (lf 3959808043) (lf 1144014369366392876) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531337228) (lf 1130511268005314572) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192074417) (lf 8191029985643268849676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961448974183116652550) (lf 112155286667271) (lf 140752387293216) (lf 9961448974183116652550)) (node (lf 1466419) (lf 8412697177994545545262) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 1130531059885998102) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023607) (lf 1153006176531857422) (lf 2023607) (lf 2023607))) (node (node (lf 5972893719) (lf 12214902838) (lf 1153040263003439142) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 8412634131997808754742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 1022413883576811558) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 8191093040436098662420) (lf 3416479) (lf 3416479))) (node (node (lf 87650737709102135901454371) (lf 17046683655) (lf 990906279847919676) (lf 87650737709102135901454371)) (node (lf 8338874188302428700867) (lf 9372081008709192351820) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909387) (lf 140754334220348) (lf 909387) (lf 909387)) (node (lf 3211569) (lf 999881586957025302) (lf 3211569) (lf 3211569)))) (node (node (node (lf 139271) (lf 3506539) (lf 999895880608120864) (lf 139271)) (node (lf 90673421238059478307651596) (lf 15301640236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629901) (lf 124804099670030) (lf 130306960629901) (lf 130306960629901)) (node (lf 958547) (lf 120955674558476) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 139646903238700) (lf 140748494667812) (lf 5436088337)) (node (lf 1482805) (lf 7896026217641687826484) (lf 1482805) (lf 1482805)) (node (lf 729175) (lf 140754333941786) (lf 729175) (lf 729175)) (node (lf 140753999134936) (lf 1153012773601722382) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1270064576834265106) (lf 12483338298) (lf 7674728336952530599984) (lf 1270064576834265106)) (node (lf 1548475) (lf 8855419040162426601526) (lf 1548475) (lf 1548475)) (node (lf 9003074085041039229092) (lf 1022420481317765168) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162383) (lf 8191201126827155750932) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436579) (lf 1135026961925505114) (lf 990906279982137406) (lf 125906229436579)) (node (lf 12027736542807803314182) (lf 138553901154406) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859755) (lf 140752723673156) (lf 1859755) (lf 1859755)) (node (lf 3359035) (lf 1153030366324899862) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3219847) (lf 140750105313312) (lf 1253509)) (node (lf 105015240155307) (lf 1144040757645852716) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912656949392) (lf 846758100450377748) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023635) (lf 1153018271025725452) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1026916381478387758) (lf 8191327236412815376420) (lf 10403094675)) (node (lf 1098981675319574676) (lf 9371864822732938641460) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 122610245066955) (lf 124807857881120) (lf 122610245066955) (lf 122610245066955)) (node (lf 1711436586065756220) (lf 990910674807488526) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14832328853) (lf 13691314252) (lf 140752253747248) (lf 14832328853)) (node (lf 12819325103) (lf 117660227125306) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 124807320944696) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293463) (lf 1044956069761974292) (lf 3293463) (lf 3293463))) (node (node (lf 127005338443943) (lf 1135039056419192944) (lf 999920076709412932) (lf 127005338443943)) (node (lf 5973286981) (lf 8855464095949909688410) (lf 5973286981) (lf 5973286981)) (node (lf 16175177957) (lf 1044959922079203408) (lf 16175177957) (lf 16175177957)) (node (lf 3162439) (lf 972862187813208090) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 8191093043734633545754) (lf 90119)) (node (lf 127005875364007) (lf 1144046255808168048) (lf 8191327255104513048646) (lf 127005875364007)) (node (lf 13490512069) (lf 9298239996915272777818) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 1022439175700070488) (lf 16980484301) (lf 16980484301))) (node (node (lf 1646737) (lf 3473789) (lf 120959030247456) (lf 1646737)) (node (lf 131404458762415) (lf 8855247898978539700270) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1022431474555158548) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7674701295563557027852) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1144009971319816197) (lf 792724797640802342) (lf 14161207443)) (node (lf 34638441930791) (lf 131953475846196) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 124809065988128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 1153049057485979662) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832279693) (lf 1080976069681348684) (lf 936853181466918968) (lf 14832279693)) (node (lf 17114325175) (lf 138550948364346) (lf 17114325175) (lf 17114325175)) (node (lf 57731273498697) (lf 15235514424) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277083) (lf 1153006177068728342) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3391835) (lf 8560226083593100328986) (lf 1335431)) (node (lf 7046897705) (lf 963869282075574316) (lf 140752388325470) (lf 7046897705)) (node (lf 13758980235) (lf 1022401787203895308) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 1152999579327774732) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 95666437472300) (lf 120960238354464) (lf 13624270987)) (node (lf 62125695672361) (lf 9371864819434403758126) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531287650886516756) (lf 124804636540950) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 16443547829) (lf 140752253452300) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282175639) (lf 1035926877187244039) (lf 990896382766727206) (lf 12282175639)) (node (lf 1107986125593821334) (lf 9298239976024551850036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376071201) (lf 1022424878559035428) (lf 6376071201) (lf 6376071201)) (node (lf 17249067249) (lf 891794094777696276) (lf 17249067249) (lf 17249067249))) (node (node (lf 14966841495) (lf 15435874311) (lf 17181671480) (lf 14966841495)) (node (lf 17181425852) (lf 119860458373196) (lf 17181425852) (lf 17181425852)) (node (lf 132506789388457) (lf 972880880249536572) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 8191102048734865047574) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3408231) (lf 855775192826560544) (lf 1351813)) (node (lf 12550758563) (lf 1080966172666970156) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 1022439170599796748) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419314385) (lf 1153006176397639692) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11745222795) (lf 125353251864620) (lf 8191102056431446442020) (lf 11745222795)) (node (lf 3959873587) (lf 8486529190285791756334) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1022407285701640218) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 855761998686978062) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972959257) (lf 981884783385329718) (lf 1153049059096592422) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 125356540198966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 1022424878693253158) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 1153012774004375572) (lf 3211529) (lf 3211529))) (node (node (lf 12013854883) (lf 1035945570965700694) (lf 1153040264479834172) (lf 12013854883)) (node (lf 6778626117) (lf 138552827412566) (lf 6778626117) (lf 6778626117)) (node (lf 109412288176133264657432618) (lf 124809335259198) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375413) (lf 7674701301061115166742) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335889) (lf 3457393) (lf 118753161838624) (lf 335889)) (node (lf 34637904994343) (lf 981902372551442476) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 1022431474152505358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 8191093036038052151308) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 819750793317302279) (lf 7674701308757696561188) (lf 11879456909)) (node (lf 33538661720085) (lf 9371765743541136310324) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311374549144) (lf 124806381305888) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 120955808972814) (lf 1024123) (lf 1024123))) (node (node (lf 1794203) (lf 981886982408585274) (lf 8560181059691454447664) (lf 1794203)) (node (lf 16980091061) (lf 9371972910223507357750) (lf 16980091061) (lf 16980091061)) (node (lf 65427989127207) (lf 1130517867491098672) (lf 65427989127207) (lf 65427989127207)) (node (lf 3326223) (lf 7674728321559367811092) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682362613892) (lf 1135032459349426276) (lf 1153040264614051902) (lf 1026919682362613892)) (node (lf 963880284776317062) (lf 8412697199984778100822) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 124809335324742) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 1153040261929697302) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 1153012774407028762) (lf 155659)) (node (lf 8486322024707362447494) (lf 810743593928343596) (lf 990910679236673616) (lf 8486322024707362447494)) (node (lf 14027399365) (lf 9371981942711529554020) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 127558584336488) (lf 8523751535) (lf 8523751535))) (node (node (lf 7379454317793767374980) (lf 3383707) (lf 891820483057057824) (lf 7379454317793767374980)) (node (lf 131403384938639) (lf 100067235512366) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 1130525562193559572) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 7674728317161321299980) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 819754097153851444) (lf 855775192826708006) (lf 1220629)) (node (lf 34638307581975) (lf 9298122882434240004148) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353229) (lf 124809468690464) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 8191029990041315360788) (lf 2089087) (lf 2089087))) (node (node (lf 120956615032972) (lf 1144026464464650316) (lf 999906875724562488) (lf 120956615032972)) (node (lf 105015911309487) (lf 9371909862027747311674) (lf 105015911309487) (lf 105015911309487)) (node (lf 62129454227497) (lf 127558583386168) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277089) (lf 936831191234117654) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3539291) (lf 1044956070164627482) (lf 1597579)) (node (lf 11879653541) (lf 1080962874132037676) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 1022408384273760268) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797105876965343236) (lf 98964972404780) (lf 120960775290912) (lf 9887797105876965343236)) (node (lf 11216124826914660876304) (lf 126455514972206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 1022425977131155478) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 1153002877996924942) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 1144013269854748677) (lf 1153029267886997542) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 102266795671606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 193520355442720) (lf 1130517866685792292) (lf 193520355442720) (lf 193520355442720)) (node (lf 17249050865) (lf 999880487445200916) (lf 17249050865) (lf 17249050865))) (node (node (lf 122058542629014) (lf 16107233392) (lf 8191210156016643063868) (lf 122058542629014)) (node (lf 1597507) (lf 138552156323916) (lf 1597507) (lf 1597507)) (node (lf 16175145129) (lf 999902478013808700) (lf 16175145129) (lf 16175145129)) (node (lf 3457325) (lf 990888685111476246) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3178857) (lf 140748628738080) (lf 188423)) (node (lf 33538393350181) (lf 981896874993221676) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 140754333827084) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107210014896) (lf 76969572302860) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731791) (lf 126450682658823) (lf 8560081973902582349860) (lf 2214731791)) (node (lf 12148170899) (lf 8855473078959908634670) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 1022424877887946778) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798361) (lf 972855590743441422) (lf 16577798361) (lf 16577798361))) (node (node (lf 14563877013) (lf 1080963975053443126) (lf 1044931877552980016) (lf 14563877013)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (node (lf 130307766132933) (lf 1022439172344627238) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326217) (lf 1153018271562596372) (lf 3326217) (lf 3326217))) (node (node (lf 29140078370853) (lf 1026940570734198874) (lf 1153043563014766652) (lf 29140078370853)) (node (lf 918844288368394372) (lf 131956025983066) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 1022425980218163268) (lf 1941707) (lf 1941707)) (node (lf 3424567) (lf 7305793441184017317910) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 17180327968) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 1080983764853276716) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 140754333843470) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 7305658327697637818380) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 918829990421299246) (lf 8191237164420267802660) (lf 1204243)) (node (lf 103915996995749) (lf 8043618184630142189620) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696389844703002698) (lf 103360737280032) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072827) (lf 7674701296663068655630) (lf 2072827) (lf 2072827))) (node (node (lf 14698373275) (lf 1080966174076698682) (lf 8191291214212866113584) (lf 14698373275)) (node (lf 34638576148527) (lf 9372026953419035902006) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 1022439173015715888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 7969930269934786052116) (lf 3277077) (lf 3277077))) (node (node (lf 56628540203047) (lf 1135033558861054054) (lf 1153043563148984382) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 9371972927815693402198) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194605) (lf 140754334302278) (lf 7584194605) (lf 7584194605)) (node (lf 3350935) (lf 8560289131788860375062) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 999883785980280858) (lf 548899)) (node (lf 3288670247) (lf 981880382318559276) (lf 140752254009424) (lf 3288670247)) (node (lf 15638077641) (lf 9298240003512342544486) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 1130531064717836382) (lf 8523735087) (lf 8523735087))) (node (node (lf 5033271307) (lf 3506559) (lf 999906875724562464) (lf 5033271307)) (node (lf 8781505959783715651726) (lf 8855256906177794457646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 140754333892628) (lf 14698569875) (lf 14698569875)) (node (lf 958565) (lf 1153030365653811212) (lf 958565) (lf 958565))) (node (node (lf 12147925139) (lf 12080685108) (lf 1044926379994841126) (lf 12147925139)) (node (lf 105015642841239) (lf 9371927873127721943092) (lf 105015642841239) (lf 105015642841239)) (node (lf 8523604059) (lf 17181728800) (lf 8523604059) (lf 8523604059)) (node (lf 14093884496544365527102) (lf 8191048004439824875540) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403111055) (lf 14362402902) (lf 120960238354488) (lf 10403111055)) (node (lf 12819292335) (lf 9371927876426256826426) (lf 12819292335) (lf 12819292335)) (node (lf 132506789404901) (lf 1022421581634715708) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195173) (lf 140747554947094) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 855774093314916384) (lf 7158066364012550996100)) (node (lf 1400875) (lf 12214255660) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 1022420478901846028) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312605488510795824) (lf 1153002877862707212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758505101) (lf 102263507337260) (lf 127558113624096) (lf 13758505101)) (node (lf 16174686377) (lf 8043744282121173909550) (lf 16174686377) (lf 16174686377)) (node (lf 122610110882003) (lf 1022439171270885398) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089207) (lf 8191029986742780477454) (lf 2089207) (lf 2089207))) (node (node (lf 1677910037) (lf 837769595174993974) (lf 8191291208715307974694) (lf 1677910037)) (node (lf 1531963) (lf 9297996782744185028662) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 1044959919126413348) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 6936714443421567451156) (lf 3227907) (lf 3227907))) (node (node (lf 158331889188880) (lf 16912539772) (lf 8191246184813662093372) (lf 158331889188880)) (node (lf 14161584323) (lf 9371981929517390020684) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 1044959920737026108) (lf 893003) (lf 893003)) (node (lf 3440943) (lf 891795194289520662) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1237127) (lf 3342697) (lf 936845484885409824) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 1144026463994478636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 1022407284896333838) (lf 130306960629957) (lf 130306960629957)) (node (lf 9445818463007429755056) (lf 891789696731185164) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3288473613) (lf 138546786959365) (lf 936838887815708708) (lf 3288473613)) (node (lf 12550824099) (lf 9372080992216517935150) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 1130525562596212762) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248887001) (lf 8560027918612425900046) (lf 17248887001) (lf 17248887001))) (node (node (lf 50031738707979) (lf 1144014369366392839) (lf 990896383437815856) (lf 50031738707979)) (node (lf 68723570810925) (lf 9371909859828724056118) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497435301) (lf 140754334040102) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260685) (lf 999880487445397524) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 1080983766396960858) (lf 8191246185913173721150) (lf 88255274378863047984037892)) (node (lf 1026932878649892996) (lf 138553766936676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958091) (lf 1022439174357893188) (lf 1958091) (lf 1958091)) (node (lf 3277113) (lf 990900779739562006) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3252619) (lf 972880879511109664) (lf 1384583)) (node (lf 91277957943850287122137102) (lf 1135032458745249836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178579145) (lf 1022408384810631188) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007219) (lf 7674638245168773726220) (lf 2007219) (lf 2007219))) (node (node (lf 5570207763) (lf 963865986695086126) (lf 8191291207615796346916) (lf 5570207763)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825607806998102042) (lf 138001460477984) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 1153030365788028942) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 1144016568860000314) (lf 8191327243009885143088) (lf 14698373275)) (node (lf 1432213954964701230) (lf 8412634134196832010298) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 131407143297191) (lf 140754334122032) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211543) (lf 1153035863748902932) (lf 3211543) (lf 3211543))) (node (node (lf 88859811120685952419553286) (lf 1144040757645852679) (lf 1153030369411907652) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 9372026971011221946454) (lf 5973286983) (lf 5973286983)) (node (lf 8389501005) (lf 138003474939984) (lf 8389501005) (lf 8389501005)) (node (lf 3227973) (lf 855768595756744730) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1153025968546758682) (lf 1335429)) (node (lf 3825541157) (lf 1144009971319816236) (lf 1044956074325377112) (lf 3825541157)) (node (lf 6107521091) (lf 138001326563388) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 6493893502061884063756) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 1089543) (lf 120959567183904) (lf 11476770955)) (node (lf 26941189365801) (lf 9297996778346138517550) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531287650886631492) (lf 1022407285433204758) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 2007269) (lf 990910674673270796) (lf 2007269) (lf 2007269))) (node (node (lf 10256632912558071889926) (lf 981883683873701940) (lf 8191201136722760400934) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 9371972909123995729972) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587355) (lf 124805576065060) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099733975230) (lf 792714901499150356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966546575) (lf 15301910628) (lf 999917870841004088) (lf 14966546575)) (node (lf 17248542909) (lf 9298239979323086733370) (lf 17248542909) (lf 17248542909)) (node (lf 15638257865) (lf 1022425979681292348) (lf 15638257865) (lf 15638257865)) (node (lf 3162407) (lf 1153011674626949142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3391845) (lf 999889283538255904) (lf 303109)) (node (lf 3959775243) (lf 918836583665713196) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 1022425976460066828) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191877809) (lf 1153003977374351372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1215980696489771014) (lf 1089580) (lf 140753058463776) (lf 1215980696489771014)) (node (lf 3691421747) (lf 8486484154289517969454) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 140752723296278) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 738668406630514702) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 12214255623) (lf 999920074696146982) (lf 2214797333)) (node (lf 94905178124558541550600218) (lf 8855355989767643299894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 124805710282790) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 1153011674492731412) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 17046757502) (lf 8191291220809935880252) (lf 11208532131)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 1022424880303865918) (lf 909355) (lf 909355)) (node (lf 3244337) (lf 1044917583901818902) (lf 3244337) (lf 3244337)))) (node (node (node (lf 204807) (lf 3285391) (lf 1044931877552914464) (lf 204807)) (node (lf 90673421238057828838834188) (lf 15435874348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 846754801915494414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 999876089398689804) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 139646432804871) (lf 7231970443788607258660) (lf 5436219409)) (node (lf 33538930286629) (lf 8043600170231632674868) (lf 33538930286629) (lf 33538930286629)) (node (lf 729161) (lf 124805575901216) (lf 729161) (lf 729161)) (node (lf 135256306680024) (lf 7674638246268285353998) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1270064576834265098) (lf 12482723847) (lf 8191237171017337569328) (lf 1270064576834265098)) (node (lf 16980091067) (lf 9298140897932261146678) (lf 16980091067) (lf 16980091067)) (node (lf 8707908163813707907236) (lf 1022421580829409328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211535) (lf 1153024868632461332) (lf 3211535) (lf 3211535))) (node (node (lf 810740302977712260) (lf 1144034161180262490) (lf 8191291221909447508030) (lf 810740302977712260)) (node (lf 98531217821732469624815622) (lf 139653412798566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056395) (lf 140754334285892) (lf 2056395) (lf 2056395)) (node (lf 3391803) (lf 990906277297782806) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3375485) (lf 882809985133166624) (lf 1384581)) (node (lf 97318524510351) (lf 1135039055815114796) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823225868432) (lf 1022420479438716948) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023603) (lf 120955674755084) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1035923580733145134) (lf 999920074561929252) (lf 12013707411)) (node (lf 1098977826827436180) (lf 117659824472116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 138001997414432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711436586065690684) (lf 1153040261392826382) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684845197) (lf 981896877879017548) (lf 1153043562209460272) (lf 12684845197)) (node (lf 1564859) (lf 119859250413626) (lf 1564859) (lf 1564859)) (node (lf 9076843046387410583718) (lf 124807723647032) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326231) (lf 140752253517844) (lf 3326231) (lf 3326231))) (node (node (lf 127005875314855) (lf 1135039055815114759) (lf 140752253911108) (lf 127005875314855)) (node (lf 7047028805) (lf 9298185953719744233562) (lf 7047028805) (lf 7047028805)) (node (lf 16980517101) (lf 1130531063778312272) (lf 16980517101) (lf 16980517101)) (node (lf 3211591) (lf 120956614082586) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155655) (lf 3375437) (lf 1153011674895384602) (lf 155655)) (node (lf 6715398561535624495238) (lf 1144052852273938437) (lf 999920076843630662) (lf 6715398561535624495238)) (node (lf 14027399367) (lf 9372026973210245202010) (lf 14027399367) (lf 14027399367)) (node (lf 1135039063399366860) (lf 1130525566756962392) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1384601) (lf 3506557) (lf 999903577189629984) (lf 1384601)) (node (lf 131403519221903) (lf 9297969756748374245422) (lf 131403519221903) (lf 131403519221903)) (node (lf 712787) (lf 1130517865612050452) (lf 712787) (lf 712787)) (node (lf 1859763) (lf 990896381021896716) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1144009971790233646) (lf 8191147093527231856678) (lf 12013756563)) (node (lf 34638441930775) (lf 138550545711156) (lf 34638441930775) (lf 34638441930775)) (node (lf 139103053766861) (lf 138003205521440) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345000124) (lf 675621310113693716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607381) (lf 1080976068271767559) (lf 120959030247480) (lf 14832607381)) (node (lf 1564847) (lf 139650460008506) (lf 1564847) (lf 1564847)) (node (lf 57731273498665) (lf 16846127160) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178785) (lf 792716001010778134) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3440987) (lf 1153035864151556122) (lf 1597575)) (node (lf 11342766245) (lf 981883680853491756) (lf 140753059414120) (lf 11342766245)) (node (lf 14698504387) (lf 124803965255692) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913489) (lf 5682263784414951669772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 95660598984711) (lf 999913472794427424) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 117659421818926) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 846759199962005526) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1153043559793541132) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 1080962875541815348) (lf 8191210143922015158310) (lf 14429659287)) (node (lf 1107989974220062870) (lf 9372026952319524274228) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376005665) (lf 1130511269615927332) (lf 6376005665) (lf 6376005665)) (node (lf 2105599) (lf 936830091722489876) (lf 2105599) (lf 2105599))) (node (node (lf 14966841487) (lf 15436144742) (lf 1044957166320730168) (lf 14966841487)) (node (lf 140750240579760) (lf 125358016593996) (lf 140750240579760) (lf 140750240579760)) (node (lf 15638241481) (lf 1022435875286089788) (lf 15638241481) (lf 15638241481)) (node (lf 3326247) (lf 1153012774138593302) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3424615) (lf 891803990382395424) (lf 1613957)) (node (lf 12550758539) (lf 1144016568389681196) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 1130525561656688652) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789224625) (lf 738667307118886924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 783705509597364358) (lf 125351036813319) (lf 8560036937906308562980) (lf 783705509597364358)) (node (lf 12282405043) (lf 8855464071760653877294) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 1022408385213284378) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 882783596853854222) (lf 16577650871) (lf 16577650871))) (node (node (lf 5973155865) (lf 1026920779524898870) (lf 936845484885475376) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 126456051843126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280644) (lf 1022425978204897318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 792714902036152340) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 999920076172542012) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 139652339056726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 138003474792510) (lf 1958125) (lf 1958125)) (node (lf 3424565) (lf 990896381692985366) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598033) (lf 3482023) (lf 14764408864) (lf 598033)) (node (lf 26941189316623) (lf 1135024762163740716) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1130517865209397262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 1153011673955860492) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 819750798753185838) (lf 990896382632509476) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 7527109350565335220276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 138000520839200) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 1044913185855307790) (lf 1040507) (lf 1040507))) (node (node (lf 12550627475) (lf 1026922978548154426) (lf 1153030368069730352) (lf 12550627475)) (node (lf 2072765) (lf 9298194941127789690934) (lf 2072765) (lf 2072765)) (node (lf 57731273252903) (lf 1022435874480783408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178773) (lf 990899680093700116) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 1135032459483644004) (lf 999920076306759742) (lf 1368103)) (node (lf 1035937878814244998) (lf 8486484176279750525014) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194661) (lf 1130525565549002822) (lf 7584194661) (lf 7584194661)) (node (lf 3178813) (lf 999920073622405142) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 990888685379911706) (lf 286731)) (node (lf 8486322024707295297670) (lf 819750793317302316) (lf 1153040265822011472) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 9298240002412830916708) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 138004280344680) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3408255) (lf 936856480001851424) (lf 1138699)) (node (lf 7010555477762724118670) (lf 7896026214343152943150) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 1044959918052671508) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 8560172032700990390284) (lf 8389566565) (lf 8389566565))) (node (node (lf 3556974613) (lf 837768490630152197) (lf 936839987327336486) (lf 3556974613)) (node (lf 65425170161703) (lf 9371909858729212428340) (lf 65425170161703) (lf 65425170161703)) (node (lf 138553297944780) (lf 138003608223776) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544902529118) (lf 8559964871516177481748) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120958896783508) (lf 1144026463994478599) (lf 140750642249784) (lf 120958896783508)) (node (lf 12819325111) (lf 8412697184591615311930) (lf 12819325111) (lf 12819325111)) (node (lf 13282128667113555558440) (lf 17181728824) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359011) (lf 120956345647126) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1335443) (lf 3318163) (lf 140752253567002) (lf 1335443)) (node (lf 15637749925) (lf 1144013269854748716) (lf 15637749925) (lf 15637749925)) (node (lf 42336231399437) (lf 1022413881831981068) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992464) (lf 7231790286609372577804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017446539126980612) (lf 98959536521223) (lf 999917870841004064) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 131953073193006) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151174) (lf 1130517865746268182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 6124994650483552600078) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429905047) (lf 1144013270325116980) (lf 8191246172719034187814) (lf 14429905047)) (node (lf 11511025036863824265240) (lf 7896044233139708969014) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 193520355377184) (lf 1022435873675477028) (lf 193520355377184) (lf 193520355377184)) (node (lf 2105585) (lf 1044916484389994516) (lf 2105585) (lf 2105585))) (node (node (lf 122058542629006) (lf 16912449541) (lf 1153025970828460092) (lf 122058542629006)) (node (lf 4765294659) (lf 139651667968076) (lf 4765294659) (lf 4765294659)) (node (lf 8855486620552901755048) (lf 1022439173821022268) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506477) (lf 8191147084731138834454) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3211625) (lf 96760781733920) (lf 319495)) (node (lf 26941055082509) (lf 1026932871938015276) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 1022399588314824718) (lf 130306960662733) (lf 130306960662733)) (node (lf 8892402629997261095088) (lf 846753699786391564) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288473615) (lf 131950321729580) (lf 1153018272636338212) (lf 3288473615)) (node (lf 12550856883) (lf 9371981913024715604014) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 1022431474957811738) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985321) (lf 120955808776206) (lf 17248985321) (lf 17248985321))) (node (node (lf 118757524684948) (lf 1080963973643681799) (lf 140749299974192) (lf 118757524684948)) (node (lf 33539064504365) (lf 8043744286519220420662) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132901) (lf 1130525563401519142) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178765) (lf 936830091722686484) (lf 3178765) (lf 3178765))) (node (node (lf 55528357437477) (lf 1026940570868416602) (lf 1153049060572987452) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 138553095848026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 1022431477776384068) (lf 1941675) (lf 1941675)) (node (lf 3178809) (lf 8191237156723686408214) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1106053) (lf 3473779) (lf 855787287454646304) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 1135026961187029036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965257) (lf 124804502126612) (lf 7583965257) (lf 7583965257)) (node (lf 2056437) (lf 8191102043237306908684) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 11678031918) (lf 1153029267752779812) (lf 1543675923)) (node (lf 103915996995733) (lf 8412553066105004310580) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696389844703002650) (lf 124807186710560) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089211) (lf 990896381156114446) (lf 2089211) (lf 2089211))) (node (node (lf 12550627475) (lf 1080966172666970119) (lf 8560226095687728234544) (lf 12550627475)) (node (lf 69823216705591) (lf 9372080996614564446262) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777095) (lf 1130525564072607792) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293461) (lf 990906277163565076) (lf 3293461) (lf 3293461))) (node (node (lf 88858040197222780681601030) (lf 1135033558995271782) (lf 1153049060707205182) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 9298194958719975735382) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 1022435876628267088) (lf 8389501029) (lf 8389501029)) (node (lf 3547567) (lf 1153043560464629782) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 140747823579162) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1035923578652311596) (lf 1153043564356943952) (lf 3825541159)) (node (lf 15638143177) (lf 9372081023002843512934) (lf 15638143177) (lf 15638143177)) (node (lf 16175194343) (lf 140754334498910) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812062219) (lf 3539327) (lf 1044942872669356064) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 9297978763947629002798) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 981902380672499858) (lf 1022401787874983958) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564533) (lf 990906276626694156) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957909) (lf 12080701492) (lf 140748628885542) (lf 12147957909)) (node (lf 100617327796375) (lf 8486529193584326639668) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 17181925408) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 1153006176934510612) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819062935) (lf 14630469637) (lf 999913472794427448) (lf 12819062935)) (node (lf 140200551833775) (lf 8855464078357723643962) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638257893) (lf 882808887701962812) (lf 15638257893) (lf 15638257893)) (node (lf 3227941) (lf 738672806019235862) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3490145) (lf 936838887815544864) (lf 1089541)) (node (lf 3154485291) (lf 981884780365135916) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 1022421578413490188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312604388730732592) (lf 7305586270103599759372) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 918813498284261508) (lf 102258474057735) (lf 17181671456) (lf 918813498284261508)) (node (lf 16174686353) (lf 9298122879135705120814) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 1130525562327777302) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 1153003977508569102) (lf 2023655) (lf 2023655))) (node (node (lf 2214797335) (lf 837769590141796359) (lf 1153035864956862502) (lf 2214797335)) (node (lf 34638710399003) (lf 9371783759039157452854) (lf 34638710399003) (lf 34638710399003)) (node (lf 811075) (lf 140752723410980) (lf 811075) (lf 811075)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 17046683653) (lf 1153030368875036732) (lf 1335331)) (node (lf 13624729795) (lf 9298239989218691383372) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 140750105632828) (lf 892971) (lf 892971)) (node (lf 3457327) (lf 936831191234314262) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3359083) (lf 972874282441244704) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 14362001452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 1022408384407977998) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 936825693675978764) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 138547391594540) (lf 120957285367844) (lf 5435957261)) (node (lf 12550824083) (lf 6863008549512073887796) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 1044959918455324698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153056760913527000) (lf 1153011674090078222) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1270046982567772170) (lf 1144014369970962486) (lf 8191210149419573297200) (lf 1270046982567772170)) (node (lf 1423205656064065580) (lf 8412697182392592056374) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 134705543946405) (lf 124806381371440) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293453) (lf 1044916484390191124) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414891845003001860) (lf 1135026961187028997) (lf 1153030369009254462) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 139653278580836) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 1130525565414785092) (lf 1958059) (lf 1958059)) (node (lf 3309881) (lf 8191246163922941165590) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3449251) (lf 120958896013344) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 1144039658134208556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579089) (lf 1130500273425743892) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 990888684440387596) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 981880385204600878) (lf 8560226089090658467876) (lf 1812127763)) (node (lf 846776247694688404) (lf 8043699249423435006004) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610379350219) (lf 124807723647008) (lf 122610379350219) (lf 122610379350219)) (node (lf 1711436586065756268) (lf 990906276760911886) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403094669) (lf 1144016568389681159) (lf 1153040263674527792) (lf 10403094669)) (node (lf 1432213954964668462) (lf 8855355991966666555450) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 135805189808295) (lf 103360737280056) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227927) (lf 8191327227616722354196) (lf 3227927) (lf 3227927))) (node (node (lf 96218610196643) (lf 1144040758250029158) (lf 990906280384790596) (lf 96218610196643)) (node (lf 7047028807) (lf 9372081014206750490710) (lf 7047028807) (lf 7047028807)) (node (lf 8389500973) (lf 1022439175163199568) (lf 8389500973) (lf 8389500973)) (node (lf 3293509) (lf 882790193923620890) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 8191246166121964421146) (lf 1597573)) (node (lf 7046766629) (lf 819754091852234796) (lf 140752254074968) (lf 7046766629)) (node (lf 6107521035) (lf 1022395190134030348) (lf 6107521035) (lf 6107521035)) (node (lf 16040911023) (lf 6936615359831718608908) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 131950321729543) (lf 999907975236206624) (lf 13624254603)) (node (lf 26941189365777) (lf 9371783754641110941742) (lf 26941189365777) (lf 26941189365777)) (node (lf 1531272257321074708) (lf 1022408384944848918) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2007221) (lf 1153040261258608652) (lf 2007221) (lf 2007221))) (node (node (lf 10256777027746147745798) (lf 1026919680013271092) (lf 1153024869840420902) (lf 10256777027746147745798)) (node (lf 855784546461073558) (lf 8855473082258443518004) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114587351) (lf 846766896543399972) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 81367618813972) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966841499) (lf 15301927012) (lf 140751984590904) (lf 14966841499)) (node (lf 17248542897) (lf 9372026955618059157562) (lf 17248542897) (lf 17248542897)) (node (lf 15638257833) (lf 936852083230507068) (lf 15638257833) (lf 15638257833)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 565253) (lf 3424613) (lf 1044925280483049504) (lf 565253)) (node (lf 11745452195) (lf 12482723884) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301387) (lf 1022431474018287628) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507057856721) (lf 693631310576697356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1215997189231337478) (lf 117656670355500) (lf 6936723459416915230756) (lf 1215997189231337478)) (node (lf 3959857203) (lf 8855419035764380090414) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 140754333909014) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 792711602964267022) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 12214919222) (lf 140752253665318) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 9371864823832450269238) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 846767996055027750) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 7010510426915794632724) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 981902372551442439) (lf 1153035866433257532) (lf 11476967587)) (node (lf 6778560579) (lf 125358687682646) (lf 6778560579) (lf 6778560579)) (node (lf 811083) (lf 1022425979815510078) (lf 811083) (lf 811083)) (node (lf 3260721) (lf 140747555143702) (lf 3260721) (lf 3260721)))) (node (node (node (lf 335879) (lf 3375473) (lf 140749299908640) (lf 335879)) (node (lf 90673421238059478307602444) (lf 16107044908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 1022420479036063758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 1044912086343483404) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 139647037456428) (lf 990895283120865316) (lf 9731956877)) (node (lf 33538930286613) (lf 8486322028001467220020) (lf 33538930286613) (lf 33538930286613)) (node (lf 729113) (lf 137999715434528) (lf 729113) (lf 729113)) (node (lf 140753999036632) (lf 990888684574605326) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1269907) (lf 12483354682) (lf 1153029268558086192) (lf 1269907)) (node (lf 12685107381) (lf 9371927874227233570870) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 1022424879364341808) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244303) (lf 7674701299961603538964) (lf 3244303) (lf 3244303))) (node (node (lf 1026913085091496068) (lf 1035953267547095140) (lf 1153035866567475262) (lf 1026913085091496068)) (node (lf 12027736550504451858438) (lf 138554572243056) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2056363) (lf 1022431477910601798) (lf 2056363) (lf 2056363)) (node (lf 3440955) (lf 8191291199919214952470) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3391869) (lf 891817184522125344) (lf 1646725)) (node (lf 105015240155303) (lf 1144046255204073516) (lf 105015240155303) (lf 105015240155303)) (node (lf 131955422757008) (lf 1022424877485293588) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056419) (lf 999876089398886412) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1080959577006932014) (lf 1044956070835716132) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 119858847760436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 124808529051680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050675347516) (lf 999920073085534222) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832328845) (lf 1026932874152804428) (lf 1153049059767681072) (lf 14832328845)) (node (lf 17114325179) (lf 125356808634426) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 124808529051704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 1153043560330412052) (lf 3162395) (lf 3162395))) (node (node (lf 100617059360931) (lf 1135039056553410672) (lf 1153049061109858372) (lf 100617059360931)) (node (lf 5973352521) (lf 9371972930014716657754) (lf 5973352521) (lf 5973352521)) (node (lf 16175177933) (lf 140752723771472) (lf 16175177933) (lf 16175177933)) (node (lf 3227975) (lf 999883785980084250) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p33611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc43238d7501b2384c28784e5085611dc22881870302129c9b38c4d192a336c28a8039012603c470b80ad097e1d4465f887b009a1dd408f4ded93d619bc33b86d90b3216ac36d936100e6138c0a58cbf0de21bbc29083eb1c2e37b45df84ad17c927ae33b866f0db64d8437886ef17fe27ac2718bed0a264da29b6c3bd093927ae37793610cde19dc36c85ad0b564d8c37889eb13d2174c9ac865126d711dc2878e12a6d3148470b5367939e27340464bbf8a322efa4b4c96912ce4d62408c74710ea20429b2c05305311e5e43a8796a6c727a44f5808ca6c319dc337935f8b421b629aec0e301194d6e15983a8a6b30adc15a808c867b08e41a9833ca6af48e434885b50ded13d619e87e509e94d5624683b907c94d4e0c09084905b0b5c16a84208fcb1f943f7882ca6a31bbc35e861d0e354d3e375836f106d207e43b881ea69b136c90f534b81d202329a4c7ef0fc921264338848a5b3171496c87e0a5af1bac1b792d69117222c3ed87118dce1c443318338a68f20cc2965345a4de21f29a1c63105360a429a0c48b0a2613b299fc2510c694cf64408832a6770d6c0b6931ea6730d6c98f53378d52184438753358bb21a1428152f9904a4be2999c5830c614cc62fe872d0e094cbe37982cf06f20d2a996c411011948ce379837d068d48c63799231069248cc16a82d725f949ae37987070e1219d4935477f90f21dfa995c78d0e931d2403652318de61784122824724614ca63c587d390ea1f4a411c35b10454c9e1ad8163263d1f5e41787d6a64b122c25853238c1a1c3a42cc8590b894c8630c8718a5f71bcc34482d505ae4bec282473b8e7621fa976c6e9083617d4976531f8de609041bd8346a63b09042f147418dd220943a092f89047058c98a474190461c3c3a0865710fa1bda98dc88d10454be637484f109de16ec97c47158dce1c5241bc6ad0e252096372888b111e1d0439d887d104a4c6a39ec73d106d4af603692bd06654c6e27884ef0b6a196c37b53198c1a1ab4387531789b612c298ac6f3059e0e3c1a253098bee4c2438753138de605d497a44d58d8e04bc19444cf89aa19ec26753118c2a1b9c35683730e214c3e37386f7261b4b84985c6e70d521844388456d8a6a15b2984d2e10df94c1e1cb871aa60b08ac113855aa60714f42a08208a6031bfc42bc5c510fa223442b482b8e7a20aa97fc88110494bf621492fb884e00d2210c425084200d2423c84711214be6330870ea5ef14fc2a08034a5eb123428d85049013219c40452f38c624bc643f888110c1434e112821f21a54bbe91a885ea5db223c39d882511161d0443e86f70cb613b2975c60d25d31b9c38852e78c06178a972c53b0d4218042ad52e38d8e04bc19152e1a59e222a3dcc68909ad1cfe39f87b88f6b1ed4423c877108d4b7e11d826ea5bb08dc150826ea5b71c5c965826ea5b3219c42c52d7858a0ce296ac48d0d8e146c09784d68e1f1b9c38752d388d218ba403c823111a201a968c823259f223443e47b790ce1eda966c6e704760dc413b871725971edc4338892a593081c30f820aa58f03e408c52c580ae081c30f928aa5871aec36e52c180ae101495092baa57f0cc403692bd8faa1d2642e8748a5770ec41f34301808a089c0de81e085ef0bdc33a8300a573015c114827f040d4ade43d878882bb123427f415b82ba00340ad52b581a606d2959c0ff01fa1a2a958c005000e055a957c2c906854ab61638322a45b1b1491652ab880e11f2954c67d0d121332953c4b5097a1a2a952d2a5209e089482e52a58442088c83552a38ae6102c94a52a18a7a15d42f1529f837a077c0ee86a505f54a760de81dea533016494c433b86a60cea94dd07f07ee422284bd29b21420fc484b529b87ee0ff48465299876e0f9294ac05725294a5e0078001043a074a94ac20b00660fa2949c40709014a463228482a51f0164205808ca51b42f431690aa8f2b21ec3ca528b844e015c0de820aa51309fc943c05704520832942c011000a000403683d90e861fee43c87faa5071bbc35a927ca5031d0493fc87d0dfd49f631083890e3549ee37686010d421c1293cc381074949de20a808ca4eb49d437f887d0e821f6c43483390b8219aa93ac5b30b6e19ac19c927390da21dc3ef44af810213920b9c48709b612ba0b8c17102e600d2938c48d0de2141421383e6a4df22343ed52518dce0b143568341249a1c4223fd2510a5511e623c808508fd48be9178504a4db1b9c1b8861504761c54926833ca48b14cc34b85f3248949ae2e78342a4d304bc268526785920bfa932c4db0a55498e376872b0e09498629d8558a4bf1ddc43a875ea4bb1b1c345524f86ce493a92dc3a30392496614d8256a4af1bc42118502a4ab04bc0d65253881e1b5a928d2351061493e34d86ed0e561c1a924c3c90069490e34985f706aa1be23eec6e724850cee37392490e8221f419d87dd0e76223c921c7130e2a195c2d886f886770cec32e9242a49b223c925c8810fb9492637387db11160cec3318712a48f0afc19c524583a2152a921c33d0b6e1be2920c35b068548fe3738823104a1d0439d887d111e1bdc2d8870ea47b0b1419f523b859e0b5410552398dd2122427652378762101434e83d0a46b223444552338a061a241a452318a0648be2498495006948b629e861f040a15fa915c6c10e41) (ReplayFast.packedGroup 6 0x4eda4cec045133a244288cc66f00fa01bc14f82b312d2166479f9283136222b446588b511b61a4c86088b106de4c34023855927822312860c38107513cfe159861b04820dec148923b24810a7e0218045274a0a7a735c37106da254a693c8b1114a0db445a46ff8a6a184c35890c08df3232c45888a5116a14d430986b103da08ec9b0429f8cde26c437f80470ab2226c14f93b90df2238448f8911125e17bc347896b84761eb2445c6bb1a4d1be6337829f277226c437f889b008e1564349896b0bee1be447d896713d208dc3d6c37111151be633789b10dfe226c14f896b03a21eb447482390df11eb64d8889b046e074437cc5f70d261b9437c888510ce1eb492c83a8933b0744875496b92d6229243fd33d10fd25ae9dc86ff1cd622d41b888da853f24540238559133a26c433786ff11360a7c79f82bd06d61b944b5911911d125ae33789b10dfe226c14f8f3f003a17dc349806f00fa0c0c103836b0dca25ac940924692d707449de8045274625aa860c1ed0ad5226e4f3891106aa22d214fc36b0dfe011c2ac90c10bee0a7c470891f121a244411b868f070a24bc445c6150fb71b94445429f8bee0dac37280470ab200dc3498383126a251c44d88e304760afc923853303a21f6c446883b0f521f142a4854b04ae0b9c174822307fa0a7c890c13f257d446611c8339221b1f6c446927ea18322b479fc36b1cd71bfc34986e5008e156445288b5118a491c2f792808f6b19cc25c86da8dff499c037807d003a01fc00f93bb040e4ef40228041008e15641be93b9279a1bfc3da835511c224bc491837303da43041298e6a8f6b010c02288a511b622b4465837303da43041728f3e8dff01bc03e801d040e0104022804722324f1435686ff11c2247c4918615046e0dcc29981ed224243047358545049e15ac3da826e8dff01bc03e801d040e010c02286ff11f6277c1b981ed21823cfc170910c8dff17dc0e882bd0d2601bc03e801d040e01149e586ff05ce0c1486446ff8dca1f2c3f788890dfd4f160228907125e27a44f981d12789446645288db11960dcc0f6835b22314f364a3890d11c622c42f781d1046e0d549e6825711c601bc03e801d040e01149e5826521914f3637287b10fde222492153cb808a43aa9e4c533107615249e3c5810db149fe34785ef0dca49fa9e2c1ed06b642fa9e1c68f278317bc9dfc6e50df14ef629e897ca7771aec1678379272a0c8c98182090b32185c36f857909860f929dcc6b51a714ede299883b0f52152412b8581053619329dac7c92767219c3d653b1a1c63d741709182a4cf0d7c02180450d3e499a37dc6e50df5491e11d924692fb166435b897ca75f4b3c0f3829b04dd4eb60e890e2a59f166430b864c91171be4967888aa5034a043ed53ab85b21a2a9cec69f27394ea6375823b06da0ce29d3c043008a4e961b182f6a74707b486453a1907e21dc3d553618ad64d8419c539f8f6e1f82939d2730cd54e760218045058e0bf29cdc2131aa14e0e9c1806ca73309f4141834aa72f01b49c180b0a72b0de41905393878a43ba9c8c10f257d34e630c871a9a4f0e0c1904c9587060ea2640c88d0fb60ce261dc1d1217d25f630b857a900f201c21949698c360acc32648c98d761b622acc53b0d3a16842ac466f92d232543378647117a010402288c89083219c42048c99aea34e41278c4c8cdf25a40208047192a16642c088c90bba174c328846113620acc33746e38a2a4c22337c68f0086011437886ef0dc61a0c379866f187626344c18959117225f447686a906a612241b89275057e0bf44894c3b8d1e17bc0218041008a011c29986e30d0619bc1e2854718763204693883f10ee220c37f834d04a60b9417f88ac8ad318442b4474790ea1d1c0364811902201b29c5c68f0bde14cc17e82fb03920d349c0c5490df24dae41f8877110525a69b5938b0ba619444b486f10dde19dc337935927021b6a9c7c27f04114e3625d84c303611dce43c8772a7131bc4377938890d72204435866aa717015c02a86830cee0c9449f8cbf27160c2c6c8538b80ae35529b5cc9512d219dc337936b0db54da69b487768ed321ec3b453898a424dec6f35387945e0d4452353839bda1d129b5c6f126d6191c2d693830ba6014c2ef80570526015433b8683064a36446ba8cbf18da3554185826711cd4e16077811ea7071bc4377808d2703138c290937f9c2e4dee377937b26fb144c28a8bc6a6f71bc43778bbd97a2145c5de537985560cc43e987bca56f06d43a8d2b70ea14dde1b583a8a6eb0dcc54e49eb966a27ac5b747cd90ee1f329b9c69710db21dc436866aa6e31e1c3adc8790eb54da643a878a94eb29d45f1536190921f829afc36d16dd37b643d875094eb2f3c28c8bc494530dbc4f5c371152d279e1a983511159232633b866f26be23224b4c6770ba619bc2d5864b08261b5a464cded13d619dc33786d90b5636ec4b488c9069e0d4453a49698de625a41d548c98d0619bc51482fb008623244f3936091930d4c02188c926c34d641d54a2996360d4c5144c958cee19bc36c49eb9a2e19bc33b86d90db64d846c889eb1bda4da470080db1b22050c33786770db216ac36d85271c26385c378850f09ca10ac0c481870302129c25f8c4d192a336c65f8039012603c402680ad023e4dbe3a8887b0ee94da60a185ab0b5a)) (q (ReplayFast.packedGroup 6 0x1adc2cb86d8a80706f42ad540187620f929cbd397110d4ffe1158206a7fb221c37b53fb8d224f529fcd0b1214612ac7ca43cb8c060f2c93053f790d6223a9fac3c526ad4fce34d938b082e1b6a381c69b0e054d1e26d8881268d4fc614a8297047e082a9f7c2190e8d4fb61208342a7d7074492853e981b24f9e3a287c105554b6e2f892daa6af4d5c93853e5a5a24efa9f1c5f7277d220697f873b11014f861e284db090e1a5424e53df8e661d7227ac23909e91c6635a8718a7bb0ac4157808c8e3f0e24310871ea7b7151c9ecc49d27af206c42153d58bea1bda9e4c6050e094e6628686050e114e5e39e852a8e0718142868702a72b106c276538f845a07929c5c69b0db14e1611885aea6af127440c8826a6831d143e082aca61317d4987530786ce1c1296ec2310d3a16ba96dc3c50a8d4b3611d8340a53f20ac276527582864afa938c41b2471494634b93c88df3349c37c524780724e5a91ec6e5271513d637584f4a45f1b9c96d4f3f8dca4c22446c6e524e91b8e37286e291031b949ab487b8de248ba43cc045253d21de30a92cc90eb0164938487386de49422b5c5350ad51ed633d87b490e31bbc983486f8de64e62434c6eb248d219e02693848ad314d42b4486580ae4e3a42ec2cf2729216e35c8f3e867b1bac19e48598dd24d02428c60f25b920de37388368a8f14cc2a34111807604420eac03d03a9075e01e81d683a700f40e943c7807e0f1a057c039015d02ae01c80aa815b00e405640b1807202c2090c04d0241047e026811e82470134091411d809a047205dc04b017502f602580bc817f012c05f41f1809e07c20f9c04f03e507be02781ee83eb013c0fa483d8dd648f21edc05107b50f7602883dc87b301441ec43df80a20f7a389c6e70e2520e6440883c8e9b22343a6474b911a1d2a3d1c85d0f451e6642e87988eab21743aa47bf90ba1efa3b0c85d0ec1204e42e881290032174400473590ea1cd23ffc87510a11fd643a87f48f4321d43d0477790ea1dda3b5c8750ed51fbe43a87fe8f971fbc3e547b18fde1ec2410c8391041206e41c881a901720e4405485590ce21620ddc867037520fe43388648f8f21dc3e3481990ee20623fcc877107d1fb63f687f890a71fb442a48158fda2052402c7ed100920be41788528fd720bc3f547c1905e1f023d2c82f0f491e6e417879a8e6721ec39947f390f61fca3c0c87b0f011cc643c87308fd321e43f4479d90f21e72335c8730cd51e46438866a8f1f21bc335474d90d219aa2e2c85b0b8906ee3c881ba8e971e3c0dd406d8e9a01b23a2c74b00d91d0e3a2806c8e731d0c03640178e72005a39bc737002d1cd639a80168e671ccc00b43398dd60ce21a0c6eb06810cfe375833e8def1b9437b46fd8dca1bf238bc6e70e2d13c637484f089db1ba427644ef8dd213ba279c6e909e5152629985488a9714cc2a5536180b24d8291dc53f24754ee637793b89a731bbc69c466f8dda19ba9aac05926a94cc63769330a6431bbc99052c5844e4b12964c05725914c1629d9304a58f010c96352bb80b24aea97ac6f125e90576378815ca55f1bcc957529d844e4a72951c22b254549f6377927c840f015c103420980ae0822105c0570415083e02b820e87d301641f443ed80b20fb21f3c05907cd0f9602c83e487d701641f5471d8dde1c7238dc6ef0e351c7e377871e8e331bbc38c47218dde1c82915c6ef2455083602b820c83bf01140ef45018de2140227fc6f109fd0d2e379834a8a0b1bc428244fd8de213f2281c6f10a051c1e3768706838f15040e343bb8a7e0eea063c053018d15fe29e857e8263015409840b7808202da08cc0430231156e29d855a8abf14ec2af457d8a7a15f22bdc53d0af515e629e857883bb01140ee41e5808a07920f0c04503c1078e02281e2879f011c1e743cd808e0f321e9c04707a50f4602383d087ab011c1ea43438de60d0a1a2c6f306890d1e379834686931bcc1a452438dca490a2aec53b0ab9158629d85608e171bb438547098dda1c22382c6ed0e091c0e3768702a61b1b94986489b808a226a2acc5fb0ab14cd63789334a607015c98152838e4e4a0a91bc047246d4f4e128824d1ccd1cc63988016a7a30d6c59953cf86c60eaa9e6c0a50bc54f2e03681110ed21d129e2c3e90a7e0ee434553c18d16042c9db4491891e124401a53bba0f646fc29491c4a76f176c2ec80a725ed4e9619081a506494e8e0148496a703064c0c7809b016d15ae308856aa6c30edc1f3497d8a7a08144be533d8be6074412b530d8dd21b9c6044bef8d521aac5f752818a2e2f1292cd22321fa15148fd52418d72134433986da8dc314545e746df8dbe19b4370523b8812103c1dd511982961b6a79fc4e309a5248e81e8f2d05c241a244dc075004a078214fc05500ae0ca2037c66f00fa0114037804313620a7c4b485991e7e248c1a682f71135248e0218045274a248a640c6e52501248e337807d00de0a7c4b485991e7e4a0c4d880470ab244642fb8c811246259c48f894713be27a411c869306de48ea491c07d12d21664037861b1e7e1604941838712b64964920890d06de248a920c68f0a6617dc3729240a4b31a3c29985f70dca24bc920c1d12701320614f82b32181267691a883a924717dc372868f133a08e4640892f124648ee30887da990308e40e882bf1902) (ReplayFast.packedGroup 6 0x42141f7844908f513061f784e485eb0bd472894d309811e4e06f94b689830fbc844929b08020ff4840907d089a536217ac79321061d541f78cf319ea02a4a779035008a0bd479094d321124a6c20083fd00b2420483e83b107a20f342ab842b08920f9426084b70d160704a678ec50f8200d4050818ca99f019c04894cf0f26420c03484a70986219c7c54ff58aa60f42083c1070d151f06014802301c6031c04694012576187c0fd84c10af50bd6a7790350f26420c3aa83ef19e633d43e0907d07fa0fc4844907f0d9a3fd408c82f505e21a2c25b84e49feb08bc01792b305ea15440f047c1a9de40d43c990830eaa0fbc6798cf50f8241bc179811900620f442a9855725364acc26094008f834184a788ff50126019c12880ab0eae1f043a987d329de40d43aa806900d6535c130833306620b6c18192c702323e2c017830b208a089c10354f1853605e41d154ef83920fbca69908925360ff483e83b107a20f34a76c60329d71a742ad54e989865002a73c2db0231538625384e4a9a71e4ca6990828f270fec83e83f520fe0ec41ff9081080642241f7908508920f3c3c98ec501c653823c9c3fb20fa0ffc84090850892100c84483fb20fa0fd483f83b107de0f3c2a990350a860ffc840806b07ce53842b1857301ce03a48228e5120a206e4133824f03e21e4c0ea54e589920f92a70c3e70b2a11f23aac75521060fec83e83f520fe0ec41f794e10799538e00680aca9c31d5484183fb20fa0ffc840844921091e4e3ce8792a9bf1e6c3b754db861606e40f954cd81225332a68cded0eb91d56a6883ef29b642043aa907d07fa0fc4844907f07d602042cc84808ed7020423d4755a9a2536c840808107de11ec3aa803302963e2c0a68f2101de418404380690792537c3a9876b02220b6c17081e12069537e0a694d129b642042268e510eaa0f24215803307de500483f814b1f163c840779061010e01a403380ad0122024c7628ff503be067481a908705c212b4a4dc1112936047a3aac3ef29a2500494d94db2102052c7c5814d1e4203bc830806900ce01ac1e6842b089a39441e885430aa640d417081110eda1d543cc80ad001e075aa6ec261018d536e1f783f307f241fca00907ca9a302041f794d108f642041f983f920fe41f4a6cc3b107995346a6d907d094e052c7c5814d1e4203bc830806900d60fbca68908107e6100483f908907624aec1e885730a86154c8229035061606e4170812103ae1e6c3bd54d1a9b641f40a58081010e0fbc21e844b0902536494d84c109760ec495d83d129a2185c2bd94dd0386021c33a855b29be081c16381dca9bf01cc03d8087048607741668034a9bb070c1918207051206c2a6dc08107de0ff41fc908921021204a6cc6452115535e033806b04a20aa2a6ac09100ce533605e94cd0eb9534e36a908a8f0703dc0ac811f0eee1e0aa68c3ef19e633d4240847b0bfe178c31c861707ce4a6aa67c775299b37b405654cb82b21dfc3a74711a46a49bc38854c98d0e19e419254c7a5d253169268338a98708b40f054c1a5e61bdaa5fc6bb0641512e28a944aa97b1a4437d54bb826e52b407b875f0eee047a996c047265952e62a983d4a96f026405b51b98a2a2ad283ad1c32372149c83a54b5a6d6151aa59c663067152c607b811ca95f033c0669054a95b025c05e54ab81b6034475f54a9807600fc01e8f36a94f1d1441785928ad31aa498588470ad1529634484d0a94708ec13954a18d1e4c3a160c2c103960ba2a4fc48709415276088949b8ed21dd2a4ccb1103a229b2a4bc6150e2d513e15e944ea92b087c3a454938d224f8aa38c5f128e1524635d9452a8db0b3c1c6946ca91f0814194548d8bea1bf2a45c6610b7613b2a36c24128da4fb2a44c895110e521e38a87130b62195c37b541989b25062a40c699290148be30a922ea90b0b3c1bc8342a907074434b8548a9031a5458c547f86f20d6c1d2547d86a221a2a3dc6cf0af121c6360862110e151e634d86da8d471a8c1b28704a8ef0b441045475858e0be2058c0d3016129462fa8a5094e717bc2fb8a72a8e712242775471878a152aa37c35f289951b60c0834aa8d71bdc9708712a8d31b0c34554678c0651963529260a82f1a74a0b54638b7e13b2a30c099006950ee310943aa8bf17dc37b545d8d6e15faa02c69d28092b3630a8acca8b71adca29544786f6511aa2cc6b928a5515e30a8aaea8ab0af4349944ea8a71a7c36d4a518bee2942a28c8470dfd513e29a86b110d951361648344a897209438954498b0215eaa23c241255d51162d986f6a887036c995d32b03694c5e2439316a8831a7c17d543f8b721c3aa1ec3a1052150ee1c48720a8731da43a154378d224f549689270a86b08e415f833ea867108c2848502a8631a4426d86fb10fe14b2408c81108e550be447873b0ded50b62f7868f0ded50ae286870aa8371224a0d54178d6e505aa14c6910d56136ca10852ca55f0d6495754278d160ed41e6542586f64fb2a11c69910d9506e348923f910248fc276888f2835508641988310e7648d4a0fc6f70b621c3aa0ed23509da506e2dd870ea833160436b54178b2e500aa0ac82b09dd500e2bc857d0b8e187c9829403040d504e97093bea8230d6c871540f8c3e15e2a06c6b70b2e4e2aa05c1c103b950260b6835b2461501e40d8886a80b))) (q (q (ReplayFast.packedGroup 6 0x24c06b93832c0958761708332ac37130c1f256198122019c6f683c10159585ea7883dcac2b15cc10556138ae6102c1f3561188220f42b07c40707c9583620583e4a9f753ec0da55f5abea0442b05c3b1080a0f32b04c44d08f5581e20784e4ac0b035c21880acac07024c056560187e60f62affc139044a047419895fd8fae1deaafdc0cb08625332afcc091019602f2afbc5a10bf61932994c1b526520cc2afac7692be71e240da53b98e4a4ee2af8c40907c957be117928eabdb1b0438e507d80a241f2af5c1c105b157a6026932aa523115c1e6409f882a4a4204ec09d013e178aaf3c413029612fc27255e58aa60f3a7fac4111fe9578e13680baabc3089cab455df8f1606d2aeec083011602dc01683ccabb70ebc2b383daabb309f414385e2abaf12ac08f55d581ce110404f80b6aba703c41708110ab57020404484810bfe11ea12fc2172b55095612a85b704bd5746205857326c115462a88300ab9f1d543a255cd87d60fb4042802d018d12be04284aeab97084c0dc81d6ab9317fc23255c7814609f40635401880a500293bc0e924ed571614082090056031aae1c03f07f61d22ae0c40d08920f32adfc097017520e62a48839108930fe61f85291885370e6e185291b81334e05092f6999f334c2948cceab7b015402b94c8ab77058497b4c7d98fa34746bc82e518f131960668c64ab7318b467f52638ce2498aadbc64908f156d616f813f022156ce09a80ef023956ae182832cab5356a46ec83f91bf54e6ead5939b1a6956c606995af812602aaa61c53b0a82530a63ed5af18fa0b7463955af85be0b8469055ad9a820b7c63a4da79b4214a46d355ab843e086468c55a988020ff46e755a781a6036c61f55a5809e012c62b55a38132031aac2d5851ae208546a855858446086469d4e05881256126fbcdf71a0a34342918cfe9bef38146f785251bed381629485271c0932266448529190956863bc811eab3f560c3c4559d9be618b46b454fba9f61e1aacdd26f0f8956662a28cf6ab2f04dc08f559580a2013465655938cf21a1429e853f07ce134aac8cd091c0737cc2948e02ab1f14ec2a0822f03c14f6e2f883c527b5563623683c51b9d562e289848b09dd562629d853f07a1561e4178744ab0b14f429f84bb07d1560e6f680aaab03160cabfcd35191e0b846c654d781ce535aabec0e708f555ee2d5864aaaf333a466e82e118dd55de29d853d2aeb022404385aeaae71054323957181d21202ab7c517171131ae0268c6b1d6d55ae0e282d8a46f052c261813098d731ac34f804f1db63ba463580511dea4b1c756956f1dfa48dc34e86d31de20c04ab58f04aadf4b1c756849b1de231ac02892371de955ae76b82e10a8a2482635c04f1db6014477a8c6d18d655ac0a584c3081255bc09880312a0a15dc1f4556f80aa0c7418b86d90ae64f12ab5d56b1da555b61c383a8aad73bf40278edb00a23bd46368c6b0a52149477c8f03080e5394264929907d600c401983b90ae615d42bb868b062e04c40438081040e4a4c23d85ff0c9a09e4aae52c782924b1aab4c1bd03b9559e11482310af9559616a824506854ffe2bf93ff0af1558e2b0822f24c155862368aa086ff1ad41bf547b8d6e51ec345555f81ca03a4230523182da1424918555d8c8618f42f141b380aa014c0d9555b82ea4bec0ba955906954bee34492faaab31784122824710f5151e1e28546aaaf1ab49745555884613f2aa9c6170b32192a3c2c7610f09554635d83228cab504c38746538caa171c329554f8d364cc21bfc37f2a9b1c9c38d554b857a1acc3a65549910a20fc31752fb8a0a10a497d5547891a1332aa2d31302ea17841a5554386ba5212aa0d349112e4ba23ddc0d5055202ac6f687baaa7f4ba42de8338aa7b1b0c2bc553b8b2a185c325478f90aa1e3aa9cc8411051151e2a384331016210a929c3d50822494aa9bc22f03c954d620883d4aa67165c36e4835906a14aaa98c2c70d1554be30685eb2a5b11b4317552b84720ce2a94c581053618c2a93c1bd040d549633e82f8aa4710542405521a46a4ba2a8fc2cd022a0beaa8ec60308ba119493080e70b52169c046551b8cf61b72956c6bb255954663498351277d545e977870eaa2b1234a1955138d221bdaa88c3990261543e2d6806f0119543608181050d9b1b4c366868aaa1703340da550985c2074aa83c1312a0b0414081868a8ecb20143b2545d847e080430f829088cf171c2ea846088bf51742d7445b88ce173422f444788b6111c2f1550385aa09141a4550182220cb4a7fc7d70edd53f62b381f0a9f71dcc08e54f98072035c39c54f78a9a112c1e7456f8ade0f9aa7ac63f0c72178aa79c6a50ac153c6402877c9faf01440268fd691d7187439048e5921223ac1b788e4a44314a491054ef81d2120aa6bc451090553560738480a9a7047400981eea99f18b491454c18116020c24054b78b060f1a94dc69120ff17a4a60507d87ee1d1a762c2c7297d1ee6363812f0f721352728c6c50c3e08142bd43278882114c2f1431f864e19f418f47c180c601943aac7d7065d0bd61f782f520a21d54074908107e60fe483f907d07620f3421582f520a21d540728e5101c25354762475585ea41441f7875520fa0ff41fc90892102191c240475585ea41443aa80470f8242041f9840120fe4224118928e8f83) (ReplayFast.packedGroup 6 0x1b041c28728ae771b1c246812f0a361342169c2d105a55ce60b2815cae6f1afc345415d8a36057219ed34506795cd6176868aae6713f40c0850485ff011402182feae63221c9ea572f905649c2b96c86d2e574bfca3157258dd6492cb9245198a32506aa90c6152a4221f2b94c1b1035a0284063567dacfa21a298ec61b26395c9e8e291b309363d72057c091019602bab66c4d1099e123c1f3451d8a3e1c721c9c51d072605d4b6657258b8221aab3dc1652cf55b7e211850928664cd424984952dbe178ab91c40d07a95b9607781352dc95c86b5d93feae3f0b1c08b82faae3b18742bc571b881e0f52b8cc047008a15829fac48927e941c603880349c9f393c839843120e15c5e2118462ae2b06bc96397138f26062a3e5c6fb0f962222b88c4d909395c3e0b1946eae171764345488d858a1a4444643c187825c2a166c2cb05995c36b26868aae1711ac21957098d221b94333c487245517062e0866706712236243888caa530804a9457078d761a7c36e57058c061182b81c545078d5c06020804303195bfe34e9562aa3719cca8d56fd88021d1ab7dc4d926d95be60ba8346adef05d499756f594ee160c53d56f38d6e15e213ac04f009609d2b78c6750cfa1b72446c6b311195bbe02b80590afd1e8e0f787a30ef15bb60458208add707b442856e9837a0822b73c60324c15b96a4e811cadc700ec01f84a2adc3180c2ae522b8a6a48aa9d5c03100664eaab6fc243047e00d29ebd3d70a955b7608696db8152062a313c3c50d2a14cc20d85eb1082202442a92db0c4e10caa3ac69f28e9523e1ca948eadb3045417b4791893a206c3c856d7891a1a2ab6ac0330792558a169c2d300695b4eaf082d109a95b4610283209edf10c47b747e58fca5b2a915c6af10d91cde3cd8736872f18841cb922a885b10b431a4bb18bd6179c5d856cf81ca02daaacc241068d4926aac92fb06911a963529248ad9b0d2c2eb85e10e4219ec2824445888a11642f156c98d2a0f14b6496cb8912106c27956c9aa72152ab63c5c70baa1172b62c40f07a15b0e3078630ad83165cb5fc6b70af54fb60c980e52701492630192612492156a1c6c38d27d95ab6ab196ad07990ece1d983cca82f1a742cb94170ab6157c20283b10c060f32084c40102115af60a68118ad7701641f18034ad73175428256b78b06305aa47c6c5291d5ad630f8201038e54dc2bd56b3891213cab58c05500a606c2b56d56301161044b5656afa60a0822b56c1dd0ab55aae0b18346ad53058c1a256a78bda096ab52c6e9091221aab51c163265d49260ed9248aac71584ab181dcad4309041c8834aad3f43ac1298e8aaa4b19b4a9255298c3e0a44a94857aad3b160431852fd8bde1a3c2a442cd8d120b3497e850489ff5a740b884ff0a0212542148034ad3b124c21384fcad3708dc99e53438c3e3944102858126854ebe9d793bcad3348b4b068e50ad2f171c336871aad2b059428248398bce160c41c968ead270d5411b82a124864cf43d8c7b11111504ea0992e8ad2354649a2947cad1f160c37f552b857e0d3ca95550f8b56543aa8ec69d2a3950be2f4942eacff17a4b3f547b8a7a51eaa80c13f2a014f1602c93c4aa831ab4aa0568d828e0cc2ab7c5152add542e0a1950aa68f144c9a3535789124d5a9fac69527e921e61138878ad030b14b4055578c1a555ab33c2312ccd574e09f95d2ad170344a56568981a202f2aedc3fd2bb5575e09d95d6ab8b0384ae254cd81965332a7ec21929f9542610e9508a8f31caca3c540d8e5650320ddc53903751d2e29c874aace3052cb385663845e598aa7bc41529ed579620895e4ac2b08acb0a5291881e4a422b7c40b0add54ee2fd953aa9cb101ca725687845a077aa57c0d1295d52ae06e94aa94a317a45284a738bd229ca2b5c6a90ad5219e09a886690cb08a4432485d8d762172a93c2272a4d571e07095c698d7012c63555a381be568ab42c40f2b1123ae35e88eaad07101c9b0466f8b9619ba962c1bd25894aee20292baa53b011494e554186de550496b568184720dbc19c542fa85e555ab26c2cd2c9959fea099556acfb4d2444486fa82d31ad40b4567b8846142428047e58fca0cfab3cc367266159de2d885b7298d59d62d0872f0d3a2322b39c22d03b959c62628130acdf0f34b1883d0acdb101c1f5566b811602140ef802b016d59a6361857ca8cb0774a3281dea79b038406395c72799599e32082b8accb090c14693cca9731044a5c56638aa60782b30c7512569597e6f69632acbb114423d565b885611eab2cc02707a1595e3df878cacab1ae426b565381c6031a93bc23124ed5946215960aac9f03a41188647057159361658034ac9700cc0ef564987625702990c0e308f51c962fa841b086505a6392932082cf05a40b392f6ac8f4bc431a56458ce619ec36d47b5899e1ae43da84ccac87101c1f342978eb61dcc05e800d02390a3e14b85d7051d59063078272ac7f165c728563d912e1c52b1dc72f0b321b7a9f6c2cf27d958e633a8322ac6f08ec43947298e5234e2b1acded2c050426ac3858e820f042408356338122032c05656318c06156ab17c3af2c0158b60dc81eeac5700fc1fc8748a9770334a5d562988120232b13c03901b657a609b95e8ac4b10acb015623900a01b2b10c62508f1586e018961aac3f1b443659504a707)) (q (ReplayFast.packedGroup 6 0x508e2449422a98b1c8c98352e98166119242bc5330bde215c9e14c8190fa1bf221dcc81067d027e073809e886b10ec2da84348fb74fec9b594708cbb1f6c974865d29894ba697486570fb561661b79556aa7f17a49df539f8d5a54fa2e2c5330dd608e42e2426f86da4ea40f6939f04dd615e2f49690b0ab59cc1d153ff845e077a16ad503068a0d1c33a867d05ae173c2eb82472ac64ffc1d88034848b0b54122834ab0a7074469144f189e213bc2dd86610e2d614604d8034a94317bca5056d78de25b5ac27c69f008a010c17e584da6fa2f42c25c2c72eb1476629391d88013086c15487bd0f2e1d1c00481d2ad735ae43905849837e0922a5ac5ef296a50b2c22d84508b9611e21f864ab08b0624230583bb0764b6a1acc35930870df41d258418c961934074847ab07f178422e573bae764b542048874b07b145c5bd583ba6d64feac1cc51516f960de12e80d504ad60d610e92fc8eab1d543bd541da6365072c19c84125b560c630a8a9ab05f2adc7288b52b05b0e1c1d1549f89b6527ac0dc17f08b920f611c883caf070d4cbc1558786e21c52a59c7150e2616f4a59549da85a220c40c8885101212241e2981b286d128e24384a2904f03bc09a949c8947136c24e4439883612242f883c50dce14ccc01927127ea20a441388411012215440c92db087210cc30884a3043e100406b81412b0d60ae3cc87d4a4e71b9c162927325ad60a62c1907eb04f179c1e2841b24e211b4403534f8d5a4d3a28cc6ab0a3160963068714ac8308dc1509640ae835d04a895823a5b64dac9df582189b645dac0fc0f1303b04f4afa581b8e4a148c24e581985720ea2c0bc6ad2f0560562f4951290ff21fc37d5813ad964b449fd56d18cea19b4b6858118c82178ac07c051009e15b2c06c32d30171f4caef531d8bfe4c72c04c4132ae1601e3078ab2b00b16843295587ab0e1642c01d2712a7251c2c00c40907d1522635c86dca7fb4bb4a44871310561984bd352f9904a4be4a2587151056195c2d893fcafff12bcbab57fd8a2e5fee3559322aff30894bfbc143265557b61c593b887330e64af6541b8a2a506a435c2bd0d3221aabfac5150e2a220444757f38912128213cc229038609e410357f18d6a1c82a69c7770f42534abf7c09101755fb68bb8f4d0936457a416c5ff2d421a1c416931caef7490c1aa81d12ef6220ab98c82b2e615fae97e936b28595cfe343973ea63b1bcc98e570387fa5c0ab6ac6032da95a36112968ca8d31bc4a3454718d2a51c22b6c6a90ad95aa61be96a8a5b71a5496d4bb18bd22ec2a41c5f3290551e635d9478afab17f4bea57e98bfe1932b94d72901c206c2bf3c7e127514b6611d92d927515f960988029018d5f8e1b6977caeaf104c23d45b38912518c9df85b30b6a5d5ab8ec6bd2e395f860fd979cafbf08e4517488d86a62232beec34f15015f6e11683aaafb30e2c38d57d782ca50ca286c50d0e112fa6244848717d15c663009718afab1cb435157d3a68a4ea2be8c36d15111ca61c587288a3b1afc1c5851ca7530b149d457cf82ca06aaa4dc0ef29355f3611d8338af97145460243cf87620f3abe4c52103555f1e23685eb0c695f16bc796baaf87183431757c181a64caa529c5eb14a554b6306952cacaf595c0da57bf911e5ef639d95128e6f00f439b95caaf770a8456444eb90aa13ac43657b98baa1192bdbc6eb0c2a08ec42a57b5aa562c42bd9c66509d65ec637582390bda21529a7c2c50dd61454244934eaf5f11b45d357ad88da2bd2bd5c0d926555ea61c38290af4f14549ca57a58bfa1cb44b457a184725e82bd1c61515615e161c381acaf070b141b79677277e5e0cbc257a18c1a5502bcfc5cd0baa1932bcec6c32f37187c2bd579984a23a2abcbc3ab25720e92bcac0fb2d795e4e0938117029d1e4629983c50f2158de30a9636af23058406281aeaf1f057c09581acae931244210974900695e36059842508c55e1e30184212f0e00d2bc5c165031d5e260a48130af0f0f2422e5785acee504abc1c87d0b7a49bc96b578184765df2bbfc23705420962a34c53d28d154f630f953caeeb008cbba577d99020ce2ba9c6172ea559fe306967eaef71f1c1735779858a5d82bbbd6bb0afd1bde2f486f6aeeb01cc08c542b8c0a50aabb9c08105715dc61278ea4aedf015402981a8aedb4984b059402a8d31234a34576b84725502bb4c239069e5502384c3670e115d9e1b3927aaecb0d8c17d5463910621f4436931b28c554a611f9528aea717ecba9542f8c1a50babb1c5092e714d3e9a7972d112216e4436576184720d4cba1934506715aae1b096aaaa8b08ac10652fb82ea146c97d9544ada71a842b096d32ac517162f985c4ae5b1ba438788912e5a223abafc5e70542520c9d0d3a126795d7615f82e8aeb70a6c1d4559b857e08e40e8833f2b360ba2a63c3710c2a08eca63575987064b8ababc86d104e13b2384c5fd0e5a1c22baad26f10755d4e2ca864cadbf186c37885ff2dbd0cf61a9833d29255d46159828ea6d34da4091574f844a4caaba6c1ff06415d2e34482d3084e1412ba4d6bb07920eea0b5c16b0852141292ac51b02ca49522b6c6110ad95aa61ad96a88f5b0d4c11c85f70f595d1e1ad9314ae8b4b1c0c5574386a6524ab3ec3512cf95d069689472ab8b08a4ae2573f8ce214ec94e82f8ae7b) (q (ReplayFast.packedGroup 6 0x237c46d81669b7308ac1044d7199ba33a416e8cee94ef56646dc8a771ae256041809883069a14ec1ad98a906d60e74c579891173562be34985f7057e62b611c977cb153521418055819ae20c046dc988314ee560429d8c13290620ec937835b174254ac1b59484b10719e4343839b2b1a0c826b8ca771b725664ac08d70ab7b08741108d1aab1b14f42a095bc9ae30e0c1b183011ae256345444d718d0e19e4190830104c24c0c15a822b1ae234d4c41824f2b46312253bcdb914ee0d8c5174a779b720d6c54083010cf21a1c29e854114ee0dac190872f075256f615a82b3041129de6dc834d060214ec53b8a470bde56f450e823b30bd56f61c0958d8566521639783a89b735664343867105f262944328db92b7a28ba6dcc6870cf20c04c5282b3056a4c0c190839f06d6176ca4295992b1a19c4acc868705f22ca457983531b7162961c183a2ab1b14ecc528ba1176a5632c52c53b24860d5443e8d2124de0744a958b9ab10f17bcb48575f8a7615049ff56b78cf219c436e86450db55666180853b0a8219c49ff986c855b088406c82acab030c04338858130d953260fc8232a60f14f429f84c307d1498e0b3834890cb19e4343853d0a820c8c43294c89b4f566466e49f19b4e33ba180c53b0a7a19c45f089f106021604464872b06f35adc60943018a76150493182db260e363418081e31a6a0b741b38db486034c1c93182db13e219e4343853b06f20c841808bb51a690de64f8930706f22e84ac0839d1c3156064f8930724c65f746da5307a4c60b6c4f88be10cf21a1cc52958f260e0c841c095812b7b4b1c63e558d869e3482ac0c53b069a0d9c5408c132ebe2b52983c2db2b1e6294c4d95770a7a14ecade89f117c217642e4988704561cac2d7932d182610549638c7d2b1a61145dd5263a4c64c1ca48c6870a7615043389490a60f27c42e4867116524b4e3959306a4c7498c1b3926313e20d8c594526393e2335c59486710d0e0be44f88be10cf214ec2a08a812e7e077c190822d070235c41508ad499af17249314bb59826074454049f197c20c0cade8bb52eca4b4cac089f11b1a323cb7a957f1a6a0874a8080ed01e24bdc0b08cd6adeb14ec2a081e293e32f845da97650a7615044fa81e313e127d629d853d315927c65f0867125a623245da830318fa0e84abc96f5315614f42c1858b0b1a07444f889f51a3a346c0a180d9257d560629d853d008a24bc4f4958113e54b4e29d853d25a601fc03e85aeb1470b84a8052d3b14a56f42a0853f25a604a401a52d38a7e14ecb088bb52eca563c2c08be125a61a4c63e834d2a7e22144208a6329062f5a969c5e90bb214ec2e4853d163a2c8cc1d860b2a262bec44280b308c220fc96957658d0e19c4bb2549186c64ffc17c4bb5976a62aa974c5d90b924ba25dacbb50cf21a1c963838306452ed6338868706c60be40e481172a3e56f433c85d10a7652445da88c90db6621cc4d97f3845e57bc20b845e976b010c97b810d0dea2f84c5497f3176a628cbf54bb58a7a1b54c578e0d1ba6160c1e28bb4a66b150429f9334b15f010c33c86850d0e19c40bd81850a1e4edc0d1970aafe71a3c5f085d90b9214f405984650a1250b444288831082206497e98a30b061364bf98c02a9235a14a4858ad963a160c59158ab8a762f5aa48d5bd0cf21a1c33892c3292255dcc4d932d045e08aca3a839d064162a633c8687064653241ce973eb14f182c5ee58a58cf21a1c19194c907026272c51c671314316049614ddf9bbe37342188c3cb13f0afc1a882e6989734dc6b9824f189562761159302b13714ec29e9899810a020c2d7533582e24cd2b7ac53b0a7a5bd2c4bc62d1ae5625629d85412d0d5676ace8e0cab733444adc8ce4b127074453f589183a234dac47c2bf0d2e08e40e8933d276a0b9ac46cd310a8a374ac45c6db082e4e12c44c6790ce21b72669c10119a5621e33c853b0a7a19c411586db310b105c2d7588398d237241348d70b103104c240575f846e5d7ac3fc0d330fb04f40da44d189a2134c28883d7108d4d76209935c908f4cdc423856ca5a34104730824f20bd13be27792d1297961ee85b92150a4e4892c3cd0b7243e14a490a58778066080c1f3577180820114880977122f50e3e0b1838f059e04bcb50987580f2006406381a8a4bb0b4c92e58738b5616b40465555891a5552b2ac05900aa1234b2a587180e601dc27246bd8d52506a30ec61d0d7a5bbac37c5992de557be02295eeac371024b0d9236b0db1cbc464439397060e4c288817513522f7c4d6835d249161a602a805909ad28064d689a900690e4e5c183930a2261a41be8a00b0d32e0c0ba851130d206cc4d4955ab0d32e0c1c8838f30d2223c39d81750a2226b44d4924930d70d34a5e586996924c4455753dfa7be02f21c9c38b07255ae60b292f4940b148c84043938a222e0c0ba83930cfa1a24b5c4a01973e2814500955ab0cf0c2c0f9562980b258a2918c35b24611e4634a8790a6f308849bc52d7911e492c44887c711264ecc42085f304720afc1a7869703a2520c96b825705ce60dc174854b07fa088c89058658c2609bac31c35304720dc4ba5c6150cb951a6b9d946925ea10a4ba55833b066224ac30c40707d1617e15f86932ef95c3634f86f10bb210a4b86570b8de25c2c282585d8d521c5ac2dc1372655) (ReplayFast.packedGroup 6 0xa641bc8ca5032a0d2a13bc16704c6372c37f826f06d60c042e885db066a27dc2c281e7060a0a446bc83a104ee27d46da45859096098c6e5833504de1bfc4fb83010686255c2e881670bb60dac14a853d0a82082c045853f07ce09ac03e80c5006a084429d81e30b0a34746ca8d1b1a523374183832b00a20fdc06c8c9d265603e401d8c72908b0dac1d14585b1560744531434382ce09bc1b583010ba2176c1488d41074209dc4fa8d5082cf1504131853b03c61bfc13783010a7a083c0b38d1906860cd41b6884514ed059e2a082630a76078c37f826f060a34742c2853d0602242c37f826f06d6176c34398b503da0d2c4f9816686870d0c29e85410602083c131853b03c61bfc1378d1906b629dc48281d1148d0d0e29e85410602083c1318dcb0dfe09bc1b585db0d0e0d0c4fb98b31a8124165cd836d1595212e1318b088b0b211454442778ba2176c39f943d1b8509ae2e885db00a6015c14c42638a7a15041808dbf041e372c37f826f06d6176c29d92af25a64e1c1838305193e625469d8263159e2414565890915aa09ac6df853d0a820c0410785db04de0dac95786ff270e0c141838c9f25a60154c4a826310963502135c2210d0e19c41798c75247a338409f85850b064fa2131cd3b1836372c37f826f06d619e434286870a7619c41b6826304d609a45d08b9b18ae06540d18cc72e1635341d18b95069a09da9c3d2d3312a36fc29e85db04de0dac95786ff0a820c041078d3d316a17442e494911b6a62c49b2c72f0c994b4e343867125a536fe137836b060217442ed86870a7a19c46df829125164b4e1b182f88f77093c3dd4dbf84de0dac1598d5d1b7d372e33885c925a5370e2e885db0e7e0a441598ca886f3291c29d8b9b0a82078c1bc8af29b7f17442ed86870ce25cfc17c9895052136d66c683051aa1365668e8d35060a1cfc68c4d7b8cf219c436c86db029a61ca679cdc319e509be13786ff86022d32137c6ff04de0e6c1d08dca9abb0e84654c6790a7614f4338988b0db1255e29e85410452082a42bc85700ae17442ed839126ca215e343895684df09bc180853d0a8214fc1c388571af63574654820b251656f40458d2307ce00f46df8cf300a20fdc0a197aa8143010c2a0853f014203ec01a4ca98ba2176c148873f1b91317e04987ba93eb19e433893c6925b0b14c56426f925a09bc50e853b15961bfc2e885c906b60d8c54f8a89108a62a4691858131620e74326492d8a761bfc2a0836303c5211656581d114391cfe29e85410456082a37fc26f0e7e21146ca8d790dfe1a1c338892d195227d4c2782fb01f2068497b8cef18be023c0a18d5b819a332e6a180ba93eb332c1c38a88925b332c6bc83010d0e14ec29e85410ce2013418581391a82082c107828b25124a2c108822b18be356c17c8db5019e24b458e89f50b0a4f9a665c3010a7a15046658d41070e083a665cd7906560c2c65481970342332c6778c5f221b0334adf8d438eb6335e3c381b48dff015402b86fe908b21141378cd7176b176c34389f7284a620c1a449f7a70e2e84bee8b28908b09bc343867105f22114425c6710d0e0be4c4a884b0d0e613c931982d153d222664f8cb90ace32b2425c6710d0e0be4c4a83010a7a4a2c42b8a1d06a6212a42bc5d10bb65ea2425d82d15aa1cac1d548458a76150403a81de8e7f14f466b8c1704de2b3c39f83871b291cfe29e8687284a2e041a98a7a86f3074468e427789d2215a137c53d0a820c04130820f04ee354c13781ed06b614f44f9830104c2242c931426f84ee09bc29e85410602098410798b31aa509de137853d0a820c04130820f0a761cac13b81ed1a860e7c1ce837917362e84c5c868f039220e4c5b43799a8234ec2ed868706920de461682512b010de66a08d3d0d0e14ec2a0867106f205dc17d81e3145e093468c437982ee56b213bc26f0a7a27dc4f98b8104ee0de237fcca9061635021bcc53d0a7630342ed8541255e2c8c53d81e330a509de1ce926284df09bc13b872b111109de137837904760b1429e854106020984107861303da1bfc69e8d43108a212c1cf924b0e7e34ec670834104ee0364a8580970f0e1d6c05e488986f20b1429e853b181a305c2f796911646222488697cc911314f429d8c0d0d0e19c41a682f903925faa137c379058a14f429d826f069a5f343f093491092222437f8c0d3176172435198bc84df0eac33885c90e0a0de411d83350a7a15041808261041e1a1c29d829b312a0be4c5e861303da09bc5da8d18b17b14ec29e8c0d14f662a459158bba786305ac5ccd190d0e14ec3388d4105f22ed21bcc6790ce2160436c82c504c214f4395872f06f262e40f6976114f562e629e85410602083c69e8d43044a0e7c1ce8d3b19c2350406c814306a2602ec058332b16f1cbc5cf58b586da62ce5c081ed153d0de61bc8c18b16314ec29e8acf15a6160c56558af99f633842b38d10b12714f429f83e6b04737342a28d2892af059cb50490b92ae27dc0f6890a86f314ec29e83789b4f369c68857d18d2a608ab3ccc1131262c9a931c5db0d0e498a53bd7d115e50c061808a770ce259e2c54d4832eaa54aa46fc8db11be61cac48cce5049a33ba5dad387176a2ca29c3d38706aa0d4c57958238bde608ac41c9071216059aacccc2719ca093c66e50718a8214fc03c9070ab03))))) (q (q (q (ReplayFast.packedGroup 6 0x62223ccc0cd0f322efc631801304de316463485410a765a1c62a85450a7a30bc627886f18ae159c4328c5b06162d82617c413002603343cc8bbf18c60ebc1378c5918d2150429d968718aa151402080c900aa052c046822918ae159c44487f72e0610acabe488980ce0194417858e90df21944ab47998f32014c020809902be4bda3ccc0530082026497b826f120a31642a0853b2d0e016c06486870a7a30bc0638261050621bc6478bbf11121e6468c8cc51a52348c2b38b811a6e0cdc1d08d20911303b400985d90d0a1a1c29e8c970216327464f8cad111206140dc83af29fa2e042818d630f3d2efe29e853f2c851e660098c8f0a8a026406480c704de014c02092f7120a19e434286870a7614f4338873f034604acb85943b0b0a059c3cc8c8b18ea2efc6414799813219e406480c72876059c34386710d0a5c2c009854504c2014c02092f701da241429d853d0f320b9465c8daf1a8236745dfcbbf0ace2fe265cc0130a8a026448280670192062405b842b19721fdc3d28d4b1bca06e4a7e4cb980260f1c1d78de48f33018c032853b02221d9c3b6877f0f32572c0eb8cc71a9a003c5df8158991f09bc04c80c9018e0a0c1308c2f00a6010497b80ed120a31642a0853b2d0e018c0328cb91aa234d46e4873f191e359c08887670f3a36d4b164d678a8214ecb43957e9ac7004c01f853b0a7a06e42a2873302aa2fe262cc41518b132861d783d8985f1504137853b2d0e0264029804125ee03b434286870236042c0c2826f120a018c03280c91a62352c0dc80c704c20a0c6e2830d0f471e8c08e426f81b2036c06486850d0e09bc6178d6300a6026402092f71942046c6b4817f030a042a650cca1034635b42928d671ad2104cb2e4d99844608946ab4d9587e61d226bec3f70e9135e614195a29abf58d43a14d478a7614f4b5b85ae8e7f015439f4c2f81b2034c6174d4580a2013c6a34d3b8286360a632c0db18c9335e32284808027004c29d853f2c22335a692c2db258d33de26c86dc99af19e433896850db933361b78166995704d4a4d4c7f82be56ea639cbd514b60d4c5bf4c618f4a1d8a62cc53b0a7a191c9c24c3985ca2ba65748b0706a6288a473ce19312e37fa195c3072bfd0bee1b88166853f5344055426b88124c1a0f0d65f0f11004e17d801318fe010c2ec85db03c2015407c819903464bdc05381851ba50786655826b03c23332135c2fb002631fc02186790d0e03ec0508161033e4bdc6308dbd00ae0a7c1358d4506560c3447341e199ee07846e949f380a65182485c13701ee53ea484c77319ad078609b801318fe061c0c28d991872034c0f092b72b61212e32494ee8e7f03e497b464d8346134a17dcdd3002631fc17d818518710bee6ea801318fe19340a68cf701a6376c36a8dd91afa08940a181b50f0e1e2c3b987d305f6539c199464d9baa37442928cf68143014c05045858a7a14fcc3041e184a609440f042fb802631fc07680f919561934acb4013802635f4110821d03c3357cc4a8d24802707846be813f002632ac07785850222242c17d45859afa14ec2a082db18b10bee077804d1b9e35f409f803b0a7a14fc3b3876d0ee61d241f795a907e637341f484a702420c0c185873f1a89004e0f08dcf1afa04fc01d80550b0a212c3b6890918e6318402587430f2a0bec69282e12ba6044466680ed0026074c69d8c3904a627cc6cc4d3b8a8214fc020985085f735f409f884b0eda043434386712dea0b6c17d811101e227cc6664c7390961db402a8d7d027e14ec2a08c731a4a01146698ccd01e2044416d81e298e7212c3b68c731abe07846e789090b0a01546be813f00760b84ae98111199a001c0098cd30e8601043ca8c39049e074a639cd7d312a3494ae981951999212e0f0890b1095241611482812605212e0f08dcf0b0a35f409f803b0cf219c43a480511b9a212c204840b0db9212e01d81e11b9e16146be813f0e920144c498dcc8b0b0fbc1ff83f30b0a37420f0ccf703c233340788d7d10960b6c08686870ce20bf409f81110ed21e24c4a89051abd212e0f08ccd01e235f409f8c7302221dbc3eb884b0665346e04980d5015531ce6be853b0a82316617081e31a49078667b8d7d027e04340f080d901a603346af8c3918c26254020817d00a606746698c7d1baa32ac326949a83c335f409f81e10369212e29d853d042208941108dd91abe191c20a85ae83c335f43c58c1b1a4a078416d8c5883c335f4c4a8d5f044204fc01d853b0a7a150429f958f03c23764045907d109531666be8c1b1a4a62546af82210f161f4c09f833298371e2c3e98bb5827e0874b0e4acf812202aa53bc2e5022127d62ec85c9031211743c949f38302374a485cdcf1213036c67b484b87ce373237fc0cb2fdd1936253853d0a7e12a42568dd1300237322c2d3071b990de63e7832c868703bc9e541ef842e0c2c0f7432b8a7a1504130826d041e3512180c1430553036413bd657055109be06680d918b1098e2e885c92b1a098cc4e864c84c70acc33c86710e5e1b64860873e82cf14ec29e8541060209bc37f826303c6059c130827706ea1fa43c3858510960d0c105895700fa215c5798b9b148e0de419581d11a363374482c0d90369212e0b3826104c6372c1a68bb48b0b09dc0b382630dfe09bc1b585d10bb61a1c0f3830d060a) (ReplayFast.packedGroup 6 0xca44a849878bde17dc462495d8bee62b214fc09101960a7cbf7493d8a2e2642468c5151331231e34a93da872f17c40e896c884ef09dc0468397025e0e5400f88cd07ce231a466c205063d231e363812f072a144426b868925c522eea41834f27410e5e13b808d132214441cb8277011a145c4dc46a183a243ba31fc6c70d3e0b1cb6b454d878a49121e7c5e9261d0ca6350971885ff1a7c16382fe85e7015c02a86890cf60ca214cc05700a617842ea829884ef014c02a8511072a06c2052c3af00da2014a7083d88147013c0258fd71f4a3ad4051827705e638ec1e785ff0c064a741458f9b1fda27d47d7824f11a2231c05285451fbe112c7e743cf81463f5c2a685fb127a0f3c7ef804f1f4a028c2a685fb253a3e6c1798e3b086222ec4c0824f0a8a3ebc3208fec879f013c7d280a30a9a17ec94e8f9b05e638ec7eb84070c8618fc1e78faf1fda3f3c1278545118d15360258eb51fae15347ef87bb81c64aaa2a6c2f31c763f5c2a68fed014a261c4ae88cc8a9b1eec1798e3b04ee028c0258eb5009e3e94115854d0a9e3f3c7cd84311176093c4f98fae919b0bcc71d8fd7130e10c4a6c8fce8f770bcc71d804f1f4a3f5c94e828b1f363fb405289e3130e15144ae83cf1f9d0bce13b804b2b463ad2145c22b081615cc2d7427784ee233471d4277851609dc3dd830300963ad40278fa505023ebc003805f049e3e6caf082db05e63eeca808f0c919b233413b495d880e10147ef84311f9d09de7e08f91009e3e940258eb505023ebc13b80a300963ad40278fa5049a09447cd8e3b253a180c3c9427780963ad40278fa505023ebc130805b00ba017c13b47bb809e3e943dd928b1f36012c75a82811f5e0a2c127824d1c763f04466c1891fcd0a2e3dd804b1d6a013c7d2828b0146171c466895d2fe223724aec04f00a2211a3ddc04f1f4a012c75a82811f5e028c7eb85731fda1eec2ff85fb253a1e4c7cd8e3b049e231c2a2893d9f9e240620283ce8f773f5c0278fa50ae63fb40258eb50ac60a047d782610146173c2e3800500be32dc65a89010c5a3f7c071840708fa0c9c3018e3b253a1eec7cd490184c2016c030805f11470aac3de87ff0b21028e0258eb50146030c0258eb50146038c7ef80df1c7603847d78083009e3e947eb88a3041a549c2ba85731f363fb4327824f014a2342451c3831f92012c75a80a301c63f7c0708083010a013c7d28fd730ee08242ba857311d63fb432780a51202280c1b8882312dd028e0258eb5009e3e947eb8cb71146028a052ca830c5a3eba051c0c7005a00ac05180a525425bb41f348a380963ad40278fa51fae32dc65a828905020a2c14696651f5e3f242f195d1076e3fb456289ab0c9e101cb4183e504023944475893d11465f1249ecfd7127a22741b796bb12ba05bc16b96a0958b3f5c312862d25263f7a541c625009e3e940258eb514ef0a044fac22913e7038415c486faa121c86a6f95d28a8f4aecbf09400869717c42a34063802e32641a5801700c6061468440638696005c031817f1a11018e1a5801700c6004c1de86850d0e14ec2a0810b0e4231bc62880ef01a2033c67f8ce52d0e31644378cdd1b4e33844f9818919de0b9408894df2b9527ce00b8d088edf004c682849b18dd1cfeaeb8cfa8e4301042a0853f13e50d2e00b834b01aa339439f8c590e426222137c6790d0a09bc269472186961dbc39047998ba21724c3993648edf104c1a580d5002e032467284810c92345239fc34b0e43035c00b8cfe8697005c613426f880e564a12fc773023d005e033801301a60334137825f2b4e307c62c8905189230b45df8c3d075e159c00b8c230696309407b87210e7e0f74a7895968e7f2efc61e84a70956310c209814d09c91c8612f80d3002e308cad380cd183e09bc4828c2d18b231245df8c3d0ace1a1c29e86711842625461882fd10ca30ac170830b15bd0d2e0098bbf187a0ebc050819d1842311425682fbac2e219a00bc0d304be09bcad38c591892033460f8905185a2efc61e856705f6014c669801685f7004c29d853d008a0bec4ef401784be034c13780cd183e241461695a718b231245df8c3d0ace176c343853d184a005c61a834917020cdc0d08c3685f715146154017802e010c39f825f01a609bc0668c1f120a30b4ad38c5918922efc61e8567002662546158545073619e42e885db0d0e14ec29e8c3706962e040d180c50e420bec562401781a6097c612826f019a307c4828c2d2b4e31646248bbf187a159c02980130cf217442ed86870a7614f4c4a8c2b0a8a005c4ef81a125ee30dc1a58b81034604a43908ccd16c1005e12f80d304de033460f8905185a30ac0dc80132b4e31646248c2101e22efc61e83af00b600fc0478017100a576a12fc26f01b6018c0648013077a14ec2a080412d0e1e6463289f51a56014c04c89051b424bdc6a480ed162e2a0c39f81a114ee32146e0876f05ca1f5c12f8d7e962f004c1de85d90b92606c05b4a8381b61e6413780130a8214ecb438d2b150615146fd823118ca014c020809925ee032434286870216044c0c2808d082e380a53bcda100821cfc53b8c8495071e6406d826f18ca24146a48013077a27d46d085410a765a1c695806300ca1a1c29e86711afe0be416e8b172b961e543e8832d04be07b46e0828315051e663cc826f18b2)) (q (ReplayFast.packedGroup 6 0x22e447689130f5a0d540e8941112b103d69d3872f008e156402180f5115a23143ed83c51ed20b848c740f5808e156437a872f00de4e9c16085cf0d2209dc07a88fb0f5a5a8c4b340f5a7f6220c40c86910086011c3ed83c5307624f40e78f69231e1604a8086df01ea5c42160c947116224f44864095928221f493788830f8e22149d9884104ee23fc30a88d1129a227c34886e7006e007403e939d124e250c4b688cf0bee08dc1aa893b0a660744a419245267a215412e983704460f0c1df809510ba08242b18591109a214c036810f05d20b041618730927723444a6939d124e24ec4a0887d24de09dc47f88d1129a250c4b688cf127a278413b801d008a011c03e885d0412258634e85970abd250e1b8947c91a309dc46888ff2622223c39d8941a7f650b449d492d84761a4437a806f0bca5df447ec043008a0d3417b89e691a3234403e8277003a0c0c10386910dea011c2ac93bd11f623f42f7872f00de173c2ff88ed114a0f1462a930f187a23a41b592af11c12346988888f0e764fec46886f50e5e01bc2ff93a712252346988888f0e764fec92188b90dea1cbc03748b98bfe22e2460c0470ab24ef44ef489d857a2c5a283c6910bea4f949384499a6460d9697086f684ef09dc1b286f51506141c44e851513a6230424c850e9183141c13b89d30e5e0accbb888c0913b22741b28277133250dc4bc489d8a0e26a424cc3650dea1cbc24c450786ca2a0c13b80790082011c03f86250c1a17a4c0a888510fa20fc98d923511a2120499193370e2a4c64330836b113a116c2838999125a268c27693430832173c230489d80f201fc312848104ee2a0c4688365302a221c39e86f5008e143c4bc8c2b08da47dc24d852a8a0f09dc99c946d02a251cc4a1427780f20104023807f1282189413b850913c509de4bc88bd00f201fc4a0862509060d943488a830dee221441f85e90c1a141c01b804708da18d4be18223054e09dc24d84030282423c44e932a84ef0d9434889410dee221c39e933b0bd201ec03c807d00fe14ac13b892c92b711b449c494192821cbc1b286f500de173c2e682b30c36007400f807d00fe0e1c0b2829125ea3254617820a92834cec9d383650d222a0c03d8079003e01f403f8927119e25b4ba18c55069e0afc2fb82392efa21f44a6836b246a09dc99b8bd9186e5a6249ec3c5187924ee4f089850d3a3142283d33b274e0d9403c801d008e01fc1c381652e02142423d8507035a24f497a812f0b9a5bfc4c3892d86ca1a4454188bd12b624b449d493d950601ec021807f127a139445fcf2d1ee214a47bb450782ca010c020818b069a4cec1b286911506007c03f85110a360f94a5e888310fa206491a9337293e22fc4b089c50bee24b49168940893317fc0374365a64e0d944d58973183e244445a81d10e5601140238703272625621b2c365093225449ce892911422a0c01b8045008e235c283872f13f617b44c889c911264b5c41f89e50abe31442c0952d1311272639789fb070201f403d807900fe09dc54193372ffa27b44e48c37840a30c6097831e9323235c9ce8929070201f403d807900fe09dc4508a83006e1a74b6889e513da4b5c99b450791ae08e49ce8929057e1a6461b838115061b9c28386750d3a5b444f289ed2eb227241d4848724560a6c3d5933c8a0f235c1c0935b00fe01ec35d86db09ca23242c0807d00f209dc54189fb0bda141c2cb8c5113da262499b846d112620fcbe145078d761b6c464939d125201f403d807900fe09dc02289e50b5e074491684bb220512661b2807b00fa01fc194869b0e5612643128507116251e41c088c90b5e48b446687df89861392283c3650e56307c3818367249e142c93c8a831322243449c894303a21454c01449986ce1a6c618933118b6233a1b2c3650fbe126446b954f119d126661886950a66141c54186ad0086011411c8c5b12520d3c0e8927318ae126479a4c5b8a0e0114023869b0e561c149988605124e26141a781d1078a4372618cc3506521a6c99889e08fbf0d94541836f069a22f4b409349112e1f7c61a832913c230c498589de8fbf0d3454196810fc221043ef82c50d5a1b9c299869510da121c1b389fb13921cbc35c806f0bfe26241e292db18ae1604621c69f0db10d961b28c4311ae316c34d872b0e0a181445c83c51172189403c804700fe120c23691f89887141c541860d18ca141c541869b0e561c14383860530b20ca411c8a8306de1b9c449888f249654ac48f89130c4e310a632d7691251141e021804505ed0d96541860d069a141c1b2976b11ad141e1a68a830c1a141cbb58c5b91ae0ca44624507869a2a0c34a8c5b18ca31a446b8507269e2302634d7a115053196306976b1171316e1a68a83078a0d9c62bc8d712525a04baa924498ab1ab4bc14c51808a011c627c6030ac1312630686309887142c48d492d86de0d4c4964c3da4864dac9224c1f8086011460f4c37a73a24a41a6838d12e60d3c46b4c35808e27942ac89fa98631664bd24c2f87ca61ba616c8cf277a232a283c6050082011c211850708c9270e1c789c29857010c02080471c623dbc7b34c25a4864efc1a9891098470744bf54c2188da552260fc36505ed2c5e2999372958b17a437e4a83a50626e24fac50b249d27ce0a18f5093c7120422d49ab92ce0ca44b94991928e) (q (ReplayFast.packedGroup 6 0x11f404a804126a2006c1948043003f010404a8037003d010e4c1858312fd006613b801900f2031c48a8043008a3b5475582e11dcd01061c58094803f01e4020804700fe0bac2408466803700dc00e80190036007c500447d8e4e0252194c037135211b445e827711de00dc4d4860f065226c42fa89150d261b9403c807f085611f4020804700fa08dc1aa82a1057239d48ad8d61085e4c0237cc5e108c1184e150969a871f47f42a2910086ff1a4c37b42ff86da5a42175c6b52a9901ee170903280df54ac0e8926f24a100de194803700f601e4023807d00fe0dfc2ac872f00de17fc175973d1412236c1c7936285d71cbc194837f05fe0d3413b835b05d6235c45288b11a4e22d415e892c85d701f413b801d040e4ef4397832900de17fc0238559008a184c9dc836b05d6240c4a889e513da26240e881ed078a430a175c72f065201bc2ff85e5008e156437c82eb30bd1be64b3893d12b1184e3978329006e09dc4838a0912a625d415e8e6b12590dfe01b837e85ff00dc17f837fabda24ba17fc3290e5e01bc2ff85c7008e156401b861305fe1be450488d706fe0d3c4b946f9806e23f41aa88b506fe236a309c329006e5cf450488db13d20e3e49e898c85ff0ca4397806f0bfe011c2ac8277003a01f410393bd05fe254447188b1128e24e44a486e5046e184c44f42ff80fa09dc00e8207277a011c2ac804506520bfc48188d713ca27b40f68c3a85ff0af403e8277003a081c9de83290e5e01bc2e380470ab2011431280370dca0bfc46d88a5185a23141bf81ed0df242fc2a2911a85ff01f413b801d040e0ca4397806f0b8e011c2ac803700f601e4020804500fe0e3c9b188c111f60dfc0f689671cd242fc12782fe871f01141c7436989761392194c0950d6a0ca41b3869b0e0a171cbec43298e46025217fc23b30c90bae13b823b0472229204ac9b9006f22f4175803705fe0da445080950652074439588989143249c15088ac86d300dc04a82ff00f209dc03e82b9008201141b488ad0e56433c73d825311410da603c803704ee01f415c80950086011439590cf1e9a0b848a7432980f209dc03e82b9065201144f088c5123e0a8439590cf06d222861b3915086d3010c020825305ca38b217fcc1f012b02544d840379142025401b836912520bfc3128045008e30d439781d100de43bc2ff83c513110e3e39793ac806f00dc17f872f071d228601b82ff00821cb41c788a1049e0d9c74148a185fe00dc3968899871e01141b390e2871f010402293d2806f00dc1a6954f006e0d3404a8043008a0e3c17b8928871f025401b834d05fe0d3c47a8972806f189404a87ad186a02543d6838f1252228417582ff046e010c0208037008a074499e87ab0ff24914a4183fd0e5e3cf473390db208204fc11297c08f5b0d9caa7438fafaa0da617582ff046e185404a939d24ce2544aa0897285ff0bfc04a954f11ad0bfe04a82ff11ad0d7ec23984085ff0da42fe834d05d61854456872d06ba22d41b8823b057e21a4a6387e10d521edc9d788ca85d70bac04a8277183e240a175c27711c209dc4528277012a240c19488fb008a011c0e8872b21de0f1438188ec812b09dc03c807d012a189430685e90d2223dc3d682b905fe229493388e124860d544428883108220fc3e382eb122223ea175c27711320c0c0218037008a0744a41858b0b1a0d7c153838f05d649d478c438f84ee226401b8045021e4afc1ad90d086bf010c0208037008a18d47318f332196035c9c842ff91ee1eb41c7835f05fd0e3e3d688f7119e1a4404a860d117a0a8483f8581071e5a4c45c88e9139a14644e148e9808a011cb7048b9917a02542f4860d0542233c34888f70f5a1bdc442883f0c6a11a4020804711710e3e04a85e90c1a22f415088cf0d2223dc3d686f7110a20fc31a84690082011c1c7891b1173108c23085cf2ded0e3e3d688f70a320e3c48c47ad91ee1a4404a85e90f5a23a49ce88b9116923a613b88a50f5b23dc18188cf0d2202542f4860d04ee00dc3d6889911d20d4c11c9743110a220c42093b3107e1f1c9ce88e1057e243415282a7122223ec0e894830b160b9c9c882e89223233c00e80470c065bfa486c277008a011c318933d0b025b8447d47ad91ee233c34880950bd2183402280470f5a0a849ce8911184a5a4c4428967107e180cb4e855c91ef1a4447b890d12761eb448989349277243447b869104ee23a462a88e2921b09dc45288f7012a17a449d893506e25a449d3890c92771a44489c09506e650ba47bc35b11eb010c020816303150b061b882c0919f02542f4827711fe233c47a88ed12b24c441b882c112725a441a682ff122523d604a88ff119e5ff413b893b11ea23a4c2c88e3025e0e0c13b987502a20594c0988f6927702542f4860d08da23fc9fd8885107e18d498882a112764e74458493b812a17a4306846d11fe233c9fd8885107e18d41508691116a02542f488b891ff223c468c73b3029233e13b88ef012a183498888230bd224e44ad93fb110a20fc31a82a1116103d635580f4913f0d542fa853303a2233c9229243110a4ecc44f8854919f1fe444192429173279c4b5489f885e097242ec6ab0a2e1952161c61730dd0b0611d974a839f0d4c32e40f58a2e1c3a04ac6f504ee0114023869111a202542ac872f00de17fc9d380f512fe) (ReplayFast.packedGroup 6 0x31a629d869d0d1531961c685152829316e1c685152e5d314628a838d0e261c54415948a987722b4a0c93f48f470894c1a400f807604f406c8738801b0854a69875f0176003400787a296c70534b034b3d860e048a4bec0f70952047a4a7c371292d252e11682f890d71ab41c6882b0a2a1b9c24484ed0b7616fc38b886b111d0e3628a88950e26145444a838d0e29181634e86d8871b252c35586ad0a2a2254c128605071a30dc5ec8b4917860e06102812f0701252e28a8895304a18141c694568c0b22544438515290d16c62039320871b225428a87150c0a16c444a8515106e0e32302c6050b62145444a8c37106e2d9a302c5b10a2a225461b8bdb12fa316a2d8c01b0e1110e639583a4871b5e8c4be8b4a8037145444a87150c2a0e3444385b1187630dc273954f0a1e17fc3978bdb0cde006c558438d8a2a22541c68712872b0e1c1d2438d912a30ec44385b118ca10e43568515304a30dc5ec87e30e2a18541c68c51072a54ac3959279143110e635686570a2a609434d894f12961cac93d870516c6181459e87150b7a10e21cacaaf040a2c141ca8ec498cb1454c128bde98af0e0c1d245b1afea16c4a894c3b910e0d34a5e8515112a60943f18c57187652cc5c14c57910e0d34a5e8515112a30dc3f194b30e2a20dc61d8b8118ae60c262dd7a30e2930ee28a8715106e0d8461d4c5792fa2cb200dc61f058616649de801b12fa4b3c1af827925413146aa78b82871b185461d8c51071a553c5a44c51aa9e2aba61dd7a328da2d2a61bc61130b930d60a395ce985f089cb744c2da4be57e2615c09d016d2a0e20a848293db0a84b6149e1889a02cc4bf490f8616242a459c6cb13f522ae01c803d007e00ec79c8e2b08ae3cda3e5c34d06b60d8c4f6890f11561f2c459490f807200f42fb89e11506243a4f0c6932486278444149ed86ce26ba3e5c6930f9627b2541c23915061bf24f6c69313d930962d0864a983f08e412e49cd8bda27324f4c039007e27a24f2c6b50db51bde34889e5280e1bda4f0c03d00762782541c7b104b9282607282b893f74accb5e47c390a61f0a4f6c03d00760d44bae49e988da10d24f3c03d007e1a5c2a549e589125b8a4f1c2e9276a0972164c2c92d51278640c87c72dc619a417449df87160baa4e9c3732cfd273601c803d2efd23be13488ee93930c2cb724799841a083c045803307cd006600c8798938b00646bd49c3803231fa4dcc01926b9215e00c88569363006493149ab80324cd216ac01905a926a600c987293470064b864999803258a24c8c0192461263600c925c93130064a34482d803220b24c3c0192e91261600c972093070064bbb497f80325e1a4bcc0192ab525d600c924885a70064169497380324bea4b6c0192dbd25ae00c96ba8d4b0064352496780324fb227fc01909fd0b3600c82cc92b70064b264959803250220b8c01902e1254e00c927692a30064a8e4491803212424a6c01927b9252600c9380928f00649e0494180324eda49dc01926b1108600c84209273006497b487b803221ea49ac019251d00d600c8034811b0064046492f842a0884887492d8dde5cda494c01908264d2a493c1390239247e34a949c8b671b942d948bd80a222f248dc6e928452266186889892330d44c2f49158d1e52d2489c51527f92446349977a8373013c0dc409580a20252486c4151a8d22ee11c88ba920f0d3cc4749038d26627a47ec51b2e75235e1a788d691f7145ca144111826a044247bc0f12b6923d61f88ca091df0334adf48ed8c1a601a474c69f2e3d238e34f951e85f31a7c17c40a3809a028a39bc6012da506e60dc873691c31ba4a3148db847e5ad246bc6972b35233e349967c8c4f1ba431348cb8762583a462c515247d04460778110918315cc9e245518d3e154245ec0db1b2922e62188328802304d407784ad002256821e9c8b9235e49ec9cc88bd21d65a7c12691592d9e00b41e991d111822bbc1e28ae691830b748c548bd83ca078c041822d0056456405b9798917346bc93d956524d6078cb4f817f068a0d1c33a85b78b9e1c1219cc73b24960afca8c85b7067122d6012807503ba0102458c05700aa0e061c0831e915b49c4a9c92da914b605497097fc9143052c44fc4090fbd0c5618a868a90df06e4437489984ca0854a6942fd8d3e0bf23c7c69f258d19ae2ff82c3277a14f433792cf2aa6006c13c92992ab913a61288d1a812b0fdc04a434189121ab4306836f2d4a19ac3c7888f26921c5c27483409097103ca7447618072357a391c13f18364ad2008c761100202f400883d88b3704fc170832c8abb0fe401f80db02861d0a252c0d301b63a6a24fc31f28ee0c8a23ec41310950ca6069960284ef0fe420091f284db00ec01c8e288413085c18583312bfa048a09dc5ed046e0a8412b40bf827604e48cd4095807a525203fc13b023d01f6252865b093d01e600c808d04621b62023c01924ee1b62022c1790351010e30f963f2d825784a0b40418bf61684a75403781a202fa00fc3072b65007634893e52d65006e2ff861708ea166c3254019a74e0ca404a827708fa010401b801d0036006400f88ec803b0114023855f2d2e157200cc037003a01f413b847d012a01049a882090086006201bc47d012a01049a88037003a011c03e807f0b5e0bac2e396fe808747bc13691448037)))) (q (q (ReplayFast.packedGroup 6 0x117c5ff92830d6a0bac1c28abb16ae183c15088512dd618cc0f3944917f1117e037872b24f6006c21a8ccd0f5a315c40344358b8a006c037828b08be1cdc34d872b0e0a173c3d6869703a2189c66384348c4f0744a9587e1108251c221ac69b0e0a179493d93c914660f14a38846d10861fe4405881b10c610cc21a84a30b762e2435c9253267e46ca2e2c01b14b1125e30686151431006e00d84970d361cac38285c724f6277c5eb401b803601bc0e8869705161a6c39587050bca331224bc73718b60a2a00dc72b0e6e0a2c24b85150d361c1c00d9270892f125c531406f80de117c511406f88be2bfc037869b0e561c142e792330516117c39b869b0e561c142f285c724f64f243d685c51632316c5dc86b50e32144461d4341858a0d022e2c28b08be1cdc34d872b0e0a171c93d85c515de316cc138af30a221c622e2c28b0e6e316c22f869b0e561c142e3927b0b8a277c58e45c58e561a6c145846d0836117c38285e50b8e171431392831611189e54487190a22609a2e2c60f0b8a202c1cbc3c508650a2e22f87370e561a6c9e4839705162bda1cbc39708be1cdc395869b27920a2c67d86271b5e2b9a313c69b0e564f2422f8737051649ec57c8c5715b21a549a7439788be1cdc34d872b0e0a171c9e4828b13be2bea037c39702a21cdc03783d389123192037c06f08be1a6c39593c90f5a125c59383d315f5125e34d872b0e0a171c4ef43d399a60e5c037845f0d361cac38285c724f605444ef8b1d15e65b2c41497df0c4d0e5e037845f15fd0e5623f982485cb07040f1406f80de117c395927b07a60b92037c3970e1a125c39587ad142201bc35c84af09ca0e541d58087057101be34d872b0e0a17243768107072e145424b873727920a2c93d971b02a2117c2f285cf0f5a331c62b87910d1657ac403806f14860f14350406f80de0f148e88387142a58dc51b480794b62e3c5ab8bfb069e5e823c8c4d9090a1e423f2c2bf1abd1e463738b7d16862f2415f86ad0f210b9639587e5239a1cac34d87070fca05ec88182dd05ca3d523f2c72b033e0e921cbc1510d361cac38285c713be334c39b869b0e564f24145927b100e0e5c1a782392a561f8442082bf0fca15345ff439797360e5c5ca4dc194da2fecc548b90803720ac00d4cfb88be1cdc34d872b27920a2c5104bb99a422ee460896791989201e395927b14b61a6c38285e527921eb467d8a5514e20f14b65841b100d36fe28a8517161536d658a8513161d348634a86991639260e9109216892f1a6c395927b0f5a1b6c36f86b7075636fc9c2445f8d361cac38285cf0b9a171c93d87070f5a238c24b82f928ea549417b82cb28a64fcc9c5817b022e061427283ab2f2e08c49c2845f130624d407080a6892f1cac93d87ad1b6a510408b83ab092e4e2c36f86b91b7e139224bc72b24f61a6c6da8d2100660eac116929d11c627d438285c90b8e1eb43768dc10d9a105c24b84b708bd3706395927b075608b43d6945b0b5e36fe1ca8aa28a931a542a44db58cfa0b2c9ff938a9a93094c2a28a5a967703bc1954aa3810a022c15c4a4f970629362368b709497404c813862d206128f68da8337203d28ce5cb8b91290229145788b7703a23312508c4e11779283e2938525241d1cde395836b074916de5088373146110e65078d4887a75f6c0f2435dabc20794157829085171cac145888f24960d74a9583d32ece293a1e9c28b111e492c1ae952b07a628cc1b3872b0d361c1c34b8533249654ac15f850b149a5a9443586b314aa147452543d386ce0e0c21c435d947a0a2c44988410e561a6c1ae88c90b6e1604a418dc086bb1cdc16d872b06ba36d45c0435d851636fc44987b710820b6c3958d231b860d7493d8b3b2dd60f4c1bd8aa29b870a2c44988411b7e348c5ba872b2ecd3706bb38b749b7f1eb46df4737a81a1cda6dfccd316ed1cde39b8cd316e91cde35b828b246a1cac34d87369b7b07042b047378be64faa2dbc72b0d360d742db428b8f5a292416d872b0d3636f41a7952b24de2eac2f6828b175e1ad49f58dbf174d0a2e3d68bab0e561a6c30697fd304a5dac5d1851516722e941c192d511920a2cb0587369b7f1804a624dbd8e562dc46dac35d1b5f0df41e94a3d99a628f26d0d8a90b021b7a498c925301e24c25ded37d1779367613393e69b2b418481a82e11e4135ee018803305b135b60d59785018d359e045808709c9358e1e28843103601f26b0c54507fa529a6afcaed057a2cc26a6cb37057a2bca6a4ca3b06da2872507c37106de283a6a3c38d10565e9a6a0c69306a2605a145d2d5025e0a2c18f4d35ab4606a2694c371119d349e16581de9347109c4d14d238b06520a690d7db03bd05be16b816f068934665b6846d167d33ee53f846d14a918de2f5846d0c6d334e1ae8ccd8e561a6c38285cf198f0df4b554cc58912106c1e29471300633144218523101610ca662c3c527b251c22dbc5b72a8532e62b38591109a1fec3ce83db002a07ca65aca2706a62bb21b2c3652ff932b61b19440962f0afc58b4ca1826e06d2566c6110c1a2b3264ec24f2b61104620883b507a1325e28180ff0231323e07898a2990b15cc11580e1050224d4092820c990751d417c82cb040d226644c95de98ff03bcada442d8bd620fc216885498eb035cb01433986a20ce2637c0f702b1) (ReplayFast.packedGroup 6 0x52cc3484a706360b34379852719fa155440a8759075a33ac09f8c71002a061c0bd8cf519e2330c19b9839170d1d6636a8d13044a33aa1d6c3f300a2149c94287430e721d646f687fb08da02b4b00962f18520eb49488cf8902b1a0c37986ed0192035c06e808d1852339c11681850312337c17c8c71187233c23acc3f300a21bc437688110c0310ac28745558de21bbc4cb8515136d13a618c82cd1a1e37e46f380db00a20fcc7058d8b02861b5470a822526560f6601d8039191a0614623431b86320fbc207841709c24e249bd80511a1e37e46eb8e151b16036c01f97f886331a0433b84cd26f6343c6fc85291c0d0c561b7837115210bc65a1836f16f90b367008d170a4e385a0e9c3f9270500562aa8015059a065c0d0909f1ffe3b441f9968b0ebe1fbc0e984a707b258bc1d69095081e0f3485981850856533472e41d3859a427c07c814902622d8c18c90952092576c27284172171005618a8555002a065c166909d03a60642166c149113d074e234801530f634243ac8555032e06847fe8ecf2d161d7c3f782cd094e074c28085cd0baa108c2578c2a859b03e402a84692c0258bc1d69093081e0f441e696bd0daa1a94301978c802b1d6407c855506361e3c0bd81852d7a00547308e3f184e228472a81a11c365a2c3af87ef059a5804b1783ad1ca6103c5b184b90daa1a2c178966e859b15540c28015114239541f980f90292129c28b81d302625444272967b06060c645d784171bb639242368cb91cbd00563ac83150aaa005416684e9086222840d094cd1d9113a6450908c859b155418a8759002a06140bd8469059a10c472790991fee024c274874f0eb60684b448ec689d305ec7fb84e9073e414a166c0f90aaa5af40c2817b0f1e0c6c0a48055102a06844a08601059a5b5ca888ba30a2e2eba40ac509034218023cbc5c90bb21182300c555062a1d6400a80d702f6371405687530fde074cb1794cd1d8d074e07c8149094e145ca88984c802b035c07c96bd05b605ec3c7831b00aa5a145b184a70972130c34582f1059a06846e281d30856533476483f30029074e287971b0c021a8c36a92e4802b02b4a6687531d863b0475e87ef0f2e087412983d9002a074a3acc0f90aaa0c6c23486ed0b96174c2ee86f11a16345c0bd850f030a330c2158c2908c2024c06b8b63015a129c26187530eb21b5467e87ef102a344c2bc83f307be2bdc2b3862d19c6339c18c9288862b061c685814901f20c540d081970262129c2aa9237030e060c7678e5b1ffa4274afd83f32d165334849875f0856103c3f783cd075a0f6218ac555030e342407c831b062a06845b181831d9e424cafd8e5a86370c6cb3845579a1e148c68345558aae06146fd852321620e7c2aa4dfb8aaa0e7c85d4555834211a42ab817b030e15542918ecd20ae39647fd907509d25344afc45558aaa155ca55817b030e42bc72e905b1ffe3b4483c83ff1bf6012c27487530e8e051c8344557a15a148c8594315a58e1a7c18a45559cc600e401f85551cd2155c72c81852159155e07c803f002600f45b184c509725af434f8e47030a342c2ab903a9c8f1a7c01f8013007200f461485571c8d39a684981851ca5399634f855785e21a2a2aace6300763ca4795803f00763c8c207814b007a3c64638826d0026115cb0594b907aa13942ab8f251e5e155426283152eda4a2c4d085671e35398e01d85231cca398a2abc55707a9399601c8e65034a3972732c1a5030a42ca731c1a51e593936028804f208d38ee71d8e4d0446085488a4e4d9c76441410c914c9c77085c1128221221138c688b8215229d37ee2918529034a37ea716c219044a410a714d04b042e41aa6fdcdfb063241a410e8221207a416c701c1bd257137ee83482172091376e72482171c99376619380b69bab052c4cc4dd3844a5bf26e8c2811b9f08a41034dcd826a0c1c3aa801e9b97452c8cb862d234d372636184d285ab0d141a382d50cfa175cb7742d5a63e0b5245dd75b11750036133800c862b12e418a4dc58126024475c4dc3a42a3a9421891fc9b7b049c0a74daf881a120a6bdc0530f2602646afc421077600d267dc69f0a7a1b14a984cd78d264c220e7c239039d33369379235058a0dbc9cf4cc78d3e5cd262dc5f730c5315e11c83532a8130eea28931097f3014c4dc4bc9875e1fbc3fa94b707b52ee60df81dc96af089401d813f20f905060a08145028e3c7a5a8c0e7081a582258cc41519ad2bde200847295cb0a049e64abb8aa64a7251bc0ef2b2d28cea93822b1905288e0439772942308ac0e3462789f206a22dbc02b0c4d10e621c85b68417071410549f5a1ea0b848cb49dfa02a3c5417090048b8b0afc1628ae4892f125c5218a150b8a28da421c8430a2a145c532484394e2144c53448298d5a1aa43558b50901714840d6480786da0dc459f45b78b6e291a3f0cb8d0a262e523d6c0e101191e467ac8f311e2e3d144878f108e6f41b48cf852923311cae2a995368e33183458247079c6639fc1708e6480370d9c00d46a181c20ea2319c05500ae0c7a313c02905b1171611d954088bf0af4356972c886b015c115808c85d704bc24f428b9af65ab41e68dbc803727d400d406fa3665c8c8df401b8f5a006c395927b086a2fec145846d0b8a01bc39b869b0e0a17942e38ccd171e54ac3f087b7107e)) (q (ReplayFast.packedGroup 6 0x1094053420ba516082c17e4a37835e06b4063814b146d3cce2e485d908b911962e485d908c9349ea208d2705ed397e34386851cbd3cbe07c97889e5b0c2c00643439bea394c02683428fbf01343ef4f25881e0eca70dc03f0072386a1dac40f076a59ba75cc14b0c01388675c8e212196087c8a64e4f9c9e4292791c2310f593c7e11687ac9ceb39d49098fdd232a3b7418392be9afb050c95e4cb9997235f278dc40907d53c66299853518193c3e0df81e29e130c7caf08f089e1b1834c534f098c6653240464f07ae3a12ec4754cd199a23eaa77cce152bd631a2776c46d16713b9e01d8ee3827a4caa76ec3fd07ee47c26f8c13d1be13b666fa90371ff2323c8314df1828637c276ac13d02863d3a768c317038a083a766c12f1cb13b0e7618f2680f73c7403d904e9d971d4cb194a538bd217b45294ec9af76296a763c5e92a923b02761d06305c240da760c6932a7d3afe0a193289d6b0144027804b1db138a61ad95e11c2a0c7c29d8e289c5f00ec01f80391c5d337e66f8eb48fbf01443ef4e2d9e4e420483190371f1a3fe41108e2c9afb35f478381391e3d3af6181956b1d6139d6028804d1fa539ce7398e749d73388470b4e73826e050c7d4862d1f79386e70d8e7299bf036466f4eb599be037406a8e569c5700ec01e80391c550c4e0e2831305b1369e6d3959914b53ace844862d210109de1f982769b6b36d410e822521fd3ac675891851f8a0c2c8914eb19d623edc1828fa09d630c1c186910e9d5f0c1c18691109d573f7474cc30712153a3e01d803f1ec93a362e7983e9ceb04dc0a18fb69cd71b0424f4e69812e02f2731c221042a410a72fc10b1271396629f93aa9cab104ca6a4e539f0e18b47c94e4fa0b218b485a4dc5809a37126edc04d1bb5319e06c8c669beb37d47934c299852319a724c9092b2d32e609e8cb89c8f04dc9b481b49c7f0a6c3168df51bc23e4c81f9001211238b61838c8e9c5357ac3454c2981ba30a2710c2230436088470090d89c3b4ad49b895f89997024495a8ccb0f120a84ac14e1b9d1e18b47464e179c0237f270ac2e503c615043454e01842255a471d4dfd843a08948664dfb849a296a6fcc03f265537d678e862d1e5d37c67a3862d1ead3786827862d20d5376e028804f1f3d3716027804b1d5d36d686b821f234536c63ca81d69b47015c114808c941f149c29491749307283c4c1455d844a15724f9c14113e5035e06b80db1cc1362e04896889937036c64d4b3d9dc63bb459e8eb29afb04fc09e81351f1135967168e289a8735d46b9868a9a17036c8b847ad80a61eb2683d06d2132393480190ab027e074a67accf524320fdc9014cf588020fcc9054cf19dc2533473d4cdf99be034c06d8e7499bf392c06b9054988f311c75f80cb1c95335666a8cdf01ae034470d4cdf9cae032c7654cd581a6036c0668e2099a3451c1839152998745bc37691609973050c09b8f08996f014c06f808c9937033477c4c67a95e52ac76e4c4781a6033470e4c41860e5b9261cc8290e2d0eee4b583ba88c7172c2ee84629853033c7654af7889a5792548c6071855101602c8405011928de0148130932f38e47cc8c9d1f0522868128e99193a43da44cd2130a52487240acf731e5e3c3c7a18f6101ba22623efc04b1d611dde06780d51c351d6601480b68de703bc09040bd9a8602f2376c0511af9180608081308abb100c95e43d98c4a12021d6c14330150c6e1348cca86331e24c3f42e38ed21572166c69d24c1097e37886ed0632097c17182cd0a4a149c18d8df1190e06140bd8409029a143c2728c4119a210ac25384c3065232bc3a980f70eee565a166c2e304be0c6416686f10dda37e464680db0a52381c7058409029a05ec1ec818519aa143c2728c470daa10ac2618e151b160ca405181431ba61d4a171c25f05c6362c2938d8085c7097c17183ad0a4e0c6c379818903021802379c10d0de21bbc3418da328820b7c2aa46018a4e310406986f106361bb466885570c02580a2abc13d256d0eb6171825f027a00ec18c82cd1bf2036c2948e071c1610241d681890302311c66a85570ea6139436a814b1c2a028c6e94557917231d4b288dd6875b036c09e803b1b620b7c0da95f50f16001c6e986d51c290b8e12f813d0632129c1d68df901b614a47038e0b098632dc07782e31b620b7cafa42e381de04f40c48181188e3354049811f0f0632ac3ba82e31bda22e49ab8c74875b129c37886ed0a4a149c18d8df1098632bc51b8cab0eea0b7c6f68da3031206046208cd10a1e034cb12425f86320b3437886ef0d06340468785571a160eb412f80d7185205fc0c28189198631c4678944119d623dc16f87670ee6155425384c310ce326a2aacdbf1b690eb62048133075a1f7c64d43ad827233aa12fcd0f04be326c261937a84bf1d642048d01075a097c20086d51a25097e02684e918e206140bd84e51852330c25394f901ee097a274c04d00761ce43b984e5094e219a1d6c4e326f50c6627483191a160c6e2938df4863313a418c86770d021bc43778bbd09ae052cc34831b059a0eb46808de10de620544508997113e36041128554932f032406c80d3019a02346b28c4118ce0abcad148a18286360244fc0512655205601d8039190e061462046f387ee155636a8dfc875b0c6433b86810de21bbc2748bbd09ae) (q (ReplayFast.packedGroup 6 0x2cecc3d86b9096a384c07e4463801a2cec36a959d073a118c302c363258d118e36a86d106c65af445980ed19650e3e0af8c2c81ff003459d845b08c6103cac486b91fee103cac486d106c622ca07ec6d3197d003631284790c4a070459d84a708261ae466583632d7a03fc07e802f1b0e0ea41c392c7192a1894a60820703ba00344dc86cc801b1b6434e86050eee00341c78f9b25a132fe36682ef13f526e63bb8cbf1b2235d409c89b89b0f057c6b5c625038230b2665d68508c930b61ce83b4967b1a742d486d886573f748ed9213232a03dc1954b3b82be06324cbccb91c5a06d43c387890ee637b4acb899685db0bb484043b5835212fc0d7415f876a057c0cd83a89373313468b8ccb18d91b2e7528f7d1e021b2c7f5492da34a3fac104913e8d9730b443343b582be0ed40cb83a8876b1b2c0af817d18520ed485b46ef836a0aa43c382210eb63a0437f8ee88d971894c40815f0752065c23c84e129aa10ac0648ff91f4500360068f71096f442c7d98209229d0ed67b8917a8383038cc40415f8382066c36584e30daa1b440ca8179033a014c0af817d02c6270c1b186ef125a12dc4dc8cdf19720ed4715828f1c9e0c6c70b878b1dde3cac3168e749373337c65c95e11c76376c7278e170f963bbc995862d1c7d24b666f836304be1a2c7278e171dde18b475e8fab23291bbe31281c100a653044dc41c182f205940e042ed9ebe3a148c2872321c907061ce81c0851f380471041c1838212f426281b083831b4427186d509c20a3c0be80eb167601540cc84b91386023459e86ef28763c1c49681c11da20bb41194b3d825e06640b183630382174c2ef82951c1635ac8288dc68383058c76681c096771b549c684a706c632e46148d87036a385c77787870c5a3a5c3b98ccb1679070603a815f02c2270c01a868b038a0704119431bb0fa06d40a18f52851f129c14785112bce147c0cf831a812b391c04a8fb1044a3afa1bfcfab012b06d4723878d1f6a3ef404a8f968637189436a84793102032420994d508d2136465c842b06362cec7778e7d036a088c7d5878b0fa60ccc927852b106620c439d923506fe4c645f1428f8c4a104ca6a8479298262040648163073a0a3a18dce771f5a3b7c7a4963326de219a147c6cb0daa1b4421581b1271a04bc14790431f460c6c743872720a310e4150904f95661454554428f851e503c9f892c9258a319c019966ea08f0fdc9954fe98f0e61f2057c0af05421bfa18dd1a11d42479c77f814301220c6a7d1ce77299a3b7a7c6d0a91f1a0cac8404eefa3463fa48f482211ddd31be04b8c6e9e5747a483e91d29dcb0c1c1828fa2967705e47958f8f26a642d459d90669c2f41648a48e7722aa3eb470b80d31ddd39f67728ccb1cf93eae1108ebe9ecb3d947d581b49f273b4ca668e609d6346547ee8eb11f2540068b580db2001410e76794cd1cb540068a490011d7d40fe90b94cf22f939ae7358f00a07710042c75037a4223a8421891faa06b37c476a5033a5d64bbc6244fbb828604dc7dd4ea39dda408a74bce970c5a3a8a816c5c70b9e0a426f0d5e128160c82648d0b920b618b48534c879bc2418a63bcc77190e18b46484f7b9e9218b47bd500f828604dc7dc4ffd8eee3bfc8bc8ea1234242cc0a18cca9c3f03340698e1e9ddf0c1c75f4eeda01e18b48164a4f845a3ff2526c22d2bc2502c4454855a02a189452797af2ac22934375853310aa5f9c7764e879dde53347434e0f9bea44846f04d878fbe30a49528df51b0e418c7c69081060e40ca6c3c03b254a1f7c6148e531bc203bc6898eb30c5a0c1c85083f32241344e828832b20b932ce6598e0f1b8e0cac6c34d019a02339c3168d12a067426c8318df521520fdc818c03b22414096a8b8634a02b179c2f68a5aa00345547578fac9ffb349c0f24ffb839204ea7fccf71216d3fde30286d306c627ea302cc430c0a5af401883d09fe347fc2188ea89fdb087410b90c8988f11240c947778eee311a7b8cf711fd53f7e09e81371e213f5e1fe83f723e93d6609e81431eb128ae209845a942f2e045158a172d2229e2526ca4d047655827e7cbb90bc5389606680d31c490e3e52d838f244d003682f8ed31f8a3e54006904c9f9305f41d24fc18c0a3f027e2d06d1f2a0c2c8264fc188b60f4462180312d793ebe77c966e9f571e1c3c4875b1bda52b41948e249f5306d47d2c75106513e8635a872724fa12bc6b38625071660622d9c6910b653e7e6838e60928f19c43438685128d1dde06c87769f3704dc0a18fbe9f333fc47d9862d1fc5319e2e397b89853319c6144f9382720cc43e787732b66047407b8f129f230c34185918a90e33f2c7d383051f7d0e161c288709ed3143c7b44f89862615fa79bcef722d6033c79b4e6ba99a3a92438c8711cd53dce7a68f810c5a3dd27b8c1371d4a332c7804f6f84424caa7b4d21522f618b49134f678036143a7b2cebb199639127b0c0e100f13d5e2bf98989ea3568c0c64f4f8b3e02327a3d28d20bd3d0e176940a9ba741747f98e4b1ba61d4cb014f39849e40da79bcfdd232a44cc77b8f2d82723cb271fc3f7240102de04d80b68df3173c37c4dcd89f2143a1a1cf33030a1e5a17accdf197237d4952826d1ca637841a18dcd05e9310665c944300f74a9471f8df51ca6378403d8c4120a13cd671f807a814f) (ReplayFast.packedGroup 6 0x54d47cf8f30815f01ec00586d501fe0a7c03d84c3001a061c02a800b0daa138c20b862508f203ac21a808d1d6a08442d4822f2a6a3d647158777071e11ac057429f80161b5421584b51f2612d403d84c3001a061c25f800b0daa138c20b829e85470ebc1f883dc853f1ddc2158055053e1124057cf5919e202bc15282a30ddd02be7178c6b036a4cac3c48ded0df20fc477880af1d210a7e21580eb096e0a7c21a808d09d208bc4558f5918d61ddc1c787f587e64caa25ac00b00f6068425a46f9a042580c74a4579998e57aa274c2211c6112de8b8852722f912d636a83a880f700340c0807a815f1e1c3c4875b1bda02ba08fc7870ee6219c08f82ed01ee389a03dc07b00150b663c387890ee637b416c963305da3ada16cce3510ce38f203dc00d030e32e40c486d50c4a129c03d847905b211b425a407b99721b5427184a7085612d403d8cb9082e038c5fc8435045e082425b80d90f2206d43c387890ee637b44338f852c0638f225accdf05b205740da87870f121dcc6f6831b1e220bb471a431b90ce3e1463a8e3c85b3337c7f190ab038a409a0aecf311cc2400c0ae8f9484133cc48368f9520823f1417096e480f71ddc6788f651f25002e03d84e1001a189410484c300163d1c23c86251e8e535c215844905b2425c73090bd214642647698bc91d950b6618d8f46851701443a1806d0fe6201416c400b8c4a0a2c0058478853f3a54a668ef480171894270800d0516535c03d842b0412002c0e08cf08017061c2248e2f0986138c0058ea91f02482c8ff813d00a20fc4bd5821105460a945fc829f1e09118e1948ded0631002e22481870856060400542d9875e52dc1ee400b9c5e3d6411184c31fae0364271889f1fae408474a91f506521b0c3a9804f001631ac3fa913117f25c0c11390f2851701ec10484bf207e130c0068187031233d47b9813d0076337c16c828b05eb149c8b842d98a4e4862145c2230c5a227c9014209801a0604006807b030e138c27084a704123e543128f4729ae0b647258ff31e3a219c3ba8ded05ea0a2cb0142d9a006398406a826d1cc23cc485e8867026a088c3ba877909d21bb46f683fd2146580cb289098841301ec312820905b20bd6064988085b300340c3862509c20824a6b82d885db1e1c3c487731bda538c08f42098412036468542d9894e0b6471e81c51c890b6616c84a7038a04dc0da87870ee6219c78b42d98c4a3e147ef8fa9051710ac23c42099e8e129c5258f99038b04dc07b8e4880f71c9c03d415d90ce4dbcb0140fd8f0e1e243b98ded01fa0ca47c188671e2503f67208e39012b03dcacb407b801a0d6c1ce8363030206240c38b990da21ae4270834d2ede01ec284848d2dae4bd428d898902d6173420c85e10baa109c79281ad2f1e0a2c01a828f098657ac0e2857905223c3442a809480f700341ce8181076a1c041b18b990312337c0c386d1094e143c03d8c771a0261f43c3877310ce03f40d1825e81fb32ec657862d194501ee215835b19be1ae4270807b035a5e3c25c812f098603f434595eb1c361be4233828f05b20714148809504ee05746438df51c9a383c09f87491ba61f54759862d176a0c14863415d9be206d4995878900a2013c0028ded015a39b204ace1b19be0bb421c8b3b206a06d43c4878d1bda330c45082a1117a23943a4407b876a0d6c66f86b909c2129c0d184b509764a9c65c815d115602541818e592cde0a3c104827700f631040da8051009a00143c48e371f9a37b4b02420999be3af466880ed132d025665c8cdf012a4a9476c8f3505e9057665c95e11c5238ec6ed80ed0f9608240da932b0f0e1e2c3c68773023e057420083f308c64592616c6a91e7d30a67d292b4973300340c08d6a96c30a84523446580260ef4a6a846508f111ae235932a9677395c79c905493e71e1c3b98f7d10ce3faa4f6c1c129aa029c23c42d385a60c8a4c4c51b131126e609e89f28b8b17146a647e585b61f924bec14512f926162f689ec8b3708742cd49518426536a45ec4011db91bce09a86f28ec308846fe4009807a0022361c0d30ec10dfe3618984812b0dfc04a48159e76093c71945d39702160c5cc4589a57e162c2c48b6088b31e243c58ded0fa602b43838332865725440129562863718940e0415faaaa11e207fc1a107510036006818301fe003422c815f01fe0cac61490b706361e1c3ad85d28bbf1894a6a45d3a05e52b47804459aada568a1c7cf75233243e40fbcc1b30f903fe0068183001a0e3c3c9832b001a0e3c06f805309c6138404686d50da203fc0af839d035a04bc25c84c302560e7435c95a306c60d6c22c85d31d1a35ec0fb82908ba7097c07e44598ba60a3477c8232865700343128e5481ff00340af8625094e12d425e84bb097e1b4465c84e109c61b541ce94d5076a037cad18cb704220d8c3c98f0908b25b9cb638e8d06ba52a407f807b214903fe36a8ea301fe0cac0da8f7b04ee1e3427488bd1fa9116622c88150ba6177c63b8291044e26e477680f1196526e66578d811a5a0b84655481586b60d8c1088cb91cb25b14b3793051c5203b410490011d6203fc3168eee8413321c7c68e530412344c316904a88c718b440a8fd9007622f20aecf0b1fa63edc5ab8fe081ff036406d916a81fb39647d7400d88c6384407f815f02ba0d9c231800d1ed2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c212976306b60d8c149442580162f82083c10708f21294212846909c211ec07184d9069a0cac1ad94bd0d22221c39e852b0a220c4c5248a3f14b217d41608165035e0e1c50943138cde0d6c1a685f70626123402285cd2f3e4b3c36683a905760dac4ae930f17010c4e1ad836316fa0c4c57f4425820e5d5c08384790cde0d8c00d86b909c2020c21281e514c20d8c00d8b072e36006c5ea81d1272612d600d8bac894b041c23c866f00361ae4270847b010610945f18a6306c62c241b1835b062611665bc8af3148e24f45cd442580821a742ac8f43284d0c4e11c85f726ee2462149c01b05263254189410788d2138c35c84e1020e11dcbb1833c871f1684b2c89a8867b17fc967835b06c60d3426c838f084a0cf4bf489690c120cac5be8459142a34a4513445998b6413c6168abc867b16042d089a90656273c48e8c2311850cae28a832b067a20c432d865728391096967801b0dc21094227801b0db21a3434e937708d62ff45898c0113b2275c22c8a6e88d70e3440d84892dc62f545308b0717b626cc22cd2d7186d113e00d8b84884b26d44d4438f8bfe0d6c1b1937705b20e3c4b48b870db21a7421285f704722464584442594b62874c438a2e871f16042d685a11352237c9b189333152257a16cc01b17c5041ebb1810706c6002c1a682d917c10cf643f832b8a2a14aa189cb9d06de2daa16cc6b90db20ea4346869d06d60a4c53993bf10fa48d46288bcc8527006c5928c0510d632545b5410786b60d8c00d84e30d72002c1a686d3071e041c117872b2a6e3d0c0ee95e117722fe430185972dae00bc1958bd92d7a177420c85d52baa0634634829307520544242836b05b23254354831328962c445c88abf0fca59dcb484313973a5f2c53e84f51809057e5ce837115a1041e1c7835b06c6006c00583a902be041a16ccc19173e0cf453f415f889a3a94880917b049e297a083c6d3189e0dac36985810d721384005834d05b212340af84bb0de250ccb6b94d50902041c1898c671ead0e3e369858108560d6c1b1801b09c61ae4270800b069a113c21f84490302061c0c485091c5e0ea41b582d9167a165cb6a856117f23d0caf08bb90eee0f9c75a83870c460e3c2f18ce718e2314c67e8cf919d6338c731813f07e236721c7cbd90c46178c1c786811eb215a46a18cdb189a37741f884e90d850e3e5698b2718322e7c53f85f72d210b6616c82fb14e61bf443e923518a2370458842fb973a303c59298a914f90b665938c11173e62a453f427b9d3642ac7ba91990e4643e2005c367001505760298f60823f1094063410b88da2eba07eccb91259011624697328017002c08583a1008a03f43c9862514ee047c25f819d0a36143c7f590b7234a40bc89f84a5121d047e085804501fa002c1cd83a1023e0c6c0d6411f80160e6cbc783632d7a0e843c9862514ee1a8402984b90296130c0ca818d0a1e5ccc0b58f25018e38bc4a683ef082e047c238846a823f44dc16c8219243103f6085800b07360e8425383b502fa06040bc987b097e1b2a022c00b07420e6c022851d0d42042c3128a7705f6022c2048417081e0ae4bce8f0d001609ec1d084a72ec6116425f80fd0312060c90a8cb908e20e3c85b40fd8856116c0c38cb901fa035c3c8815d30fa1e1c08f87fb1fb658bc7e8445986c6002c1cd83a105360d34bc787b92d7a61ec0c48e2f08b2035c235c46b1cc23cc46b28d0688d73d640da85271efe1e2c8d4920916ae48a222cd19923be485c0e29137060a1b845b742fb8016042c1d0804505f6067418dc18130f50bee005810b07420e6c022836305f612fc25e800b00a60c6cad184e312990e3e4f981b48637002c1d0842b063605340c38f231f810c6e3128a77094e32e407e80d70f220574c3e87870f121dcc6f6831a81fb42ac07e84a503690bee3128a770d42014c215978f035a13140a584c3025e253479187ad2b46031c116808f042215f467a96bd167a38ac16c82fb1eb241b409f8f3085f711c471582fb1c9a41b4845904d217a0c142c442fb836a149c22c91a885b3480c8558ed500a21294995427b82fa060422d404584f612fc215800b07360e8408584a7008a06a465c817d0302335416c81b5216d0a562f492f315890a2e35f871c850b1234211973284f7002c1cd83a1085606bc0be81811cd509ae13d82850bc507162f496471589042e31298090015003602a812b03422502005c00d0302002c08581c50ce2172400696850daa56e400b95a9002600fc33c85d90d0a1a1c13584bf097656547398363051e4caa135c7012e1608cec22850e821700340c0823300161a1c312800d0d0a061c085826a8467002c0e2839d0daa18940a58363046607042e885db052a530498142338a7615040f1823317f20ed2135c4130bb612044f69070838b0034005826b0302018c2538cd91a2a071465e426b80160bec473800d0c4a004c01f9685094e09ac0c38479085635cc70c8d15192637ac06c8d991fae04f414542fb801a0604312800d001655dc20b989b086a14ec2e897f3030e06246c78d531a6e33646498c4b10dd0a7e92f86fe84db0fcc17d40ff83fa0c7a057d2f50852031a03dc3670a1d002e0068189001a060403d800b0daa03fc006807b030e02bc136829f0986015400586d509c6105c312847901d610d404682110b52) (ReplayFast.packedGroup 6 0x54bc5b88bad06722bd22e9c71d106e2d222c1c26b08ee06941c19879073e0dac0b281912b461afc0c789590de2140c2ea8a91010a020c94c85830d9e1b242d792b313461e422c1c5030baa61e423b8511096e1bc4b78870128f608342e986cb0392160c377cf370d43042c5f045838da6224c44788410e76196c52985828cb7223c39d889110321bbc52895128ba727dc32d88290da6294c3bb88930df220fc2e94583aa261a842c18bd490372f645ef8b0519ae0d445bb4807992e236caba47e5948a0d5457847b9945a0ce452247919f1251ea2e9c791069e2a742e989848f232a1c58d8b210b06261224fc6bb093d1dde34884988ed71a7ca984701913242d232dc70117b21b4c448888f10321cec377942d0d224c2432d471d9122223c40c873b2a261bbe5db8bf327c2303a135c6bf0dde059492b8495032202cc249803508a602d40c784230de21c741d583a504d62a8c511871902311c760c880b524ae19ec3398b190db91c66165811705f208b40464701964e304460c8ad3310e2e7a37cca5b0b06285a377c6bf08f102f606680bc8dc7478429290848dc3294cbe1455d828e157205bc0e7016d1b4e56687148d7f1afc39798788d7f1cbc35f42858bee0a12365c2f92a4a1a244d18502813b178c04e98488d7f191436f46a1976651c460546458c8a191c1d546818e1e4cdc30a8aac8cd3286c51c8c3b14f119761a883531441196e57c835116e917d6a3a929d274916263758b168afb05942814569810a022408c8948817f403c05f8f8e8ac35bc417c44efa38241dc29291c6896f470483b8529237511de23b84b70a4a149c9064477a15a42cc29190a488eb11dc23a808c89d302243b541bf837e135e1169464897b087c6b044b7a42214a490d446ba16e487c292922488cf4b1c34f92c31e5d11960668e6888b7039c615438f8b560e3a22ccad526be2e82075c47701d510e6552880716f110961be81ac876b4824914856722850ab6b2b82ac873b17dc11c843a867b03640698e7884c7098c82c80d51cb5098e06c80d31ced057e0a18f54820f104c99040fd882e104c3294045881e28aa00cc01307fa0fc46f4400d960a2abc5c182ff1691002e00d80fd0bb2011400595ed09c21ae427180fd0ce217242ec95890016041c3978263094e003425f80631a9634246588e4706163612006c72f09c203f4ac485d10d0a172427186b930d2057c4e180190ca2119cabe8bbf0752003426b41078e5e143c119846908ee0cf4ab986d880f713e4b2a400b801603f42ec80458a360112005c0fd1aba109407e853d00160d340b38bd90d52184403d88d313fe1b8c4ea407b81fa1a1435c853b0cfe19c41b18e15002600fc27095890bb2172400589c300f612fc25d80632b2a041cc22823309d232c46988d091ad21b541ce81370436358477741078cfe070423294d5030e251a03dc0fd0d0a1ae429d867f0ce20d8c70a800b020e01ec6988e090a2a52645fd410781fa270c27095890bb2176c2e48541308a53540e08106864b4d24b1e415f87365ac449d4107814e06ac02a84b9098604ac6af40fd86b6041c07e83a10a3903f60af810709c6138425383a107360adc49d8da300aa5dbc0bc818101f9057e00d81070742041c0af851b2caa138c35c84e100160d341cd894d2ae25ca4261812f17be1a4419294bd10fa48d422d843908b24cdc5ec95670f5a0ed40a88b8324da2aba22cc4590725116e8f6908b0a4e477a192cb9f15a629fc5b6823b0bee0b14bf1415f820e138c270800b069a057c6038c05172252f4348981710fa2d6c91a926f13aa2534c258abf06e212da0afc10700160d341cd815f0a2212fc5ef84e30d7213842778151076a03840ae8da30cea0c9422d415f820e1384271839b2d62253435c800b069a12f4b9484c3025e15840a883b502ba1eb4346869f0d3a559c0af845b88b62e0a0afcc1902be11ac5ce4561897a1224a39882b110e52f460c815f18c913be24484ee8a0f1b9c35493f7266d119e2ff8477016a119c32844f5a83a20c225ec51517c1116e3488be114be116662a8b48820f041c212c7270a390cae5b98a43171e24f45764313a49a253a149c95d2efa0a162f78a5a820f006c1b1835b020e1b4436a872f073a109414286b900160a4c5c18a5114be0d3411c8691302e0c4cb6b832b0576054421d432b935a26245a44313897a2eaa149c00b17bd0a160058be117be2e0c0058a5f069a52f4443873d110620643489817001613642fb823918b60a1423482930d220d340a8817d030210ec22d866926d90a4e27184e116922abc09783b501863c22142c34d0a561444142832a820f0d6c1b1801b0d72138426c81070526194cc0285810da613d41d4836b08b2006c1b1835b300a194c2c0859907520dac283834d0d2252f443e923524de4c2c6288b81296614441898a5c8a0f2e145308b0731522f5222cc34d17c611642838a552fa2296a283cd210bee08e44ae89190cd22bec4638b1c89eb6014337865306b60d8c2ff86510baa611420883d1192a3962149c293084a13a600584a506b60d8c1a694bd10fa49bc5c18a5114be4ddc11c952b0e32197225ecbcd0a2a141a252c01b17bd0a4e212800b069a0a4ca5e84a510f912de62897b514d91296937923506b62e0c9bb834d18a252cc288828517990cae1958bcc8527)) (q (ReplayFast.packedGroup 6 0x236a4a0c13902863e5249ec69f0cfa0b1ca834933880e24b2497d1291f223f2a496c4512af924661f883fb1bc5239e5dc92e703c91bb610c86ec91bf049c0d448db861a445a128ce2504a23982469cb61153d09ce30a827291a33fac89f91a522f6033c78048bb8ae636e242aceaf1dca3ee2403d07510aa201a455d0870a46420a326c64d099922860719292913f04bc1c181b088ab148c82b444388aa110c96041d5849e07520a0c3ff07f2424209fc9b9028204fa107c20f041a00ac04180c68e032ccc3808b6c90d31b1c434411f823e118244cc4391a3211b45cf836d15a504fe832813f02863ca243fc59d2d7d21be27184e1011916762ce8f4e90d304bca5292e290af08bc0ee48558a4a148c8394843af5a2c12418d537045e180c7e7482d83a217cc12e481ba66e2f62408cba308da2f0a403d1bd0a5241e223fc47f266d1c6638c98a8864b0dc419297cc8fc30a840e247df8916144c47047b987e620423cbc1c929d91e462fd8c2487971a742d383ca8f0b0df40d943e980660fa2357c6af0d662da23bbc6b311391c76b2786de8e330dac45d425b8bda0a8411b825a8a0f14d4283470b94521162300c1b10c0206ba2cfc1fb0b3e5afa380c37106de2a521c8c67d0db50a6642b8391263a0a6441646f99122223cb95891a836705d40d989788ddf1cbcafb46e38d6e1a74a9946e186fa51ba369c6b3058a21b2189c371062621a2233c94f249a119a367c0332be1033e0678f2c8d9717342ea864a8d931a7ca2086bf8cfa1b6233bc6730cf61b62169c63305a519a601d943911ed094671280cb1da5090e01c822104a2090a32dc013077a1e5a311c22104464602156c089055916963248dae8ad315a42d2424381ba090c23693408ad3260c2b445a5930642c22d1c5a50b460232303c21b044224bcaf090d4848703741109246814f090c05345f580a2012c77945e585a255422e9c2c7288116a6016960e84bf114412f84468b0703a43238a828ad342ec29190aa8a935b3c01596728a071bc427b95c70bc502de31e80b689f731bc3c294ac896f039461542fb81a60334711400d801a26c425b8013077a19c42e4870b1b56270c0c7819109f64ba449c811505f6148470444fb8f26148422d44b79356003222dc1af03560e0c797443b82ca1482191c693057e10ea006c01b00190ab6040848084c70b7cc0e400d801a098c25b8477055a15240c742ad84c600340c798a51e5d02c60588efa84c700340c884b708ee039c13180991ad9098e00684b70355078606d890a817f19dc3418322816f190c22d40b19dee14a4767400d801a02dc21584b709de11dc05880bf2166486c0a2826302ee0ab40ca92b503c23bfa131c193089a13ea05fca751086058c1a9956f0fc102c623b84ef0856140c0bb82ad0ad202d42c18bbd017e03a48598fe72342034c18380b11d7e094c112821721fa488c89e841504c657822c1c4ef0856160c1288bbd2166486c0a280b08ad30ab4235839f017e160c1288843016242ca281c477032611342814263822e254c046822d0ac102de0b184b708ee02dc15684ef08d60034131819b032a16c405a856904a256dc2c1d17922e6149482c4569908642cc90d8fe7240e034c2558a6914820dbc7234263896e11dc05b819301f613bc235800d04c6065c7978149074619244a994ef2e0e15a22bfd59f0369098e156846b03620e7c05f826304a22ef48bc42ad9d423a742928e5a84c7098c42190b3234245e47fe82ac8a933cbc0a492c712a65c1a058d6610161140e5de84fba43647ec24d8f78896f003429042fb94ea0bec2aa83510fc1119e1b892cc85f755bc53a83510aa909ae95a87512b6102d637191e6813b108c23c400d803609acc3c86bf02ca06440c784b708ee2564378800d305a0e1c15882af013a1b3c36492b3016a108c92b80b3092600d417d86030b4e57644a6814903510bee92b86890846160414d8511100e10442fa871908ba16742f282fb1e1a18c4430885f0e7648d41d9951317c50ece414870e85f72f6428182fb266d02d63c996cf035210a40a48c97011a1b2c2d3966a813b546c23392570f2606a2006c16504d61afc0c8818f08ee144425b89592b460ecc1b58383034a027492b80b52a36160400685a70b2e16a4046811713ee1b4c449888f107e13ec4688669130a2ac227dcbdf2f7a17dc3dc400d8b02495c33d842308221174b6385e5001a1b2c08b8a33039257bc2bf84fb17c6152444295128a93210497e8c728a07306453f8353173d13ee36988931082152463942fb911e1ceca898bde801b325c4fb808926aa1f7c00698251126223c41f97bd18923b245748a61170a26bc96b400d801a0bea1d9d5a303520e8c072846704620ae204ec16504d661e435f8191031e11dc28884b712b20dac2c183b30b021b242cb809d09f6268c4fb86d3112620fc40d952f0dc229245d683552f59027631185810de2140c365854f0139140e31186f1192e27dc04086d31856224c44785e5107e5ef440d952f17590ece2c1816503221bc4a8d85030b9a17541668c2b010a0eca2c1c26b08ee06941c19879073e0dac0b281912b461afc28884b712b21bc42c184fb2a36160430385d30d9628cc04e86090dde1c54449865b107e54bc52489851541174e4fb85d31762294417d45d38ba66094449888f107e) (ReplayFast.packedGroup 6 0x18c6848cb11b6a57a208ac07b04de1a1c0ef81148437086c11282191a79086e6c682171aa1045600b809f258e01ec0508185022a059e07486493101045603d886512ae260ca61809f01421b549cd894900c609bc33f89b0802f09bc391807b013e0284137801708fa11444e1818a802f01ec1378013077a005c7998966802f004c1de85d90b92086c230807b312a09bc63e868705fa028439380b30a12045449c80ed0256059c6df85211a1a322c00b981c8437006c04f80a10daa004c1de95a900f662541378c7d0cf21a1434385410a7e19c428781712e163814457872f0d0e0bf4009803f10861cfc6bf8d2b002e08746be40a184de01ec34381df0142027c01196bd00f6530c050826f18fa245a050c07b04de086c0508e1084371a1c0efd89505f1028603d86790ce21b6462c8ca904de1724382809f00260ef42ec80a12abe11844e2950f02960456059817f1cbd028603d94c30cf219c436c8c5904de1724382809f0a7a150429f80a109c60534287980102e20b8a050c07b0cf219c436c809f082e24ec654407b84de1a1c03d821b0142510417c8013077a14ec2a092e9022a077c03a8938814314ec2a081e30afe09bc10d809f0daa028210dc26f013e004c1de86870b92150410d857f0daa0a3c17c94650e5e5302147c09f0afe1b54137807b0436114429d854103c60a3c4d88343258e0e541a48bbf2b290e565df8018868715fc397826f00f619c4a15807b04361144137809f0afe150429d81e318fa062c284846909b20e8c393836b02ce0d0c295839510662c444408b24868719e434285110aaa61a44e1421b80f609bc00983bd0d0e086c1a19440843714ec2a081e30ce209bc03d858518fa50ac10d458580260ef41a1421b813e15fc36a828f0b921744327826f00f614f428483a30e4e0dac0b3821b0b0a2c4458f86bd1649161600983bd2b52262401f95b91afa196a10dc53b0a7a24ac49094a11249028600983bd0a7636ac6b48e0d1a6262346fd407b8afe086c137807b013e15fc36a8013007e0ef44c495a90b0a176c16d973f2b0a1ca40c880a10ca11ca6009803f0f261946ad28d091afa36122edc585013e15fc36a8013077a56a44c4807b007e0a3c9638d092bd232c22c2c26f00f60e8c0c7819f136501ee2bf807b04371cbc23c407b8036027c2bf86d500260ef413785d90b92150403d817b030a143c10d946525ea359a10dc6870ce21a1433c970b1c0a004c1de95a9131200fc17c821b13624b1c4a49595265501ee1378687288214ec2a081e3013e15fc1378013077a1b543439441051e56a42e485d10c9e262432884e100f61cfc2c285da80f7143c137872900f6062a2edc989002600fc29e853f0f260f9c2ed4651b0e21ca43c9873f0b0a1942394c5410a7e143c0b8818a8e47270c0c7457f84de0eaa1a4c01712920d22137c26f0a7a14fc04f800b3002004c01f8d091bca005c02883f10afe1b546c297f91c1915fe708826f830e19e4338826f0afe31643b7457f8312276429e853f013e09bc00598010afe1b5400c841300260ef429d85412eca0a3c0f18da70b0a13940a59595069115fe04f800b0cf219c436c857f0e5224122bfc6790ce21b6404f826f00165d7c0c4818108261764342857f121a5ccc5de8d331a1a362464587231889243608385090a41241629d853d1ace621239fc68705fa27b2137c73f0cf219c4137876f87421b6239fc013077a17642e4984503122624137853d0a7e027c00598010a761504bb2828f03c6369c39f80511bd2377cc1189808e7f161433fc013077a56a46fc465b9afe355c3168d8c8ca314f429f9801002600fc2edc9d52655161609e814318f109be04f86d50b0a060413745858ba214ec2e4853d312a08bc328988484df027c36a826f0a7a14fc005980105c722bc171457f8cf219fc27298710296251a171c0131a2a37fc69b8c9319b2363c10e82e32ba509be04f86d5082e17442e486512aee090e00584e4813f622412189af0cb6027a121c9ab2b21027e4d79591132e622433886790db6004c01f86870ede27cc121890d18b2027c0438211045608bc4ec82f9258e0464137898301da161448c87490ef20d2464c873f1a090d266fc80128487176c34389f3069262244cb86710cf21b6c00983bd0bb214ec2e48541048627c44ff846113ae4ffc17c839f19e615fc67f8cc11ae210c419b8ae68aff005c2bf48af93aa24146a2424393721a1c4f98997311214ec2a0898913e227fc4eb93ff05f215fc67f8ce91ae23374c488ce5115e090a2bfcccf13d6024c129857e93ff06143b749f3830e1dbe4d798892ebe1dba4f6ccff2af2210a3b7c76f0026322466789eb0936360cae994ff176926c6009853b136127ae69785291a55276600b8ce501aa309a32dc01b1bee37340bf865a93af30fc6134989802e33fc06e8ce492332464009421b931256f410d8d1c932f265c69d8d0493ab01440258c629373004c1fc83fb1bdd26ce7048df30a4e34224d8ccdd19de309c6a48d10935f62244d5d6b729822432385c9eb0e164dd204fc451013d265e0a3814519d12626ade8d569307013c0268c9e92f301dc038848292d3093c004494f99c232640318013007e56543a287a5315e25424a4c94919d204e464c4949826e050c65248dba3be14a48f248718c766042183c871060e))) (q (q (ReplayFast.packedGroup 6 0x894318430d91b6422a17ac3630dc1029e05980a685bf10241b442638aa6104432541399dd2015c02a8eb70fc20b7c17a813904c63ab209cc2f505be015c02a87e11db6085c75b8139061a05dc7698ebb0eaa025217ac02500ea0b6c17a81dd1dad0c3676982df00ae01543f08eb71c4a391a17ac2e105ba3ab477581871e010b7e02c8ef500aa3adc2558efd00ee01cca704263904e1bca0f7c00b095d06de02793ee814b1e3c0c54019a0be098c77080a522ee00640f790128033098c77082df22e2417c00c8e7b01a606dc6f680a522ee0bd47d9813701ee0ca421585b122ce2424aeb42df814a45dc294905e83df067416f41b785ea3ecc82f8775036e07bc433809512723d320f7c77503de456417a8fb307d20c3488581b7014a45dc82f82631dc235d425591672b460a2414684630a5245c2231c3270b610fa6052917720be0bd47d9813704c63b8417684a9024507be052917705ea3ecc1318ee120be066c0d3901312fa45f20dbd05f1cf6034c3c483e8814b098c770905f014a45c4293917d034e45640ce901301b60bd47d98e99229d029682f82f51f66098c77080a517f205347a6914f01de06dc8ac801f0eea1dcc3b487872b6a61fc8a88e7b031245ea0dbcf4d04c63b8482f819b034e404c8be917b036e16c4215845108c639ea0dbc2631dc2038c17a8fb3014a459c256886719561dec16d82e10f4a433caf081dd221600ac0db94dd03dd0bd682f82631dc2068c8be87f504c63b8482f81a322fa02940a58bf905e9098e2d190131232168c80983a9032e3ecc8bd817b1e9a03bc8a8905f019a098c8a74919830245ea486c7812be5168e82f85a30286453a47ec2ef09791fd629291768faf0c2c17643e9a29e050c0da42ed826e52c20a3c40b117615cc1f440a5875202948bb81472026067c82f82df8a4a45f2052c1472026029473d817d07550296052914f1ace130c7d98139014a359c25d917d09863ecc253905f0a4e45c4069808301164ad4b2d82ec828f417c16f842b229e050c0a38c291cf5051e0a3914f0fae3ecc47e8f4d1ace129c005892519551f5e0a380a50986359a0a3c2df0856453c8bb81470fea39ec3eb917a8feb30a482f47d788ae0614bf642df8106022c16f917d20be149c3eb42df8fea0b7c73d905f014a08442d881a322e23ecc48696268feb417c8a781431dc2168e232905e85bf453c82f82df22f5029682f916700a2453c1088143003239ec01c80d3014a1fd48b840a5811601d404180870422453c8b380a5003239ec069803900a2120c48c917f0b4624ac1fa83f122ee5c6c8af492b81a600e4bfb4919a29e050c0288211208d1f5e23d917085bf06240c291511e9a0b7c48c981e803300648bd46c38fae0b6c19640a5a2f6417c0528e7b007210ac8b38051229e08440a180d3125645c4224915f07e21b0c809817b1dc63d32495d16700a20fcc36194f920261d6cafc852712563b82052d167229e114422b917122be417c0a180db00a20fe401f82110e721fec043808b2c5e0294c10493982ee404a254c4a9202624ae0ce917c924b0b7c8a84921882a10d248cc0d3019a39ec3c98ee0922f532c0564905ace22412486c3ff07e60fe48bb916722be12eca004905897212f247ec1830755239e294919c9167149c2929192915f085c10c91aa90e33a9c73085251d3d21964e789d1306630da38dc00b29111886310871a908703dc186811c906709a46ad48318c3e4aea410d1bf239a149c83d47e19db60c2c75b47b186a20d4c506471d84521c723b7c76f196a0d541a88a428edf2e4c537834f1625095e2fb93e30f62095a3b5c6eb25b11cfe09788cd11f91ca624689a325e9078626d81e08e4759dc6668c8083c320ac39e88212b1614b429581e126491c76a938c828897318437f443d889610f429d470583360e92370cec5185e51d2190c67506410d0e1a18b788d9b5d140d646af8d5a2d62345c37115511a1e1b897b70cbe4baa212c163084a0d6c1be86e12e291a1679794408cff0d6cc2146798c1e1f82338c71d0755004e00994f48cc3004c438465b8026239a328c0131279193e0098830896f004c25b425f8026097a281c0130a05192e0098e64816f004c05b464980261daa2bcc0130af118fe0098dd88bc7004c66345db80262b922ecc0131855174600989fa8b93004c4594445802611122d2c0130c7d167e009898c8b37004c9e64585802657622bfc0132c3d1556009955c8a83004ca82453f80265432223c013088d14f600986cc864f004c193453b8026178a25ec0130d1511869709824852b183414a4395875e0f721c8c5cf0bae192a1c2c02d0066109c43d435fb056166a1aec61115590d2633a839086875f445cd432386a20c8a192c61506490c0607485a485fb1aac35742e38c3e167a147d2ed2646195c20d86612e6213b2052c03f014909be2e6835e83a700ec0e9421b9e1e0d720efc03d0979073e22b89e082cf1a54662411584420c02050c0d91f55027e393838480f717dc0e74063843a323a00cc1890755005e1a9895c802701ec343826f03be01ec04f80a10daa005c02b821b00b201544a494c30026006410d894919d2253c66e401380b20064009803f00920154031932a802f01ec137868703be027c050807b02ce01ec0508115002e027ca6186d500260ef4ad4803f258e) (ReplayFast.packedGroup 6 0x24c20f833e82cf2c240b38a6285cb2c241728cd309e6059e0e885f102cd13ce48f8a8085cb2c242a18a5503a2334c5dd835506b6334c273850f21be0b94b54434b869613ca27ac01b177513ce584801b1776308c52a434b89122c2434b841b115a231c291834a867f122411c82bf067e1f8c41584f286c31a6c1b0942a89e3513c5c044918d72124226ac66d2c71134e35792ea899f1a549eb849c871b4a7c1c6404980924194831852320d112460b2842089070d4c11c8256890304bca47433d867a416c06a8e5c88ff0adc1c7447582960eba239c6152b0d119e1a7831288bb0a6cbe340118022119a210c0110e510e1600883848813004443f43db802216721e8c01110dd0036008800c876b004423a41cf8022073a1d7c011125101e60088078808f0044023438f802226a21c4c01113210d9e008859e86cb00444c3433b802225fa179c01112e9097e0088972847b00444b6421380221a920dbc01109fd05c60088958827300440b841358022254a05ec0112659027e0088490811b00444a64077802224ea03ac011084101ce008887a806b004401a40718022023202cc25f064e11da02aca0f22d1014e507916c809322cc4739196804f009c8f1852923b9009e29291d8804b3f947ca85291fc5008e82d845520a90086306902480230094011802100e6014c02a802300420044013846913a2012499b4055803626d402985190045014e010801b0022009c01280230e1a014c02a89c71396270499b882502a25f22010c02500e2004403b847b0a1212043978021004a265202bc51509ea14aa024c8950e7a4992012c0252caa015c024805900aa009426784d90046004423489db0a2a009c23f89ee80af0094b2a80250046014c02a878f113e06acb58815106d60e1c47c851525f10126008807100ee027a012c01100e201dc2408075017a054428880230e1a26d40b2819f004a058c4cd895f00922464011833b00ae4b34454405780ae0aec33184d5289623e205ec01100e2014c02a807703520dac1c1848100ea26d428d8511004624fc356869110cd01d63968074813f1a6c1b393312856120a03ac0110e061a6c1b3933112f101ce28b85151381009e038805900ee009a024d349112e1f8c41584f0804f0b0c2404023802201c403b89bd2bda1202010d8712699004600880210046009c179851100a604e402a89bd0c1a1e3c4af80492ede05440398633127d01ce1b788731f96422c11e8137017901263c7895f00a604e402b805507060e1c49f88f308123f147cd8464804f004401180570c3a009c024871f0732269c479893f03da0e2c8944049935a009c28f8fa100b201544ca838b11b64fe2013c78f0092187402a8075013e009a024c36b0d6a1882008c02306ca00440128d390d821e3c1c48027927e23cc1b6895e804b26f4012891911e500961b8878f12bd00461b293b9137a0d94312802300b2009c02980770272477c8eb83f300223d8c1d7842b076a0f348e84011804a0b6c1b2802323be01648eb83f300a604e40688057225201547e587f50c4a01cc038804900ea01dc01d8011026a04448f687670eda1d6c40986ed0e9252b423991ef042a084c80e8913003247acbf5863b09f21e449b3402586ca008c8ef805923ae014c09c80d100ae44a402a8fcb0fea1894024802500ea0e3ca9d97751ec600ec09a81b70f72084c0ee90ea836f01648eb80551f960fcc029813901a200448f68625071e06dc3af94ad203a244c8f584f913a2335c48e41b780aa3f2c09a803b00ae44a40db85a123dd0ebe0688473101a203c3ad8ded295a58cc80e81771d150e3e0138077113643ac1c783d123a10e3e02b9129042600f402c91d700a604e402a8fcb00920ebc1c797751ec50ed621891eb030a3a2a1c7c3f301a204d403687b90d22201498483da86cb0d942888169137a145428b861886cb57b44de802300b2015c161838f2412450c3a089a70ace224c1da88410b42267c22e83651369117638192db12f50e3e011845d0e0626d4386838f0a36016416187410e2a223a1c7c5210a120e3a22ec05905861c341b5802300aa1d0444792ff08ba26d42fe954f0d361c2435188b50a16148435c800b09a61b5c242858112f64e54432445d8e1a0dac02c82c3004e01dc1e6855908b91d0699b89a68e2b1cec348888128be230a22ec9bd134e52844cf438f80e601c403b85ff08465f5c22e86730cf613941c786dc80471c9c4de87f50e5e1c540108511004623fcc12836b02ca5dba011c78f0a2223fc30685e900a60154c12870f06d61ab40d481510e82251445888268043009c01280210046280247cc965128a58dc47c491980ae014cba84867a8d6506c2fb88c2904f27744b2837111f11fd600d89b48f1f0df40b1976e8e2b0bcc1c596b085e7006c17946bd8c065c5a179c9b5137a0bcc1b2c05300aa0d944ca85192f9e266a1b2c059058659544d386bd13350bce4da89bd135a1a4417983650a2a18664ca965513350bce3068691302a0d9443e8499132a48d435386ad0e2a61a449f836b05e50e26b9e86190c3a014c03a82b307124fc2379d3970df91b861b893088ccf180c166419383225e540c945a386c651d222ac52708a912a6be986fa88cf1a7c4ad84bc88c71a643334411943e0d4c5714409858a1ab423343e980324e3c82043698442)) (q (ReplayFast.packedGroup 6 0x31740d181c38a4e36b205dc0831b3e02f46ac81f50a4e20cc6d681a51b25020e67680831b4a052c0b38c1d01760c0409840bb817602f46ac80d9010636940b38535098a36dc6d484490daa5c6c3688db30c46500c4d0834a8177020c6d284c31195020e2068083017600ec01c8c7b186605240738070817702ec6d98403017a35641118ced06c20cc205dcced017a35640b38c1d065e02ec69f81c31b3608541b08263844235da10acc1d0a6a00ec01e89a1042a31ec68f85710066098cb31436180a203640b381f50a6e14d43a487390f1a1fec1ee84a71e5e61f463d4215807a00e468f8af71865070e1d8856f29ee070a05dc21501750cbe1b08cec838758542b981c32d0614ea041c0bd1ab233b4041808704220cbc6d989211a7e02ec1b0c3f50663366c1d894e506610cbe06c81f51aee0cbc3ff95de817703640fa80bb18ba068c198c5251b5902ee02785390a6a099c0f8879d0f421ce43af800101750c062bf8db6817b02f46d48db708920c02132c14b08ea04d4108822d1b66099468f40bd99da367c05e85291b490c5ea008d9a817b33b46bb8d9f02ce30740a5840f062e36cc1188f23017a31740728c33066214fc09843318a6e129c2618d9b1b161d94b0043178296036c0b381f50a7214dc1128401062e347c11680710f5a039462e8c33009600e4a7c809106961cc40768130862f08940b3803d06963ae47978cc918f61c840eb4265807a14d429982650696222440141f3893636920b3c1671b4a0cc463d81f30936365a0f9cd77062e34fc10b83030a7214d40f9879f0f2a0cc463d81d71a3e174c0b38da50f4e214c197872b1b65075e29c853305c2075a198c1671b4a35dc18185390a6a0c5c69f821703e61e9c429832f1b6630741988d97067e4b1a1afc23101790cfea3a86bb04c50cc618185390a6a0c5c69f81f30f3a013c0b38da503ea00fc1fd87391b52061467680d318650cbe29a8533044a100c2c743179aee059c6d2830303ea14d429983171b660894201858f10a61f641984317825e0cfc6bb831d062e0c0c60e85390a660cbc25e86490aa24b1c68f8c7b05c20d7c0eb432f863a0c5c60e867306c20cbc6cd840b11810d861b08d9f01b633b21b0c0c9024a2482197c1671b4a0fd4028833f1aee07d429c8533065e365c55d94751a3e4b1c01e8c7b0e860b846d8432f82ce3694028830303ea570c3ea849b065e349463d433f9aee0c5c0b38da5043a088468f8d5910f2052409a821b9b3e14a467641678436059c19f8d3f1aee174c10e95e11a3d0cfe0b382171aed059e10d8c7b0076052c18181f50a7214d419f8d3f009e07cc3ce8ced025e059c62e80cd09821ce20b3c12f19da052c0d18dad0a4e059a19fc33f19d90d2e2618d9b00a207d413283f72c450cfe0a582991aee0c0c75f429981b603646cf8d5904520eba132c5370a6a129c2618d9b07ee0f7210dc265043633b2132cd77029630741088217044a087469f8db31a3e0c7496384170c9601c425c84ae84374b1c6bb814b060607d460e85390a6a0b6c10d879d03e634fc18e864909720cb43e9878b036a036c0b3c16709c9086e16d8d7706060de40facced028635da0b3c4131b3d055667d8e51245a12041dc960c802f005c0b3850d002e059c0aa8b0917c6490c531415597c6298c58483550bde150c690888310fa49bc3e388852766122458489bb03a2308c61e83c302aa043410d8b870b1208e4a958903306e0c240fa421b82c60a645598237105a0d6cb6d41558f8e0ba415f82bd170e208c5a6401d821e137c2504017802e055400e826506b6005c0aa801d043609964698b9e84370a6c1be83a2803b2c2410d81d10be6055400b85431a420b641aa9243110a220c9d987c7267a095411a85c3046e02a400e8a9b02a24cbc54c82bd05d204341ad818a8437005c5238155143a29fc584848902ce1ba41b0816315026054442888306b65d1c1be88492a0628ec1a3816f2d1e1ddc2eb824714f60dfc53441558036005c5c38be316124ce453181510bde12242a186e903a20d549218c23003a221444185810b8621049d9933d17c2348c14d8bdd0c3e39441bd8b4d04360af444e891106120e8c0c090e6802f2c2424485431a4214cc37482bf02aa29fcb3c8a030be60d3c11c801b18324efc6118c3d1222005c132888511060f0c112874d27661f1c184983720620ba20aac3350a8634840b3842b003627dc531815527662214a498be282ab0554937952b091214cc15f86e90e9a08e40e885e7105a184cc1b84f30eae1fac1bb830912222f8a0aac23903a2179c15f883b0f521f1493f89e7290660dc1748a0b0b1616340878154861f179c9df88830f8e22149d982bf03a208e46118911002e60dc174858b0b1a13e2173c41d083e1cc2172c01b141509961a8927e83eb0894818416786962c2434b85330dd20b942448167131e262c52a8b790be6074415f834f0472133c173933d306e09741118155067e02b4087875305d2235c3d087c90f8a054c420926f0e9a152ca9583bf0e6a1d2c187826503e90b9e9d98885248613d20aac239069e0afc0e885f309121a5c3a3875302aa13cc12e87ab0f521f1c2c4926f05ce54ac27cc309206107d62b281f489e70cfc056415584720d3c15f81d10be61a5c46b89e302aa02b2267c48908060ff4267433f869e) (q (ReplayFast.packedGroup 6 0xfec8db83b1236501fe21594b880d737b4427404b845e154cb258ff4806f1614063400f801e329c01b8c7b01de023c6d2806b00fe1dd429b8539001e329c01b8c7b01de033c02687330096365c041840d16a230cc0488da918ba1124990408f806e020c05d8c5d011e012c6cb8c47020d02ee0078ca7006e31ec07780cf009a023c61980910196037a047c04b1b2e2d4404140378096365c041840d0176053401b8c33089a039caee8070806f012c6cb80bb029a020c206800f194e07d4299808f017a35640748135075e368c11680371aee36cc69f8d1f0f3e1e941fb830b0f2a1dec6cd95cb11960b6c253811901da048205ec08f0096365c04180bd1b660fdc6cd96491b5102f608080bb029a012c6cb8083081a14e429980d50ec6042403880bd045e1e7c68f879503a903560478067001e329c67680d50f0e3282084c08301c657e462e40d58106012c6cb840d020202ec3d280bd01c6317404880cf001e329c0268c1d0a7214dc3ad87310dfe03b413082672d7a34fc19f8a32811f040405d80cf0096365c041800f194e01340fa85370a6a04243fd879d006e356406a8745105e04446d9808f1b360f742538b628223040429a85330b1d00de05d814d0096365c041840d001e329c29a80e9075e368c116803682130404067800f194e01340fa873901a633b2080c0bb029a020c10883af04c6356205dc0830096365c0078ca71b4a01ac6d496491b360fd405d880519da1df404a81228107020c067c03b0072033c63d40839b3e33b40e18083033a0422041c1091b3e003c6538c5d010631ec0778101012230cc0bf8da8821333240b38093186604443c08ced001e329c6cf80db0096365c10d85bf0cb219946d48457030a582c63d8d9b021212742568817263649bc276815b1aee3a642e04167801e329c07b804d0a7214dc39981118f1233b40078ca71b3e036c65041098a6e14d4136410181a2003c653804d01bf14e429b93de80d7012c6cb800f00d6329a05dc5370a6a12ac1ee406b894e12ac18b404b8a6e14cc025806b1b4a0fec24d83c718f604040358da51b52126c63d800f194e14d40bd8cc901ee02ec06f8d9a8177575ca7880ba81bf012c0358da5093631ec29b853307f60f1c2158da919da003c653817b199203dc01f804d03ea14e42d884071266317423d8c331c3e025c07487330e6235643ae87430e9e346c14e86fe80d733b46bb8da90a6e14cc02581111866042421583c707e2366c1fe8db301be367c21f80d300d631ec0078ca701de3074c3f981d0f120b6c17096191a3e193c62e86391141042606980df1b3e01ac63d803f02120fc46cd85b118ba586418c411181be367c209892c8213003c653804d03ea3dbc0888d5881bf00fc0078ca7009a07d429a85331aee33b406d8db70daa36cc112810880d735dc67685370a66012c0358db307fa0f1c215803f02ce356406f8d9f022311f46db406b829a00fc03581111b3e04d46ac8d7719da059e110800f194e0364af4412382f63322088c5330a6e012c03580df078d04066cf80df8862033e61981851b5101ae03583f907e2367c6cd808f811e31740718b191b6d023e0a681351ab2105c0078ca7011e10d46bb80cf1a7d023e29c853501ce30cc0478d3f04ce112c0f8408f81ce30cc0078ca703ea15ccb098f1b0066129cb0a88bb0606098414f812280971fdc3f887f30f4a1d6c3c48ced00960fbc035806707f60fe41fe83f11b4a367c6d98d9b011e3564c3e8c7b017a038c0738c5d18661bfc13082671a7e0376b098033117502f60078ca70a7214d40a684351aee619c69f408f80960ff46d983f92ae6367a025cced0fe21dcc0078ca70096369405e8c7b029a037414c808f1a7e33243eb8d7681bb33b43f98789001e328465340bd99da1fcc3c4987d19da1fb43b887f70f36003c653806501b2034c06d8d591866367c0888d7705b636a40eb84510a92347a025c04b093631ea05dc4ab0545023e06981771865012e01f87f10fda33b40258cc9010705ec6d4404b8ee6003c653804d03ea14e429b809501ee25f425384ab023a1cc46d68d9b0606023c04b809318ba30cc06f80c7034e364c4218d3f05024a8c6ac8db301b2088c03640379a7e35dc4a88d1e801f00dc6cb803f0a7214dc676808318f6003c6d681a303323174664804b019a025c07887311fd1003e0078ced02ce30742928da51b6e052c2bf8130801f020c63d8ced006e365c0b385370a6a14cc253812b017636b429385251b3e36946db92371b3601441f883950ffa1fec3f983c7085611f436a8d591b66088c00740bb810631ec01b8d97097e07ca041cced006e365c0b385351e5e129c0418dad097e068c0d281990992369462e8d931992366c1fd80cd012e0e543f7875f2b7e23bcaf182611ab234fc38e92c68107059c79784a701f233b401b8d97007e07d460e85350a4e14946cf8da51b6e36a491b96710972366c96386d5030a01441f883951aee192c61987fb04ca1d840698738806f00dc6d28083043500de0418d9f02ce33b401b8cc9017631ec79784bf038500de0418d9f017a35640b385370202065c75c8195246e364c2538c5d1b3609a4b008765006d02ee01d8ced081e052c05e8d590106367c06e81f50176001404b809318ba30cc65b821126560fcc4258d9a817733b40418d9f0176) (ReplayFast.packedGroup 6 0x1c749de83a501be3cbc08683590d3e006c0a6817b16c611fc2ac86d901961a9ca928511034e072426c83a506d6059c073861506b9059e5f1816714b62d945f6888d1735059e5d78d6328e1056e37586d2803b1a6400e4155a89a0b52091c2c702a904863418650823f1ae42718089024e5b32088c6e90681042624486f8820f1b442e440e7874a0dac38b888f0e76041c0738b4a820f0a14a8940d581761cbc15b82b5006e009406f82b30bfe14240bd8117030a148422d807708fe020c08f840f0dbd009606a803701761484284872f056e0acc0128101aeae19c2012c72f003200dc39780450176035429084f709ce0e940cf81a7034a14441be836b0cde0acc00d829b13ee025435681010dbe1cdc01285810b4219841858235245e2a6c3d88a87143662a456441018e5e0e941be801b012a0404073d28909b21ab41b587131f8a22547cd8c9b0e7a06d429587870eb61dfc07341018e5e4ef416186cf2f2d039e94480e701da31bc80b830b201903b63f08ee881cf3adcb458f8481ab1cbc1d2837d006e02ec159801b01aa039c41080ed0a1e032e0b280ca81db011400d809506d600dc39780bb0cd64a2478d8509177a03b48d49209228642ec90b805107e6085c185814301b619a47f78f2f1efd039e02280bb0e5e0adc15a8037056603541d2837d06d619bc312801b0c8a0ebc20986430c7a24b423a9757026609bc2cd853b0cb611240d5827902a237142848bbd01da41e48e591b121c20bec0ef40d58ce215a2065c72f0cde0adc06586df0cee1414bab86ca81970acc15b863b0c82166c2ec845b031500de397801b019600dc1d2836b01ce064c06a818f02a20df4bc5801901db27dc1e9876e81ab0adc0a696bd01aa1d62073c72f006e0e9415a80cb008a02ec34f80df1e5e05345b1807708fe03542ac86d92a4a59ac0c8870502ca067c5de90b31f763bfc70e8ea081bf349c2d086c8806f032c05d8045056e00dc06f814b01aa1d6409840df8e5e0acc01b839b1f9234d206ac5ff056a1cbc03b8083081e5b1cabd4037819602ec0228037031a3ae41cd82b308765ca2020c089079a5c6c0199673008100de1cd834d01961cbc15b82b5008a02ec1598f2f029a2d8c23f808313321b2c16181832b924a1c01b835b06c6370c067cb3f15162b6459588290626145c5d140cb8e5e1b7c323987881770ad415b83d10e5e1b7c1c780bb074a032c0bc8dbc81971cbc05d82b7056a0f4415986df0c820e3c31d866f0b36237a05dc2b7056a0f4439786df071e02ec093924081770adc15a83d10e5e1b7c1c796450176069442d40bb856a0adc1e8872f0dbe19bc159963b0b560d241f39361005a00cc33096a9049101161c1872f074a0d8c15a82b3056e01141c78599024a127a022c01b0e5e51fc1d29675056a0adcc3686df0cee1a3426a803b0296002c4cc82c3056a052c1d786cb0236139426c83a5271e0d3415980450a2206642909433013602ec14293bf110a210406580d5019e2e8a06ac883103e1aac24384b0819f2f045bd86e1154d032e5318baf0a9a2c2205dcbe317de2e145308ab108ce2c1a04dca5b15562dfc5808bd517ae08dc15f83710525011620797332b8a2ef40d7817d030240dc0229259174d025604d86f5012a0d541a88a30813728e459a834f15c502562088ad6810704d41d786de80df0c1c497406d95122b541aa8a1c807f0f6c36f84c32cd100de42a8036807719b41904037a24a21547e3830b230d007e35c800b0db5006600c93bb0032471400f84690032471401d8f5d2e4e126c5a891c9089201bc93d8dcd0315007e8e6852520f5006600c9019006e46fc83d80db003d006683d8037237e036c00c8fc3121600647e1907b00763d748df80db23060c2c88f981f05b657849d840378076104c01b803f125a062a01fc0370076063a01bd07b006e007e8c180191f8600ec7ae80ef303a32849d8801f0f0e1dccad983030616549c88f403ba0f600ec8e481851d0647149dd808301a600e400c8fc3026e01348c186df1ede55cc8a8403ba39241ec01b814d00323f0c09b804d007613945b183ef082e46cc8e7803f2e9e460a01dd07b00323f0c0bd90190076053416f91b7026e129c04a87750ef206146f688011d06024c19487830856139c287927b2e3623d48d9403ba0f600647e191cd0a4e14948df91c9238a104c0bd814d09ca406425394bb012a061477587751d06038c6f6832908565d5a00cc0cb20f602ec8e680190a4a471200cc4c3236e12e426284a720f602ec8e6803b019e149c8df91c9082600dc00c83f707e2473c8d9844907aa168423c401980a2052c83d806d239e04d48c18f6f003101b6209814b00da460a01bc0d3006e3a0a036c22500a241ec0368f6f100a45441ef80e91b46159c88f403b9b7600ec01e809b1eb9033e83d81432305032e83d80bb239a149c29291bf238a02f6209814b09c902ee0d283a48137438c32592c6813303647b7408387f6100c1fa80832366473c8db84491202590c2c1975308f100de0668eeb0f260334775809901b2454406d91bf019236ec2208453006d023e03a9704803f04348c181431b760b6c9d8808f235e007c3b9878719424ad406480db01b2033474191bf22a23bac04d828704fa18fa047c2610286578488f830b042e534c3c58ca1019a066c775408387ea))))) (q (q (q (ReplayFast.packedGroup 6 0x13c10b81891d4e0ebe01c97c082bb11ac1d7987a8137222c35d809b02b9122e09381ac807f00941cd84f5030206bc07081ad024e0e8453b86b9001600fc245856889eb0e842358025301261ea279c2b32e5113a628e81690732288c30044df801e1daa267c2a314820d4451244c9878e0a8c1a782de873b0d4c1ce44c1837a165c2d3854f019e5aba04dc349082e026a25fd5c108920e147b3446188c260521e0c18b08a2063a02acca100aa1e1a135c25304d5059e1fe8166844317ac1e0413da43642cc06c8f79027a40ac11083ff07ea0fec2019211240e47ec911940101c60ec4b09913d121e3f9c0da8127183657bc87e4221a16603647bc813d20560884027913d036a607c60d82db2bc243f2110c221216603647738f78897b00b49d144b38b464a7419cc2c711150c46af4831082b714cc0ad417d8d2205f425042738cb25112131cc2127a908de19c888f06a252cc9a287dc80d70d5437382370c1e0a842f692430d265a4c442941304ae4ecc3db883f0cbe1aa40e6825b04e6261431a826300d512b61b1925b0b4501aeb19806b207512ae11d83710c2a1c4224fc08d0751122e1d486df0db6105496e4481a0fe1604a75447f8d261a3c577447da77e4f0c3498aee88f712f4a05855e88f322945d144758a2a1262233c72f259d117e47f955688b75e3419d437faf1e5e441004309859e2d7c162976106110b5e79794410242052cb7842cf86c6208ca3a81c906122e541c183a30d220a6c2418a70825b00c4014812d05a5091e1229559068e0d142eb824705ae0b3c1bf4459859e0d1222bc3e31b9101b637294548037006c036409580360252229c01b0edd040600d81008467006c119444b8036294a220c01b15d110fe00d89f68877006cc17443980365e8a21ac01b17dd10be00d930c885b006c940441f803627e2209c01b1825104600d8a06881b006c5b3440b80362cd21f8c01b16b90fa600d8b5287bf006c56043dd80362a1a1eac01b156d0f4e00d8bc48793006c58343c780362e2a1e1c01b12e10efe00d8b928777006c59243b380362a5a1cac01b16950e4600d8b6e86f7006c5ed437980362ac21b0c01b15a90d7600d8ba086b3006c60b434b80362fca1a0c01b16d50cfe00d8c0e8663006c568432f80363062190c01b15010c6600d88d8862f006c46a431380362e72186c01b179d0c2600d8c08860f006c60a4305803627f2180c01b15c50bee00d8b2885bf006c58642d5803629ba151c01b14cd0a7e00d8a60853b006c53e429980362f52149c01b17d509de31381b084df006c9408bf680ab036c3ad94ac80a73cbc0d440238046014c292805484db005c58e426988de162c31740f5903a207c97f889110b216ec07a426780a2013425942659e4615820adc4870d2a056a131c237276610b412d41e1affa225424586ab0c1a145434c845f03c109261c0852084371aa4691899d264508561b79681249a20da109c6e7246a50fc3a64211857e5c92100d79d2a7a08044b540a782c20314053420b806a027c1dd420987065542103c8e3042506fe11695d5141202dc2aa8643089a06fa0f9c6472a4503e607c81f283eb1a7c47e41f3920a3cba0f8c13d121256ca029c05320b5023e1e4808e83bf296c00b8a7083af4ecc420853304720d3c9229483267a20b4314842f2f610486090868483ab2cc428a8b36838711a445f85270a463ca2065c0cb0a2e46e20cec14d0019066635488c48327220c448941e82fb205c40c92351106507a0bcc6250559059e2a2859281cf1a7cb8386dd0d6e082a06fc2d12e99035e0129484804f11a401388aa81ab009c8418a05210d033e04683a281972b0c2898ab8817704a401a407786de0b143568722808b0afc23140418e5e009464a4037850a548437e4025abda01042ff80cb006e02ec39782b30cde00941cd81810a12011436f863b0a42166c0d74045856601040658025073600dc0c0850901760adc0228521146d010639782b5008213a4041404181aa032c01b872f056e011415a82b30536006c020807708fe0fbc33b86cb0dbe0e4491d8999081e143c1618559041a0794a54809b038e04e4067839b031209ec06b80df01ce059c826908b07d2400c8368f31060a018a0b3cf592655039e028804f2261037e7f688af222d033e0658024813719d435f40418e5e0adc02282b5003600dc28781330112035406580bb056600940b2834d06b60e6c0c480410b8e17ec32081e507aa1b7ca54814b0352031c016802b07ca081cb7980e702021a4413d8ddb295209dc0378209019e026ca218ff10b0e2d1a020c0370e5e011415a801b019600940c4839b06b60d3428781650266035405d82b30cde554c10687cb01be053c0d681a90082144427b95cd2b8e140c2ac86610c1207940738101050a1a449df887d246a0ecc0378b4c81cf376c8f788bd21a6039c995944301a63a12073d061208a3c846ca89c91f15037e3979553019600941cd8045003600dc1ad834d0a1e059405d82b30cde046c0a586df0b02168431d859b035e144439b830d01ce037c080c70b08b1037e1428691277e2214441887d1082207c91a80de81cf0c2417e882916a9037e340843925b64c5c5f640d5819600dc0c3802481970d8c39782b501be032c36f811708fd032e39782b7008a0ad401b80d51ece139c15980bb0202) (ReplayFast.packedGroup 6 0x42548538ded0862580a0f1c0a30246014484f81a1210e568c72e905b03c61e64a9388eb207a093c45388dd06e628d20f1c0a30246014484f81a1210e568c72e812f074650040a395cd0aea07f4475820306b623c482d81e311ba093c150903d14064a742fd946483c7416c1b888b7049e0a8481e896f0dde4a72091c04f2092013c09195a31cde014489780a300b601740ca81a12016449c0e381b5066a1e246f683290856078c09781c111d616c495d9135117244aa0f1c04f0246568c7378051225e0014a00912b2c0a44d42d4965282470144027912f1a9e028c02d8195201641240f1823705b6607c7a08f2f02463c6cb368255227108de028804f225e078ca0080a30342449c82481952016071c19b911d0076441c11b82572c361b1478d4257809e44ac05191390c0a126c7a04237809e09840518195201606848939049038e0cdc88e805b00ba06d43c687bf2226078c3c4876900a244bc02f82a9055608dcb06803304ae215c8624257849e574c73781831e8108de8a0862d226a5e6cb3641e38146013c0939049032a402c11b808d03c60cd40e34237809e028c028912f098644e4824840704a9078e0518051009e44bc26384cb025e04ac0d091272092065480582611a9e017c8838237052208fc12b8e6f038e317c19b824f223a43142bc85e318d2078a12bc04f014606848939049032a402c0e38337227a062488e4237809e028c028912f098644e482481952016030c30d8831225608dc7378793227a114412ac529226908de028804f225e001402e92b50f1237b4194960508564aac89a4215800e016c4ef8f15303a3ffa031d01f23223dac03190f083a31acc2d941c780b6017448692b0838323940e0893706e225520e0c8e506e60db44bb41b780b601740308e5d20b6248c4b4903c83630df43978025074d02ce8d4852720d901e6209832103a20bea00fc025003d01be36382ea807f0e04557401f807e00ec28883a107360a6c03781b10c1a0d6c1b181b700f2002c00f86df06921a742c092e3202a312442f92350e1e1ab45a28a3508161c64180407987360e8401d803f00de06c41b181b706b60d34288829b0a4201e422580b30b020704010846d0969070633186ad0d5610d41e38325087502ce3068c4910c6217c3fc92350e1e1aac21a82df05465014a41829280f3059437897d70a12108c33986890cf6125424996450cee359c25785d1082e0ae403c818d223202cc0d4803514ee09f4143865b038d06de14d834d036e2b142f4860d0a220a6c442887d107e48d462486352ff6160433b81c108da2e8a0e0d7d70a4106de2f4834d0016007c36f868d0b0254fc9788c48836301bc01d8511036e07041d0947f0626107c18286e707360d341b1829d07760afc1928331056206c4183933711224b5c19f869d003e118c1a541c1874201bc0db947f007614441cd834d06c629340e08af1145a17dc62d8a85056206c458f86a90c221a4432a41c1a8fe0c0c14d81c1148a490c442887d10824ecc91a933717b250145cb81d121b6410412a87a301a63afa0e0c6930536070415881b117b24cdc447873b0df5070611b83711432490c0ae887d042a2b1a0dbc35b007614440db83a105360d341b181c1166628d4570924302ba21f45a28215a46a501440d41c18d5a07045228af10bee490c34988850caa4ecc2de8611267a2f64a028b96838308546a08a2c836f0d041a6835b053a085418941b18d76394446696d122320f6a037c3a100de50140e08363036200fc01d851107420a6c1a6938f036e0b94208841306420bec11c81d10e32241c99e90410b0216342c587af02861b7c39e944309b214aa0dbc03f0536298c5eb8b0902bb1a3c0ae41b186c600fc0e081b7074201bca02839b05360d341ad938f148e0d74579897717365a4c0e881b108fa11fc87590db2082095c430888506ea050c2de93b30fd218d4134836929f209520e0c03f074201bca02829b06c60cbc608868f06b629fcb3c8483173d01be01f83a1053601bc5ec832f06c62c9c349835b14fe2e7c9218483057e220cb3c869d003e5c245fa406f807e01bc0dbc5e90bda0c82037c03f053606dc0378bd71e1a4ccc5ee406f853606dc01f83a107361a7400f8f0d0c6a18c40858581079653b436f88c909ca4a2c5a6814b00dd06de43081b1007e0b620d8c73b30d505a600586de82bb0744241403f804a0e8428e839b26a24a0c5118aa3007e08c42d782b90d3a07bc4f240bd888a5b3a01fc4e50dbd00ee1d0839b00520a2c0b4871f07325ca42748a2301c25f92014c39b005213cc01d839b005206b40d883a103020704c3d403b873600a40d683a1017900a601f83a1005200ec05ec18108d5026e83690b10aba42f201dc0bd063500a601f83a1073606bc014814b0ad20ab4159863d0c864dfc2cd4029873606bc070803f0742009401d81311e5e00bc0148dd1075e00fc1d0808b07de020c2b48417081e057401f83a100e606dc21185cd0312135c04d827b1022145c350409ba286013c04d403b873606bc012803b05a229dca5f43af893e031a04dd1a92176450c7538143042e0eba01dc39b035e00941d0809b0b9a17742ea85db0075026e1cd81af01c20e8427a8da3007700ec04d44f5873606bc01f83a101160fbc5518281018a01cc0aecbbd235242ec8a1815d0286)) (q (ReplayFast.packedGroup 6 0x373c0158d6c80a301640d0819b01a600b4017839b073e006416e805d1c7a39c4722830b00a101766bc8059819a0e0c016839b073e006401782dd04a2326c636838700b63b6c02c8eb701da27243e08ead0ef605dc1768eba80b7575411482790aaa282202cc39f032e0e1c636839b008e0614780405587360e7ca928c4280a31f5c3e0877a808f0f040c780b71546535a01dc7951bda0b741299297015500be1c18387073e00bc864802d1fda050c1cd801906fa011c7ce830b012a0b6c17b803b065a05dc0cd87d31c4a577a023c04715460e7c0d291030a4e55c487c4047805a0e7c15a805506fa0e7c01790c9005a0e6c00c8f9d0616025416d82f70076066c0cf8046805f0df41cd827f0e3a00bc0168143073e00641c5836b087e025435680250452079c14d8a7714120ae476b8e6701d2024412590f91ab6149c917402f873e0e6c02d822904fe320c1c18dcf005e009402c8a7714123cf4712855700a1016e1c1839f219200b451a830b1f3a01560cb81a100a901660128a23023101560a18ed708ca401a028ced7159e399a023c1431f3a3b5c0668ca10f0e011c864830b052d011e07d8c832d7a05ec235403b82863fb47ce900721920c2c3aa87d6805b0e7c8368383070e0e6c00c8025005a3a04069803b036a04cc0a28f591f36467c7978197098a069405280b3008e466201dd06d1d02034c3c387890eb637b401d825314462a8c86d822d01061eb48cc8d8b1dd100eead780ab202e02440cd8ee8806308b4504402d873e41b40169199234a036c059817f034e069480b8ee900aa3efa016c0e5004a6204072839f03e61b7a014c5d70b9e113425b4009887a4aaa003c3a9003e0e92002c1230146016c028819503420014014802d000e002416d80311e5e00ecb0d84c70996381c0fa80c680770014051802900a2016c0ca802d02460684003800905b600c434f8de7240a03e417780c6806300c4b0d901f303e3daa018d029303e3dda004c0070246028c014802d00b601740da95e1001200c4b0d90fb1eee306c8ce403180a23dac8788c1b2321002696380a2800f028c00392c706c6001405181230342031a003c123014606840028029018a01440038c8d1ed600c434f8009251606f42bb8541006a0ee42f180c680130b6c01d800504c2016c02e80611e76002412683631eb500c60038c8d09b200ec0918005005a0a34144826100ba017c15495e1102a01643c940078076048c05181a1005a065402d805d00a2001c80f91d5303e071c16d81b5147a481c3c48ded2bc243c40c48c9d1d25001e26c8123014600a4016819500c6500495180070262021c073805b00ba57840da82150f12126c3b4918d2ba643b2003c1230146001406284d900c6016c016940101c6001c018810507da583c2bb8011303a012424d82e12bc243b2031c0a3032a00b409181a1000a00a406184d90076022403180c681c7126c6eb40c785020e8a044c13d2341018e051812700c6001c02d805d00be0224038840707c24a2cc0e852913e90226130822703120aa4c0e849b0e0e093c8764063a57607ec202403b8246028c0d08005050200a4144805122c635bcb0d91750076131c26583a300c63d2c24d917922ba110cb05406383ea4b1a01dd61b22ea3cbca008f4b09364572016c0a30052014484f8123000a0a0482d82610342065402d806100be00b4044808709164a5495185632172228c01480a3005a021c028909f024602240d0819509164a5400282891a1e0f941db92a125460524140828d04c2189464887bb064e180c94e81b6805b00a4028909f02460014140905b0186098402d806100be00b44908407217201c41138547207a425401d8625114100ee02d805f007500b682d8261005a07ec1158227257642e4648903d212a00ee15587c302cd00b682d8935080a42e4648909505561ef43ff859102ce158c945903c80530014061812305020984051805b00ba01441818125025e07e41028029213e416c83489352cda32449bc40298146048c0028281040a07e409781250186098401489352cda0c0c02d805d00be06d43c687bf005a3afc8a5402d80b6017c15580c71b9500a601480a30342048c00281ff02520c0c062828d051206540288de7203e47543c98447064e0cec94e81c700c6060c51e4029814606840028303024600a41028261007600b473f403b8606016c02f8ebe805b01740278051256a1e1c3f48377108e2692014c05b00be038a002c0a3005206540d095a3005a048c10788eb2a4e001402d805d036a1e246f6803b1c86406c80280ab0382093c1228dd1202100ee02d805d036a1e246f687870efe001c0028157066a070474490e904d632748d6803b22ad00a601695a301460654091805d00a204bc01495cd185e571480f8e9321e2458c95a8751193900a60518303005a068402d805f0052038e75f91888053048c0fe80a3063a0c0c01681a1032a0144014901f038e28f41b18de1258e018a014c02d0052038c04280a3025e0494272830300b6017c75f80488053028c091802903fa04940168dd500e2101c0248023018f0c0c0504029825e051c0d088eb03fa568c0ca80e11baa00a405292c2805b568c05181950246016c028909f1ffe39740f1822901c232140638dd5217241a4016802b215e37441818125025e5a34202960f0fa2) (q (ReplayFast.packedGroup 6 0x91c549406788b20552032c6c70259018e247845680c300942334005800a17d202fc657061d016e1a1835c80ab0cac1df40538c06076c22d404b8d8e49a201dc007007500fe26d96e501e64c5cc0e881f01b620d201dc4a50d222f8401d848709b6145c47d86ab02fa50840c99265103e036c25880ef007e607415e81f0807f064c372821310da21f4139403b80a600ec0258bc30a361e1401f405397861244025cbc3007612945f0804b30960b24029835314da12945f08691269e28d2029c4a50d222e4459984890d5a2312025c03b17c2129402580530d5a506c588835514d9014e5e1882300760d3402a404b807600fe02584a4807700ec5e18be100b600fc0298ae117c21294a5e887d246a00fc0298b5b18a2017c164870080a71294a5e887d246a1ab403b93112836014a02fc03f17c2511c5a484a50d5a01dca0d8b9080b712945f0869100be605c02d405f8a361e142488af0807712945f0803b1786146c3c2805b00ee2e0a02dc51b0f0a016c02c8b3280b71294a5e887d095605945578b49070e1cfa01dc03b17862f8425294bd10fa49bc91a803f00b6250c98893d080b700fc5f084a50d22016c24488c50d5a2d2202dc4a516b601dc029403f97c21294a5e887d00b612ac5e68be1094a1a442448199007e2f6202dc823170500ee5f084a5297a21f4937803b16920e0c5e188230746016c01f89431705016ebac8689070630c411481e7025e1aec5f08bd900de134415883d080b30e0c92a405597c21294348837d02c6097c1238b5b17b212240cc403b894a52f443e92350d5a01dc988941b00a60e4c389836b074600ec5c1405397224c9c55f4051890e552a026c3ab00120e92025c7e506a20d4c516403986fa0d6c01c83a2800f1c9c1c58006808f22fc0e18f6d0a4a3c9a01ec0e9011e5a1a01dc00904be00e6004816f004a5be40ba95c704824c540d48a23026100be0bd8052805b10e438b402b82ca02bc0d7402988362eba00ac6ab07d1004e0b297392f16067464b400987060e7c1cd8013032e0054004822d070e009450482b9031602940c88f2f098a12e496384210db2192c7b3804b0b961774aaf4015802606941cf819700120e6c00a80290ad24b1c0c583c10a9100a6009839f07365104a2c8f2e802b004c0d2839f032e0e1c1be800907361a0c33e8689020657ac325818b005615a2009c02d073e004c00a8fa7042e013c7ca80291c7a034c01c8941001208b41cd8019036a5f043c483ef0ed200bc70e8eb6805f3e540cd87ad034e3e147f788f71e2205342928fe4802b0e1c00a800880270e1c0048013002b0e0ca934013805a005410b822500ca004c1c3802900120e7c8a28e712c9e44dc0178edb194202443c48ded2c0a02b403f912c805f0e7c0168015042e0e1c11291451aaa002411680e10572599c31d859a802b004c1c38029073e00b44a08009045a0e6c00c801514462a8c15c87ad019200ec650878b0fa600bc196403b92820c0c18595271ce2387476d4015802601341c38029073e00b44a08009045a0e6c00c82b7002a0c0c18595271ce200e40698ca12f821e241f7876900e231fc7a2814d22760ffc20191372c9e451200ac01300520e7c0168941002a0944c06839b073e0064017c2db06fa00ba00ac009005a0e6c1cf80190336005419682db2ce6540c017c383012900563e787d30ee61e2c17692b51c89004e1c38029073e00b44a08009045a0e6c00c8013005e03840cd82b9200603dc00a837d0706249c04a86c30ef5005610b8015253a4132017c39f001200b40178217209a30bca02929c805f0e7c7308251005e42ac7698091009a0024016803b217a00f41f983f9214642641d88ff4807b00e43a195cf1bda0b6cb02872b213100ee1cf90ab1cc2094401c802d08024afa017c009045a03a401282b880530e1c014402bac9e06fa014c009004a00c200ac225042e42f48268595185d004e1818e031f890026016839b073e00640178d1720820b7410e801500ce01a401d8e6100a23cc41c18009008e3e5407795011f8a08a413f8dcf04f2083402d8a090056185c85580bd07f24262004c02f073e0e6c016801500ce01a401d8e6101ca018400c904105ba00f468b90b101360ffc1fd83f52156426485195d52c9e00a400988310011011e016839b073e00bc028801500ce01a401d8e6101ca0fbc68b814b032e02340388047046242ac20090bc80a30e0c017839f073600b400a806700d200ec73080e507de345c02880551f8a08a413f8dcf04f2083402d8da3141200ac30b90ab029a02f40a04055873e0e6c00c805506fa025202ac02f073e0e6c016801500ce01a401d8e6101ca0fbc02a8117046201c2028c02f073e0e6c016801500ce01a401d8e6101ca01841f7801920820b7401e8f2f029201c411890bd01360fdc26190a28077410410e801905ba00ec3e88332802b01441cf839b2a4a00bc17b947505f20b2cbcb80591f8a06946218149026a0054855405d8c4a282202cc02f073e0e6c028947505f20b2cbcb904d009e1a2417b96d9005a410410e801905ba00f451a811704a639840728055046204d449a835f00e242ac6bd84171da642c40688c3480a300bc1cf90410736006401682dd06fa1102017c39b073e0144016802f043a006416e83ac80a30164141819b01920e0c0d081a700a2) (ReplayFast.packedGroup 6 0x29c0e4837904b25334b204219889e208c164805d072a21ac1e440158d5a005203ec1b50f1a3b9cb15807c82030174080421781760b4a10ac29b08d21124b2786350cce4052109c183031e0bfc0c8420f878a296a07ec6df0f6a023c04d80e510ea3d9a003c00701f901e6003807881f7001c07d40f5800e03d2074c00701d1025e003809680ff001c03f4013800e004a014c0070051080e003830883ff001c16741fd800e09b20fdc00704dd07e6003824883bf001c0ef4017800e005a02dc00700b507d600382fc8203001c080400d800e0032085c007021507ce0038f0c83e3001c2e241ed800e202a0f5c007177907a6003843e83c7001cc2641db800e23b20ecc00717d1070600381c083ab001c4db41d1800e26ea0e3c00716d1070e0038b8c837f001c5e341bd800e2fc20dcc007161d06de0038b4c8363001c5ee419f800e2aca0cec007170d065e0038520832b001c5aa4193800e2e520c8c0071629063e0038ac2830b001c6014183800e2d7a0bfc00717a105f60038b0882f7001c5174177800e28720bac00714c505c60038a7082df001c534416d800e2e6a0b5c00717d9059e0038bd682af001c5654155800e2ffa0a4c0071639051e0038c0c82830d341d1413d82da0d6c179817109ee4c4c01c4139812a028c34e86b90db104d61b181db05960be2033c35b06fa058c03341338992133c1aa835315d5041e0c8818d06c6041a098c69d291104b6bb182a28253122428a838c824f006c54d41238bd21bf4443873d1106206444287b70a26128ca18926507fa11943169443043209c2084c69d021101ce0b586f108f6157c16681d90b9a04e403940f1800e0b62076c00701da2eba049c2e904ba60dc0788093122d03b6091803b01d9048e076805d0246144421280ec8247118425a40ed824604a41b580ed058e4b8c0938ba281db12d409684b50d222dc4094837106d6048c020953f110a212423c812f18621354550838101da1384271800b019d03b60768ba8825b19745b84129896a048c0948461008104a60948ba302462dc425a8515025a2ea41c08ba5154216944678af4825b12d43488123079e0102094c123024f12d445280408247048c5b884b51672350457a4123967212d43488b7106de50bc08c403b86b600ea08cc095004a4f3a084c6b70db904164a583a2820710542ef40fdb07a2e1a07cd235199a4c4454d40f581de0b6203ccb8705b203d4531405d90460172037c04700923b0c49182e10a4640e202ec35b06d601740128095074d01761b5956502c651bcc2a9327000e006c07c805d146a0dcc190405d80ba03e41b59565000e4c9c0b1946f068a01bc00d83470bae173c33e86750ab621146e7857b01fa0e441ac82fb082601e434b883881fb0dcc206830107e22d1428a821a80bb4c9c0b1836b28de0e8c06980d100b903e61b59565000e4c9c0b1946f068a01bc00d83470bae173c11a867d057619d4422829b1b9e034c068967301fa03e402ecf23046206a402e974481f315ec2ad810306e62d14347969315ba03e456f41038bd2183c081868f2d2660a459141039e3210bc58e8bff168a30343498355248607b43589009110a13ac44140fd946a0dcc53140fb92624af207cc6a908e903de1178a10807f144c2f486912a264d1c07787df058a00fa067c387019d03d6348839c81e705947b3405787160dac1be838301e6015c22f80978c1a28d403d88a508c22cbc24881d480af0e0c1ca837d089e0dac004838706fa0e0c07980f701ea555c44987b70c1a4b7c0f4888f24964ea4a5182c52c6e09d4448881f0f9a20fc9d986ad06c60b6c02b84e70922025c1ab82a30fce145c3bf8c6f262d025e16d85ed139a261431a858108de11c427d82d701f63e1a02bc30d0c1a555c449883f2f8e58dc3db94a3012e4b7c0f681e9047609d444792ff27661ab428a934f0912054c27680570d2a53342da841d206618d40dc858f08e2096407c884c81ef03cc1c1837d070e0dac07b80f5953603d41bc405789121374237805681f735f418840f58c1a01ec07a40f786d603cc1c182a101ee0a7a07cc75b062e1ab416a85150912054c27694ad05ce07ac43b40f7854203d62f48a352f7e555a079c38306fa0e1c1c5836b01e62a6450e8a9b2ef20d82079c36b07160df41c18363170e0b6434885e901e654fcbc0888505760b149d982f91ff628d2079c35314c503be3489815280e527a076c1e7314215aa075c6ab09b603d499240318c4a00c201dc1b100750096012803a80c3018401d40d781ae00ea020c041007503a63128898813b189404e40e781d600ea072c3b50075038e07e803a81b71894c4040d38c4a288a068c625154503363128496819719ac01d40c7af3e00ea062c38f007502f6161803a816f5fa401d40b3847a00ea057d63b007502b62ac803a815719bc01d40a58c4a4a4a051c5a10075026e2cc803a812b1cbc01d40918c2e00ea047c5ad007502262d5803a810f189415c40838ca600ea03fcacb002e2b0a034cf6712cd006e00d835b0361006e1be970f06fa208cb54835b057601bc003803b00362acc1bc869100760df40348475155101a635686a900d1006e065807f01060d8454c801b03a22ae2041c08307660f7435681092631020ea0d88a50d5a2a3a03fcac307be229455a406f84be00e2034c82302c6)))) (q (q (ReplayFast.packedGroup 6 0x195499b805f17ce010c5f240278042018c0018001114a2c2a010c0212cf61444beb8493000600042f4860d2a2622943488885093220fc35686a9004e16043188a5716822f041509699154d009e010967b0a22000434884990d5217a4a89888310322294beb84930cf61214339850900061b7426c84af2be2036c24e8bc1077a5b1cb794021800600042f4860d01da0084a8988a5110a21f441f926f2f8e0a6c0b2803907460d341b180270a220e140d6800715fa250c03b8aa716825e4435d80df0175009e00088a50bd2544c44288870e7a18343488263107e5f1c111880913d211b4001852f0a5603640a284dd13264caa010c05706d60df41c183870002000c2f49513114a1a4443e942f24de2cbc547894315b5000e000800306d6117c001838707060df401096b9083200042f49513110a21f491a8b2d0d0e2a32010c0030706018c5a14003800217a430680030042009c076846d1ece544c348888510fa098c41f92350b025f1c14d8033005658848ed402b80c601740158046806704bc26a871b074500aec2c8373024d009e00085e900c6000ca898885107e0084306802700160e8c14d8635005600d400085e92a2621f491a800300c61184aab852720de114cc258096805700042f480630006544c43e92350d22208c02e8163048e0f3c2694027805600040318003004200cc0138511006a1182013c3630042000c43480268067000c0158063004200d40194047862a2cc201ac68b16f900ce00085e92a26221441f860d08c2144405a80d5042a0e8a015c00100c6000c348805d06b6058c1e782471795009e00080630c1a114c0668027062a01ea013c00100c62cc4093869113a5008699380030002018c010829b055e0ac41e8802716fa0d4c52c40278006000430681c5052a160401396f12eb1009e0318b7d00562d0c288836f004d00ae000806305e21182010c0210006144400080630d22126435686a9168607e45e54021a64e008407680630282029c00186b9000217a4306978f00a6030c37e8885109200ac019809f006a01d402584cd07c60f5c05292bb08ee201c119902d03ce15b45358b5918ae2e02019c053018600ac001802101da050435c803328ba0154023964307b2133420a951a808f047c11f80010bd21bf4442883f10924c9c13080630c1a201c01183630f9606240c38cdf027e011c024836900e2022c1f783cb01f60794037811501423b9c62b896280e300cc35c807107ce133495480f72a35015602a802b08ed015635c80db2c860f6427784cd082a19cc38d4053913e4c9c0318141000600042f486fd10fa2df46668b428057002c1d140218c1a00ac41f845d004100ae000888527f5008641f93272a5e16041d180010bd20d3437e887d246a002c1b1842b0006018cb78813125c60154c2c8b4280071ae400085e900064c9cbb1816500b21244b5c851b0bc217542148427035a06bcbc78035258e1e4c0c5834d003e002c37e945d0522551c44281e72ba21c6c1eb88490ada1a345c09817168d000e000860d02ca016424897632d72146c0d9802b01da1064213809d035a06bc04280c908da4b1cad180e1079a062c0a08e8f001652340e280d5110a21f40e0880901f2181c024813f04424afa000c0b900a618340008003053e02fcbb1838903f60f1c01080b9017e5f5c249867b0d120004bb18389078e07ec14f8383297e079c06083d501be029c10b40c188e60dc49658850817f000405f83d2804300541f480212ed60a6c0998057028102fe14f80b90c1a0164248851b084a113c1e497690729000e2f6812d0895000605f860d00c6014c05c84a700725ff4448881f112a1cf4449883f0c5e145c35580210446037415385170d56136c24393170a62099c09b8ca101821e1c000800307861dcc3bf8159047221cc08e40dd8c1a5ff4449883f00a618bc28b86ab0042088c44a873d1122207c18c831709b6030406c85308183136c98b81730a620fdcc2d40bf8bda0a7a05cc0630619014e031830d08da03b423497630a120e24beb842d053e0f4c2278689092a1aacbfe8891111e207c9259317023608241ca836f02b654ac14c83c90c061af40298135039e53ca032c0df042d018e30684890a2a03ac2f486910a325d04bfa941b2a2622040cc815106d60174356887d0f664c6c91c85c300c62dec5c08b2d025e0e040d4831f024e02e40f38271054228fa031c51501d617a4a89887d263648e420c888310322204430828f01da506c35686a70c1a5fd41b5974102a2122434881990a32139c19b83710222018c0cb8aa7178206bc0d680c3040a187c092840880c71a9c348812f00ca30c4bac80bf09aa06b40d485e50d12044c55680ff00c603041e8864d01ba4b0a031c36704165bec0314113aeb21a24c2580a703f20d9c52e8b03134a5b5402f8bd2822317a45a08a8d168e54a405382e3013e044409581a901860f4432683e100e2044c6de411186ca082c1008b45077a160448a40eb84321454244811106de0dc41ca837901d60f2434c81e1057e0f4c283838106f5044610c8515304a223c9258111072a03ac1e4952b053d03ae1c18515255a612c08d80eb07a5044628a9825112620fc3db93b3025216fc2da85c30912351c07682190c1a5504088886b069a1a3434a83c90532015c14f83a3053631242c082072c62) (ReplayFast.packedGroup 6 0x15c1d180d101a613940068f6711c60484007822d00623c7c043802f035232b40b086830cfa1a24165803d0021003e17b85611e4600ba001c007003e000c0b2800f06c6124402b83a301a6034409084e503523c7c132400f800205f40008691001e007c001813d03e207a401f8175004601e2007c003027a059400f80070bd2000435c848d2a2a5ae428d80ed0216076c3488419084e098c9ea8581110a20241cb843300420ef434e80728007001c000818f02e2003c16481912d26000c0aa400f8002007c0c18007031e064c1b6800e8007000400f818302e2001c0c785e905b6490c001888500ba019c3db96eb0309007e000801f03fe0644349882303d205c4003818f0542183c0c9907f0072120c33c85810d3a0724236963101d9007e1c1800700b2007c34f8363058e168c474833905ea12ccc528105098204242578086803f00040be8823003e006400081e90d2254fc43e926f00b250d401f8023aa7e220c40c8885107e4ecc003800101de128c087819f03a219e412d813b130a087c0e9401f800205d200cc0010339003e00385e90002000c01a819280130a840ba4007803200040bf9327000200240f480231d8222144048883070e003c00f819d02ea009c2dc81f305c651740ee8007005603b439281d7077a25840b3402ba64e00040ce82bf0056246a003c00f003e009c0119327000200240f4819d057e001c005810b0c5600ac22a85b2804f4c9c000800903d2008c760887d24de22140ce8175286a0afc4418693001e001c00586e52f66009c085802b11c221b429385231a0500ae053800102ea4c9c0ce81d1070e001c35c800903d2017c0b3869d2daa010c0d886b100ca06da013d327000200240f480231d8221f49378885263606740ba94352f66054c15f823903aa0744443873d107e220c1c3800f003e001c2f486351d8e0a941538581006606dc03681b12f3a0dfc0f38511005613b4297852b05ce0514201873880470004004817c8033001c007801f091a002c35c9327000200240f485e90dfa221440483872ec65ae428d80ed2c42042c20c85e10baa13340118433086e0a44ae88131041e093c3ed8166800f4c9c000800903d217a437e887d263649bc003802702a20064ac58191032650d40b8402b839606ea013c007032e07ac9938001001207a4013804702ea00ac0ce40478bd21bf4443873d000214b426d81be8057003c00f8007070e07ac2f48261264e000400481e90dfa22149d981ed258e00ac0c4833d047221f4937888527660e1c9938001001207a413085e9008e01243c387890fd237b4b01901b107a0dda024c1b530fe057a023ce331cfe07dc12e402b800245e47bc91e7205642cc0c680d930fa02a43c3878923421fa43b481152ba6307c1ba4027885611b4b108f672421001e9938001001207a42f486fd1106221437280270a1203b40158007007e05f40ba81d7057e118c0b38043036100fe00081be8057009c284800102164c9c00481e90bd21bf4443873d24ca06fa013c165264e000400481e90bd2009c234809d02f215f42808c970ce619ec288818d0de6040c67b402782ca1bc41c380272cf611dcc3d81af0f26041a013c165070e003c00f9327000200240f482610bd21444013902322d642948ed86f301b2051488684d9016246540d18eaa804f139c9938001001207a42f486fd11061f1c40c8885276611b4238846f037e07440ce817d02ea03d415f82390d260c8c04984db2862043c0e6807c803307a40b781c3286a06e2007c027264e000400481e90bd2006400785810daa60b414d86fd110a20fc31b802b01d900e60c9815d02a9003e9938001001207a4013800f0dca1a44a9f888310fa06fc0ce817d00a2121c15f81b7245639440d8402b8002003428481e3032e06fc26d91c2804f009c0408085019d009e013982c805305fc00b8166804f009c00080090d224c9c0f4953f10fa4c6c14d82af07a200ac288817f02ea067400b92390906059c2dd80290392180c240402b870e4c9c00081e910d213bc40381f11ece1144366815100f1009e00486f1091a60b41c397d702ca5ae428d82b10b9a17542ec86cc801300e401382af05360d8c9938001302a1a444428883103200fc004808d00560764023810d01de12840b781c309b2120c0e48560808f349c1e580688057009c9d9803905360d8c993800102ca05d40ce802b06a608e4b6e96a680130abc004836311d2045c16b8d27008e259c03480f32e2609da023c363014e081a01fd815110a20fc441869100720d8c0138009074a0abc14d86e50002160436a907f0c6e00342dc860b01da14240ec803f11d2045c6568d2705761b8c43681bd0d66071a01fd815110a20fc013829b0b0218dc076803906c600241d286d5001a1424348907f0c160ac416d9327000202341ed85a7037a06145c084b303ea00fa01cc027055e0ac414d869f07a252242c0979307b607cc94d40358002080c0b8402b800203d40df402786c660b2010c149168a05b417f81568037076cbe340038426064a000c001114a009c01080030002018c5c48a65264e0b2402e801b00d62c2a013c021000600042f480630c1a009c02b9513114a221453293b318ae0d4c11c84ad169d009e19a8021000600042f480630c1a114c16080270d263b0442e887d156a26fc532923503d6)) (q (ReplayFast.packedGroup 5 0x6041a6800903de090c0a58012802f00040048083018e19dc25f9695015a3d9c14286fd016e032c43e81eb0c1248d461c80288027000433f8003008202ac00385091ada16dc25e853c800f000405182850dfa21f44418691013603b40038829261203e401b8a92800b0004020802500260014044809b009a035c235824302960534008954500363d440d540058dbe005c0008025018e004c33b84fd0dbe038c026801907d607ac002401b8336234200cc001004a038c27280832b560182009c001004a004c04880bd015e026c05b84bb002b5ffc041401380261b7c00a80178016013200ac001004a004c04186df2bce01046b380d7034e0e1c10688d08027000406b81a7070e069400080412a8a009446840058002001401287cb240e45e485991a12446050c1fb80988013000c004400d800215a423580e51ecd002600080252ada0f24000804102020024078886b07290026186800900060f22004c29f00020024020816505b603c4373800d0a125d8cbeb84230166032c009842d002a1214080802d0d320d34448888f042213c4205400d81da17e40008009008203c41ca86ad089e0dbc1a7952b2692225c008843906f200b421696b9001a106426f40118002003e1c380d6801b00040788041072a0dbc09c800b1b420a62004c0010075001e00081e901da160404d805b01e21b94c1d814902d601140a3400382320006001800101e1000e007800310460062001c0070002067c001800d0002139c014860f0022000c244981510fa4c6c4418819110a20fc348800d0bd21b94000869d001218d4be380ed2dce0ef4251849d09b2148c91c85bf0dba1a9c35c886d03720af40ca400980020022007c011302a22149d98003001a000400b80070bd20cd40f4801f003607c40109761001e19e409d879701d1006e0009815001a000c003801111062064244869109ce1aec1c1801d00fe1a7400d401d8002605443e926f001a000c19a81e90706007c11c80110912220c40c8885107e1edc9d986f7002e1a4430789850cf204ec12d82a108da0724a6680ed04e253b402781e703fa30c400e9435024605aa00fc001302a00340018007066a07a400888831032122434884e702ee05ec0ef84a930ae1a7451a836b0d76006e96184d9093a0ef42af95e11bc230c46b340118b026054442883f0002003c4c28174801f001c000819e801b000c0038363001a1ae402b83a305361a442449815110a220c41f8819003603b4007858103b641fa007c69f0dba1364250849d021a0ef417b9467149d00361b1869f000e015c1d180d301a2139400685a3067212cc26092c2801b000c2738363000e) (q (ReplayFast.packedGroup 2 0x1b7c0a780c501ce3d9c28d800680170d34005800f0a12065a007c0010012001c00a400d8002003c0008005009a06040c3800d001605a42b48dbd011203f2006c00101ae0dac002804d0312061c0c0834d0cfe000c02080250012005c0478007085614240f58013001a21c40a781a1299a3c0a009c0010112) (ReplayFast.packedGroup 1 0x404a8001000601040128009000a0034008804d01ae0d341ad818703120dac0d381a50016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33611 : (runProg 6 (evenMask 217) (s33611,get4 s33611 0) p33611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h39 h42 h46 h48 h64 h78 h79 h86 h92 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33611 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7305 u80 80),(R u1 Z4 1)⟩,⟨Z956,Z4718,(R Z7819 u46 46),Z956⟩,⟨(R u4 Z1837 4),Z5830,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2784 117),(R Z6672 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3875,(R Z7455 u80 80),(R u68 Z168 68)⟩,⟨Z1161,(R Z5192 u86 86),Z1161,Z1161⟩,⟨(R (R Z2081 u103 103) u112 112),Z6140,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),(R (R Z6838 u64 64) u92 92),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4239,(R (R Z7563 u46 46) u64 64),(R u65 Z424 65)⟩,⟨(R Z1340 u92 92),(R (R Z5367 u39 39) u103 103),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2345,(R Z6328 u80 80),Z2345,Z2345⟩,⟨Z3200,(R (R Z7033 u46 46) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z688 78),Z4491,(R Z7695 u92 92),(R u78 Z688 78)⟩,⟨(R u96 Z1584 96),(R (R Z5537 u39 39) u103 103),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2666,(R Z6512 u92 92),Z2666,Z2666⟩,⟨Z3443,(R Z7172 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3722,(R Z7382 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z5076 u86 86),(R Z7847 u64 64),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z5958,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),Z6725,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3967,(R Z7472 u80 80),(R u65 Z212 65)⟩,⟨Z1186,(R (R Z5247 u39 39) u103 103),Z1186,Z1186⟩,⟨(R (R u42 Z2159 42) u46 46),Z6186,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 Z2977 121),(R Z6878 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z517,Z4291,Z7597,Z517⟩,⟨(R Z1389 u92 92),Z5410,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6362,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3263,(R Z7073 u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4533 u39 39) u103 103),(R (R Z7727 u46 46) u92 92),(R u79 Z748 79)⟩,⟨(R u96 Z1647 96),Z5586,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u124 Z2703 124),Z6546,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3501,Z7221,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,(R (R Z7410 u64 64) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5106 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z6008,Z1954,Z1954⟩,⟨Z2898,Z6773,Z2898,Z2898⟩⟩,⟨⟨(R u79 Z309 79),(R Z4158 u86 86),Z7492,(R u79 Z309 79)⟩,⟨(R u57 Z1244 57),Z5290,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2223,(R Z6234 u80 80),Z2223,Z2223⟩,⟨(R u121 Z3038 121),(R (R Z6935 u80 80) u92 92),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4334,Z7630,(R u4 Z561 4)⟩,⟨Z1473,(R (R Z5455 u39 39) u103 103),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6410,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,Z7104,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z845 65),Z4592,(R Z7759 u46 46),(R u65 Z845 65)⟩,⟨(R u42 Z1723 42),(R (R Z5720 u39 39) u103 103),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2732 53),Z6578,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3550,Z7254,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3827,(R (R Z7435 u80 80) u92 92),(R u4 Z147 4)⟩,⟨Z1129,(R (R (R Z5146 u39 39) u86 86) u103 103),Z1129,Z1129⟩,⟨Z1973,Z6070,Z1973,Z1973⟩,⟨(R u57 Z2921 57),(R (R Z6792 u64 64) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4190,Z7528,(R u68 Z366 68)⟩,⟨Z1302,Z5323,Z1302,Z1302⟩,⟨(R u124 Z2276 124),(R Z6298 u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z6981 u64 64),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4386,Z7667,(R u79 (R u78 Z627 78) 79)⟩,⟨(R u78 Z1536 78),Z5494,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2611,Z6469,Z2611,Z2611⟩,⟨Z3386,Z7143,Z3386,Z3386⟩⟩,⟨⟨Z914,Z4678,(R Z7787 u46 46),Z914⟩,⟨Z1799,(R (R Z5749 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u117 Z2751 117),Z6632,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3594,Z7281,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3675,Z7322,(R u1 Z10 1)⟩,⟨Z966,Z4730,(R Z7831 u64 64),Z966⟩,⟨(R u68 Z1853 68),Z5837,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R Z6690 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z172 68),Z3879,(R Z7459 u80 80),(R u68 Z172 68)⟩,⟨Z1167,Z5207,Z1167,Z1167⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6150,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2944 121),Z6853,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4251,Z7576,(R u65 Z431 65)⟩,⟨Z1348,(R (R Z5372 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u78 Z2383 78),(R (R Z6334 u46 46) u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3208,(R Z7042 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z698 78),Z4506,(R Z7702 u92 92),(R u78 Z698 78)⟩,⟨(R u96 Z1588 96),Z5551,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2672,(R Z6522 u92 92),Z2672,Z2672⟩,⟨Z3470,(R (R Z7191 u80 80) u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,Z7389,(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5082 u86 86),(R Z7852 u64 64),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z5972 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2866,(R Z6733 u80 80),Z2866,Z2866⟩⟩,⟨⟨Z228,(R Z4124 u86 86),(R Z7477 u80 80),Z228⟩,⟨(R Z1203 u32 32),(R (R Z5260 u39 39) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2196,Z6194,Z2196,Z2196⟩,⟨(R u57 Z3010 57),(R Z6883 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4306,(R Z7604 u64 64),(R u79 Z531 79)⟩,⟨Z1393,Z5417,Z1393,Z1393⟩,⟨(R u48 Z2472 48),Z6374,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R u96 Z3299 96),(R Z7077 u80 80),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z4538 u39 39) u103 103),(R (R Z7731 u64 64) u92 92),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R Z5658 u39 39) u103 103),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,⟨(R u124 Z2707 124),(R Z6553 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3527,(R Z7227 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R Z7420 u80 80),Z88⟩,⟨(R Z1070 u86 86),(R (R (R Z5127 u39 39) u86 86) u103 103),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1961,Z6022,Z1961,Z1961⟩,⟨Z2905,(R Z6780 u80 80),Z2905,Z2905⟩⟩,⟨⟨Z334,(R Z4168 u86 86),(R Z7500 u64 64),Z334⟩,⟨(R u121 Z1268 121),Z5301,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z6253,Z2233,Z2233⟩,⟨(R u124 Z3083 124),(R Z6939 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4350,(R (R Z7639 u46 46) u92 92),(R u68 Z574 68)⟩,⟨Z1498,(R (R Z5460 u39 39) u103 103),Z1498,Z1498⟩,⟨Z2582,Z6426,Z2582,Z2582⟩,⟨Z3355,(R Z7114 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z864,Z4614,(R (R Z7765 u46 46) u64 64),Z864⟩,⟨Z1744,(R (R Z5726 u39 39) u103 103),Z1744,Z1744⟩,⟨(R u117 Z2738 117),Z6594,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3568,Z7262,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3833,(R (R Z7441 u80 80) u92 92),(R u4 Z156 4)⟩,⟨Z1137,(R Z5164 u86 86),Z1137,Z1137⟩,⟨Z2030,Z6094,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z6808,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4198,Z7536,(R u68 Z379 68)⟩,⟨Z1313,(R (R Z5329 u39 39) u103 103),Z1313,Z1313⟩,⟨Z2310,(R (R Z6306 u80 80) u92 92),Z2310,Z2310⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6991 u64 64) u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4400,Z7673,(R u78 Z633 78)⟩,⟨(R u78 Z1545 78),Z5502,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2634,(R Z6478 u46 46),Z2634,Z2634⟩,⟨Z3413,(R Z7151 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z922,Z4690,(R Z7792 u46 46),Z922⟩,⟨Z1815,Z5795,Z1815,Z1815⟩,⟨(R u53 Z2755 53),Z6646,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3606,(R Z7288 u46 46),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,Z7340,(R u1 Z14 1)⟩,⟨Z970,(R Z5059 u86 86),(R Z7837 u46 46),Z970⟩,⟨(R u68 Z1860 68),Z5859,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3883,(R Z7463 u80 80),(R u1 Z176 1)⟩,⟨Z1177,Z5214,Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6164,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z6862 u64 64),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4258,(R (R Z7584 u46 46) u92 92),(R Z461 u14 14)⟩,⟨Z1364,Z5393,Z1364,Z1364⟩,⟨Z2401,(R Z6342 u80 80),Z2401,Z2401⟩,⟨(R Z3233 u64 64),(R Z7052 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z4518 u39 39) u103 103),(R Z7715 u92 92),(R (R u78 Z702 78) u80 80)⟩,⟨(R u79 Z1593 79),Z5562,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2691 u60 60),(R (R Z6532 u64 64) u92 92),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3483,(R Z7199 u80 80),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R Z7397 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z5088 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z5986 u92 92),Z1937,Z1937⟩,⟨(R Z2881 u64 64),(R Z6744 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4130 u86 86),(R (R Z7482 u64 64) u80 80),(R Z254 u14 14)⟩,⟨(R u96 Z1216 96),(R (R Z5266 u39 39) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2212,(R Z6218 u46 46),Z2212,Z2212⟩,⟨(R u57 Z3014 57),Z6910,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z543,Z4311,(R Z7617 u64 64),Z543⟩,⟨(R (R Z1419 u32 32) u60 60),Z5423,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6386 u46 46),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3317,(R (R Z7081 u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z4546 u39 39) u103 103),Z7745,(R (R u79 Z756 79) u80 80)⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),Z6560,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3534,Z7236,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3795,(R Z7425 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R Z5134 u86 86),Z1090,Z1090⟩,⟨Z1965,(R Z6042 u80 80),Z1965,Z1965⟩,⟨Z2909,(R Z6784 u80 80),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z341 4),(R Z4175 u86 86),(R Z7512 u92 92),(R u4 Z341 4)⟩,⟨(R u121 Z1276 121),Z5308,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨(R u124 Z3090 124),(R Z6943 u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z599,Z4362,(R Z7651 u64 64),Z599⟩,⟨Z1507,Z5476,Z1507,Z1507⟩,⟨Z2601,Z6442,Z2601,Z2601⟩,⟨Z3373,(R Z7123 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z882,Z4632,(R Z7775 u64 64),Z882⟩,⟨(R Z1762 u106 106),(R (R Z5731 u39 39) u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2742 117),Z6610,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3582,(R Z7271 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R Z7445 u80 80),(R u68 Z160 68)⟩,⟨Z1152,(R Z5171 u86 86),Z1152,Z1152⟩,⟨(R u48 Z2050 48),(R Z6112 u80 80),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2932 121),(R Z6817 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4211 u39 39) u103 103),Z7549,(R u1 Z392 1)⟩,⟨Z1322,Z5336,Z1322,Z1322⟩,⟨(R Z2319 u46 46),(R Z6312 u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7015 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4413,(R Z7677 u64 64),(R u79 Z638 79)⟩,⟨Z1568,(R (R Z5521 u39 39) u103 103),Z1568,Z1568⟩,⟨Z2648,Z6486,Z2648,Z2648⟩,⟨Z3420,Z7160,Z3420,Z3420⟩⟩,⟨⟨Z940,Z4705,Z7797,Z940⟩,⟨(R u4 Z1822 4),Z5810,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),Z6656,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3632,(R Z7292 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R Z7361 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z5069 u86 86),(R Z7842 u64 64),(R u4 Z980 4)⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R u117 Z2834 117),(R Z6710 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3907,(R (R Z7467 u64 64) u80 80),(R u65 Z202 65)⟩,⟨Z1181,Z5221,Z1181,Z1181⟩,⟨(R u42 Z2145 42),(R Z6174 u80 80),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6872,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4278,Z7588,(R Z490 u106 106)⟩,⟨Z1384,Z5404,Z1384,Z1384⟩,⟨Z2413,Z6350,Z2413,Z2413⟩,⟨Z3258,(R Z7068 u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4522 u39 39) u103 103),(R (R Z7722 u64 64) u92 92),(R u79 Z744 79)⟩,⟨(R u79 Z1598 79),Z5575,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u124 Z2697 124),Z6538,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3493,Z7209,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R Z7406 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5100 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1949 u46 46),Z5998,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2891,Z6758,Z2891,Z2891⟩⟩,⟨⟨Z281,(R Z4142 u86 86),(R Z7486 u80 80),Z281⟩,⟨(R Z1231 u86 86),Z5284,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2219,Z6226,Z2219,Z2219⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6917 u80 80),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4322,Z7624,(R u4 Z554 4)⟩,⟨Z1469,(R (R Z5443 u39 39) u103 103),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6400 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3327,(R Z7091 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4550 u39 39) u103 103),Z7754,(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5704,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),(R Z6566 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3543,(R (R Z7244 u46 46) u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R (R Z7430 u46 46) u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R (R (R Z5140 u39 39) u86 86) u103 103),Z1099,Z1099⟩,⟨Z1969,Z6054,Z1969,Z1969⟩,⟨(R u57 Z2916 57),(R Z6788 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4183 u86 86),(R Z7520 u92 92),(R u4 Z351 4)⟩,⟨Z1282,Z5315,Z1282,Z1282⟩,⟨Z2242,(R Z6290 u64 64),Z2242,Z2242⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6964,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4374,(R Z7659 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1527 96),Z5483,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2607,Z6453,Z2607,Z2607⟩,⟨Z3380,(R (R Z7127 u64 64) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z894,Z4643,Z7782,Z894⟩,⟨(R Z1787 u39 39),(R (R Z5743 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2747 117),Z6622,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3587,Z7276,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R Z7450 u80 80),(R u68 Z164 68)⟩,⟨Z1156,(R Z5185 u86 86),Z1156,Z1156⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6126 u92 92),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2936 121),Z6826,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R Z7556 u64 64),(R u65 Z415 65)⟩,⟨(R Z1336 u92 92),Z5357,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2325,(R Z6320 u80 80),Z2325,Z2325⟩,⟨(R Z3180 u64 64),(R Z7026 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4470 u39 39) u103 103),(R Z7682 u46 46),(R u78 Z684 78)⟩,⟨(R u96 Z1580 96),Z5531,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2660,(R Z6494 u92 92),Z2660,Z2660⟩,⟨Z3427,(R Z7167 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z948,Z4713,(R Z7807 u64 64),Z948⟩,⟨(R u4 Z1831 4),Z5823,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),Z6664,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3641,(R Z7301 u80 80),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R (R Z7306 u64 64) u80 80),(R u1 Z5 1)⟩,⟨Z958,Z4719,(R Z7822 u64 64),Z958⟩,⟨(R u4 Z1838 4),Z5831,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),(R Z6674 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3876,(R Z7456 u80 80),(R u68 Z169 68)⟩,⟨Z1163,Z5202,Z1163,Z1163⟩,⟨(R Z2082 u112 112),Z6142,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2941 121),(R Z6847 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R Z7565 u64 64),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z5368 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2346,(R Z6329 u80 80),Z2346,Z2346⟩,⟨Z3205,(R Z7035 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z695 78),Z4494,(R (R Z7696 u64 64) u92 92),(R u78 Z695 78)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5538 u39 39) u103 103),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2667,(R Z6514 u92 92),Z2667,Z2667⟩,⟨Z3445,Z7182,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7384 u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5077 u39 39) u86 86) u103 103),(R Z7849 u46 46),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z5962,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2857 u103 103),Z6728,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z213 65),Z3971,(R (R Z7473 u64 64) u80 80),(R u65 Z213 65)⟩,⟨Z1189,Z5252,Z1189,Z1189⟩,⟨(R (R u42 Z2161 42) u46 46),Z6188,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 Z2979 121),(R Z6879 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4294,Z7599,(R Z518 u15 15)⟩,⟨(R Z1390 u92 92),Z5411,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2459 48),Z6366,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R u96 Z3294 96),(R Z7074 u80 80),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4534 u39 39) u103 103),(R (R Z7728 u46 46) u92 92),(R u79 Z749 79)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R Z5654 u39 39) u103 103),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨Z2704,Z6548,Z2704,Z2704⟩,⟨Z3503,(R Z7223 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3782,(R (R Z7412 u80 80) u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5107 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1955,Z6010,Z1955,Z1955⟩,⟨Z2901,Z6776,Z2901,Z2901⟩⟩,⟨⟨(R u79 Z315 79),(R Z4160 u86 86),Z7493,(R u79 Z315 79)⟩,⟨(R u57 Z1245 57),Z5291,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2224,(R Z6236 u80 80),Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R Z6936 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4338,(R Z7631 u64 64),(R u4 Z563 4)⟩,⟨Z1495,(R (R Z5456 u39 39) u103 103),Z1495,Z1495⟩,⟨Z2560,Z6414,Z2560,Z2560⟩,⟨Z3351,Z7105,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z849 65),Z4598,Z7760,(R u65 Z849 65)⟩,⟨(R u42 Z1726 42),(R (R Z5721 u39 39) u103 103),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2735 53),Z6582,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3551,(R Z7256 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R (R Z7438 u80 80) u92 92),(R u4 Z152 4)⟩,⟨Z1131,(R (R (R Z5147 u39 39) u86 86) u103 103),Z1131,Z1131⟩,⟨Z1974,Z6074,Z1974,Z1974⟩,⟨(R u57 Z2922 57),Z6794,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4194,(R Z7530 u64 64),(R u68 Z367 68)⟩,⟨Z1304,Z5325,Z1304,Z1304⟩,⟨(R u124 Z2278 124),(R Z6300 u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3105,(R Z6986 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4391,Z7670,(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5495,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2613,Z6470,Z2613,Z2613⟩,⟨Z3388,(R Z7144 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z915 u86 86),Z4679,Z7788,(R Z915 u86 86)⟩,⟨Z1805,(R (R Z5752 u39 39) u103 103),Z1805,Z1805⟩,⟨(R u117 Z2752 117),Z6634,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3595,(R Z7282 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,Z7329,(R u1 Z11 1)⟩,⟨Z967,Z4731,(R Z7832 u64 64),Z967⟩,⟨(R u68 Z1854 68),Z5855,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),(R Z6692 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3880,(R (R Z7460 u64 64) u80 80),(R u68 Z173 68)⟩,⟨Z1172,Z5210,Z1172,Z1172⟩,⟨(R u57 Z2095 57),Z6158,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),(R Z6855 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z436,Z4252,(R Z7577 u64 64),Z436⟩,⟨Z1349,Z5382,Z1349,Z1349⟩,⟨(R u78 Z2384 78),(R (R Z6336 u46 46) u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3209,Z7047,Z3209,Z3209⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4509,(R (R Z7704 u64 64) u92 92),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5557,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2678,(R Z6524 u92 92),Z2678,Z2678⟩,⟨Z3471,(R Z7193 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R Z7392 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z5083 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨Z2869,Z6734,Z2869,Z2869⟩⟩,⟨⟨(R Z249 u14 14),(R Z4125 u86 86),(R (R Z7478 u64 64) u80 80),(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),(R (R Z5262 u39 39) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z6899,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4307,Z7609,(R u79 Z532 79)⟩,⟨Z1397,Z5419,Z1397,Z1397⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6378,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R (R Z7078 u46 46) u80 80),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z4539 u39 39) u103 103),(R (R Z7732 u64 64) u92 92),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R Z5659 u39 39) u103 103),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨(R u124 Z2709 124),(R Z6554 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3530,Z7232,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3792,(R Z7421 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1084,(R Z5129 u86 86),Z1084,Z1084⟩,⟨Z1962,(R Z6026 u64 64),Z1962,Z1962⟩,⟨Z2906,(R Z6781 u80 80),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z335 4),(R Z4170 u86 86),(R Z7501 u92 92),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),Z5302,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z6254,Z2235,Z2235⟩,⟨(R u124 Z3084 124),(R Z6940 u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4353,(R Z7640 u92 92),(R u68 Z581 68)⟩,⟨Z1499,(R (R Z5462 u39 39) u103 103),Z1499,Z1499⟩,⟨Z2585,(R Z6434 u46 46),Z2585,Z2585⟩,⟨Z3357,Z7115,Z3357,Z3357⟩⟩,⟨⟨Z869,Z4616,Z7766,Z869⟩,⟨Z1750,(R (R Z5727 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u117 Z2739 117),(R Z6598 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3570,(R Z7264 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3835,(R (R Z7442 u80 80) u92 92),(R u4 Z157 4)⟩,⟨Z1138,(R Z5167 u86 86),Z1138,Z1138⟩,⟨Z2042,(R Z6098 u64 64),Z2042,Z2042⟩,⟨(R u57 Z2929 57),Z6809,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z384 u80 80),Z4199,(R Z7538 u64 64),(R Z384 u80 80)⟩,⟨Z1314,Z5331,Z1314,Z1314⟩,⟨Z2313,(R (R Z6308 u80 80) u92 92),Z2313,Z2313⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7000 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4402,(R Z7674 u46 46),(R u78 Z634 78)⟩,⟨Z1553,Z5504,Z1553,Z1553⟩,⟨Z2635,(R Z6480 u46 46),Z2635,Z2635⟩,⟨Z3415,Z7155,Z3415,Z3415⟩⟩,⟨⟨Z928,Z4692,(R (R Z7793 u46 46) u64 64),Z928⟩,⟨(R Z1816 u103 103),Z5805,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2756 53),(R Z6650 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3611,(R (R Z7289 u46 46) u64 64),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R Z7342 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5062 u39 39) u86 86) u103 103),(R Z7838 u46 46),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z5862,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3884,(R (R Z7464 u46 46) u80 80),(R u1 Z180 1)⟩,⟨Z1178,Z5217,Z1178,Z1178⟩,⟨(R u121 Z2126 121),(R Z6166 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z6866,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4266,(R Z7585 u92 92),(R u78 Z467 78)⟩,⟨Z1378,Z5395,Z1378,Z1378⟩,⟨(R u48 Z2402 48),(R Z6344 u80 80),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3234 u64 64),Z7062,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4519 u39 39) u103 103),(R Z7718 u92 92),(R (R u78 Z704 78) u80 80)⟩,⟨(R u79 Z1595 79),Z5564,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2692 u60 60),Z6533,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3488,(R Z7200 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R Z7399 u80 80),(R u65 Z33 65)⟩,⟨(R Z1018 u92 92),(R Z5090 u86 86),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1945 u46 46),Z5989,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2882,Z6745,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z263 78),(R Z4133 u86 86),(R (R Z7483 u46 46) u80 80),(R u78 Z263 78)⟩,⟨(R u96 Z1217 96),(R (R Z5267 u39 39) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2215,(R Z6220 u46 46),Z2215,Z2215⟩,⟨(R u57 Z3015 57),Z6911,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z546,Z4312,(R Z7619 u46 46),Z546⟩,⟨(R (R Z1420 u32 32) u60 60),Z5427,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6390,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,Z7083,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4547 u39 39) u103 103),(R Z7747 u64 64),(R u79 Z757 79)⟩,⟨(R u65 Z1692 65),Z5700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),Z6561,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3538,(R Z7237 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,(R Z7426 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z5136 u86 86),Z1093,Z1093⟩,⟨Z1966,(R Z6044 u80 80),Z1966,Z1966⟩,⟨Z2910,(R Z6785 u80 80),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z345 4),(R Z4176 u86 86),(R Z7513 u92 92),(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),Z5309,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z6274,Z2239,Z2239⟩,⟨(R u124 Z3092 124),(R (R Z6945 u64 64) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z618,Z4366,Z7654,Z618⟩,⟨Z1509,Z5479,Z1509,Z1509⟩,⟨Z2602,(R Z6446 u64 64),Z2602,Z2602⟩,⟨Z3375,(R (R Z7124 u46 46) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z885,Z4634,(R Z7778 u46 46),Z885⟩,⟨(R Z1763 u106 106),(R (R Z5738 u39 39) u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2743 117),(R Z6614 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3583,Z7272,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,(R Z7447 u80 80),(R u68 Z161 68)⟩,⟨Z1153,(R Z5179 u86 86),Z1153,Z1153⟩,⟨(R Z2053 u39 39),Z6114,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2933 121),Z6821,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4212 u39 39) u103 103),(R Z7551 u64 64),(R u1 Z395 1)⟩,⟨Z1331,Z5339,Z1331,Z1331⟩,⟨(R Z2320 u46 46),(R Z6314 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7019,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4414,(R Z7678 u46 46),(R u79 Z640 79)⟩,⟨Z1571,Z5524,Z1571,Z1571⟩,⟨Z2649,(R Z6490 u64 64),Z2649,Z2649⟩,⟨Z3422,Z7161,Z3422,Z3422⟩⟩,⟨⟨Z941,Z4706,Z7801,Z941⟩,⟨(R u4 Z1825 4),Z5812,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2760 53),(R Z6658 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3633,(R Z7295 u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7367,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z5071 u86 86),(R Z7843 u46 46),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z5903,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2836 117),(R Z6716 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3915,(R Z7468 u80 80),(R u65 Z206 65)⟩,⟨Z1182,(R (R Z5224 u39 39) u103 103),Z1182,Z1182⟩,⟨(R u42 Z2151 42),(R Z6176 u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6873 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z493,Z4282,Z7589,Z493⟩,⟨Z1386,Z5406,Z1386,Z1386⟩,⟨(R u79 Z2440 79),Z6354,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3259,(R Z7069 u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4524 u39 39) u103 103),(R (R Z7723 u46 46) u92 92),(R u79 Z745 79)⟩,⟨(R u96 Z1634 96),Z5576,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2698,Z6541,Z2698,Z2698⟩,⟨Z3495,Z7212,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R (R Z7407 u46 46) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5101 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1950 u46 46),Z6000,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2892,Z6761,Z2892,Z2892⟩⟩,⟨⟨(R Z302 u15 15),(R Z4143 u86 86),(R (R Z7487 u64 64) u80 80),(R Z302 u15 15)⟩,⟨Z1235,Z5286,Z1235,Z1235⟩,⟨Z2220,Z6228,Z2220,Z2220⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6931 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4326 u39 39) u103 103),(R Z7626 u64 64),(R u4 Z555 4)⟩,⟨Z1470,Z5448,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6402,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,Z7092,Z3331,Z3331⟩⟩,⟨⟨Z833,(R (R Z4551 u39 39) u103 103),(R Z7755 u46 46),Z833⟩,⟨Z1706,Z5707,Z1706,Z1706⟩,⟨(R u53 Z2728 53),(R Z6568 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3546,(R Z7245 u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3808,(R Z7431 u80 80),(R u4 Z144 4)⟩,⟨Z1100,(R (R (R Z5142 u39 39) u86 86) u103 103),Z1100,Z1100⟩,⟨Z1970,(R Z6058 u92 92),Z1970,Z1970⟩,⟨(R u57 Z2917 57),(R (R Z6789 u46 46) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4186 u86 86),(R (R Z7521 u64 64) u92 92),(R u4 Z352 4)⟩,⟨Z1288,Z5318,Z1288,Z1288⟩,⟨(R u48 (R u42 Z2243 42) 48),(R Z6292 u64 64),(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z6970 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4378 u39 39) u103 103),Z7661,(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5484,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2608,Z6454,Z2608,Z2608⟩,⟨Z3382,Z7134,Z3382,Z3382⟩⟩,⟨⟨Z899,Z4644,(R Z7783 u46 46),Z899⟩,⟨(R Z1788 u39 39),(R (R Z5745 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2748 117),(R Z6626 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3589,(R Z7277 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R (R Z7452 u64 64) u80 80),(R u68 Z165 68)⟩,⟨Z1157,(R Z5186 u86 86),Z1157,Z1157⟩,⟨(R (R Z2078 u103 103) u112 112),Z6129,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2937 121),(R Z6828 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4230,Z7558,(R u65 Z418 65)⟩,⟨(R Z1337 u92 92),Z5362,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2332,(R Z6322 u80 80),Z2332,Z2332⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7027 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4472 u39 39) u103 103),(R (R Z7684 u46 46) u64 64),(R u78 Z685 78)⟩,⟨(R u96 Z1581 96),(R (R Z5533 u39 39) u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2661,(R Z6498 u92 92),Z2661,Z2661⟩,⟨Z3428,(R Z7168 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z950,Z4714,(R Z7812 u46 46),Z950⟩,⟨(R u4 Z1833 4),Z5824,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2780 117),Z6666,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3642,(R Z7302 u80 80),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7317,(R u1 Z8 1)⟩,⟨Z961,Z4720,Z7824,Z961⟩,⟨(R u68 Z1848 68),Z5833,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),Z6678,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3877,(R (R Z7457 u46 46) u80 80),(R u68 Z170 68)⟩,⟨Z1164,Z5204,Z1164,Z1164⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,⟨(R u121 Z2942 121),Z6850,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4249,(R Z7567 u92 92),(R u65 Z428 65)⟩,⟨Z1346,(R (R Z5369 u39 39) u103 103),Z1346,Z1346⟩,⟨Z2347,(R Z6330 u80 80),Z2347,Z2347⟩,⟨Z3206,(R Z7036 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z696 78),Z4498,(R Z7699 u92 92),(R u78 Z696 78)⟩,⟨(R u96 Z1586 96),(R (R Z5540 u39 39) u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2669,(R (R Z6518 u46 46) u92 92),Z2669,Z2669⟩,⟨Z3446,(R Z7187 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,Z7386,(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z5079 u86 86),(R (R Z7850 u46 46) u64 64),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z5966,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2859,(R Z6730 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z214 65),(R Z4122 u86 86),(R (R Z7475 u46 46) u80 80),(R u65 Z214 65)⟩,⟨Z1195,Z5257,Z1195,Z1195⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z6190 u92 92),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4295,(R Z7601 u46 46),(R u79 Z525 79)⟩,⟨(R Z1391 u92 92),Z5413,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u48 Z2461 48),Z6370,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u124 Z3295 124),(R Z7075 u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4535 u39 39) u103 103),(R (R (R Z7729 u46 46) u64 64) u92 92),(R u79 Z750 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R (R Z5655 u39 39) u103 103),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,⟨Z2705,Z6549,Z2705,Z2705⟩,⟨Z3505,Z7224,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3786,(R Z7414 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5111 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨Z2902,(R Z6778 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z321 79),(R Z4166 u86 86),Z7498,(R u79 Z321 79)⟩,⟨(R u57 Z1248 57),Z5298,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z6238,Z2225,Z2225⟩,⟨(R u121 Z3040 121),(R Z6937 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4340,(R Z7632 u64 64),(R u4 Z564 4)⟩,⟨Z1496,(R (R Z5458 u39 39) u103 103),Z1496,Z1496⟩,⟨Z2576,Z6418,Z2576,Z2576⟩,⟨Z3352,(R Z7106 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z851 65),Z4602,(R Z7762 u64 64),(R u65 Z851 65)⟩,⟨(R u42 Z1729 42),(R (R Z5723 u39 39) u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2736 53),(R Z6586 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3563,Z7259,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R (R Z7439 u80 80) u92 92),(R u4 Z153 4)⟩,⟨Z1134,(R Z5157 u86 86),Z1134,Z1134⟩,⟨Z1975,Z6078,Z1975,Z1975⟩,⟨(R u57 Z2926 57),Z6803,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4195,Z7533,(R u68 Z372 68)⟩,⟨Z1305,Z5326,Z1305,Z1305⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6302 u80 80),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6988 u46 46) u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4392,Z7671,(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 Z1539 96),Z5498,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2622,Z6472,Z2622,Z2622⟩,⟨Z3390,Z7146,Z3390,Z3390⟩⟩,⟨⟨(R Z916 u86 86),Z4686,(R Z7790 u64 64),(R Z916 u86 86)⟩,⟨(R Z1813 u103 103),Z5790,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2753,(R Z6638 u46 46),Z2753,Z2753⟩,⟨Z3596,(R Z7286 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R Z7331 u64 64),(R u1 Z12 1)⟩,⟨Z968,(R Z5057 u86 86),(R Z7833 u46 46),Z968⟩,⟨(R u68 Z1857 68),Z5856,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),(R Z6694 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3881,(R Z7461 u80 80),(R u68 Z174 68)⟩,⟨Z1174,(R (R Z5211 u39 39) u103 103),Z1174,Z1174⟩,⟨(R u121 Z2121 121),Z6160,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨Z440,Z4254,(R Z7579 u92 92),Z440⟩,⟨Z1358,Z5388,Z1358,Z1358⟩,⟨(R u78 Z2394 78),(R Z6338 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3211,Z7050,Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4510,(R Z7709 u92 92),(R (R u78 Z700 78) u80 80)⟩,⟨Z1590,Z5558,Z1590,Z1590⟩,⟨Z2679,(R Z6526 u92 92),Z2679,Z2679⟩,⟨Z3472,(R Z7196 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7393 u46 46),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5084 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,Z5978,Z1928,Z1928⟩,⟨Z2878,Z6736,Z2878,Z2878⟩⟩,⟨⟨(R Z250 u14 14),(R Z4126 u86 86),(R (R Z7479 u46 46) u80 80),(R Z250 u14 14)⟩,⟨(R Z1208 u32 32),(R (R Z5263 u39 39) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R u57 Z3012 57),(R Z6900 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z535,Z4309,(R Z7611 u64 64),Z535⟩,⟨(R Z1415 u32 32),(R (R Z5420 u39 39) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6380,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨(R u96 Z3305 96),(R Z7079 u80 80),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z4540 u39 39) u103 103),Z7738,(R (R u79 Z754 79) u80 80)⟩,⟨Z1659,(R (R Z5661 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u124 Z2710 124),Z6557,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3531,(R Z7234 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3793,(R (R Z7422 u64 64) u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R Z5130 u86 86),Z1087,Z1087⟩,⟨Z1963,(R Z6028 u64 64),Z1963,Z1963⟩,⟨Z2907,(R (R Z6782 u80 80) u92 92),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z339 4),(R Z4171 u86 86),Z7510,(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),Z5303,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z6262,Z2236,Z2236⟩,⟨(R u124 Z3086 124),(R Z6941 u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4354,(R Z7641 u92 92),(R u68 Z587 68)⟩,⟨Z1500,(R (R Z5463 u39 39) u103 103),Z1500,Z1500⟩,⟨Z2598,Z6438,Z2598,Z2598⟩,⟨Z3359,(R Z7117 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z875,Z4626,(R Z7767 u64 64),Z875⟩,⟨(R Z1760 u106 106),(R (R Z5728 u39 39) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2740 117),Z6602,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3575,Z7265,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R (R (R Z7443 u64 64) u80 80) u92 92),(R u4 Z158 4)⟩,⟨Z1146,(R Z5168 u86 86),Z1146,Z1146⟩,⟨(R u48 Z2044 48),(R Z6100 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2930 121),Z6811,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,Z4206,Z7543,Z387⟩,⟨Z1319,Z5332,Z1319,Z1319⟩,⟨(R Z2316 u46 46),(R Z6309 u80 80),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7003,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4406,Z7675,(R u78 Z635 78)⟩,⟨Z1564,Z5505,Z1564,Z1564⟩,⟨Z2639,Z6482,Z2639,Z2639⟩,⟨Z3417,Z7158,Z3417,Z3417⟩⟩,⟨⟨Z935,Z4702,(R Z7795 u64 64),Z935⟩,⟨(R Z1817 u103 103),Z5806,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2757 53),(R Z6652 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3613,Z7290,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R Z7350 u92 92),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R Z5065 u86 86),(R (R Z7839 u46 46) u64 64),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5864,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),Z6704,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3885,(R Z7465 u80 80),(R u1 Z182 1)⟩,⟨Z1179,Z5218,Z1179,Z1179⟩,⟨(R u121 Z2128 121),(R Z6168 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6868 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4270 u39 39) u103 103),(R Z7586 u92 92),(R u78 Z472 78)⟩,⟨Z1379,Z5396,Z1379,Z1379⟩,⟨(R u48 Z2404 48),(R (R Z6346 u64 64) u80 80),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3235 u64 64),Z7065,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4520 u39 39) u103 103),(R (R Z7719 u46 46) u92 92),(R u79 Z742 79)⟩,⟨(R u79 Z1596 79),Z5565,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2693,Z6534,Z2693,Z2693⟩,⟨Z3489,(R (R Z7201 u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R Z7402 u80 80),(R u65 Z34 65)⟩,⟨Z1023,(R (R (R Z5091 u39 39) u86 86) u103 103),Z1023,Z1023⟩,⟨(R Z1946 u46 46),Z5990,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2883 u64 64),(R Z6747 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4134 u86 86),(R (R Z7484 u46 46) u80 80),(R u78 Z269 78)⟩,⟨(R u96 Z1226 96),Z5277,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2216,Z6222,Z2216,Z2216⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6914,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4314,Z7620,(R u4 Z548 4)⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6394,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,Z7085,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4548 u39 39) u103 103),Z7751,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1694 65),Z5701,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),Z6562,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3539,(R Z7241 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3800,(R Z7428 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,(R Z5137 u86 86),Z1097,Z1097⟩,⟨Z1967,Z6046,Z1967,Z1967⟩,⟨Z2911,(R Z6786 u80 80),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z346 4),(R Z4181 u86 86),(R Z7516 u92 92),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),Z5312,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z6284,Z2240,Z2240⟩,⟨(R u124 Z3095 124),Z6957,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z619,Z4367,(R Z7656 u46 46),Z619⟩,⟨Z1518,Z5480,Z1518,Z1518⟩,⟨Z2605,(R Z6448 u64 64),Z2605,Z2605⟩,⟨Z3376,(R Z7125 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z887,Z4636,Z7779,Z887⟩,⟨(R Z1764 u106 106),(R (R Z5741 u39 39) u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2744 117),Z6618,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3585,(R Z7274 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R Z7448 u80 80),(R u68 Z162 68)⟩,⟨Z1154,(R Z5181 u86 86),Z1154,Z1154⟩,⟨Z2068,Z6118,Z2068,Z2068⟩,⟨(R u121 Z2934 121),Z6823,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4218,Z7554,(R u1 Z396 1)⟩,⟨Z1334,(R (R Z5352 u39 39) u103 103),Z1334,Z1334⟩,⟨Z2321,(R Z6316 u80 80),Z2321,Z2321⟩,⟨Z3158,(R Z7021 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z641 79),Z4418,Z7679,(R u79 Z641 79)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5526,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2658,(R Z6492 u64 64),Z2658,Z2658⟩,⟨Z3424,(R Z7162 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z942,Z4707,(R Z7802 u64 64),Z942⟩,⟨(R u4 Z1827 4),Z5813,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2761 53),(R Z6660 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3635,(R Z7298 u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R Z7369 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z5072 u86 86),(R Z7844 u46 46),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z5914,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2843 117),Z6719,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3931 u39 39) u103 103),(R (R Z7470 u46 46) u80 80),(R u65 Z207 65)⟩,⟨Z1183,Z5233,Z1183,Z1183⟩,⟨(R (R u42 Z2157 42) u46 46),Z6178,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6874 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z514 u15 15),Z4284,Z7594,(R Z514 u15 15)⟩,⟨Z1387,Z5407,Z1387,Z1387⟩,⟨(R u79 Z2443 79),(R Z6358 u92 92),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3260,(R Z7070 u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4530 u39 39) u103 103),(R Z7724 u92 92),(R u79 Z746 79)⟩,⟨(R u96 Z1636 96),Z5582,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u124 Z2700 124),Z6542,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3498,(R Z7214 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R Z7408 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5103 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,Z6002,Z1951,Z1951⟩,⟨Z2895,(R Z6763 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z4146 u39 39) u86 86) u103 103),(R (R Z7488 u64 64) u80 80),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1239 57),Z5287,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,(R Z6230 u64 64),Z2221,Z2221⟩,⟨(R u121 Z3036 121),(R Z6932 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4327 u39 39) u103 103),(R Z7627 u46 46),(R u4 Z557 4)⟩,⟨Z1471,Z5450,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6406 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R Z7094 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4552 u39 39) u103 103),Z7756,(R u65 Z840 65)⟩,⟨Z1712,(R (R Z5717 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u53 Z2729 53),Z6570,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3547,(R Z7246 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,(R Z7432 u80 80),(R u4 Z145 4)⟩,⟨Z1101,(R (R (R Z5143 u39 39) u86 86) u103 103),Z1101,Z1101⟩,⟨Z1971,Z6061,Z1971,Z1971⟩,⟨(R u57 Z2918 57),(R Z6790 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4187 u86 86),Z7523,(R u4 Z353 4)⟩,⟨Z1299,Z5319,Z1299,Z1299⟩,⟨(R u48 (R u42 Z2253 42) 48),(R Z6294 u80 80),(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6976,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4379 u39 39) u103 103),Z7664,(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1530 96),Z5486,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2609,Z6458,Z2609,Z2609⟩,⟨Z3384,(R Z7136 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z911 u86 86),Z4648,Z7784,(R Z911 u86 86)⟩,⟨Z1789,(R (R Z5746 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u117 Z2749 117),(R Z6628 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3591,(R Z7279 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,(R Z7453 u80 80),(R u68 Z166 68)⟩,⟨Z1158,(R Z5188 u86 86),Z1158,Z1158⟩,⟨(R Z2079 u103 103),Z6130,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2938 121),(R (R Z6835 u46 46) u92 92),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4234,(R Z7561 u46 46),(R u65 Z421 65)⟩,⟨(R Z1338 u92 92),(R (R Z5364 u39 39) u103 103),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2342,(R Z6324 u80 80),Z2342,Z2342⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7030 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4482,(R Z7686 u64 64),(R u78 Z686 78)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5534 u39 39) u103 103),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2663,(R Z6502 u92 92),Z2663,Z2663⟩,⟨Z3430,(R (R Z7169 u46 46) u64 64),Z3430,Z3430⟩⟩,⟨⟨Z952,Z4715,(R (R Z7814 u46 46) u64 64),Z952⟩,⟨(R u4 Z1834 4),Z5826,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2781 117),Z6668,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3644,(R (R Z7303 u46 46) u80 80),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3671,(R Z7319 u64 64),(R u1 Z9 1)⟩,⟨Z964,Z4729,(R Z7827 u46 46),Z964⟩,⟨(R u68 Z1851 68),Z5834,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2805 u86 86),Z6680,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z171 68),Z3878,(R Z7458 u80 80),(R u68 Z171 68)⟩,⟨Z1165,Z5206,Z1165,Z1165⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6148,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2943 121),(R Z6852 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4250,Z7575,(R u65 Z430 65)⟩,⟨Z1347,(R (R Z5371 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2382,(R Z6332 u80 80),Z2382,Z2382⟩,⟨Z3207,(R Z7038 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z697 78),Z4499,(R (R Z7701 u46 46) u92 92),(R u78 Z697 78)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5541 u39 39) u103 103),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2670,(R (R Z6520 u46 46) u92 92),Z2670,Z2670⟩,⟨Z3469,(R Z7190 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R Z7387 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R Z5080 u86 86),(R (R Z7851 u46 46) u64 64),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z5970 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2865,Z6732,Z2865,Z2865⟩⟩,⟨⟨Z225,(R Z4123 u86 86),(R Z7476 u80 80),Z225⟩,⟨Z1198,(R (R Z5259 u39 39) u103 103),Z1198,Z1198⟩,⟨Z2189,Z6193,Z2189,Z2189⟩,⟨Z2999,(R Z6882 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z526 79),Z4298,Z7602,(R u79 Z526 79)⟩,⟨(R Z1392 u92 92),Z5414,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 Z2463 48),Z6372,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7076 u80 80),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4536 u39 39) u103 103),(R Z7730 u92 92),(R u79 Z751 79)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R (R Z5657 u39 39) u103 103),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u124 Z2706 124),Z6550,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3506,(R Z7226 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,(R Z7416 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5114 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,Z6020,Z1959,Z1959⟩,⟨Z2904,(R Z6779 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R Z330 u103 103),(R Z4167 u86 86),Z7499,(R Z330 u103 103)⟩,⟨(R u121 Z1265 121),Z5299,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,Z6242,Z2230,Z2230⟩,⟨(R u121 Z3041 121),(R Z6938 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4346,(R Z7637 u92 92),(R u4 Z566 4)⟩,⟨Z1497,(R (R Z5459 u39 39) u103 103),Z1497,Z1497⟩,⟨Z2581,Z6422,Z2581,Z2581⟩,⟨Z3353,(R Z7107 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z859,Z4604,(R Z7763 u46 46),Z859⟩,⟨Z1735,(R (R Z5724 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u117 Z2737 117),(R Z6588 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3566,(R Z7261 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R (R (R Z7440 u46 46) u80 80) u92 92),(R u4 Z154 4)⟩,⟨Z1135,(R Z5163 u86 86),Z1135,Z1135⟩,⟨Z1976,Z6080,Z1976,Z1976⟩,⟨(R u57 Z2927 57),(R Z6805 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4196,(R Z7535 u46 46),(R u68 Z373 68)⟩,⟨Z1310,Z5328,Z1310,Z1310⟩,⟨Z2295,(R Z6304 u80 80),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6990 u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4398,(R Z7672 u64 64),(R u78 Z631 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5501,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2623,Z6474,Z2623,Z2623⟩,⟨Z3412,(R Z7148 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z917,Z4688,(R Z7791 u46 46),Z917⟩,⟨(R Z1814 u103 103),Z5791,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2754 53),Z6644,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3598,(R Z7287 u46 46),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R Z7339 u46 46),(R u1 Z13 1)⟩,⟨Z969,(R Z5058 u86 86),(R Z7836 u64 64),Z969⟩,⟨(R u68 Z1859 68),Z5858,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),(R Z6696 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z175,Z3882,(R Z7462 u80 80),Z175⟩,⟨Z1176,Z5213,Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z6162,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z6861,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4257,(R Z7582 u92 92),(R u42 Z456 42)⟩,⟨Z1359,Z5389,Z1359,Z1359⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6340 u80 80),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3232 u64 64),Z7051,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4511,(R (R Z7711 u64 64) u92 92),(R (R u78 Z701 78) u80 80)⟩,⟨(R u79 Z1591 79),Z5560,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2690 u60 60),(R (R Z6530 u64 64) u92 92),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3477,(R (R Z7198 u46 46) u80 80),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7394 u46 46) u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z5087 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1931,Z5982,Z1931,Z1931⟩,⟨(R Z2880 u64 64),Z6740,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z251,(R Z4127 u86 86),(R Z7480 u80 80),Z251⟩,⟨(R u96 Z1213 96),(R (R Z5264 u39 39) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨(R u57 Z3013 57),Z6904,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4310,Z7615,(R u79 Z538 79)⟩,⟨(R Z1418 u60 60),Z5422,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6382,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z7080 u80 80),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z4545 u39 39) u103 103),(R Z7740 u64 64),(R (R u79 Z755 79) u80 80)⟩,⟨(R u1 Z1663 1),(R (R Z5662 u39 39) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2715,Z6558,Z2715,Z2715⟩,⟨Z3533,Z7235,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,(R (R Z7423 u80 80) u92 92),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z5132 u86 86),Z1088,Z1088⟩,⟨Z1964,Z6034,Z1964,Z1964⟩,⟨Z2908,(R Z6783 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z340 4),(R Z4174 u86 86),(R Z7511 u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1274 121),Z5306,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u124 Z3089 124),(R (R Z6942 u46 46) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4355,(R (R Z7642 u64 64) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1505,Z5473,Z1505,Z1505⟩,⟨Z2599,Z6440,Z2599,Z2599⟩,⟨Z3372,(R Z7122 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z877,Z4628,(R Z7768 u64 64),Z877⟩,⟨Z1761,(R (R Z5730 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u117 Z2741 117),Z6606,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3581,Z7269,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3839,(R Z7444 u80 80),(R u68 Z159 68)⟩,⟨Z1151,(R Z5170 u86 86),Z1151,Z1151⟩,⟨(R u48 Z2047 48),(R Z6110 u80 80),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2931 121),Z6815,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4210 u39 39) u103 103),(R Z7545 u64 64),(R u1 Z389 1)⟩,⟨Z1320,Z5334,Z1320,Z1320⟩,⟨(R Z2318 u46 46),(R Z6310 u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7005 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4407,Z7676,(R u79 Z637 79)⟩,⟨Z1566,Z5508,Z1566,Z1566⟩,⟨Z2645,Z6484,Z2645,Z2645⟩,⟨Z3418,(R Z7159 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z938,Z4704,(R Z7796 u64 64),Z938⟩,⟨Z1818,Z5809,Z1818,Z1818⟩,⟨(R u53 Z2758 53),Z6654,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3620,(R Z7291 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R (R Z7352 u64 64) u92 92),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z5068 u86 86),(R Z7841 u64 64),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z5868,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2833 117),(R Z6708 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R Z7466 u80 80),(R u1 Z186 1)⟩,⟨Z1180,Z5220,Z1180,Z1180⟩,⟨(R Z2131 u106 106),Z6170,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2955 57),(R Z6870 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4272 u39 39) u103 103),(R (R Z7587 u64 64) u92 92),(R u78 Z478 78)⟩,⟨Z1381,Z5403,Z1381,Z1381⟩,⟨(R u48 Z2407 48),(R (R Z6348 u64 64) u80 80),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3237,(R Z7067 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4521 u39 39) u103 103),(R Z7720 u92 92),(R u79 Z743 79)⟩,⟨Z1597,Z5573,Z1597,Z1597⟩,⟨(R u124 Z2694 124),Z6537,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3491,(R Z7204 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7405 u80 80),Z35⟩,⟨(R u53 Z1027 53),(R Z5094 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1948 u46 46),Z5994,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2885 u64 64),Z6757,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4135 u86 86),(R (R (R Z7485 u46 46) u64 64) u80 80),(R Z277 u86 86)⟩,⟨(R u96 Z1228 96),Z5283,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2217,Z6224,Z2217,Z2217⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6916 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4315,(R Z7622 u64 64),(R u4 Z551 4)⟩,⟨Z1450,Z5430,Z1450,Z1450⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩,⟨⟨Z811,(R (R Z4549 u39 39) u103 103),(R Z7753 u64 64),Z811⟩,⟨(R u65 Z1698 65),Z5703,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R Z6565 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3540,(R Z7242 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R Z7429 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R (R Z5139 u39 39) u86 86) u103 103),Z1098,Z1098⟩,⟨Z1968,Z6050,Z1968,Z1968⟩,⟨(R u57 Z2914 57),(R Z6787 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4182 u86 86),(R (R Z7518 u46 46) u92 92),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),Z5313,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z6286,Z2241,Z2241⟩,⟨(R u124 Z3099 124),(R Z6958 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4368,Z7657,(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5482,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2606,(R Z6450 u92 92),Z2606,Z2606⟩,⟨Z3378,(R Z7126 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z888,Z4641,(R Z7781 u64 64),Z888⟩,⟨Z1765,(R (R Z5742 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u117 Z2745 117),Z6620,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3586,Z7275,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R (R Z7449 u46 46) u80 80),(R u68 Z163 68)⟩,⟨Z1155,(R Z5182 u86 86),Z1155,Z1155⟩,⟨Z2072,Z6124,Z2072,Z2072⟩,⟨(R u121 Z2935 121),(R Z6825 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4222,Z7555,(R u1 Z398 1)⟩,⟨(R Z1335 u92 92),Z5355,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2323,(R Z6318 u80 80),Z2323,Z2323⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7023 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4419,(R Z7681 u64 64),(R u78 Z683 78)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5528,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2659,(R Z6493 u92 92),Z2659,Z2659⟩,⟨Z3425,Z7164,Z3425,Z3425⟩⟩,⟨⟨Z944,Z4708,(R Z7804 u46 46),Z944⟩,⟨(R u4 Z1828 4),Z5816,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2762 53),Z6662,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3639,(R Z7299 u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7380,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z5073 u86 86),(R (R Z7845 u46 46) u64 64),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z5954,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2845 117),Z6721,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3959,(R Z7471 u80 80),(R u65 Z208 65)⟩,⟨Z1185,Z5234,Z1185,Z1185⟩,⟨(R (R u42 Z2158 42) u46 46),Z6182,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6877 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4290,(R Z7596 u64 64),(R Z515 u15 15)⟩,⟨(R Z1388 u92 92),Z5408,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u79 Z2446 79),Z6361,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3261,(R (R Z7071 u80 80) u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4532 u39 39) u103 103),(R (R Z7726 u64 64) u92 92),(R u79 Z747 79)⟩,⟨(R u96 Z1641 96),Z5583,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u124 Z2701 124),Z6545,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R Z7409 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5104 u39 39) u86 86) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1952,Z6006,Z1952,Z1952⟩,⟨Z2897,(R Z6764 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4154 u86 86),Z7491,(R (R Z306 u15 15) u39 39)⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,(R Z6232 u64 64),Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R Z6934 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4328 u39 39) u103 103),(R (R Z7629 u46 46) u64 64),(R u4 Z560 4)⟩,⟨Z1472,Z5453,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6409,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,Z7098,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z843 65),Z4591,(R Z7758 u64 64),(R u65 Z843 65)⟩,⟨(R u42 Z1720 42),(R (R Z5719 u39 39) u103 103),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u53 Z2731 53),Z6574,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3548,(R (R Z7247 u64 64) u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3826,(R (R Z7433 u64 64) u80 80),(R u4 Z146 4)⟩,⟨Z1102,(R (R (R Z5144 u39 39) u86 86) u103 103),Z1102,Z1102⟩,⟨Z1972,Z6062,Z1972,Z1972⟩,⟨(R u57 Z2920 57),(R Z6791 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4188 u86 86),(R Z7527 u46 46),(R u68 Z361 68)⟩,⟨Z1300,Z5322,Z1300,Z1300⟩,⟨(R u48 (R u42 Z2255 42) 48),(R Z6296 u80 80),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z6978 u46 46),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4380 u39 39) u103 103),(R Z7666 u64 64),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u78 Z1532 78),Z5487,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2610,Z6462,Z2610,Z2610⟩,⟨Z3385,Z7139,Z3385,Z3385⟩⟩,⟨⟨(R Z913 u86 86),Z4674,(R Z7786 u64 64),(R Z913 u86 86)⟩,⟨(R Z1790 u39 39),(R (R Z5748 u39 39) u103 103),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2750 117),Z6630,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3593,Z7280,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R Z7454 u80 80),(R u68 Z167 68)⟩,⟨Z1160,(R Z5189 u86 86),Z1160,Z1160⟩,⟨(R (R Z2080 u103 103) u112 112),Z6138,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2939 121),(R Z6836 u92 92),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4238,(R Z7562 u46 46),(R u65 Z422 65)⟩,⟨Z1339,(R (R Z5365 u39 39) u103 103),Z1339,Z1339⟩,⟨Z2344,(R Z6326 u80 80),Z2344,Z2344⟩,⟨(R Z3183 u46 46),(R Z7031 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z687 78),Z4490,(R Z7687 u64 64),(R u78 Z687 78)⟩,⟨(R u96 Z1583 96),(R (R Z5536 u39 39) u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2665,(R Z6510 u92 92),Z2665,Z2665⟩,⟨Z3441,(R Z7171 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z954,Z4716,(R Z7817 u64 64),Z954⟩,⟨(R u4 Z1836 4),Z5827,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2782 117),(R Z6670 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3645,(R Z7304 u80 80),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33611 ok33611)
