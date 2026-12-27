import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s38383 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140204511707326) (lf 5903633724897170210836) (lf 90117)) (node (lf 29140078338083) (lf 1008905279020367877) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 1135009369000722476) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 9298276032309361573990) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9597722763) (lf 3424565) (lf 990876590483390486) (lf 9597722763)) (node (lf 33538124849165) (lf 123151745449989) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521035) (lf 9150611976940543574062) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803303) (lf 15234973722) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3422773267) (lf 3514795) (lf 990895282852429856) (lf 3422773267)) (node (lf 12550824083) (lf 139654083772423) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 9150512904345811009594) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 7010402336126691033100) (lf 7584210991) (lf 7584210991))) (node (node (lf 50031738707979) (lf 126450682527749) (lf 108863462883376) (lf 50031738707979)) (node (lf 94905178124558541550665770) (lf 1117004865827602460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 118761685827734) (lf 1144039663502917710) (lf 118761685827734) (lf 118761685827734)) (node (lf 8389566565) (lf 990906276626694156) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335431) (lf 3178765) (lf 7231844334202947633172) (lf 1335431)) (node (lf 10847144904496058220550) (lf 927843786880041018) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026930679425286276) (lf 123151745450028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859779) (lf 1022435872064864268) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 3350935) (lf 104463671476246) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 1035945571099918422) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531386436) (lf 7600977391653600460852) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052579047833768) (lf 15235055652) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46732801155093) (lf 3539307) (lf 14765260832) (lf 46732801155093)) (node (lf 103915996995733) (lf 119852807585820) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178595473) (lf 8855446063959214129210) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856913489) (lf 7010438364923710062604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 33537319477269) (lf 98964972404780) (lf 990899682778054716) (lf 33537319477269)) (node (lf 33539064504365) (lf 136347495596060) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622509769) (lf 1117018059967332436) (lf 123709622509769) (lf 123709622509769)) (node (lf 1684412239321022550) (lf 5682272792713718054926) (lf 1684412239321022550) (lf 1684412239321022550)))) (node (node (node (lf 1613957) (lf 3375389) (lf 8560081965106489327636) (lf 1613957)) (node (lf 7046766629) (lf 139650460065850) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 139653412601900) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229092) (lf 1022405086275698708) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 113809185431691) (lf 3490125) (lf 101165404979226) (lf 113809185431691)) (node (lf 8781505959233624260750) (lf 139652607565914) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1035926877187506228) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 16845832248) (lf 1941675) (lf 1941675))) (node (node (lf 14429642899) (lf 3449251) (lf 104464611000356) (lf 14429642899)) (node (lf 12416606359) (lf 1035923578652311580) (lf 12416606359) (lf 12416606359)) (node (lf 5704933443) (lf 139651667624012) (lf 5704933443) (lf 5704933443)) (node (lf 1085498367919587504) (lf 7231844329804901122060) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 270351) (lf 125353251864620) (lf 7674737355146901635140) (lf 270351)) (node (lf 1564735) (lf 139653278367772) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1144050659156230230) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905574121688) (lf 6789122473134578204686) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1646727) (lf 3260711) (lf 104463537258516) (lf 1646727)) (node (lf 3020251171) (lf 139651668025420) (lf 3020251171) (lf 3020251171)) (node (lf 13490512069) (lf 1144026467215704110) (lf 13490512069) (lf 13490512069)) (node (lf 1071984270166999206) (lf 1022408384944848918) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288604689) (lf 3227993) (lf 14765211674) (lf 3288604689)) (node (lf 1080961229026295952) (lf 1135032459483644004) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 114912858300559) (lf 1144039661758087220) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 15235334214) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780629) (lf 95666437472284) (lf 104464745218086) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 139650056749084) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12544308436063486509076) (lf 1144050658485141580) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056437) (lf 96766418878476) (lf 2056437) (lf 2056437))) (node (node (lf 53328528777233) (lf 981880385204600878) (lf 990910679236673616) (lf 53328528777233)) (node (lf 12685090993) (lf 918833285130780716) (lf 12685090993) (lf 12685090993)) (node (lf 6510305359) (lf 1144039664710877280) (lf 6510305359) (lf 6510305359)) (node (lf 1711436586065756220) (lf 103363622961166) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 548871) (lf 3293443) (lf 990874391325884436) (lf 548871)) (node (lf 55528894341157) (lf 1026919677798285319) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 963882476215304236) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709823844560) (lf 1144052859924349040) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10403045515) (lf 3178809) (lf 7010483406417541988374) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 126452763508820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 1144046258425298990) (lf 14698520779) (lf 14698520779)) (node (lf 136904835915945) (lf 1022418281220735008) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3457381) (lf 104464342564896) (lf 14161191059)) (node (lf 33538661834773) (lf 139654620708871) (lf 33538661834773) (lf 33538661834773)) (node (lf 101553310987325458780586000) (lf 1026922976333430842) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194343) (lf 78074720927756) (lf 16175194343) (lf 16175194343))) (node (node (lf 119857170497674) (lf 136347495137285) (lf 14765391920) (lf 119857170497674)) (node (lf 94905178124557991190806554) (lf 981897974504865820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882133) (lf 1144052857642647630) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564533) (lf 14765096972) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597579) (lf 3293453) (lf 8560009907512451268628) (lf 1597579)) (node (lf 15503532199) (lf 981886979388424197) (lf 15503532199) (lf 15503532199)) (node (lf 56630687948871) (lf 17046339628) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 16845471756) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017453136398098436) (lf 3195205) (lf 114359276273686) (lf 81000834017453136398098436)) (node (lf 105015240155303) (lf 139652338728965) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124496039062568972) (lf 8265060178308352278580) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893003) (lf 1022421580158320678) (lf 893003) (lf 893003))) (node (node (lf 83418980840614172431630340) (lf 3457393) (lf 7010555471708161441828) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 136347495268380) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 9150611983537613340730) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 5903651734897633214476) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10478020867438799962132) (lf 112155286667269) (lf 990906279847919676) (lf 10478020867438799962132)) (node (lf 68723570860077) (lf 1008926169741606940) (lf 68723570860077) (lf 68723570860077)) (node (lf 136903762043033) (lf 1117024657037197396) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440164409) (lf 7010438366023221690382) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 581639) (lf 3490077) (lf 990893083023835156) (lf 581639)) (node (lf 11342766245) (lf 112155823800325) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 139654889177132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1022420479438716948) (lf 1892455) (lf 1892455))) (node (node (lf 927820697673220230) (lf 3211601) (lf 7969849208440028119066) (lf 927820697673220230)) (node (lf 62125695688721) (lf 139653010202720) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707800064226900869260) (lf 1144031965176578100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 1044959920737026108) (lf 1958059) (lf 1958059))) (node (node (lf 2214797335) (lf 3219847) (lf 114360215797796) (lf 2214797335)) (node (lf 12819259559) (lf 139649654046748) (lf 12819259559) (lf 12819259559)) (node (lf 14430134467) (lf 9150566957436944203852) (lf 14430134467) (lf 14430134467)) (node (lf 1085497268139327664) (lf 8560009903114404757516) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 221207) (lf 136348368306220) (lf 990906280384790596) (lf 221207)) (node (lf 17114325179) (lf 1117024657037197340) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 9150593986731289870426) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904768684216) (lf 7969714093854136991758) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1646725) (lf 3440941) (lf 990906277163565076) (lf 1646725)) (node (lf 11745452195) (lf 113258623828046) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 1026916379263664174) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1044959918186889238) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715087) (lf 3359067) (lf 990882088712699936) (lf 10805715087)) (node (lf 3557187603) (lf 139653278654564) (lf 3557187603) (lf 3557187603)) (node (lf 1071971074416656582) (lf 1144050656874528820) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389500973) (lf 13959454800) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563942553) (lf 98959536390151) (lf 8560118009296671146032) (lf 14563942553)) (node (lf 12416622761) (lf 981886979388424220) (lf 12416622761) (lf 12416622761)) (node (lf 7986683991) (lf 139651801841742) (lf 7986683991) (lf 7986683991)) (node (lf 2056419) (lf 7231970430594467725324) (lf 2056419) (lf 2056419))) (node (node (lf 123156108083344) (lf 1116988374025961518) (lf 127557308317776) (lf 123156108083344)) (node (lf 855787295642878112) (lf 1008905279020367916) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 794703) (lf 9298276029010826690656) (lf 794703) (lf 794703)) (node (lf 139104664527037) (lf 7305793436785970806798) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 6936669407425293664276) (lf 548899)) (node (lf 810740302977712260) (lf 1116991671687872517) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55531042054213) (lf 1117004865827602476) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709555343520) (lf 1022405085738827788) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 13624369291) (lf 3309881) (lf 990879889018322966) (lf 13624369291)) (node (lf 26941189349415) (lf 136348368306260) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197963) (lf 7600896326860307644468) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 1022408385884373028) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013756563) (lf 3408231) (lf 107762877497376) (lf 12013756563)) (node (lf 31339638464533) (lf 139654889177095) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858317001) (lf 9150548933142830039098) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 6789068428839538032652) (lf 17114718439) (lf 17114718439))) (node (node (lf 981886983751221386) (lf 17045880837) (lf 104465953177656) (lf 981886983751221386)) (node (lf 105015911276699) (lf 1080977167783411740) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332425) (lf 1117012562409111636) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712114357) (lf 6051198666989325418510) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 7231862348601457147924) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1026922976333217797) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848774) (lf 1117012562409111596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076771388835266596) (lf 1022420479036063758) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918813498284261508) (lf 3211591) (lf 6936696432321592819738) (lf 918813498284261508)) (node (lf 131403519221903) (lf 1008926169741606917) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 8412643138097551884340) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 1044959919931719728) (lf 811083) (lf 811083))) (node (node (lf 810731505810817156) (lf 3391859) (lf 96768029491236) (lf 810731505810817156)) (node (lf 134702322458773) (lf 837765192095219740) (lf 134702322458773) (lf 134702322458773)) (node (lf 8265082710607389065360) (lf 1144046259230605370) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074449) (lf 990876589812301836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214813719) (lf 113254932512775) (lf 14765490236) (lf 2214813719)) (node (lf 68723570810909) (lf 1026943867054456860) (lf 68723570810909) (lf 68723570810909)) (node (lf 1008925627905540248) (lf 8412697199984778100822) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466033208) (lf 82472901722126) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1630343) (lf 3178789) (lf 7674692292762348781588) (lf 1630343)) (node (lf 11879653541) (lf 1026932871938015237) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 8264952088618760306734) (lf 5973286983) (lf 5973286983)) (node (lf 108202919607636519910162470) (lf 972858890016981012) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1187857) (lf 3375445) (lf 8560172040397571784730) (lf 1187857)) (node (lf 11216124826914660876304) (lf 1035953267547095140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1695823) (lf 1144034164199866420) (lf 1695823) (lf 1695823)) (node (lf 2056363) (lf 16845881406) (lf 2056363) (lf 2056363))) (node (node (lf 5972893717) (lf 3441021) (lf 127554355527716) (lf 5972893717)) (node (lf 104465954128038) (lf 98961684070428) (lf 104465954128038) (lf 104465954128038)) (node (lf 981902380672499858) (lf 1144037464345411660) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958515) (lf 7969732107153134878732) (lf 958515) (lf 958515))) (node (node (lf 4228046863) (lf 17046011911) (lf 118760409858116) (lf 4228046863)) (node (lf 12819325103) (lf 810743593928343596) (lf 12819325103) (lf 12819325103)) (node (lf 139103053766861) (lf 1144039664308224090) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007675) (lf 91268994875406) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384601) (lf 3359023) (lf 118757188632596) (lf 1384601)) (node (lf 12550758539) (lf 1135020364117164037) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 8412697177994545545262) (lf 15638077641) (lf 15638077641)) (node (lf 66527500754985) (lf 1022408385213284378) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456909) (lf 3490139) (lf 7674638256163890004000) (lf 11879456909)) (node (lf 1482931) (lf 1135033558256893957) (lf 1482931) (lf 1482931)) (node (lf 1071971074416623758) (lf 8265060181606887161914) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175177933) (lf 15235481688) (lf 16175177933) (lf 16175177933))) (node (node (lf 3959660571) (lf 112159112134684) (lf 990895283926171696) (lf 3959660571)) (node (lf 1515673) (lf 1116994970222805020) (lf 1515673) (lf 1515673)) (node (lf 103367511405016791359471638) (lf 9298122896727891165262) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859763) (lf 103363488743436) (lf 1859763) (lf 1859763))) (node (node (lf 2886000675) (lf 837768490630152197) (lf 2886000675) (lf 2886000675)) (node (lf 104465954111648) (lf 139650056749100) (lf 104465954111648) (lf 104465954111648)) (node (lf 712783) (lf 1144040764490956900) (lf 712783) (lf 712783)) (node (lf 1139548161054703804) (lf 990900779202691086) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 84672327663636) (lf 1335429)) (node (lf 1026919682362613892) (lf 139650056749063) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125907840311491) (lf 981897974504865836) (lf 125907840311491) (lf 125907840311491)) (node (lf 811075) (lf 1130511268005314572) (lf 811075) (lf 811075))) (node (node (lf 42333143932939) (lf 3473723) (lf 7010609507207108591638) (lf 42333143932939)) (node (lf 25841409253391) (lf 17046339591) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 8412553066105004310580) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 1022424878559035428) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 29139004465171) (lf 3391851) (lf 990906277968871456) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 102258474057756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085573321) (lf 8855419042361449857082) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718383) (lf 7674512144379207122956) (lf 17114718383) (lf 17114718383))) (node (node (lf 15944730714125) (lf 95660598984709) (lf 1044956072177893432) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 119852807913500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103971162662587912732344344) (lf 1117015860944044116) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1135043461982748852) (lf 7969660050658608447502) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 565253) (lf 3162391) (lf 6789149498030877360148) (lf 565253)) (node (lf 3825541159) (lf 1080966174210916410) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 139653009899564) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108474179749) (lf 1044959917650018318) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5301723147) (lf 3244363) (lf 6936714446720102334490) (lf 5301723147)) (node (lf 8781505959783715651750) (lf 1080983764853276677) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 963869282075836468) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958125) (lf 1022425979412856888) (lf 1958125) (lf 1958125))) (node (node (lf 10256777027746147745798) (lf 3252619) (lf 101166076067876) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 963865983540641820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609772716176) (lf 9150512914241415659596) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856689) (lf 6493974566855176880140) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214780943) (lf 117656804573228) (lf 114361960628286) (lf 2214780943)) (node (lf 16980091067) (lf 139653009899548) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454455960) (lf 8855464093750886432854) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238745) (lf 7969687072256372719630) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1106053) (lf 3309861) (lf 103364025614356) (lf 1106053)) (node (lf 15637815465) (lf 1080976069681348684) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 8412553062806469427246) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 1044959918052671508) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957263) (lf 3539285) (lf 114359544709146) (lf 5435957263)) (node (lf 16174686383) (lf 1117018059967332357) (lf 16174686383) (lf 16174686383)) (node (lf 5436465167) (lf 9150593965840568942644) (lf 5436465167) (lf 5436465167)) (node (lf 7584194661) (lf 16845930564) (lf 7584194661) (lf 7584194661))) (node (node (lf 10268893333) (lf 3383707) (lf 8560118003799113007142) (lf 10268893333)) (node (lf 104465551376534) (lf 1026919677798285340) (lf 104465551376534) (lf 104465551376534)) (node (lf 12544182333624451366932) (lf 1144039663368699980) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811091) (lf 7231916387398939181068) (lf 811091) (lf 811091))) (node (node (lf 1318945) (lf 837765197128482862) (lf 114362497499206) (lf 1318945)) (node (lf 12819341473) (lf 1116988373152940076) (lf 12819341473) (lf 12819341473)) (node (lf 138553499295962) (lf 1144050659424665690) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056379) (lf 101164599672846) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1138699) (lf 3309873) (lf 5903651740395191353366) (lf 1138699)) (node (lf 33538124898317) (lf 139651802259534) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107537483) (lf 9150593962542034059310) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642313) (lf 1022431474957811738) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027202705) (lf 3408225) (lf 990893083829141536) (lf 14027202705)) (node (lf 1532083) (lf 139653412872294) (lf 1532083) (lf 1532083)) (node (lf 53331750412365) (lf 1144026468021010490) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135039063399366860) (lf 15571116136) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 6107127827) (lf 123151744991237) (lf 7674728336952530599984) (lf 6107127827)) (node (lf 16711622837) (lf 981896874993221660) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 8855446074954330406990) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 7969876222341210996748) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013838499) (lf 98961684070405) (lf 12013838499) (lf 12013838499)) (node (lf 97322144410151951708749891) (lf 1008908577555300396) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510288929) (lf 9298276031209849946212) (lf 6510288929) (lf 6510288929)) (node (lf 17114808558) (lf 990910674807488526) (lf 17114808558) (lf 17114808558)))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 6789077440436839301140) (lf 548869)) (node (lf 55528894275619) (lf 1008905281637974068) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 139650459451436) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1144050660229972070) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10403029131) (lf 3473717) (lf 84672461881366) (lf 10403029131)) (node (lf 90671650296583557193433100) (lf 125351037140997) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99739700883462732043010058) (lf 9298185929530488422446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404873) (lf 16845586458) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3375461) (lf 8560136014899087638560) (lf 10134659219)) (node (lf 1482805) (lf 139654083960944) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 1144027567532654650) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927759) (lf 7674485122781442850828) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073868947) (lf 126452763508764) (lf 114361021104176) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 139651667558428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211594469526) (lf 1144040763014561870) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389566549) (lf 114358605185036) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597575) (lf 3195149) (lf 7674566191972782178324) (lf 1597575)) (node (lf 10847144907794660253702) (lf 102260219002885) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026932878448541828) (lf 125351037141036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859747) (lf 120955675107340) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 7305793441184017317910) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 1080981567373705302) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12248998395249496195084) (lf 918833285667848244) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052578913616040) (lf 16845668388) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46732801187861) (lf 3285391) (lf 127554087092256) (lf 46732801187861)) (node (lf 103916265447589) (lf 123151745122332) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 9150593969139103825978) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856716849) (lf 7674521151578461880332) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 33537319477261) (lf 98965106622508) (lf 8560172059089269456956) (lf 33537319477261)) (node (lf 33539064504349) (lf 17046339612) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904298930391) (lf 139653278367828) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 5903633721598635327502) (lf 2039929) (lf 2039929)))) (node (node (node (lf 122887) (lf 3391773) (lf 96766955749396) (lf 122887)) (node (lf 3825606697) (lf 139650460082234) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 1135039055815114796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8707908163813707907236) (lf 1022407285298987028) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 113811198713999) (lf 3539277) (lf 7010609509406131847194) (lf 113811198713999)) (node (lf 1450033) (lf 1035951066443415557) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 1080962874132299828) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 1022425979681292348) (lf 1958115) (lf 1958115))) (node (node (lf 963853893275631750) (lf 3473785) (lf 7674728330355460833316) (lf 963853893275631750)) (node (lf 12819308711) (lf 1080959575597105180) (lf 12819308711) (lf 12819308711)) (node (lf 5704933395) (lf 8855401037858544992332) (lf 5704933395) (lf 5704933395)) (node (lf 8892402629997261095088) (lf 7674566187574735667212) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 516129) (lf 126450682658821) (lf 8560181070686570725444) (lf 516129)) (node (lf 4228341807) (lf 1080990361923141660) (lf 4228341807) (lf 4228341807)) (node (lf 1126020867820241098) (lf 1144052858179518550) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905574121656) (lf 6936696425724523053070) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1187973) (lf 3309863) (lf 990899680093700116) (lf 1187973)) (node (lf 3959791659) (lf 139651667558407) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 8855364992568851546158) (lf 14027399367) (lf 14027399367)) (node (lf 1071983720075411622) (lf 1022425977131155478) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436088337) (lf 3277145) (lf 127553684439066) (lf 5436088337)) (node (lf 1466419) (lf 139653278367749) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 1144040761269731380) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693645) (lf 16845946950) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416393365) (lf 95666571690012) (lf 8560172046994641551398) (lf 12416393365)) (node (lf 1405189058262794264) (lf 918836583665713180) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1761367) (lf 1144052857508429900) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 6936804511016068513804) (lf 2007267) (lf 2007267))) (node (node (lf 10625756950164750401552) (lf 1026916381478387758) (lf 8560262142076933308496) (lf 10625756950164750401552)) (node (lf 12685090977) (lf 927840484519739436) (lf 12685090977) (lf 12685090977)) (node (lf 794715) (lf 1144040764222521440) (lf 794715) (lf 794715)) (node (lf 1711436586065690684) (lf 7969849201842958352398) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 82473304375316) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1035926877187244037) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 981896874993221676) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013430876934635680) (lf 1144052860461219960) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 11476787339) (lf 3211577) (lf 7305631311597431685142) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 131948912214021) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1144050656471875630) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 1022420480244023328) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403111059) (lf 3506533) (lf 7305793446681575456800) (lf 10403111059)) (node (lf 29140480991253) (lf 139654620831864) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901283135817486237712) (lf 1080966172667183162) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114734831) (lf 5682263784414951669772) (lf 17114734831) (lf 17114734831))) (node (node (lf 119859250946194) (lf 136348368306204) (lf 127555160834096) (lf 119859250946194)) (node (lf 105016045559963) (lf 1008919572671741980) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769431) (lf 139652338729044) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 127552744914956) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335443) (lf 3162383) (lf 87970862596116) (lf 1335443)) (node (lf 11745419427) (lf 981886982408585274) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 139652338729004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 666610816820346894) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112709673787531) (lf 3227973) (lf 118757322850326) (lf 112709673787531)) (node (lf 97318524477583) (lf 139652339114070) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531337228) (lf 1144026467618357300) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892971) (lf 1022425978204897318) (lf 892971) (lf 892971))) (node (node (lf 83418980840616371656237060) (lf 3482023) (lf 7969786163542802956324) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 138546786959388) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 9298185936127558189114) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 6789095450437302304780) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10478020867438799962124) (lf 112159112134700) (lf 114361826410556) (lf 10478020867438799962124)) (node (lf 68723570860061) (lf 1026940568519524380) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904298930377) (lf 139654083772500) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 7305586271203111387150) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1171591) (lf 3522845) (lf 101165002326036) (lf 1171591)) (node (lf 11879653543) (lf 112159112200268) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 6862999539014284247086) (lf 1646665) (lf 1646665)) (node (lf 65427989127207) (lf 1130511268542185492) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7600842263877932630150) (lf 3244369) (lf 990896381961420826) (lf 7600842263877932630150)) (node (lf 62125695672337) (lf 139653009899527) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854109071898132620) (lf 8265123228703135580212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 15235252284) (lf 1859787) (lf 1859787))) (node (node (lf 3825410071) (lf 3375485) (lf 118758262374436) (lf 3825410071)) (node (lf 12819259543) (lf 837768490630152220) (lf 12819259543) (lf 12819259543)) (node (lf 14430134419) (lf 1144034165810479180) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 87970325725196) (lf 974965) (lf 974965))) (node (node (lf 4228079631) (lf 138546786959365) (lf 8560226106682844512324) (lf 4228079631)) (node (lf 1564847) (lf 139654083772444) (lf 1564847) (lf 1564847)) (node (lf 1126020317460381850) (lf 1144037465284935770) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056315) (lf 990879888481452046) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1253521) (lf 3457325) (lf 8560226080294565445652) (lf 1253521)) (node (lf 12550791339) (lf 963883579015348302) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 139649654358062) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 15234940950) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456911) (lf 3391835) (lf 90170691190816) (lf 11879456911)) (node (lf 3959840803) (lf 1080990361923141637) (lf 3959840803) (lf 3959840803)) (node (lf 936862535504150670) (lf 1144052855897817140) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7315497005) (lf 15235416144) (lf 7315497005) (lf 7315497005))) (node (node (lf 14564139161) (lf 98965106622492) (lf 101166881374256) (lf 14564139161)) (node (lf 12416622745) (lf 1008908577555300380) (lf 12416622745) (lf 12416622745)) (node (lf 5973401623) (lf 8265105228598277226574) (lf 5973401623) (lf 5973401623)) (node (lf 2056403) (lf 7969840193544191967244) (lf 2056403) (lf 2056403))) (node (node (lf 2617548835) (lf 139649654046725) (lf 14765719640) (lf 2617548835)) (node (lf 104466222612656) (lf 1026919677798285356) (lf 104466222612656) (lf 104466222612656)) (node (lf 6107619407) (lf 1144050659827318880) (lf 6107619407) (lf 6107619407)) (node (lf 139104664395965) (lf 7674728318260832927758) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 7010456383720266088468) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 1116991671687872519) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55531042086981) (lf 139651667558444) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013430876934635680) (lf 1022407284762116108) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 87970996813846) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 136347495596039) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504387) (lf 837768492375031860) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899561) (lf 1022418281489170468) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161240211) (lf 3424615) (lf 7674737335355692335136) (lf 14161240211)) (node (lf 33538661720085) (lf 139654889267324) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573325) (lf 1144031965579231290) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 6936642381429482881036) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143888236565) (lf 17046741020) (lf 107764488110136) (lf 18143888236565)) (node (lf 105015911211163) (lf 1117005965339246620) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 139652607197268) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549861) (lf 6493920524759159963662) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 106501) (lf 3277077) (lf 990882087907393556) (lf 106501)) (node (lf 1384489) (lf 1026922978548154426) (lf 1384489) (lf 1384489)) (node (lf 118210990497987) (lf 139652607197228) (lf 118210990497987) (lf 118210990497987)) (node (lf 134706081112293) (lf 1022425976594284558) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 112159649513604) (lf 3227975) (lf 7010483408616565243930) (lf 112159649513604)) (node (lf 105015105904783) (lf 1026940568519524357) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849541) (lf 8855364995867386429492) (lf 121509793849541) (lf 121509793849541)) (node (lf 811051) (lf 15235153968) (lf 811051) (lf 811051))) (node (node (lf 98966046916740) (lf 3424627) (lf 7010591500505180471332) (lf 98966046916740)) (node (lf 6936804533563976614036) (lf 918829986595848220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855378520966094717072) (lf 1144050657277182010) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074417) (lf 8559982881516640485388) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214813711) (lf 5637505029) (lf 127555966140476) (lf 2214813711)) (node (lf 68723570745373) (lf 1080987063388209180) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117015867454570648) (lf 8855419057754612645974) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643491687329514818043960) (lf 5903651735997144842254) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 335889) (lf 3195173) (lf 7969840197942238478356) (lf 335889)) (node (lf 12416524453) (lf 1026932874152804428) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 9297969756748374245422) (lf 7047028807) (lf 7047028807)) (node (lf 108203214755541699262988326) (lf 1022435872601735188) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1140973581) (lf 3424597) (lf 107762474844186) (lf 1140973581)) (node (lf 11879702697) (lf 1080989262411497477) (lf 11879702697) (lf 11879702697)) (node (lf 5436465223) (lf 8412724202890844700724) (lf 5436465223) (lf 5436465223)) (node (lf 1663147) (lf 1044942873944719428) (lf 1663147) (lf 1663147))) (node (node (lf 3825475609) (lf 3473789) (lf 6789194543922755797030) (lf 3825475609)) (node (lf 104465954128022) (lf 963869282075574300) (lf 104465954128022) (lf 104465954128022)) (node (lf 48933972369477) (lf 8486529206778466173004) (lf 48933972369477) (lf 48933972369477)) (node (lf 974947) (lf 90169349013516) (lf 974947) (lf 974947))) (node (node (lf 188431) (lf 17046757420) (lf 14765555780) (lf 188431)) (node (lf 17114325179) (lf 918829986595848236) (lf 17114325179) (lf 17114325179)) (node (lf 139103322218701) (lf 9150621008329054142554) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072827) (lf 7010555459613533536270) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1646745) (lf 3457327) (lf 1044956069761974292) (lf 1646745)) (node (lf 26941055131685) (lf 139651801792517) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638143177) (lf 1144034163797213230) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642341) (lf 1022418280818081818) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940557) (lf 3539291) (lf 990888685782564896) (lf 14026940557)) (node (lf 12550840499) (lf 139653412601861) (lf 12550840499) (lf 12550840499)) (node (lf 1071970524325265550) (lf 8412634134196832010298) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980484325) (lf 16846094424) (lf 16980484325) (lf 16980484325))) (node (node (lf 6107144219) (lf 5637373957) (lf 8560136023695180660784) (lf 6107144219)) (node (lf 2039993) (lf 1135009369000722460) (lf 2039993) (lf 2039993)) (node (lf 119311441748167) (lf 1144031966921408590) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 990896381021896716) (lf 1728691) (lf 1728691))) (node (node (lf 87650737709102135901454371) (lf 837768495663366196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103366442483872) (lf 918836583665713196) (lf 103366442483872) (lf 103366442483872)) (node (lf 1576312652178309198) (lf 9150666049822886068324) (lf 1576312652178309198) (lf 1576312652178309198)) (node (lf 1139548161054572732) (lf 108861181181966) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 6789122476433113088020) (lf 1597573)) (node (lf 1368103) (lf 918836583665713157) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1135020364117164076) (lf 125907840344261) (lf 125907840344261)) (node (lf 811043) (lf 1022425976460066828) (lf 811043) (lf 811043))) (node (node (lf 24740957921293) (lf 3506491) (lf 103364159832086) (lf 24740957921293)) (node (lf 34637770711055) (lf 17046757460) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 8855274923874838855732) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063144) (lf 1130511269615927332) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46732801122323) (lf 3441003) (lf 114359947362336) (lf 46732801122323)) (node (lf 93091568025198314593222676) (lf 112155286667292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178595529) (lf 9150566947541339553850) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040714415) (lf 990873291277369356) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537051025429) (lf 95666437472300) (lf 14765457464) (lf 33537051025429)) (node (lf 9224218816401005428890) (lf 123151745450012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048106303450790821912) (lf 139653009899604) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 990873291411587086) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1155205) (lf 3211543) (lf 91269397528596) (lf 1155205)) (node (lf 7046766631) (lf 1116994970222804997) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 1135032458745249836) (lf 127007486173379) (lf 127007486173379)) (node (lf 134706081079461) (lf 15234875406) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5301985295) (lf 3375437) (lf 8560027925209495666714) (lf 5301985295)) (node (lf 8781442908838841073806) (lf 1117012562409111557) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 981883680853753908) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 1022435875017654328) (lf 1941731) (lf 1941731))) (node (node (lf 10268893331) (lf 3309943) (lf 7010609514903689986084) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 981880382318559260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1144027568740614220) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 6789122472035066576908) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4228128791) (lf 119852807585797) (lf 118760007204926) (lf 4228128791)) (node (lf 139100906021045) (lf 1035953265466703900) (lf 139100906021045) (lf 139100906021045)) (node (lf 1794139) (lf 1144039664039788630) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 990876589946519566) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1187975) (lf 3162407) (lf 7674701299961603538964) (lf 1187975)) (node (lf 15637881001) (lf 1117004865827602437) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 1144016571610906670) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 15234924564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 3424599) (lf 990910675612794906) (lf 2214731789)) (node (lf 132503030849681) (lf 1117018060839911524) (lf 132503030849681) (lf 132503030849681)) (node (lf 5302181903) (lf 1144037462734798900) (lf 5302181903) (lf 5302181903)) (node (lf 8389533805) (lf 1022431477910601798) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805780631) (lf 17046757381) (lf 101166210285606) (lf 10805780631)) (node (lf 1515577) (lf 1035926877187244060) (lf 1515577) (lf 1515577)) (node (lf 12544308436063486623764) (lf 9150621000632472748108) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059))) (node (node (lf 2214830105) (lf 918829990421299246) (lf 118760544075846) (lf 2214830105)) (node (lf 12819308721) (lf 1135002771930857516) (lf 12819308721) (lf 12819308721)) (node (lf 138553297944780) (lf 1144052858447954010) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072701) (lf 7010609502809062080526) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006739467) (lf 3195187) (lf 6936669408524805292054) (lf 1006739467)) (node (lf 33538393350181) (lf 117656670355540) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214723) (lf 1144037462332145710) (lf 5302214723) (lf 5302214723)) (node (lf 66528037642281) (lf 972862188551864346) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850316) (lf 3440993) (lf 101165807632416) (lf 7674638256168252850316)) (node (lf 1466531) (lf 1135039055815114757) (lf 1466531) (lf 1466531)) (node (lf 62127843434573) (lf 927843783457488954) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 16846225512) (lf 1957999) (lf 1957999))) (node (node (lf 6107127819) (lf 123154362794012) (lf 990899681972748336) (lf 6107127819)) (node (lf 16711622825) (lf 1008918473160097820) (lf 16711622825) (lf 16711622825)) (node (lf 118761685926086) (lf 9150593980134220103758) (lf 118761685926086) (lf 118761685926086)) (node (lf 8121131109) (lf 990899679556829196) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476983971) (lf 98964972666932) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1026922976333217836) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 1144050660095754340) (lf 6510223393) (lf 6510223393)) (node (lf 140204511707326) (lf 118756785979406) (lf 140204511707326) (lf 140204511707326)))))) (node (node (node (node (node (lf 90119) (lf 3227907) (lf 7010438369321756573716) (lf 90119)) (node (lf 29140078370853) (lf 1026919677798285317) (lf 29140078370853) (lf 29140078370853)) (node (lf 8338874188302428700867) (lf 927853678659469356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 1144052859253260390) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11476770955) (lf 3506485) (lf 6789122477532624715798) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 125353251864660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 1144039661355434030) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404841) (lf 1022407286104293408) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403094675) (lf 3391845) (lf 103364830920736) (lf 10403094675)) (node (lf 31339638579237) (lf 139654620708869) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 981886979388637242) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927727) (lf 7969633027961332547596) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868939) (lf 131948911755269) (lf 118759067680816) (lf 120409073868939)) (node (lf 94905178124558541550600218) (lf 113255335444508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 1144046260572782670) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 990910674673270796) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204363) (lf 3244301) (lf 7969714097152671875092) (lf 1204363)) (node (lf 11342766243) (lf 102263507550266) (lf 11342766243) (lf 11342766243)) (node (lf 1026932878649892996) (lf 126450682986540) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876069) (lf 1044959917515800588) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3359043) (lf 8560172038198548529174) (lf 81000833945388945089052676)) (node (lf 97318524510375) (lf 1117010363385823237) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827885064449117683724) (lf 7896125296833490157620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909421) (lf 1022413883576811558) (lf 909421) (lf 909421))) (node (node (lf 83417800140907063963435012) (lf 3408241) (lf 91270471270436) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 125351036813340) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 1144037463137452090) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 990874390789013516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537050976269) (lf 102258474057733) (lf 107764756545596) (lf 33537050976269)) (node (lf 68723570860085) (lf 981902372551442460) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622509721) (lf 1117019159478976596) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440295513) (lf 6789077437138304417806) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 188423) (lf 3440925) (lf 6936804515414115024916) (lf 188423)) (node (lf 7046832169) (lf 927853682350473292) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 139654083772460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 1022413882368851988) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 113811198697611) (lf 3457359) (lf 990895282449776666) (lf 113811198697611)) (node (lf 62125695688749) (lf 1135030259721961477) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132676) (lf 1116991671688134708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 1022431477239513148) (lf 2056431) (lf 2056431))) (node (node (lf 1253401) (lf 3506553) (lf 990899681167441956) (lf 1253401)) (node (lf 12819308695) (lf 1116988373152940060) (lf 12819308695) (lf 12819308695)) (node (lf 6107619411) (lf 1144031966787190860) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 7969714092754625363980) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127759) (lf 126450682658823) (lf 108864805060676) (lf 1812127759)) (node (lf 1564859) (lf 1117019159478976540) (lf 1564859) (lf 1564859)) (node (lf 1126020867820241050) (lf 8412724223781565628506) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 136905573990584) (lf 7010483402019495477262) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 1253509) (lf 3162411) (lf 8560172037099036901396) (lf 1253509)) (node (lf 3959808043) (lf 139651668041804) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 1144027566727348270) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1022431474689376278) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3293529) (lf 6936714450018637217824) (lf 5436219409)) (node (lf 3959857203) (lf 139653278638180) (lf 3959857203) (lf 3959857203)) (node (lf 114912858267791) (lf 9298239976024551850036) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 1022435876628267088) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563877013) (lf 98959536390149) (lf 14765309990) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 927843783054671900) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106587207) (lf 981897974504915022) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 101164465455116) (lf 2007251) (lf 2007251))) (node (node (lf 15100813465) (lf 1035923578652311557) (lf 118761215164496) (lf 15100813465)) (node (lf 12685025441) (lf 98961684070444) (lf 12685025441) (lf 12685025441)) (node (lf 6510272591) (lf 9150666047623862812768) (lf 6510272591) (lf 6510272591)) (node (lf 14020088513050675347516) (lf 990896381156114446) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 5903651739295679725588) (lf 548875)) (node (lf 125905424130211) (lf 1035926879268028468) (lf 125905424130211) (lf 125905424130211)) (node (lf 46734412161093) (lf 1008918473160097836) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844512) (lf 1022398488668962828) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 13624270987) (lf 3227961) (lf 7674566193072293806102) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 131950321729620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 1144052855495163950) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388489) (lf 15235022880) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013723795) (lf 3539301) (lf 7674728328156437577760) (lf 12013723795)) (node (lf 33538930286629) (lf 139654889177093) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553901350691461298454544) (lf 1116994970223018042) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194319) (lf 5903624713299868942348) (lf 16175194319) (lf 16175194319))) (node (node (lf 119859250946186) (lf 136347495137287) (lf 7010609525898806263864) (lf 119859250946186)) (node (lf 103916399648923) (lf 1026933971449659420) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882121) (lf 1008926169741606996) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980582645) (lf 5682263785514463297550) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597587) (lf 3178773) (lf 6936714443421567451156) (lf 1597587)) (node (lf 15503515811) (lf 1008908577555300357) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 1008926169741606956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598382910851810972958756) (lf 1022398488803180558) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 79174300680324) (lf 3342661) (lf 14765178902) (lf 79174300680324)) (node (lf 131403519221927) (lf 139652338728967) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 927840484922605620) (lf 114912724082885) (lf 114912724082885)) (node (lf 909387) (lf 1044959919260631078) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 3539313) (lf 990888686051000356) (lf 810731505810817156)) (node (lf 134702859460773) (lf 17046011932) (lf 134702859460773) (lf 134702859460773)) (node (lf 132506252353681) (lf 1144039662160740410) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488242360368) (lf 6936669403027247153164) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10478020865789331144716) (lf 112155286667271) (lf 990910677894496316) (lf 10478020865789331144716)) (node (lf 33538661785629) (lf 1080983764853276700) (lf 33538661785629) (lf 33538661785629)) (node (lf 136904298930329) (lf 139654620708948) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164312) (lf 7969669057857863204878) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1237127) (lf 3244321) (lf 7010609506107596963860) (lf 1237127)) (node (lf 12416524455) (lf 963882479503720524) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 7600869301964008489006) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 1022425976996937748) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927837190414786694) (lf 3260753) (lf 104463939911706) (lf 927837190414786694)) (node (lf 11215841098488869093392) (lf 139653010219104) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854107422429315212) (lf 8855419039062914973748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 16845865020) (lf 1859755) (lf 1859755))) (node (node (lf 2214797333) (lf 3391869) (lf 1044956070835716132) (lf 2214797333)) (node (lf 12013854871) (lf 918833285130780700) (lf 12013854871) (lf 12013854871)) (node (lf 14698569923) (lf 8855446073854818779212) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 6936714439023520940044) (lf 958563) (lf 958563))) (node (node (lf 221199) (lf 17046011909) (lf 114362363281476) (lf 221199)) (node (lf 2089151) (lf 139654620708892) (lf 2089151) (lf 2089151)) (node (lf 123709890977997) (lf 8855464095949909688410) (lf 123709890977997) (lf 123709890977997)) (node (lf 1024123) (lf 87970459942926) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384593) (lf 3506477) (lf 114359142055956) (lf 1384593)) (node (lf 11745452171) (lf 1026933973664432206) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1144031964773924910) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 16845553686) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940559) (lf 3440987) (lf 91270202834976) (lf 14026940559)) (node (lf 3959840787) (lf 1080990363332509798) (lf 3959840787) (lf 3959840787)) (node (lf 8781587041621250719886) (lf 7600977394952135344186) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 16846028880) (lf 16175177957) (lf 16175177957))) (node (node (lf 7969822190145161576596) (lf 102258473926661) (lf 7010609521500759752752) (lf 7969822190145161576596)) (node (lf 16711622837) (lf 1026922976333217820) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 8412679181188222074958) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 990895281510252556) (lf 2056371) (lf 2056371))) (node (node (lf 2885984291) (lf 139649654759470) (lf 127557845188696) (lf 2885984291)) (node (lf 104466222612640) (lf 1080962874132037676) (lf 104466222612640) (lf 104466222612640)) (node (lf 745559) (lf 1144052858850607200) (lf 745559) (lf 745559)) (node (lf 139104127525053) (lf 8560172033800502018062) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 990876590349172756) (lf 1138821)) (node (lf 8412526037914533249156) (lf 139650056749061) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 113255335444524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 1022418279878557708) (lf 827491) (lf 827491))) (node (node (lf 1155085) (lf 3391803) (lf 96767089967126) (lf 1155085)) (node (lf 26941189316623) (lf 17046339589) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504331) (lf 8043618184630142189620) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803273) (lf 1022420480512458788) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 8560181050895361425440) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 95660598984732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595533) (lf 8265123232001670463546) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911023) (lf 7010429357724455305228) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888236557) (lf 17045880839) (lf 114361557975096) (lf 18143888236557)) (node (lf 9224227824150620029098) (lf 139651801792540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865737) (lf 1026943867054456916) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549813) (lf 7010429358823966933006) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 172037) (lf 3293461) (lf 8560027921910960783380) (lf 172037)) (node (lf 2751782949) (lf 1026922978682372154) (lf 2751782949) (lf 2751782949)) (node (lf 118211393167559) (lf 1080987063388209196) (lf 118211393167559) (lf 118211393167559)) (node (lf 134705812644037) (lf 1022431474152505358) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 112159850864772) (lf 3260743) (lf 990879889286758426) (lf 112159850864772)) (node (lf 105015105872015) (lf 1026940570734198874) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849485) (lf 9298086853637220974644) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 16845766704) (lf 614443) (lf 614443))) (node (node (lf 98966248267908) (lf 3473779) (lf 990893084097576996) (lf 98966248267908)) (node (lf 9002857885867424759972) (lf 927837185984806940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609906966672) (lf 1144052856300470330) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191877809) (lf 84671790792716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4228128795) (lf 8926167084) (lf 108864402407486) (lf 4228128795)) (node (lf 11658900734477227884572) (lf 1117015860944044060) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1117012018962432152) (lf 1144034166481567830) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543862660726840) (lf 6493947546356924235790) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 598057) (lf 3227941) (lf 990895282047123476) (lf 598057)) (node (lf 15637749925) (lf 1035940071326973957) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1144013273075974190) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 972858891627593748) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731791) (lf 3473749) (lf 990900780007997466) (lf 2214731791)) (node (lf 132503030849705) (lf 1080989263820882020) (lf 132503030849705) (lf 132503030849705)) (node (lf 44535523106831) (lf 8486511179185817124916) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 15235317828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972959257) (lf 3506557) (lf 8560081975002093977638) (lf 5972959257)) (node (lf 101167016493206) (lf 981883680853491740) (lf 101167016493206) (lf 101167016493206)) (node (lf 48933972254741) (lf 8855464088253328293964) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 91268860657676) (lf 974931) (lf 974931))) (node (node (lf 516119) (lf 810743599364210734) (lf 127556503011396) (lf 516119)) (node (lf 12819341497) (lf 95663149137964) (lf 12819341497) (lf 12819341497)) (node (lf 1135030266232520908) (lf 1144040763819868250) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089211) (lf 96766553096206) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646761) (lf 3522863) (lf 14765162516) (lf 1646761)) (node (lf 26941055131661) (lf 139651802243150) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 8412724199592309817390) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 846761398985261082) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 3277151) (lf 96767761055776) (lf 11879587985)) (node (lf 12148170915) (lf 139653412855910) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 8855355991966666555450) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 1859804) (lf 15906676941) (lf 15906676941))) (node (node (lf 32437539397643) (lf 8926167068) (lf 103365904662576) (lf 32437539397643)) (node (lf 16711622825) (lf 139650459451420) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 8855419053356566134862) (lf 119311441748119) (lf 119311441748119)) (node (lf 1126034062429536434) (lf 104463000387596) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 11208532131) (lf 918833285130780677) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 102260219002924) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 9298240002412830916708) (lf 1843297) (lf 1843297)) (node (lf 1139548160517701820) (lf 7969930266636251168782) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 6936696429023057936404) (lf 1138823)) (node (lf 56628003282983) (lf 918836587625283642) (lf 56628003282983) (lf 56628003282983)) (node (lf 918844288368394372) (lf 139651801792556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876195) (lf 1022431474018287628) (lf 1876195) (lf 1876195))) (node (node (lf 42333143965709) (lf 3522875) (lf 7969849206241004863510) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 981902375571374166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 9297996781644673400884) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 1022435873675477028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 29139004497941) (lf 3457387) (lf 990910676015448096) (lf 29139004497941)) (node (lf 101716973740197) (lf 113254932512796) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353743) (lf 1144034164602519610) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762097385646) (lf 8559955859918876213260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537051025421) (lf 95666571690028) (lf 990896384243122236) (lf 33537051025421)) (node (lf 9224227823600260169882) (lf 125351037141020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297584074776) (lf 1035953265466703956) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 8559955861018387841038) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1220741) (lf 3227927) (lf 6936768486617095995412) (lf 1220741)) (node (lf 3288670245) (lf 1135009369000722437) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 139653278367788) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705543946405) (lf 16845488142) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 81605370723237347941498886) (lf 3440973) (lf 96767358402586) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 139652607549530) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 1008905279020630068) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056429) (lf 1044959920468590648) (lf 2056429) (lf 2056429))) (node (node (lf 118207768879251) (lf 3408249) (lf 7969840206738331500580) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 1008901980485435420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 981896874993287244) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 6936696424625011425292) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 270359) (lf 119855827861548) (lf 14765506622) (lf 270359)) (node (lf 16980091061) (lf 1080989262411497500) (lf 16980091061) (lf 16980091061)) (node (lf 12765696388194831515674) (lf 1144040763551432790) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641107641) (lf 84671925010446) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1253511) (lf 3211559) (lf 7969849205141493235732) (lf 1253511)) (node (lf 1400875) (lf 1117004866700378188) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 7896125293534955274286) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 16845537300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3178841) (lf 118757591285786) (lf 3288473613)) (node (lf 16174686377) (lf 1117018059967332359) (lf 16174686377) (lf 16174686377)) (node (lf 100949364581849158054887438) (lf 8855464075059188760628) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194637) (lf 1022435875957178438) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416393367) (lf 2953019397) (lf 990895283255083046) (lf 12416393367)) (node (lf 66524279119913) (lf 1080962874132037660) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762974708232082422267924) (lf 1144040762880344140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 7969786150348663422988) (lf 679987) (lf 679987))) (node (node (lf 2214830097) (lf 95666437783598) (lf 14765572166) (lf 2214830097)) (node (lf 12819308705) (lf 139649654046764) (lf 12819308705) (lf 12819308705)) (node (lf 138553499295948) (lf 8486529217773582450784) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065756268) (lf 7231970431693979353102) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1812045835) (lf 3309875) (lf 7010456384819777716246) (lf 1812045835)) (node (lf 26941055082509) (lf 119852807913477) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 8486529190285791756334) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404901) (lf 1022435873004388378) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1543675923) (lf 3473761) (lf 7010609512704666730528) (lf 1543675923)) (node (lf 1466515) (lf 139654083772421) (lf 1466515) (lf 1466515)) (node (lf 44535523155985) (lf 8043708259921224646714) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211047) (lf 5903597691702104670220) (lf 7584211047) (lf 7584211047))) (node (node (lf 6107389979) (lf 125351036682245) (lf 8560172052492199690288) (lf 6107389979)) (node (lf 16711622809) (lf 1026932871938015260) (lf 16711622809) (lf 16711622809)) (node (lf 118761685926038) (lf 1144037464479629390) (lf 118761685926038) (lf 118761685926038)) (node (lf 8121131093) (lf 8560172032700990390284) (lf 8121131093) (lf 8121131093))) (node (node (lf 8338730055520019054755) (lf 98961684070407) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1080966172666970156) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 1144052859119042660) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114808510) (lf 14765113358) (lf 17114808510) (lf 17114808510)))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 7674521155976508391444) (lf 155655)) (node (lf 55528894308389) (lf 1026919680013271092) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 112155823800364) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1144050660901060720) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624254603) (lf 3522869) (lf 6936696430122569564182) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 126450682986501) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980291) (lf 1144040760867078190) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915977) (lf 1022413883174158368) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013707411) (lf 3424613) (lf 990896382364074016) (lf 12013707411)) (node (lf 31339638579221) (lf 139654620815480) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192721) (lf 1008908577555513402) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 990869992742436876) (lf 7449731119) (lf 7449731119))) (node (node (lf 102264984453258) (lf 131950321729564) (lf 1044956071641022512) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 963883575726948380) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348821) (lf 1144050658619359310) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 118756651761676) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1335435) (lf 3260685) (lf 990879888884105236) (lf 1335435)) (node (lf 11745435815) (lf 963872583899070522) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 136347495596076) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 15234859020) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 3490115) (lf 108861718052886) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 1135024762163740677) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386380) (lf 8043699249423435006004) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893027) (lf 1022420480646676518) (lf 893027) (lf 893027))) (node (node (lf 83418980732527781374738436) (lf 3441009) (lf 6789194542823244169252) (lf 83418980732527781374738436)) (node (lf 134702859493557) (lf 131948911886364) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556881) (lf 8855464078357723643962) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 82472767504396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10477894764999764770828) (lf 102263507337260) (lf 108864268189756) (lf 10477894764999764770828)) (node (lf 33539064438813) (lf 139652338728988) (lf 33539064438813) (lf 33539064438813)) (node (lf 136903762043081) (lf 139653412601940) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440295481) (lf 6936651389728249266190) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 319495) (lf 3473693) (lf 7010591491709087449108) (lf 319495)) (node (lf 7046897705) (lf 927853682484691020) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 139654620708908) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074083391570215076) (lf 1022418280415428628) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 783705509597364358) (lf 3490127) (lf 103364428267546) (lf 783705509597364358)) (node (lf 62125695688745) (lf 139653009899525) (lf 62125695688745) (lf 62125695688745)) (node (lf 8117504253868195217548) (lf 139650057011252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 1022435875286089788) (lf 1958091) (lf 1958091))) (node (node (lf 1677910037) (lf 3187075) (lf 107763145932836) (lf 1677910037)) (node (lf 12416508055) (lf 1135002771930857500) (lf 12416508055) (lf 12416508055)) (node (lf 14698602707) (lf 8412697194487219961932) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367650955440) (lf 990879888347234316) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 4228079639) (lf 136347495268357) (lf 7969930296323065118788) (lf 4228079639)) (node (lf 12819325103) (lf 139653412601884) (lf 12819325103) (lf 12819325103)) (node (lf 1126020867820175514) (lf 8855446081551400173658) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1121530463204868280) (lf 7674566188674247294990) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1384581) (lf 3375405) (lf 107762072190996) (lf 1384581)) (node (lf 90067113590792198824411146) (lf 113255335444485) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012103) (lf 1008901980485746734) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1022435872735952918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731956877) (lf 3342681) (lf 7231862355198526914592) (lf 9731956877)) (node (lf 3557187619) (lf 139653278367751) (lf 3557187619) (lf 3557187619)) (node (lf 131405666967695) (lf 1144046258827952180) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 1044959922079203408) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416458905) (lf 98964972404764) (lf 990893084902883376) (lf 12416458905)) (node (lf 1515701) (lf 102260219002908) (lf 1515701) (lf 1515701)) (node (lf 5973401671) (lf 1008919572671791182) (lf 5973401671) (lf 5973401671)) (node (lf 2007219) (lf 7010609501709550452748) (lf 2007219) (lf 2007219))) (node (node (lf 15100813457) (lf 1080959577006932014) (lf 14765654096) (lf 15100813457)) (node (lf 12416589985) (lf 981883680853491756) (lf 12416589985) (lf 12416589985)) (node (lf 794711) (lf 1144046261780742240) (lf 794711) (lf 794711)) (node (lf 139104664527069) (lf 104463134605326) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 6789095454835348815892) (lf 286739)) (node (lf 125906229469349) (lf 1080962875541815348) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530505183301) (lf 1035940071326973996) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709823778976) (lf 1022399588180606988) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 11476885643) (lf 3277113) (lf 7969714098252183502870) (lf 11476885643)) (node (lf 1433647) (lf 136347495596037) (lf 1433647) (lf 1433647)) (node (lf 14698537163) (lf 7527109350565335220276) (lf 14698537163) (lf 14698537163)) (node (lf 132506789388457) (lf 16845635616) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161207443) (lf 3359079) (lf 8560172043696106668064) (lf 14161207443)) (node (lf 33538930286613) (lf 139654889250940) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901350691461164236816) (lf 139650459664442) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194287) (lf 6051198665889813790732) (lf 16175194287) (lf 16175194287))) (node (node (lf 981886983751221386) (lf 138546786828293) (lf 103366441533496) (lf 981886983751221386)) (node (lf 103916399583387) (lf 1035941170838618140) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882073) (lf 1026940568519524436) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114405) (lf 5903624714399380570126) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597603) (lf 3195157) (lf 7010501419716539875348) (lf 1597603)) (node (lf 15503581351) (lf 1008908580172857402) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 1080983764853276716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678058756990325784612) (lf 1022408384407977998) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 918813498284261508) (lf 3162439) (lf 127553416003606) (lf 918813498284261508)) (node (lf 105015240155279) (lf 139652339130454) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301387) (lf 8265069185507607035956) (lf 121510062301387) (lf 121510062301387)) (node (lf 909355) (lf 16845684774) (lf 909355) (lf 909355))) (node (node (lf 83572884127876) (lf 3359091) (lf 8560081973902582349860) (lf 83572884127876)) (node (lf 134702859460757) (lf 810743593928343580) (lf 134702859460757) (lf 134702859460757)) (node (lf 8855446076609906966728) (lf 1144040761672384570) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312604388730732592) (lf 7969687071156861091852) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10478020867438799912972) (lf 112159246352428) (lf 118759872987196) (lf 10478020867438799912972)) (node (lf 68723570810925) (lf 139652607197212) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117015867454570696) (lf 139654889177172) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164280) (lf 990874390923231246) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1368199) (lf 3359011) (lf 7231970434992514236436) (lf 1368199)) (node (lf 15637749927) (lf 981896874993221637) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 810743596075876398) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 1022431474555158548) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837190347636870) (lf 3342673) (lf 990899680496353306) (lf 927837190347636870)) (node (lf 11216124826914795094032) (lf 1035953265466703877) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8707854109071898083468) (lf 9150566944242804670516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056395) (lf 1044959920871243838) (lf 2056395) (lf 2056395))) (node (node (lf 3825410069) (lf 3416479) (lf 14765293604) (lf 3825410069)) (node (lf 12819161239) (lf 927840484519739420) (lf 12819161239) (lf 12819161239)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 7010501415318493364236) (lf 958547) (lf 958547))) (node (node (lf 516123) (lf 17046741036) (lf 8560262135479863541828) (lf 516123)) (node (lf 17114325167) (lf 139654889177116) (lf 17114325167) (lf 17114325167)) (node (lf 139103322218715) (lf 9150612001129799385178) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007707) (lf 90169483231246) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646737) (lf 3522861) (lf 990910675210141716) (lf 1646737)) (node (lf 12550758563) (lf 1035941170838618117) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 8265123225404600696878) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755017) (lf 1022407285701640218) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 3473755) (lf 7010555469509138186272) (lf 10805715085)) (node (lf 11289668610479358230546) (lf 1117019159478976517) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1071971074416656526) (lf 7896125300132025040954) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980517101) (lf 1044959922616074328) (lf 16980517101) (lf 16980517101))) (node (node (lf 1269787) (lf 112155286536197) (lf 7969840213335401267248) (lf 1269787)) (node (lf 1515689) (lf 1080966172666970140) (lf 1515689) (lf 1515689)) (node (lf 5839052823) (lf 8486466157483194499150) (lf 5839052823) (lf 5839052823)) (node (lf 1859795) (lf 8560136003903971360780) (lf 1859795) (lf 1859795))) (node (node (lf 3422855203) (lf 139649654046727) (lf 15571058792) (lf 3422855203)) (node (lf 104466222547104) (lf 1135006070465789996) (lf 104466222547104) (lf 104466222547104)) (node (lf 745551) (lf 9298194966416557129828) (lf 745551) (lf 745551)) (node (lf 1139548161054703836) (lf 107761669537806) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 8559982885914686996500) (lf 1204357)) (node (lf 1026919682161262724) (lf 139650057412660) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 963883575726948396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 1022424876948422668) (lf 843875) (lf 843875))) (node (node (lf 24740957888523) (lf 3440955) (lf 101165136543766) (lf 24740957888523)) (node (lf 34637904994319) (lf 17046741076) (lf 34637904994319) (lf 34637904994319)) (node (lf 8043708269824413548682) (lf 8264979113515059462196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803241) (lf 1022421580024102948) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1220629) (lf 3359083) (lf 108862389141536) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 98959536521244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858316945) (lf 8412697184591615311930) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 7231790286609372577804) (lf 17114718415) (lf 17114718415))) (node (node (lf 33537319477275) (lf 17046757404) (lf 118759604551736) (lf 33537319477275)) (node (lf 9224227824150620029082) (lf 117653516222492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426865689) (lf 1080987063388209236) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547829) (lf 7674512145478718750734) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 303109) (lf 3326229) (lf 90169885884436) (lf 303109)) (node (lf 3288670247) (lf 1080966172666970117) (lf 3288670247) (lf 3288670247)) (node (lf 127008023060679) (lf 1117015860944044076) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644005) (lf 1022435872199081998) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171471) (lf 3342663) (lf 87971265249306) (lf 1171471)) (node (lf 7010555477762724118670) (lf 1035947767908483077) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 1144027567130001460) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133264657432618) (lf 1022420481854636088) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 3506547) (lf 8560118002699601379364) (lf 1237015)) (node (lf 9002857885867424759956) (lf 95663149137948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8855446076609906933904) (lf 8265069198701746569292) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 6051252709085342334988) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 270363) (lf 5637505031) (lf 990906279982137406) (lf 270363)) (node (lf 12685107381) (lf 1135030259721961500) (lf 12685107381) (lf 12685107381)) (node (lf 9150593986187843141784) (lf 1144037465016500310) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496542763149099064) (lf 7010456380421731205134) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 79791760605869320014184452) (lf 3260709) (lf 8560136008302017871892) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 1080976068271767557) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 837765193840148526) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 120956211978260) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473615) (lf 3490133) (lf 990906277566218266) (lf 3288473615)) (node (lf 11879702673) (lf 1080989262411497479) (lf 11879702673) (lf 11879702673)) (node (lf 7449747535) (lf 8855446060660679245876) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 13154345028) (lf 1941613) (lf 1941613))) (node (node (lf 5973155865) (lf 3539325) (lf 96768163708966) (lf 5973155865)) (node (lf 104465954029718) (lf 1008905279020367900) (lf 104465954029718) (lf 104465954029718)) (node (lf 12544308436063486623812) (lf 9150611993433217990732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974899) (lf 7010555458514021908492) (lf 974899) (lf 974899))) (node (node (lf 516111) (lf 837765192095219717) (lf 8560226107782356140102) (lf 516111)) (node (lf 12819341489) (lf 981880382318559276) (lf 12819341489) (lf 12819341489)) (node (lf 123160135155916) (lf 1144046261378089050) (lf 123160135155916) (lf 123160135155916)) (node (lf 2056411) (lf 8560117990604973473806) (lf 2056411) (lf 2056411)))) (node (node (node (lf 7379454317793767374980) (lf 3211569) (lf 127553281785876) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 139651801792519) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 8855446057362144362542) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 1022425977399590938) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027071633) (lf 3318163) (lf 7231952427191074488352) (lf 14027071633)) (node (lf 12148170899) (lf 139653412601863) (lf 12148170899) (lf 12148170899)) (node (lf 44535523156041) (lf 9150503897146556252218) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484301) (lf 2056412) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738724379) (lf 119852807454725) (lf 104465416306736) (lf 50031738724379)) (node (lf 12416622761) (lf 927853678659469340) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 1144034165944696910) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 7674728317161321299980) (lf 2007157) (lf 2007157))) (node (node (lf 11476967587) (lf 918833288956182580) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 981886979388424236) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 1144046262049177700) (lf 6510288977) (lf 6510288977)) (node (lf 9335178535360133824700) (lf 114358739402766) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 7010483405318030360596) (lf 1204359)) (node (lf 10846892702916925472774) (lf 927843783054671877) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8412634141899923931268) (lf 119852807913516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 972854491970469900) (lf 1892579) (lf 1892579))) (node (node (lf 42334217707533) (lf 3309885) (lf 990896381692985366) (lf 42334217707533)) (node (lf 91277957880799342247591950) (lf 1035945568885194757) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388872717) (lf 1144016572013559860) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 1044959919126413348) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190542357) (lf 3506539) (lf 118757993938976) (lf 46731190542357)) (node (lf 103915996995749) (lf 5637505052) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085573265) (lf 8412724206189379584058) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 18143888187405) (lf 98959536521221) (lf 104466221613116) (lf 18143888187405)) (node (lf 1548349) (lf 131948912214044) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297449857048) (lf 1080989262411497556) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7986798679) (lf 81373390077966) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1351813) (lf 3293463) (lf 990888684977258516) (lf 1351813)) (node (lf 3825541157) (lf 139650459451397) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 1117019159478976556) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229124) (lf 1022401787740766228) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 96216999387275) (lf 3457357) (lf 6936804518712649908250) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 139652607197191) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 1026919677798547508) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 15235219512) (lf 1941707) (lf 1941707))) (node (node (lf 14429659287) (lf 3424633) (lf 103365099356196) (lf 14429659287)) (node (lf 12819308723) (lf 1026916379263352860) (lf 12819308723) (lf 12819308723)) (node (lf 6107603027) (lf 1117004865827668044) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587536) (lf 7010483400919983849484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 4228128783) (lf 125351036813317) (lf 127556100358206) (lf 4228128783)) (node (lf 138551150198964) (lf 1117018059967332380) (lf 138551150198964) (lf 138551150198964)) (node (lf 121510733439131) (lf 1144046261109653590) (lf 121510733439131) (lf 121510733439131)) (node (lf 136904835801273) (lf 6493974567954688507918) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1384583) (lf 3227943) (lf 990896381558767636) (lf 1384583)) (node (lf 3154485291) (lf 139651667558405) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 8265060175009817395246) (lf 7047159881) (lf 7047159881)) (node (lf 1071984270166999238) (lf 1022407285433204758) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5435957261) (lf 3211609) (lf 1044956070164627482) (lf 5435957261)) (node (lf 16174686353) (lf 1135032458745249797) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300615) (lf 9298185932829023305780) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 1044959921408114758) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877015) (lf 9060057116) (lf 103365233573926) (lf 14563877015)) (node (lf 1405154423310975000) (lf 1135006070465789980) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12544308434414017740820) (lf 1144046260438564940) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 111830139851395718072385586) (lf 8560081960708442816524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6509830173) (lf 963865986829303854) (lf 127556637229126) (lf 6509830173)) (node (lf 12819243169) (lf 837768490630152236) (lf 12819243169) (lf 12819243169)) (node (lf 6510305367) (lf 8855464099248444571744) (lf 6510305367) (lf 6510305367)) (node (lf 14020088513050675347516) (lf 990895281644470286) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2885787659) (lf 3375413) (lf 7969687076654419230742) (lf 2885787659)) (node (lf 33538393350157) (lf 119855693643860) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214667) (lf 8855464071760653877294) (lf 5302214667) (lf 5302214667)) (node (lf 136904835916005) (lf 1044959918455324698) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812111379) (lf 3490145) (lf 7231970441589584003104) (lf 1812111379)) (node (lf 12550824099) (lf 139654083944560) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192783) (lf 8265069188806141919290) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 6493893502061884063756) (lf 7584211023) (lf 7584211023))) (node (node (lf 50031738707987) (lf 125353251864604) (lf 107763951239216) (lf 50031738707987)) (node (lf 1531963) (lf 1080976068271767580) (lf 1531963) (lf 1531963)) (node (lf 972895731106496662) (lf 9150611994532729618510) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121131061) (lf 107761535320076) (lf 8121131061) (lf 8121131061))) (node (node (lf 1351717) (lf 981883680853491717) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1116994970222805036) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 1144046262183395430) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204511707326) (lf 127552879132686) (lf 140204511707326) (lf 140204511707326)))))))
set_option maxRecDepth 524288 in
private def p38383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c04221858325e94c0629080770b524bfe22284f2a5fb16b4978c52d00ed3b463b087c51da21db41e092fd25fe4bc403b52ff878203dc1f852fd87821db497dc04d009e0d6297cc78912672504499875ea5ef24e4470482b928e20aa97ac7d70faa376c6c485eb1b852c4e589876125db0dcc3e24b13a5da2fac5fd86970faa2c4c3eb8ddb0e7a1b3c36285ad0b4601dc6e180eb09de17ac6c452f39192208e4a48822a5e3057c1a952e582d24b6e07a807699bf0134027835498770ea41d289a097f71d8451ac3730f851da65f587690d8a1d849788a350d161d0439f863f0f86190412b80f9008201dc010825706f208425f5c6c50ec21a5439f846f0f8128d651a92db0fb230ec766837917d62fec64c4beb874a2faa61dc7d51bf92c9607b8076946b4bc496d87610f861a5c34a8a3495c307641f94a359d9a28d457083a1074a30ea51ac6c50fb228d451992e519be01da570c76d0d8a1d845f58337007a2c94570807725ae337e3a280f707e52c961d483ab16492fae5f58cdea5e34b6c3b687d90ec24bc43458ecd06fa1f147608165066e39741878cdf19322fae1d48beaa5e31d843e0816b0f852fee1d78bfaa5df14542ea52ed9dee4ba63eb85d8a5b71d841b987c50fae4b6c2d685d91ded4b6e3ea92db0ec20dcc3e186970d2a4b743eb8ae915ca1f1436292e925ae1d14975c5290bab175477b52e98faa2ba457286c50b5a4b7496b852d0e894b9e468855aa5cb28d451992d69037015c40d88e2a5c7015c28792dfa5be2062970c8e125bf24e446548559272215296ecae515d201da96dc6c50ec21a2c3a083e10f854b660768076831b05ac03b418b831a00940c552d785be0b7403b52d584c60ea41c252d38a8e100c22052d186b20d44085815d0285227644e88a311e51fee3ea87110ff5236e4a088da918f240446352cf81f201da921c7d102ee490a966c8a3113924564958914a597185448188bb0c620a0425552c9a452252a963d2890da94b164a788f8a58703ac06452c184d64a1a95fc4290c99481613587d9078e0ee490252bd8dde1fc295dc6eb0142489a95cc0a1082612a2937c2f924dd4ade24284c4a44711b403b47f38fb21fcc3fa876724454ad640d8056911b213449c888c912323dc44852b38cb61a7a409c81310cd4ac63878744923b247435b52af8e161fe2956c5cf0fe61d942e147e38f9a1f8a948c7d90ee60bfc18092910b95202e405894ca55713ec39552a98fb209ac1e38398a54f09ac36a52a5a51e1b52474c95911d148963ec8185092a48943ec8271030a0e6a951c06f00e607a28ffc43f17b123fe386873e8fff1c2c3ff480f901e23fa2d9c7d923fd16be2d780730b654a863ec83d30ff94a7e3ec83d310014a76248848d0061195630b8654a537187c389843f0cc533163c18cc4a533187c3118230922f204c48b86b6a52f1f9435b894b12b2245a94ac8c1120221b2478c80f11e123ae4a788eaa52702440c19291892600c2909c7d905f2484a947c48b090e00c2946c02d03114a2e333864ea51318843118030a50f0f14942c7d905f20e72941c953117f24ac45f52818ba61bdc3fa527f8dbe13ec23b80a1094d49f6394927b929a253c49252798c3a1e4c3798640a4ef4424830819f1ee949d613582bc90eb02ec1514811902221d2489c9411225246648c86b6a4e702ec14f52718d6e23bc495891ca4df1b243629212a4db1b6c3eec7cd0fb949ae4748959129521ce4958872a4d30d8c02b888f1037248c40d526785fa1dd40878352a4cb0fec221433d807e09240fa821486670ccc3b3833ca4c7151c2e252618212041c3ba525f85e60e5292ec2f106a5496e01e87910269197630f865d0da944560fa821304221e5c19b511383ea084a886c05108021214220510ba216113c226910ca217444c22a910aa21f496c88a844d221d496e22984592215496624286d4825b0414096525784860d7a92ac10502c604b2929c4890da94946028846700ed493e8918725223549361c58186815b00ec056524b87ba0f9c8bb48539292214a000c00d000a000402b842b102a22be4a388ae879f1f541e752498a4601da923c813248b252c3f243cf8e320f3c3fd5243870e1d742de40af81e202ba920c209075a203291fc7d30de61e4c3f8523d86f648ee1be8076a47311c403b46a78d4e1f944a58813112624bc1c086b30ebd1a9e35386ab0ebe0e0491bc9331282225a91ac103026548363eb920c901b104c3c380a10c2a18c4483880d246721a445e920324631ad4254522f80d616c2916c8c10d6e203c48f522b8e3613ca8fdc5470fae47ec2e58493088548a64ac88928a6b0bec1b7822506a114be297806f0a69489e27c8477094d48963b985caa3e347c42e552038dd6480a8fec6150f121b948fe52238d820e52910c2f30675487e30e863ea43b1f5c24485c8a4370eb41049219824640b290bc46b0f81485617c8774a4270f141ca52118fa61fca907c7d70a8e483624785c2a4171f5c8fd52098f0a1ba41d787dea40f1f64902c2f9072922564a78894a4070284145520185ca0e028ffc2f904d60e528fec2090c6147ee24785470b9524664a78918a3f31de437387dea3ef0fec230878f084147d63e7817d070947ce05081aaa3e315342a7803097b3187c38a822f0cc51a6e132826317b11a6634c80750d35) (ReplayFast.packedGroup 6 0x4c209ac03d0269190630e86408c8b187432246618c3e198232fc61f0cbd084601f8210843300fc10c4215807e085210bc03f042d107e020841e883b010420e44238082108a210c041084110960208424872b1f641ca43978fb20e5a1ccc7d907310e6e3ec839aa4131f3490446438c3a190a323c61d0c8d1fde3e987f68feb1f4c3fa47f18fa61fc23f7c7d30fdd137e02584dea6571f3499547698dda1da294cc04f253147de02091f6a68b09fc13d8f529007200c009534381ca113c2ea5341818e022c04686d4a67f015c092882f102d4cf67ff81b321c5462e8c591850f5645aa99dc4450c42100c3ba53398d9a09c41378775266f15242a5803089bf03b427093328803137c2008442a66b1d8c3e05333811a0322998c26b07a20af2997c78f0d161f02996c6e504120a12995c7cf1bb54c7e98f932780a216028b0cfe7052a458231fc78f242e18fa7bdc13f1ef54bfe014849125fd4c7e2c0857d0806110a0b6c7bb0f7205b298ccf7320be067c88352c588ca11ac2024ed18b563b42923c193033e3cc2892c15f02ba1f12867c70d090a13ba7bdc5a90b0130ee97d802b021608c41ac43758d2e0dd43e14a33882628ca589d0b5212207147e54a33a0c6433c0cc8f7a93e71c3428a8744934f1c3429087448a371c3434a851b0e7d01663f2805891271f34923405980b20054031806511260b643878745134e0dcc1e58a32934f0b64387826b078e0af41b983f103d2147406448938fca02bc44987ff142e2c4c98f89a713e528ce1df83ea93e70dcc1df9318929b17fc962894c91272c4c98f8893134f30ec4f983af134d224e98f932711260f3450b49d9829e49a2449c3c10f9a01043b489d913c628cc900889312b2252c90449d987821f3489289d905ca098c1c09329912625649225125841200540318059018e0dcc00c803f00ce449489f823107ae4c2a892c03f1f9e4c641eb9125052a44c2409c81311254c9e1e0931f0f9a01043b4932713aa281c4f986e10f0209944b38171248e0e12993c3c1263e1e143e680410ed2266c4d389c124021b8492353258eca15d43e2531f80b2019c00c80690036019498f53238c2a240c43f862b062a19941ad87c2a48b1e0437087cd24894c863c086e10fbf1f343ef531f86e60be41e28bfb06a64a6411886810e121cfc3e4865f0aee16c428e8440a63b220c435c92b10d54c6e3b387c2a63300f401f9317a27e4164188918ea62b00ec0208525099d4c4e386851d09e11f863e687e0a40309949005311a0563d2c0cc90b6a61f082489f530d8e1a14743a2530b8d024c263848740a60f053c1239268918b24ac46252ef9e5a3cf40cc90b09e5b064c0cf8f2ca48f491c44952df8ae61dd291dc2d9079648de1b983f09ddb0c54484c9091256220a760c907128221a23f2c7910fc93a8e36487449d3721cc44c4e6da46e1d7a3f2c03d007e0bc43f2487192b221c2725c2091d2938a611a8eac9c331c3428e873e97f70dcc1e2835097d7145439f4b13815e4abc58749df8e1219824d0c5a30f811f2e38782d90e811da630e878f0d1618fa057c0af17f61f543b4873d139e00ec01f87ca91c324ac48447cb9d6a3a8c13e8e288ed302bc01d804117f619943b487d50d9e13245878a970faa1f2c53047e586e60ce23e5c7810dc200f401d803f008218543e5876d0ec2104c3148e191c963a6c483894112a21f941cf828106260cec4d048199272206402b45d58a1a167e96f8056815f02bc3b08beb17f61a5c36285d50e8a1da458989df25b61a0433286250f961db438f87a31dda3a3c071859f0f7e3b040a982df00ee16a40af81651cda3974022803511c23b8c2278ed904323a8c11f92689de70cf41aa4ed98f021b8430a8339066e07fc1cf862b0fbe3abe483894112a12386222802f05b21db411883548b3f3bb43b092db1d1e038c3d187c51de6116c0aa85fd0a1a232c49c88e10b3e16742b18eaf088a00b41fd8ed90aaa39740b1812e9d5f159c77140af8ec22fac5fd86970d8a17543a289df25b61a0438f87a309a23bb474780e325de1f1477981550bfa02bc2238eaf01d648ea057ceed1de6116c268876b0ac6167447089391196143c0578eaf0afe03ac0ae8076815f1264221926500523b6424f80af1c514bbe77692ef0b5201dc07584d91c794bbe77684d1088e134c77142a9855208c296dd2e514d61f1241cc94710713b462d6807694d7059c96d49df8d8a1b3c025805109da4bbc3df89df1d5e29aa498c94f12621d7a757ceed1dc6135471e4a6b8ed60134028857f14d63bcc2b68ee293bf013473645d597f62fac2ea87611da21f1439e869724763bcc75a876b0da21b14026804b009e01447368e3d1d5e0aec771857f052a15b44ef530591be20be4a4882e8bab14b429485d4a6072fc4980c3a518054bf602b80a31046205a975c84d03c517563eb85d49da31f5c768852d25d54bd60a992689da31efc34b8ed125de4bf2768c7d70baa145476892ef809e01343b683549da301dc2d487d51da24bbc2ef85e11ae54bbe6be85eb1b6d3b463eb87d51b961f5c3ea8db50bca35da589cbfb0d021a5c5f586c516261d141b98ed107961d843e2876d0faa1f5c66f92fd191a4c0407680770b524bbc97a53018ec21f14768876d19be4c047578e3d052a3ad2980c76b0d9e1b141a78231005e)) (q (ReplayFast.packedGroup 6 0x5f41c353ff84120c529fec4130c614fee179933924bd4fe61c68774a7ef4a7436a4811817611dc15188110d6d4fd62d193eca7e7144c24293b98e264ee29f8c797243d4fa61e393e8a7271e149c953ef8b12155a9f6c79106f21f125fdc70717f54fae1388398a7d309ac9db53e781761c1c1504da98ef21e0c6d453e590f6252a9f1c07500e216e2570c2c306b62b829f0c0ef09914f7e036807103d14b1e35c880099cb1d9c40086c90729310e67283b1075a310a672cce507662fb21c9c18503060e4c96353dd80d614e29edc17107054f661798336a7af0e2c0c553d5905e20529e9c6f508414f461728386a79f098c1c253cd8e361b529e5c53d0aad4f2617987748a17167c28553c78dc21e043ee53c58116033a9e1c08501594b4624492d0a783144c2e6860ea77f127c9dec955277721240d553b9887e13a29dbc3b724bd4ed63ba93b387fe10729d8c7110ff14ebe3c58932a75b238431453ab8cca16143d653a983f208429d3c1230762157c3ef93a591ae25529d1c6f90da94e86209855709424e7e45f88d4a73b05c49a053698ba64da29cdc4730cbd4e66331865f049e1a8a9cbc1b121414e562a384350b4215ea9c9c3b10fbd4e463c1934e914310544508056a71f1bcc3c987eea71b24ec276538b88e6476a31fc6910c7d4e2637a841b243d4dae379936aa70f022406353858f1a4ab423987c4a707202c49e529788ee4a5a9c0c5470b954dfe3bd86690f5d4df60b18130a6f708244a453798112033a9bbd261026121e688f87ab21f50b3e40b8879059d4dd633491158dc644529b9d26b0fbd4dc637487dea6df1e4419b536d827220e4403536b8f26487a9b4c6f70fdd4d9e04492c2a6cb022406453638d7e1fba9b0c10b030d4d7e38d85130ba6121437b84ef0996031406180aca6bb180c3e4535b8a261214274535985ae0b4c03b53578e3220028f9c1df23e54d5631493538aae4d4646b890aa69f1b9c3ee534d8dee17443f7534184ca4d029a5c3b9247d4d0e24785cf0b854d061d587df26474b241c252ff81da033297dc6f70fe14b5607b81e8a5a317342e152978f9a09941d59296a5973f340dd8fb0a4d3090c93452bf84a20862956c78d0f85493612c869ca48722e447652018efa164c3d642d1902e21e416851fb8cca18a28f8c5470b85445620986289e5b162c3d64ed98e2e1fe261dc0eb01992fee12f88e689d71b1c2754a6b87f611124acc803100d253e2c487ac92931e24991494780924d0a4a0c7cd1db124fe37292ca8d4f1f34353493b80964d0249cc01d25fd24de17e8c3a926b11e4921492fa5f64b42495c7d723e124a601f91148c7f187431f49238f3e4afa490c7d72559247e02891fa901b1bac406491d83423cb248dc7d124010aa602782a8921f095c535490785f22fea482c7d125a92406041924c8ca7185c32946518c2e19421c2c7d1070918a630a8628824b00d4092464d8c2e1932105c0370415105e01c8416882b00e420a40a78066029a051c0330145029601980a4815300cc0544139808a04e2094c035025102f602180bc8443011c110421f808e087a095c0350255088e0238222824f00d4093442d809210b2217c049085d10ae024842a88630124218464f8c2e193a421c94f108523de4a7890490f7256443d481f92b2207a0f9c95903e523364ac890e8027248c00948619246218242bc92310ad209e4918826916b248c46648b3924622d2402c939100922ae49c88aa90bf24e442f483d927220f2418c9391061228e49c88b2910f228c443486f914621ba425c8a310950fe648083f891af240446b48c192022302424c9011091239e495891c91a724ac49448cf928224fa440c941110122e64a088d2915b250448348a1914222b245bc8a111cd22a645088ce914f228445b47a191ee1e82177c8f705dd227e47b889e90f323dc43c486391ee218a42cc8f710b120764a4881c914b25244544267928e099a401c9471005216e4a3885a8f4324ec3d0475f926e1d7a43ec9350ebd21ee497875e8d6f248435b4865923e1ada427c91b0d6d120e45c848287f3229c1fc481f914a0fe2177c87d05dd207643d82ee84cf219413341f3909e07ca02bc81f00ad205e40e8056902b205c02b4807902a015a009c807002520264048012900b2014009528b8dfa185c94543818fa20e021c4c7d107110e0e3e88382870f1f441c351f98f9a47e22dec7cf0b7918ae30a862a8c5f1854317462d8c2a18b2318c6150c614906375924088030144200533380964cca962c62125894b0e02592c293bf187c4ef50cf8a2a433a4f9c6f113e54c563789314815f1f4c05752d380a24b4a3ffc7d50ffd4af63e992bca55f1f54957534981e202b2932c05124c94a063e99280a4c71f5c931525f8fb2497a889c2492225495601e9254825b00f40965347810602b2118c04f04611116028844488930144224444380a2110a220c0510881111e02884468ffb1f543fe47f98faa1fe2400c7d51001084e01f82128b8f1f5c2e345c58fae17121cec7d90739172e3eb85ca8b871f5c2e145c98fae1722059c03b016507f631181fc880b18842024133807a04ca097c03d025d032e02580ca819f012c06746638c3e198a91ac03d2469050e0268142819b012c06640c78096031a064c04b019102c601d80b0816b00ec05a4131807a) (q (ReplayFast.packedGroup 6 0x28c41188768fd3543c3d6462f8fd218bc59887e70c5e2cc459a8793167e2cdc3f492811666104c3718795165e1d9c5a385cf167614fc23c8b390c62240c47485bd02de0e5c1e98b489673082458a47e7a84e1fd2317cb350f2a2cbc3f3862f07422c523f3cb350f2a2cbc17287d10f262cfc59b87e925022ccc20986e30f1a2d14a958615168e1f9c2e78b3b0a7e11e443d89030c5219cca9b8b428c5f2cd43ca8b2f05ca1e4c59f8b370fd24a0459984130f1a2d14a9586150eca2d1c3fa86ef162a2d0c13182090ce65504481862e8fd32cd43c98b3f0c2a1e345a28795165e2cdc3b28b47073e1fac3f4952b07722ce458a8b310dca098c10495411206219c31582850cca19cc33482c316864c245a055418fa22d1c914887b070e14fc0b785c5167554fe4678926aa6f19945a386150dc6104c334887d168222fc38484a109ea1cfa98fc67d0e121cfa59acb35263d54d62d28610966b2cd45a2936916662d1c36e9537247e484459f85cf0ce62cdc59d841308f254d43145537a6d22ccc36e8b35168a54ac5a3839f2a6e1afc37987ed162a2cfc33983b91662098c1de8b2f05ca0824a9f862b0a76240c914838702de1724a008b3aaa7f1f4430a82e5041221f4470862aaa571e6ca955539922e219aa9bcb3526d22ccc36e87ef0b9e2cec3e78b370a7e11e4a958b1516722d143cd8b472a6e098c1dc8b30aa6f185c37e952591ce21f259cc3bd07722cbc1728b30966b4da45998b372a4a173c59d8b3908262cd259cd369166654942e78b3b16721b8c59a4b3996724c7e5a192af16912ce69b48b332a4a173c59d95372a722cd659f8b351672168c98f8b48aa7b4ecc20e83fb0af54c7e3e0867f0d221f1476c87fd068a4c7aa9dd3b50c8d2cd62f58b34aa732d1c31486672a5754ac5a0553788f254d648588c1094213ec59acb351db22d22a99c8e111dd54c61f387c4aa5f18a4250952d9182242aa95d3b11691485e212846d242d54969b487ef24221b5c37983bd166e2ccc59f8413162a2d1c59782090c62242c46b95250b0a168c9e58b38aa53095410c55258f825494a93c46d084954963e087c504b608648a25523a6fa1f12a8fc35b0b0a1f12a8ec7d529692d1e5a38b3f0f0e2cda5a3cb472a3a2cba5a3d51f168e1bcca8f940b168d54861318380aa3f1e0c59b551d8f162cdaa8dc6f7281554661318b14a56f144c95b551785e6488419a8163025d545647b8924aa2719cc315950f0f5d54463398628aa1f23dc49e53ada75a250a496c86f125954363338628aa170db492e55098f0a0e943ef53fb8fb24feaa83c7830fb95416a7f815f028615d41a594fcaa071a5c02c8076aa0314bc29c80ed09e553fe086810f29fb1ee43ba413d8056009409e9482a9f74984a6f54f98622082aa7bc44508824434a3154f5821e04343ba54f38102039c05654f18e2a0ae2a77c02701d208ac06354ed830e4fa406354eb82be15dc0a154e981fa04a2a73c6b90d8e1322267c4cf0d7e131aa72c2ff04de0e6aa71c12529c30d7c4488834a9bf058409752598842107437a9258a9bb00cc06f8806a9b71b0436984caa9b300ac0138186a9af11c429c94d58e6e1cc436a54d38f7e5314a68c6ed0d3d13c6300874489d713ac27854cf81f214e2a66c4bf0a71532e0798536a9931ae436384caa15715bc85554c780ea01b429b44178cce105aa62c7bf0d4149f636d927ca987114c40c54c185e20d42a5fc715045e1982a5ec7950fed130625884c10da952ee465883d907a04e2a5cc1110ee952de07e8126a96b0bc43ba54b383f20852a58c6390d4552be2b185b0a95b041409754ab86821dd2a54c34d0ee9529e31c8420a94b12dc20e54a3810602c2a50c08f0311527e2d7868b0a71527617e8030817b01ec05e549b8102039c06454998ee20d52a4bc0f3016149f693e87dca92b094c10952238082488aa49c45b0bfa038c2ea54918c721092a47c5470af952367578628a917116c773422183d60882a44cdeb0cd23782a43d48519d21e2c6d654858efa1dfc6635483a66e15f29d3c785274d52063b9857c94d71184535547f83d6082aa3ece5906263a7a90ac7d9242951ee0b28134a8f305a42d8806f03d151de0da81aca8eb02840d7547388ee2fea100c2e704020c62a38c301073551be2c3812328db14f42ad546b81de02d2a34c0e90199519e3899465845a198aa31c7130da951860418188a8bf191c0ff9202a8bb02240c4545b845e24baa2cc1c51f89515e4408316a8ab1e541dd82f30fe21b041cd545382460c5aa28c3b92899513e3bc87e0a89b0be41e28396a8970ecca24c78326e150ce17c83d328664a7a9fec6e327f9511e4138832a88b11e425454438246157aa20c8e9108150fe3c687c0a87b08bc1ac543b8dce1f8aa1cc10b028550de49b8231004e0622a1ac25f27cd4dbe1b6936ea8671b241ce543184ca47d2a17c0a1035950b60ff84070c8d50ae1728263280150a61dc94278d82484aa12c713087e197aa11c4730d4550860918bcaa83f08243c4862aa83b0e9448d536f85e24dbaa0dc3c506ce0edc1f654198f061f82a0bc78f0c8d50563ca87f099cb0f241dc8ce5258e1fc2a09c35b06a550461b9878d0f89503e3cd8932a81b03d40f4540b8f2a0ef43f8540985f608c2a03c6ab070d5016178836d0669500e3cb8774a803) (ReplayFast.packedGroup 6 0x52daaf4d5e909a657c2b18d2b511c61672886c4eb14d6580c886871309dd58be20e960307fa13a2b16c6ed0c8152e608994b8ac5701ec06980a4ac531bd432055fd87ee57f2b13c1eb043d589601c84552569588e00f801702ca11bc03b562188ca01dab0fc049168d587623184e50881586e21888a700ad1cde39b86a2ab8b0c44ae256198c06585e0b485b8ac2b0c0c1af56138cb208c438786a0ac230094056560f88da1082b06c4670889582e0779609898602c2b03c16b0f7e11cc2da560581de02c2a01c2f12805580e1fd84610839580606f849f014957fe03e80a4abe3232c46488a3104657c4afec44f085557ee12d8076abf353d40a1434b86961dd2afbc465088157d604080e7016157ce0818142867f0cfc3ba55f1801a0292ae1c1052b85530e02494c2abdf005c00f8076abdb005400e8076863b0c7409755eba4c204baaf4c44f09a61422af3c06b00de16e2af2c46f01ee14c2af1c3fd083d5786098831da4b6498210ac31d0429577e12d869eabbb147c76855db810a021c36a483d81fa20f2aecc639083d529e23694a6aaf30924abc55b9806a56e2aebc15f2871575601d80ef00ed574e27084e70da9574622683f70856105445288b0ab9f0ffc21142b18dda3862153c2a705621b52258c0f30962021c05855cd81fe0c4409240a784fa029a146c07100e6196c350428385061aac14654b188da52c2ae5c0472b93205cae3c89106bd4c1609393050b31571611f835eab870594097522f80de48baae0c231004e031a459c25b04a61902001c8b3256a000c21555bf8de2133291cc0f92471529623494a4923b247478581971e253ade04492889c9339247498eb70626391aadec0d51c6936763368d9c9d230c3c0a781249ab7199c6ad4e299d2238a474f55bb82aa053472955b9a56a20cc09355b781ce020406355b5804a04baad9c07d014556c60b285b8ab5f04bc19b55ad88d61082ad4d5a9066d56ae3b895a986a6569e0ac8103025d3926ad38e49061a390aad3c30f06223a52748c24104763a4274cc039006e3a62ad2c0db01c63872ad1c4c3084556861948e409d5b3b9c2fe8eee9d4b3a9475882371d593a96122823b1d49567e2fd85f91dc956760b584650b71566e4738899070d2f2677c861d0c3e2f22accc1610269565e0d495959092226a6d2cda10cce3692ac6c10502652f265e4958d177719b43398bbaaafb04b402e957c9c8318743118e40ab2748a443f4e6f9ce639bc1888e3e85a303841684e638092011473155919df23bc43d58ebeab1f11cc34f558d8c3a187c5e1cbc30cd22ef2ac5c3870d6a16f2ac4c61d0c46095410a53558dc6104c9aa55878c3a1884210496792ce25ac03b496192c2258c03b5585896e560e234841e99bf1dc466f557d807a55f25e4c61d0c3e2f165df8bc90cce2f12ac0c163026955fe30e861f00c2017c34e54cd81e65332744d24d25593906129821485d33a2474283111c81046608c82e9062d55f6082808325114ace30e861f24af01cc038869c9c7703e429b4add8f261fda549c46715b90cc602283311f61206e40d85989427205c448925688071ae436082bc869b0c440988f9e8663011c7e880491fe60d341a38fd908061e443cb89fd1ff6284c23384611ffe0cc47f74a138f2e1e440238fd100923fcc5048fef15ba3ffc198c7ab14262a4c7e7855506623e7a4fec15f0aee18f623285b48807011c7e883471fb20d340248ff3246a3e7c31e8ffb02be15dc23285b523ee1e3c3dc8fef067a100c7ff463da46a3e7c0238fd1068e3f641a680491fe627f42aa8fef08c218f24fec0471fa227f41888fcf067a18dc3c78fff0f562a4a31ed2351f3e0d340248ff323ee0fec50486350c7a3ffa56ec24f2565284e3d5862715b928261fd84208c7b0d340238fd1068e3f643d58a93142615541888fef1f9e18f421044039f9e0c443138a08869b011c7e880491fe638f4201815f0aee11942da804d069a0d1c3e1865b26752c2624784ee8af315e43ba4403808e3f440248ff31c7a38ec20185792951100e7fd80471fa201247f984030cb655f47ff834f068e1fec7ec87ab1611100e0238fd100923fcc71e8e3b08060d3c1a392670285100e0398445080652a2abec65b0f8155ee7cf83111fb155e60fa8210aaef0be41a9439585fe09bc1ca55758c8e095490f5573a1723d340cc902caa231deca88557181ee03e41f7556f81e203e426453e181ee4f82ab6c6f10a5255ae07784caaad303a49c355678e761cd436a5565891217342e352918ee64a42ab1c6d304de09c44955561878a0fc2aafc74707ce1f22aaed23d00ee1a5c3e45557882654ba200c5a32aae14b4295923d0f8a1f243b28681080215eaaabc6c70d7e18443a2873f03ca555aaadc4850a2a4ee2aacc7090d021cfaa0ac3bb2829555e34a92d68e934b5c3a3c7490d721d1aaaac6f10a4a1cfa491c6171245554e0ad8142aaa31f74aa7d3830f595536326954b8f5a552621385850af5551e3c6934caa7f54fc3935545884e13d427443d396920f4c3fe8b48aa871c5c4005541919a252aa9bc6c70ff154ae4a988d30e4d4a7e38b929ea523172c24a9290a84f151c2bd52eb887e15ea5a3c81925d52d1633987ac9687020c1cc4b418772484a59cc22d00612cd611883509667123c2744877aa1e18aa166c0dd059a)))) (q (q (ReplayFast.packedGroup 6 0x151c3ba576d8e06245abb5c02f08325b72bb4c16f070d253e3be894eaecf16f435a8384adfb1df4b7e53ef8a7a4fbabb2c6ff2e8d5d8e35a8386aec31c6c24786d4aebf104ca88575d8106063abadc421099d5d661178350aeaf05dcb8c5755845e0d52b6cd4bf2db22f6287fd0ff033e413aba9c8e92452562aba8c71b09d1253e3ce894eae9f24b4395574d80e65d2e03886a2ae9321ac144503da07a5c2c7895441ae3251040d6574789f61c9aba2c6ff0ce61b6420984fb2a225456a8a8726ae87560482a56a7ad4e5c62ba0c42709b95cfe0cc855eae7b1e7c499573b84360d6c1a8484f915a213a1c4c53f0e0209943e886dd2e3249c43a9875b07115ce62c4855a87131f4447688f312664b343598388ae6f11ac20e527188f249c2b8dc4852e355cd629f817d08f25abc8fa5733805200b40c3573183823f4ab97c46d08395cb624284caae571d6c47352538de2494ab94c0a10dd60a22938d2712e315c9e82a8f6d033e4402b92c5891b855c8e37588e6a11f423c0e98fc8ae430694880494789a6251a7e0cfcb03a642427d3c1bd03823e9a7d2cfa5210a074c7e04fa5837a07047d2571f82c652b2955c6ff25555c763368728ae37144c2775291aac64a441cd4e018ce63802a99c787082654ccb8cc53f2e29544e36c9512ae2f06840d18f1cae2b11e42de5713abb602c2b88d6bf03115c3ea8a8728ae1b21ec4815533aa6618c2b85c0f101695c2635c86c709890ff61fe8422ae0f1bdc95b57058f0e1b64339853f082611e431495330b795c0e38087288b670f442d956e3adba5b8c20e528d80524a32b80d5db26915bfe02b88a90a115bf63ce85890f6109361268230a73716d431e939aadf703cc9a356f985720adc38d9364a71b1b2436686d327195bde0af8142adeb08bca7856f38cda37c2b78c0910106132ab77c53f0b795bb6b01921f08ce55d2a10d42119cd5bae15c92c305815ba617f96bd07395b9e11582b6aaeb55d4350921eadcb16d40af816b06ad5b8eb6e807508da084432056e18dbe0a22498c7cf0a7e24c2b6fd56325220e72b6ec6472aea0842b6dc2f92582151c0c2854d125e08ac01854958de21c3424290cf09d253cc50484c88d6f11e435b88e7259a23bc49a54558f2a5154b5e9494ad2f3dc486395af810602caa8bc5d32d2d52561799517020a4884a4a8336aa2f0bcca8b821300e2094cad756d984b6119c35156d782ba050ab6ac22f297e0d44332835b0f5d5b4e135925e819f4de4067808b07355b46134822b03f95b3e5d08d3f0142309ab66c2c30e8d5b2e37087810c555b2624a8030ad8f08b40fe56c58a9a124c2e152498a4e4922b61c70d09dd566e3e8959aad83097c99656bf8a8e4b42b5ec02700560622b5dc7011b554b1e96387f492431fd435f8920aa730b1412f953905115ae605083ad1e992d0e059808516855ade1d7825f058a4824b5ad32d2d2b21bc4ab52f18a564bc2b1dd509259250729edc2e507464f6aa90c2e5074254826cec6731b3920463838810ac270964b4a483d828e20f2a81c6952a05527e239949e87271f641c955e981be57a2001c0490005538e0a794e2a9270554a4953398fb24ce299dc05126754f2e3c193ca827b019409e4929849224a2592c04d164957360a795cc814f037405354038c3a500aa7cc24f2c25534e249963aa98b08fca7c537f88e6534a40fc25b2989186e3cd937e8c33186440f41f38c3607cab44c46b0b690fe630c83f8abe7119cb44421584a608520acc1592be552c612a94b0abb311b4aec55e58c0e5792a3fc23528fd544636c9510a9830db4a6049238e06248a98fc6ed263d02f606980bcad27094410942a984960aa2598c3d31661039e0739692ad670584a56433180860cc2504c46114115ac62359586815f1af4057526588c24992889c03f222559be17b966ead5f226c47885bca60b054498256ad84360d42b55d2cd12ae1f829c4c68d27115aa6b01865ead4f22741c356a58d165a8e3c78a34ad4312fc3a2425788e616e20c6c25703195a7e1288210ad3b09643515629883a58a4210569b88b60394403569981e602d2b4bc6f70fed5a5696b86a0ad270204a4d96918e36031ab47d3652d1b1c6c9c353f184224fc4109568b8f1e190259cc04f16715a2632d8442ad0f1afc27756858b461602b41c71b09d952462369490ad0358440974415807222ac40c8009082959fe0789346acfb03ac9c3567b8d921b4c279567981e612fca51562382ca588c097567787fa107291cc259247159d6048808f0da959ce07c82590e7a0b82b38c0f70a7159be17a8030acdb1c34242966b8de21b52b34c92b2ccf060c01856658dce11e42504b2582b62c929e4c7d92791598e3788485219e5986153965f81d624eab2ec4770941596e3aa8556acb31e349b456578eca1f12b2ac581264a15eab29c6210c3e1dbc2bd965188c6110a15fc2bf1ae617bc6da42bf8be217b46bb42b7857e1b2415b42a18e020a82b27c6170dfa245a56ec6f315b9593634087c8ac97056c0a1854f0b8559261e687fcac8f4f4c26544c7898e132c37a8a08ac8b254c4708630ac870be41e29634aa1b1b64a8656418c4218740398420ac7f03a49b2563d86ce4972b1dc029005a15340c385c8ac731d9c1a9563781de4d1ab1ac37306a558ce05684ceabe31c2432f54b7828e) (q (ReplayFast.packedGroup 6 0x5ea6b2f84ecadab19f43a056c98e0e11dc48b554b83b20fc2a3bc3a925925122736c17d23ea226c96688f112ae39b2a01c47d2f514eae0b981ac9cdb1f7c35496ee812f592404b8dec8d6314fc091877d05ca05dc1d1875f0b7a1ad43588e6d070d025e04b83c50efa592404b83c11a4a2ee41e583ab308a31ec4a5826502e248a41c2527382461972563c22b06a11cc63b9949d0926172a32ec9511172156a241c41908090806b6296c90b85026ea1293ab25d5025eb24877d0136349461c8bb92896254445c80971b6e14f42c4855b0246612466d4097ac92026c6928bb91872512c4aa884912a222041d982f90efa612466d81232806025c1ad958107c20f8c18d906120861cc48154097b09a592404d8d2505f22ee461c83b328962554424984919b6048ca01895111021df41008547119e254c48a887311c2252c3748ac715961f5c2dd87cd06a60d44ad38141043655e432e83190412378430e90750bba126424486f51cae05bc1c781ad0daa025c13e82770df651dc3aa87590a82150caa58917100a31ec9398482a8ef048c45c87cd0efa156c9d3940f0b0a101c6f1857b0cb6190a72bc48927011cc613e94768cbb612417c83512af20d4c0a08bb918720ecca2589551092336c09194030a8e254445c894b0dd22b2456687d70f9a1df43d1875d0eae156c9d38e570b0a101c2ee8489270205bc0c2838f035a4a242bd8095242a1e6437a86430cba1b54264824f08ce1cc4350554b89120be45648acd0fae4b04b6a81851bc64a24c29979d1bc2379c37a92a6a8070e5c0b7958d0352070c826409bac921df4a018db717720eac3f0895112aa21243be853d0b1222e42ad811f15962b1c46796fd129e091c2ab845902460d7c44792b502e207740d5809b1871522612394e2a8071df4b248bb907561f844a5922912a2233c4a98915309a05c461c85470fae1e8c1318905070e0f0c171875705ca31ecb6a8cdb1bc60d9ca0183512912086caa58652aedb185cbb6584db09a0f14c2858538cd2507ac28d84d2c921764c288dca9caf0d4c1a895a72af2395c8249033060a21eac28cbb9309230e466d944b0766048c4aa884902e606a40e191bcb09f070c0d4584d8bb25924692818b2f864382c25c5b3072a08c2c24c2f9076e0d9c494d63d06a2569c49457bd80e20dbcbde559d8afa56742c1584787864d026eec6731bb9284e1218a128ebf0b943be88ed11e623c445c8881259a156c18b83870f521acc3af584587561f82c21c48923e161061d49448ad570e94b55583f92a24f1aa00d229280160f61e1963ab07703a4064583981ea60de12582e0b06b098c1e182c527cd50c61e19430b05f60bc654549d85f65272c19d1af23661eac8c75831aa4e10942348742b05f335c27d8caeb05b5a64b858744b0571bbc3f752c9a5922412c14c31f0ee9609e23484e8b04b35446f08bb92482336ac11c5dd241d60863eb854730410cee01f803d067560863ca94b4b03f05bc90556a98eba0e0290fc7090cfa5aa490f581daa4e1094234873eb037104cb9f5819a0ea47ac2aa91d2b02f43840c990748fef17443fb58158e1a14543a157f78a2a5f4cbfb58138c3a1e4c90a5811858627cac07cdcb0bde35f2b55d6ab123560367f081c122094a9e38792a6b01746bc8d2855520b1602623585b8b00f598c4f95805827e095ac01c18503064a22c00d6752f055ffe8909075033e3e22bfec79526995fee7f081d321355fe61c786d4afef1bc428a972cafeb1454bf9c48509915fc62348424afdf05f4b8c558b84365e72475c75d0ab5225647588952b153ca60d28f2891fb23f42ff574b84ae11ccba557ed88d61092916d22d2cb923f646988fc871305f41c457eb8f265fa63798646afcf164c3be975f0ce65f8c470875512861eb2bf2c041007e191aa9ec46d2a795f8e3be841326a65d7abf0c0e912755ce629e9738afbf5bac1159292afbb08ac15c57db8912132abecc8b90aad5d2612f974912a55f5e30b870308fa239a08ac1410a960452a07c617281d5f562c4894f2f62155a3d2c8b90f061f3430a9115082624cc3d28556afa753cc276457980a24cdc2bc8114afa3576c059573f929623a4b8c853f12a222e44a988bf2e7e5112be2d2292f895f3e3658774af9b117cb18572bae560e1abe5c1770b795f26639822f1ba95f1e389865eaf8b1acc3ad8380af8705f40b88baeaf83168ca4757bf8dea1322bdec14306a55eee3c796dcaf731d942e457b788265972bdac123142d5ece38d84eeaf631994203921eaf5f053c2ad57ad8b0a156abd5c47711cd4a5e3738707252d5ea638388e6aecf48a4474853f02ee5d9abd3c04f00a2198ab8ec6fd2e395e9637397a388f2129abd0c16f258119562b38654af3f07d4118579d8dfa19b43cd864eaf37140c06d872b2f331ab42535797807200cc25557958dea487abc9c0ff02495e4601a80390abd5e3e336879b0f5d5e3637a8642ae7b185cb9e578b8f3e5492930d26102655b4617d96d0af13123c2e3578791ae2212bc2c4fb2cb95e0ea5c8186af034d44318570f8f0e1b74b8791148e43104c3c3861508f21b7447088bf11ce445439084a0a80b1e44a02577f8dca18a2bbec79b0c995deeb948bceaef354b4a2257778aae5dd646b875eaee7185c38188e6925324a4199577182ee5d5c44e8384aedf) (ReplayFast.packedGroup 6 0x384bcd58eda73e12a2c75c61f0e125c043a154bd8dee52f2c74c995168d639e3ca83bd2421639602480450ae15ec645c88cf2f61638ec388cd0b1c314fc29e8db4b18b63149e358df8de65f92c6ec5d13085634620998d0b1b717a45ca58d98cfa190aacad59523e5635e4099202aa1f19a4320950f240163569519618b18b19a4c6258d38a8e123c90792eb0c024ee2a5ec3bd297948b623b922cb1a313e4b2e58cf80d614caa9fc6fd0cda54fac66c6ff09fe1c9ac65c6fd0e4d632613196a6b18f225c1c358c5a7064802a9fd53f2401630e25084f50c2163061328380a5571b7495558bf87f6107a9fbc70d27ed5eae37397aab17b123c2e558bba85a480ac5cc7d104c61b7c4734b458ef62d12c5bc3a716b162d628e861107e64c343a386bf27724dfe12d937eb1671dec371862ab16362c45f683a3164d62c61d083a716b924862e78920b1431494c5042bb8da60aeac57c6ef261962b62e78cbcb15705dcb8a58a9887e160a5f5c70d0de22faa9b1c5c50b8e1d949b158a7a0b240ac0cb81a32032528c78f58a58d7e1b1c3a058a3a776226ac50c6f11c3d627e0ce8f4ab13b1ca4393969b0f59626e2928746b133149430757778c2a104cbbb5435858a50d220cc6f5251e00c420c84c4af631df4bd85897875a097c1629728a6470eacc228171264562562ee85c2b12705ccb8c589184ca0e9c05082c50702204cb70588f81423da2bb4c4852ed1623608b8332afef097c16282869a3f2dacbfb8d1eb0cb61943f7588b82460e8c18b58898e1a601a449c89307015b5638496d48fd31df420987e8b10f220418a5885875a028478957398efa5ce2c41c06b05c14f9630a93e5278d620621c8404b0ff059c0f45457a8ae2542c3bc12330dd61d624485d10fee61963b285c2a43f1bbc3c9921eae47151c2e5926309121772b6ac6ed2da9556e2388530a6eb0994b6447e98ce61fa4a88525fab1a04cc180839687770eec92f86c12829414e23b97228c831df49ba40978c82025c1e283cd1a491d7e336864c812f190404b98770ffa414a04bd8790c82025cc3a955b024661945a08ce505f20ee4138826f15922b3461c933730261d7c6f058658c821ff4692555b992e339466d49258f2a0d9c1de95a88ebf0e5c1ca958d2059190632098650ebe61e4aad83cd1249556e32098790ebe61943fe89258f9e36dc66d879d0d61225616c89f28ebf61943209879112a0f343af4895b0ca1904c3c87fd0ebf05dc29f87cf19b60b941d186b1112a1d7c3cd89250bde5d5c2de8de31afa354435484750d5a50949dc955b0cca13d43938de68ebf05dc29f87cf02461d7ac3ec16103d161de04b9875877a0bc43ca83672b51619604b879505e261d43129864a92b1454a4a572b874e098c36f972aa0a7414c5dc47f38c3e1a6477c46418c82189404b87f330d659246928bb919b62d04a2883b9024609bcac6902d18711fce04b86410c4a61acb248bb919b6048c1d1877d0fe61b6433982e530de30e2c39c6d9058a507cbeacec126595ec629e97d4ac0b020cb02538185ca0c62809c8cf11721df42b097b10f59190604b86412026347c6728de0a02761cc04b901330f24e04b2490538f4616bc04b8cdb1a4a30e46db8123075a51441dc85892b1a414a9c0c6f30f2618743e99863269a4e02be2c3c530911906c3a86412c923782973c2c306b60fc2320d877073e025c37987930fa20dfc80987d30efa61e4c3e93812c9230e466d8d511b6e098c09182e50a7a16243ce855b0c824b9c46883c12f894e0630e85470eea0becb7184932e664e02c3ec09730f71e4c9a65879ac922ee2c3bd23f012d61d604b82f10f2a0d9c1de8337066a569cc39911306ae0f346f05873812e61c61de923ea027025c5d490131b8a61c468a8b41078a5144c2483b904de56346168ccb042e486ac38c7f32026371433986d91752025c3be8c2d074e61ac665812305ca61be104941f30db242418c586b85e21e54c32c367077a0cdc19a95a7304b444c1aa50139b96025c37987930c3a2ea43e98ce5079a0f3c68a940b18de332c091818b02e20f0c9309012afef2fe49208cf0aed31c3428a97f7141213123fbc6f70fed564e172826304120e1cac98318ad9b028420986e511c222fc435911509565ca433292b189ea5b32816c2171bbf08241d6902c8fe7377c312809730ca5da43f98de719ca34823f9d2af0dde3494a0a83c507724ac43f95769812e1df4c338625255e1bbc5dc940b19b6048c1d182e51872098c1049825063212242e8934d10fe1d9491497690b914ac62e898251871387e16c92b0928b56540d6464181421df42ad88d511b2235c435884b128a480cb9481af03fe0b0c0ec864107e219941ad87b29bbf025c6ef83bd0772619470f9867ac92379a70fc0970fa61e8c95786ef177237846928cdb271e1e4c3e8812305ca1744c3385af1b6e162470f98698f3a4b9a70fcc391772354405086171c3e378c384982cb0cf30e45dc8d510142187469285470eea0bf417d81332dc600a4059818702e23c2ac32cdcb255e371a6efcddf012d618e2a39214b0c359d40c352e78efa14f42c4887b25cd377e91f8de1255e377ac2fc2c50e510c1631583050f5d61760a08030b0b71bbc3fa5859a2260d5ac2bc38730ab48a4481585185e20d9c1a8584dae765e3a7edc1c11fb5))) (q (ReplayFast.packedGroup 6 0x23840f086e10c5219944a58c232462358437887670eca2fac3e58d87191617846ec80bb259205bc90e8bcd076605c469983b7019e0e6c7ee86c9096e1cfa964c25f245265443c899532f8a34cc1d48384a4631e44ca88dad03c2104c24c8df332a617d437087950eee65549c88dd912a6254445f88b931a2652c6c398231b8137ceca887911be6311a8b8d44b32b6254a6f9c79132a22f34ca9879132a237cc6b083b3246137ce3c899511be61e44ca88deb1846628464581e132a61b843bb92c8a2bb628429286f10f2e1d8c3b0870d2cda27cc16f938d14125c04bfa4fdfa2e23f7c14a915cb2c3176c304595f85024692caec4f505b21d1ac9cc6b53271656e1d996ccae7f104c37094452e7e1f7c0ce81a52e32490cca65959887e62a49dc946702824a72918c1e132a61b843c899511b5a1ddc3ef8953117e308c2098c472d9a02849185957882648b2caad3c712a222e44a988bf0a7e104cb3285f70aad652620986e33291654e3c887951c1665469578c22b29f1a7c3a3594b8a7a652aca6c53f0826157ac47c413311d652e2c38556b29313e4916577988265de49fe485790ae223a494c76706ce0f2c49459478bba479aca2c50309560374395594381423dfa941c6d908264a0c9c859418e26123c3cb87910eca10fc9dc92eb08de4e62c9fc7130f2e1e443b292eb087e16849cc58cb92a64c82611d6491845550607c8532a5074a0cbc24d399db234e2611c791184637cebe28d3298471e443ca8e0b18461e440f08e070db21e5470587771be6322c964c3c3273a2f326f9c7910eee07843ca8e0b0db231f470187df12a6252c48a92290796614410d928b0eae37cc1318c469be70e1c0b88bcc9aff445475787de9907199cc654c818f9a1854a018953278d308e1d58bcc90eb512c0b892c883c31d9c0f087910f2e37ec1e6836706a2086c9578df32f8a308caa18d2912a635fc43986ff079e32041e1826510e9308e3c881e10f2e5f146948da1190661145df41e183c21e5c61197c51a11308e61181e10f2e5502611c1e10f2e64fc63482651846320c3bb8b9d07561f7c4a59229070b0f0c1c24c2383c21e5c6118c82ae7725444678953122a1e6c3bb87670c9e5cec3d7593f83c21e5c1e78da298471ba4611554182e22e7204dc7770eca026a9ddc76525a14e0e1e885b3064e37e263ec367079637e20f0cc7d2762078263fc4890b9531f663f83c119061e5c3bb83c5079634b463e8c84a4d75c6493593909bf31d9cbac4c7f8f2e31fcbe28d2c98ff1e5c5e081e119061ddc1bf8c7f30a24c8c1178265190931fe63f8d2c9be350f44fe8bd88e731ce436a4c7f878661441178c8483c307841e2984903c359243cb8d2d19061e5cb24877703c22f0413283c3264531f65e0939d0dd230f2573c3b7072d19c69c1939083c31e5c0f09649190907861e783cb03c2025c64187970eee37c4c28821b0ce234ac6fb4671a7d234b41b398a105b2356461e83f127222f041d481d902e2255405093ba8cdf1bc495344358ece14743868b09241610e4044810b030e00c41ca826f065a07f20f0c79718fa321463e859319061e5c181877718fe1e6c6fa8ae715c637dc1e593e905b26144b1e8d2d044e37e44a88955119e203c90087b10cca19bc338843502a60d7c4478bc103c24ad26fcd845178110d638785ff09ea1d0c35f86f10806356427c8d8109d2030c2f38dbb027e10d496e4c7f8f2e37c263ec79718fe0f3c63e4df58f361b6c336955098ff320c3cb87770ece0d9c1e692af06a2086c69583cf18fd34ae36d979d2a821f72641c7970f221e546fc8dfd079a1ffc6fa83cf0ff620046418def0d321b2433693b7237e0f0c6954da58dfe1c046324d9d9b3a3692b56d6ad2f3964f633686671bf164ee3458746b27309dc25459378b4650429b0c08926c164d6b248d2eb267119422259318112061ac97c17303164382afdc4712bf5517e46a88bf10d612ac25384070d6a517ac96c78f25d964ae40593c6b25302ac07d4405880a11a4a80576184d25d82c93c5d90989649621a84eab247151c9a159218f1a1fbac8fc7bd0aea1dd2c8ed185208615548bf591ba222447c2aa902aa75b186c33493acb23311e437580a1094e1154a22591782c204b2c8ad11508265de2919c0a10dd648cac89cc2b2d7e30cac61c5850aaa630ac88c0b32b5e09c41cd4f3d83be3cf2c43d209075e0824c438950a79b09ac9e65799af321c9ac87d6cb321b3abc9e3590b82ee5e8c2fd81aa92671bc4499590988f2239ac83d2792af21982c29c6e530a51fce30e87f2a54f1f6495358458f066112b90c19f2e415dae37a976aadd309bcb7457618fae5d82929c7d724a55b0e28e96c2827b017409e53fd8f0e4ff2bfac6f12fe944563c39114ad8f0becb63541f8dca507a40fc473103d6416377940a842b07e410a55cb806e572ac81c6650cd2197c702590180da1a8a776c6e5283e0824776565d8826387c3e584f50cca5974a969114b1ff1b8cc68586587460e9c5f855378b9e63f4a9b9864b1fb1ae43fc55258e0a5492c7dc709284a1d0439f865f05be10dc29858f988de14c2a8cc2652a3163de29284cb099e5324243960f2aa963d624486f70ba26192499c5250e891ace47688f312664b343598386b1e7145427458f187423122c67c073319d63be3ca9368af37) (q (ReplayFast.packedGroup 6 0x35a4a1282778bda362a080c6e10f9a19dc33a86650c2a14fc209939132d649ac4a989513036238445f88b927fa1e94b329445329a155cbc8810101be01f40a88c81024a2ab44199425104e29dc05184d704ee414a8aec6770cd219d41818d5d15ee2bcc6d38c81882614fc370939124d6254c4a8981b11c222fc45c87a52cca5114ca685570202037c0a8933e90e305d40f0829f0dc2033c334879510e235746ea8da71902378ca3695072796254c6de88bf31a2608c6c14c81853e0784067866902ea21c46ae8da70cca1ddc6408d830a3a2f1c3a38c4105b245c412f8c8699030a7c0f080cf0cd205d44388d5d1b4e0cac6ea487182ea078414f80cf0cd2199430a877713be4c8c4388c8122ba5f1468e97c927de35dc94b8baea7df1994a12996b1b6945768ae97c527dd4e761e1939ca7df05bc14f8175264607843708665019e1ddc195996b27de50945d38d13297e611c63653ef82de340ca5f8c65308e2e528aec29f02ea4c8c0f084130bea1b8406786770ce619d43bb8765317a172c23a832b272229cc53b8b9512a6254445f88b90952128487f809d0ba9320643881752646078414f86e10cca1ddc6408d690a3a2e8c3a38c2901420ecc16182d90fbe5d246354c8182ea4c8c23b81e1053e1b843e686650c2a1ddc6148ba301420ecc3ef8953117e2fec253995d18d521c60ba87970e12199432f8a0913be07843ca85dd23a6189c889914e8e8755bc8ae41758e86078406786690ce6199443881751bfe375c6f385e11b0a50942ef8dbe82eb21c43a181e1019e19a433281751baa378c2f08beb1b0505d6438874303c20a7c06786690cca277c6408d931b965f240ba8db5284a0baa640c665019e32049c6c5e3012d32066cd85df1b1650942f08d6890e31994438938d019e07843398c45019e0784339866510e252fc644825f019e078433986651b5652fc64487431bae0a7c370817519024fbc6df55f18bde36128aec7630ec21324aed80ac90e31d0c0f080cf0cd2375443885ef1b0521c60f080cf0cd219cc8ae8dfe8e871d94968874303c2033c33488711bc6077c5e34743819e0784339866910e237fc6d3829f0dc21994af88de328da541c4aa880f0bfe13d437887630ec217a46c1870d2cc61d0aaf8c0cf03c219cc33488711bfe1bc46d38489053e1ddcb5f85250b9a36f426285890a7a101c2ab88b9307d21c60f080cf0ce619943b288710cbe1c4c3848d8525a217a46f3487190e2033c0f086730cca52fc644876525a2379c06781e10ce636ac14f866502ea36fc2f493efa84a3612438c7971412122433287610de221c414f84f50a4a14549f78d9b0bd235a29f7c1e10dc2033c04b946d2a0e255440791d18bfe077cc6d4871b1d6132214fc0cf0f2a36bc14f809703c219a4702866510e23624a128c238bce370a438c29f019e1e546d785c98bd2025a14fc795019e07843398e090cca19a470289df1b5e308c3a382c30e121cfc35f8c4904361e5c2e48a090eee0b64646825f0ce638243348e050e121994aaa8d630dc64744481890b10e2230414f95f0a3a3097c3398e090cd2381438486652aaa358c20986e327fa474446a88bf10d621cc9f7829f32be12a214fc6ad08ee0a7c6c480b72d854fbe1cf977aa3a3104c8e897b71b1250949f78dc2af6f097c371861508ee5b2445d95f1a5722f3a611c1e10f2a033c3398e090a4a358c371851d1b1213d43cb85c9141219943348e051b5e185461197b711764744a5f8c8d04be5b228e8c4131dad308e3ca8c488b9319a43398e091c0a1c24c81432b88ee078420984990dc2033c9e3974532d6254c4a888e1117e22e488a864109525edc3328c2301be07849fe8037019e445433b8675082612643cb87770eca1724af891d10f56464c193832b234a419c0d28281165957c62fa85850c061584888819f029a63a2611c7970eca28241fe8423084a4b147ee8dbf2be236f22e4c4d123a628241fe842523ba172403784d526ca3ff2444c4d1057d0bae2f48d7682eb05d406781e12f8a1e742c493c712a2233c4a78b450cca34c49c685e7012d05d606781e132e65bf418186e10f9a14f43ce85890eee308c9e393e512a6254417682eb11c222e446d85572e725e44c72840b029e6594444880302ea611a611c94f0cee1e74b7e87cd0a7a308c9f2895105da22e4a719738b2e70784c95d92b12794c8e9d897c519f21e546b1877718fa318413283c326462e0acb8c6730e020b1493e596fa7d265b6a5f993483bb077404e81aaa1ff165c08f85609ed343fc7b45805b1a65094c54980525d565ae2c493cab2d31d94c9f851d32b14f2e2099391274a4f2acb3c6e301426452cb2d92706bd658ebaf995b9d5e4e42ba3c6732e8d654e38684e8b2a30a2c06e8284b24f19dc11f96caab8f571c41f546d8b26025a404c6e517f50bbe1778808a71b1c24aaa5231887213a27eec7650af522360a981e3111a0d7a6f9c48f2d85033eca88791019e311a6c3c1df035d308e3709506819f654c3c899511b5a07843709507184665443c892311ac21bc46f985f50f2a033c2038fdd1bb217846c38515090a649a7eecfdd32a21e449188d610eca31fa964c58728d93f76067840712aa212461199510f2248c46b08df332a605bc5e683b303be06ac04a97f50bd2361a067c79132a21ddc6f9995312a6) (ReplayFast.packedGroup 6 0x18a43d685970b0a10444a788d3122a02143b2864d084e19d439384348ceb033c3cd810112a6245432684270c9e254446787770f5a16140f088e10c36649cb6583030eca572c072927d086b15ec6df42d183c21b84080877712a6238431484112d96254446788d3122a05d404280cf0606357c9918d5d0f361bf4945861b0f5a1ca439382350b2e0394ae5408582020784168817503c20b4404280cf264635742e48097086a252c9e345c98f36631221ac8cd019e02149918d5d0f36299453085c903c20b4408087770eca19d46a293c712a2233c3d685851fba15f4213864d0ca61c0c382821b1a7631841e584348ceb64ac4a745c985a21f340428101019e078418187770eca4f1c4a989511296238448a88cf11d24454b65894f2646352c6a28d5d0a7e1e6c30d940f0f5a649c0f785850af6109c32686530d5a1c1410f85bd10ba05f40bc881c85a3021408081e10f2a358c88a890311d20b446ed971902e62f3a168c795019e1ddc0f08101010a358c14f8097222a23844a1894f1b86242c460890308261b8c3cb87910eca17248ea82d1179e19d49f48889272a482cc69851d16121a7c0c2806d018d22263718d8908ee4ae462446759dae233436386fb0e1a1c2438785cb1b123814646937908ee1e6c327976d05323fba168c0850f2a033c08081e11ac644544708943129e370c16885c98f2e2824bf68fdc85a307843ca80851ac6104c3b282d10b962f3c62495af32850b460f08795010a358c2098d35179e05c48e985c121a50a7e88a88e11286164c900875526a902163ca829f0cea101c195808505a214546c485c9019d203e1e08df88e8705c41c342d18f2a0214067829f0cea101c195809705a21b4c37884c929e617a48678d88810b033c14f8675080e0caca36809703c20b4436986f10dc2541c4aa880f010a13d428a91d08ceb04040f087770cea1b84a4695068ceb033c33a946d012e04040f087950eee3124bbf890b11c2235c4a1965b240119d614f8101019e07843ca87772d7e19d46e1894f12863124470977e8ceb04040f087770ced0a7e08081e10f2a1ddc14f8ddb0dc219d43ca829f1bb60b4436986c90de2040406781e10eee101c44487a50a4a1d0c3a24889880e376c36986c9073e4c844a888cf129e36d4444809724021e6c6ea82eb0a2a5fd421f97d291131b4c378852501090a7e16886d30de2040406781e10eee0a7c9c68525111219dc2038085898a021426448898f2a1d862f78d88853f0b4436986c91112145437887970ec61d8414f874514125ea2444c6f10f2e1e54bb498a10bb112d69c680ce85a31bc408080cf03c21ddc3b387650ec61d84b3682d1111212d46408d77278e254c4a8894b122a233c474894f1ae63fe4b7784750d5a1b5438484c10f3655327fcc16f02fa0e6c6814c81896a0b44444876719020e6c2f78baf1a3a0eac0b890c699032224be2818a896b1e5425a888985a21d8c3b0966d0202033c0f087950eee4eec04b87a510e317a46c447a5a8da025c370950712a6254447088b9119e5b2c90087b703fe1d541ad988d0ab519de3708675b21a18a2168c7630ec259b43ca876505a2362433a85e925a237b2195c6f10a4a0caa33ac79505a212d63b187612cda0cbe6c4832d8bde376a168c32f073e1d8c3b0966d0de2040406781e10eee1b84990895312a225544708915119e2124314840705a2149419584b5065a1b5426486fb0e121c3c04a949b09821e6c32687ad084e16142aa86751aee31cc05d8f9e8ceb19d49d58b948ceb1d942bd8888896b2af42f78a74865b1ddc0f080cf02021bc4370839f2642254c4708629080e0b44292832b0ec61d84b3687a50cee254446787ad0f5e649c2aa85970b0a12d424385f508225b2c01b8915065e0cb4193871f0ece1d9415f857d0af6013433a84270982110c329864d00de119c023870326663e7478e906b01a617523d2c77703c2040437886e1073e4c844a988e10c52101c1688525065617d43b187612cda1c7c98a84c503c21b840808777073e4c844a988e10c52101c267949b12a2233c1978499019e19dc370862908225b2c01b87ad0f5e165c2aa992720d23e6c02180d925c519de36380cf020207841cf932112a2233c4a7894b11d20cbc19683270ece1d543cd84c12f4e19dc23a8d731aee5b1c2de928f02de045233bc6c72f4e1d9c4448675ad8e4a3c08a810b03160e2cabb44c19b0617bc6ea432b8912173426242d183c204041cf932112a2233c3b187612cda033c04b92010f360b4492987090bd2360a168c101019e1ddc0f0839f26422544467946d0f6e025c45c92010eaa156c0a7879b0dc2254c470862908221d8c3b0966d06561d8437887630e121b5424581e1019e0e7c990895311c204043bb8951119e1edcc9386e10c52101cb65803712aa203c3c887950606176433a82d1099e53cc1af80ad11220344af3881700863fe2168c7610de21d8c36a80370e3e13d426084df0bfe0cc47c4918904fa0b4233ad349099e1cf48f7432b9b0617846ea40858d921bc404293492d410a7e3b187612cda5fd44f98085269105d6cad91148203033c0f086730cea1ddc181829f02ea357c3348dff1b5604046eb86e10cca4e44cb589531b7e22fca128d8531a20cac04b467590e217bc0f081750eee033c14f887122ba4c8c18181010cca))))) (q (q (q (ReplayFast.packedGroup 6 0x40406786150eee13dc27e82ef0f5a1ebc0ab881b324e240c45697c512a2343c8fc8085073e24a463542ef88ee000c067879b1b4e1e546d787cd03c25f1463e8c291a1e31ac1d4809b31950b463ca80031b5e1ddc9a7427389321e540018daf0202033c3bb8d9b269e2544467827309f235a41518d8b3046178c6c942a38f3a3cb2139c1e10eee1e540018daf269e254c45f84990dc21d9413997a3094e364c23a989484e71e5408081ef093209cc2ee918923de1cf48f34273819e04040f087770f2a000c6d7934f12a6238413998b283df07843ca80031b5e1b8408080cf0eee36ac0f78d9b269e14044a988e1117e234cc59872f2f3209ce13e8c2883df1e540018daf1b5607843708101278e254c45f88d303de140c39780dd2f3107be0f08795000636bc37081010eee033c6d593c712a62384314840f1532254446788d303de35a413986fd1b4e05ec6c5879d0f5e649c54a829f102e22440f080cf0f2a000c6d793c712a623844a888cf02021ddc3ce87af324e0a7cb0a42738006078406787951b5e1b8446981ef1ad204043bb88e10c52103cc5989150f9a2a6454a861506061ca439380e5047a126c473827310a2214c4578815053e362cafe817b2efa369a14fc79d0b1e1eb20f7c6ff2e8d069e405934e82f7000c54d8a9732d1029e382864c8137185440440858fa24dd2003c25f02e20e9c1c240038f2a001c001832d0f2a001c06780a70b12370c2cb85950b0a026c2fa81e1010a382436c8b0d162204043bb87651b124bac2bd8e05084e1e6c37e864d1222244c48a88f7124e250cbaf862b0e521c9c30d823f02f30394b7f40a7813617d400387950006376c29f932b161a2c440428e090202033c0f083030eee2f3c0b997e31ac60cb46c48179014e250c4a78b451b861e6c9f98e04814f1b6430a88e10c5218ac20880a682f314fc35686fd0b7a381447693f3119e253c6e140a791a605cc29f87290e4e08f407285091196232442a8819104609cc0ed811f11ce156c24088d9014e212c0d3409b800e1e5400184b51bb5000e3ca8007179e033c001946d012e02143ca81e1000e382436c810103be179c6e1809b1b12633427f88fc81371e5c3c89941241e1a648f698d52245000e9dd85bb03c21e5404280071c121b6408080cf0eee358c88a8413053e5d14481890b115a238404b8d89119a230446b89271286253c5e78dc321fe634c702879b0dfa4eb4945864d0be665143938239089e000c47a400783c24f1c0428101019e2544467894f05a205e40038dbf1bfe0bbc6f385e90bc63614ca08dd6800f033c00387570eaa05e416881e10dc204043bb895311c218a420896cb006e2544467894f129648a447488b9010a1e5c3c8809b0d5e1ab437d86ff0e0211fc0f7809728da1e943db817b073e0c9cc9384c1086a14442838db5054616f2288c5e31ba9141e21f94250cc6093c351851108e647948ed85072c3510d61cf843510b9130637f86af03c21b843bb8da51b064e0c6fc8d030782224a21ac7910f2e482cca0816f0d32321c1c3996e83df1d9496887010dfe1ab40f785bd05461ab42de816f0e0205f421a93f3190e4b0469742a39b7a31b40be93831a2507be0f78db48137033c4a988d302020784370809b319a025c394872701ca2384b65823d000e1d540bc82d10eee18a4208803712a2233c4a7894b117221cc3e68615060611fc2a99625100e205c447885b10b209cc48b847d098265940678101010a1e5c3c887770ece1edc2aa82a289835afc6de9913019e07843bb997110390a8e26882a3098109ce11e827303da082a151c729047a0c0c2cf8c7301760b14105947f2f8a07b468e83c30545167e14796d92eaa08bc11195a72071154e55696bf0b3d026e06780070eaa05e40808951119e253c45c895311a6238404281e106061ddc23f809b15ee2ab453b817b327e51b204dc6e10e521c9c07296cb047a18a4208803702ea206446585090b26026c3db447f8b2e5ebc3db41efad7e3754c9f8d7682f71e5c3c8804915ee2ab453b843f284a1c4c9c5939881371b84394872701ca5b2c11e8abf0c51001e0bc82d103c21b84080877712a62384314840b08225b2c01b80cf12a2233c4a788d3129605d43e6861506061eb43d7920128da165c2a9992727ca07bc04d867524fa1c9c072800708fe14240bd88cb155a206223fc7ad0b2e51b44a787cd111211fcb5f8aac800f1b843939927000e2afeb12888f32c905ee284817b11964fcc57b881891131eb42cb87cd08fe167e2f78abe88ff1c9c0728037313a205c401885908fe082c139891682f7142453b859e8137033c4a888cf0eee04043d6946d02f20b444a780851b7e37fcb5f809b02f519d6042895311c2078437081010eee18a40bc80cf12a2233c3d6855328da161416896cb03fe253c4a588e905de1c04042867510bb36f440ecc7d18d919d638086fb2d7e10d43b2993f090a144c57c8af5190e13a4277857d2da210e4062985c886b1bfc3568da51aee13049c185bd02fa340a177cdbf1bfe5afcc9f817babe2375a0bcc2d103c21b84080877712a62384314840b2d9600dc0678951119e253c4a588e90f9a0214181879b0b921eb404b855327ca07bc21a86ad0dfa2c046df96bf1bae16f40bd817d02f20bba21ac77703c2033c4a888cf0202254c47086e10f36) (ReplayFast.packedGroup 6 0xdcc1b386990d5a390467386691d3e47d61048c449c6738e476782971d61112630f862109a202ec21484491c6547461e583f0a33b579c8b8c46f0a6d45766f481e0a1ff5ed44c950f3a84236aa875c25f30e543a669189cea1a70dbc1b986bb0d9a1b0c90983e10e821d14835c4710b3d414e5e68ce9024636b2827cce919c219a46715039979a2f043348bc69ff3168ca1f4f2d99d62f3c0918dae9daf1b0436487409d1336ac6d686731b45381e5e38bcd0cda2f2a6f5c70f266137a604b8d9a9bcb11bc97885b89b9311bc96c4dbda1d243cc13e8f469b4b43ac7a5827d21e9366604a81ac9af744842fd91e69aef048c10490369a9f00bc11684429a5f1ae4b434d2380ca018c01e803f00d2264c50b92dd24362a5a66cc46d2c5d31e6a2b87de945f52743ba4a218dce1de4336952b269d287634a869700ed24963b289248e2f1c5c517804b143a014451c8a210be217bc51396bf145528e628984ea943b287438b8a2f0096014451084eb0c0e18040268ffd215a06e48904a1d98f228e450e805b00c2134427d853300a2012c640cff709b6476261bc7791be91c5e028804d0e2e28ac61b8c7d8a8e160a61bc5f5186d1e4624787908e2f01440258c7d143a17845218a210e2e12142794c7d80a2012c63e84eb0bc2288263ec4990bea016c030853918f34abc5214c3780c201742d84bb58e225e9a588d33d22452be6232846f09d12b9e1b993851d112026340865e8d4f0ec42834543ac92150c40486a71c1236fc2f38de7157f0ee449046a79c122bfc5818547157e1e3417c86a6957f2bfc581854705f2604c3538df71796000c6738dab02462afc6f396bf0b9e357cb6292630826108cac69062957f36ac35685470bd2361490798050ba237fc6af879b2a1d249e0918f129013150cb248808924b013402885828d4f618cc0186a690132c0c57f88092ac64a1a404c9251b7e179c2f897c519ce36ac3c18d851bce05bc5e583b1024631144048955109206a40d681d901424f046af492595fe2c0c4928de70bd23614905816f030606145e5928903be249a494c6e10f1e37da493c547242a249c6228777000620246738955109206a40918daa924b2bfc58196bf1796357c492800319ce0ec414f8dab12aa048c42483c52dbe31140b7942e924b2bfc5818924924f0ecc62249258a8e0f1490a98032dbd24162e68513099d150eb248d308a83048c14f8955109206b404c809d0352254445c895311c21e0c37384131afe4ff49d385610482117c10185410a8605544ac48fd8826418a47ac2fb0ee9231e35a828a91130144b10486585e62b9a431c271250921768ce8f73034a417a42cc3a70142628c40e48518f0e5dda40ec3a7279d205e085945c82bb0574a1c4811a34241542aa91ac8d5b381c1e686ac9017501c9c948098dd20ecc3ef47a587721f9a3cbc19f1ecd1e56063938727d51e4638b84f28d5f252c47497148d5b1ff470346a9890a5eca288c413209d10d636e8701058a5d3cb94432785ca048c139c945070d07861938deb079e31e49578de503c237a45da82731b9210d46918c370d523364bfe8d4f31220b8c28846a9879e31e49578de5186e07846f484351a462ed41398dc905ca6244c7a8d4e89fb0b943c2889283c337ac0f08bb5086a348c1d58171070a4b344ab84fc8d4f1f5cbe785ca84e709cc6f546758a7e4eba329c3a302ee4f4230dc2c5255517ce13293e71d3647d2139c3cd04e512ae3ac874d0ea61d6c353438584ca0e12251c4ab0d52128a2cfc61f0c3a1a7a2a9c52f1e3114461e689248a0f1b6c3ef44fd886a348cc228d9889ef0ea43748263113625540bb87df0ea20e1a260c6e907521f7a25ac2550425126e17f826f073910d61e2843486371e141d6944b02462544440831a886b1ff46f5433ba77a4822196d6bd042d0c9e6f583c10ff90bbe3c5812306310b46099958d28e10a7e373939284e717bcaa18d7a83df1f5cbb741e1879e31e20eec003007e00f419c41a780060bcc19d93fa82f70f34b1e41018c2a6522067c48531e5014e1d493291209000eb24800300a631acbe28d0f03c21e546d78ba30dc2029e3bb939c80a7000c0f087951b5e1b840808777019e014c6a08ba3014e05ec990895311c218a44a888cf122a62841e58c7d1b3661446d382a304361e6cb9d86530e065742053c00317461e546d780a702f70ecc61440a7800607843ca8daf0dc20404990895311a624546d5817b18d6029c614417b8006033c1e58c7d30a2562c6d340a7ad76617a029c795000636bc3bb8053034e24f2029c2d112a6000c0298d8b019e1ddc080879d0f5a16343d7829f0f2a36bc0f088e117464f1c4aa88490f2a000c6d781e1019e649c54c8a9506066594be2888f1a1e4ad40b883ab03b9014e13985f503c21e540018daf0dc2040406783030eee158c0298da70f36186c3d68157278e254c4708629081e1664472889132c9014e139800300a605ec6b4847703de1c240f08795000636bc37087cd0c2a5f1463e8d0f18d602ec1e1870704ca2044432821b118e5d0433140538ac609cc2fa81ef0e3e000c08080cf03c21ddc3b282ef1ad205ec6d3879b0c361eb42c2845b02ae15ec2cc842711ca238c43188b50a1a014c168895311c22454c598653014e589a177c0030ac609cc2fa81e10f2a36bc3708a99152a)) (q (ReplayFast.packedGroup 6 0x1b436186bb21a61d142389587273248d43f793690b9e62bc27880b51c2e594c4a04e438892014c3b192bd07b264147429399246a188c30e82170d761fbc3668b4105d23a647218d2d178205c40ef8e6f1d2a378274cc44900a664143b192bd1d0a4e6491a86230c3a085c35d87ef0d9a2d045968c0302e2077c7378c391d2b173c0c54e4387960f0422480530ec64af47428665073e188c30e9905042e1b345a086e51c920824a0f8b7518b6390c486825f033e3a2e437828a9d0b1b0c35d87411d7e434a724d41f30aa5482720c0f11c6357b405649d3939e274c50e4e17814234ec2f78d4a9283385c7108e0d0aaa4ca2029c0531282096c224871f0d861b3430e86bb0c3e0dcc1b3869f20d63924720806f08ce11cc74c8e8724263a148278e951d8a3b1c76180491c3e1d149c183e71d4e3a2c11a949309a213540668e309d0f1b0c35d83e10e893a16029836719d63904366861d24264a224a0c053128211247438ecb06ce3afc7428ec89d97014c4a084490d9a0d9c75f8ec92426413a743c05308923a1c75fc6c30d760f843a04e8780a6250436687710c3a3b247438e411d3e3b2cabe839b209e3afc675504fa6060ebc1d48c9e9d9725040298e411d3e3b243668e25050231245f8921326013a1e1b380529d0b3904a3e8cea9c93187430f825b08da1a7a6bfc6e11afd38467088e8704fa3a12719c24f0461014e66f84490ee2014c7658e4907b238ca724c44900a63b2c724904f0d9a1dc430e8763066a484c6759289a79634d2765c7711d960f7c1a84e4980a6413c66f84490d861dc435d876325120f641e583c50e8a1d0419a80f7273248d40ad8e492a062fc45b08ce9193e1ba43bc93c0a513014c66f84490ee238ce1a9835102b61b0c30e86bb0c3e1d143a0847101ee093ca81869e80a7112402990d31c660c0cab083bea1a71dc41eb8ecb06a138ce029904f08921dc43b18e33067256ac1eb90d3277538ce0298cdf1282112436186cd0ee2285c1df83c5250e0d4c1a8810b2512022476582bd18aa4a641278e329d97187c3118ecaa77b22bc2154deb85b237aa765c2dd05b208c21f4c3cb05b20fc2029d04f0ee21d8c19a805305520fa49e78bf087d31dc4224805305b20b7494c835107821b34909904f277a1d8c8278771066a33ac64f83a91d95014e36692130ec6413c3b883350c3a0fa41e083cb27a24ef46758ce1193e014c0b88b60a77b18749f28d351d7e4ef29f2c61d24120ebc4a58e9524520824a908d2ca7a330f46248bf117ba300c370963aa1a7569c9cc504f88921b0c30e86bb0c464c8c25a874092831d8c3328a351281392e7438e8505d209f45f84ae78c3e18842bb84449283199422486c30d761d0430e89411bf62b9457386651c9611224a0cae70cca112430f93af21a625047018e4ba7a256424a0cae721a6250433484490ee2187430f86230ec60b7416c821325324eb41a883c507ae34cc19a83a91c96413a9e8c2a902be337c36186bb25ae11bc39f53bb8d861aec3a053af95ea19a458353ad988e19a4620533da41254246014ae795ce434e33286bb08921b0c3a04ae786b62504224861d0c3e0b0c573836707c2413c869933d187a0ebc765533da75a19a4c9a933d18814eb66238d33267b0ebc95a52979b4e19a46d64ae78cca4eba4a0c7630cca18746fe861f1c0a19a451a8e0a85531dc430f862306a60aa4a4c44498ec611244a08665146a4cf24a0cef915ce0c0c9d6894108921dc430e861f0d324e64ac4929706a2241c1e593bb279f48d472453cb9d7e31249dec3a11d294eee30f861d0d320e7c1ec87630f8a0c0cac4861f0c4248d417493bb0b465834aeb93bd1a6a2f3c79681711c7d4ef636186cb0d761d8c3f785cf0c0213a415f53bb8c3a4eec0ef8de118f643ac61c53bb965a2f048758b48a52f4eb494b4ae7a7762b9c9d693990ee218743118763096a4ef2573d3ad2732187c30e86991282112436687710d761d8c6758b4117e2327c57392970fe2098c1a8839f2b4e0f2c1ec8b6118aa001c16288991c8a3a1c435819f2dc14ef6ad38338a7771d8c51a87f2a7570b146464ebf9bfa08246244ea18622538a74ec3111d3925069de93ad27764e6433293ab08921b6c3b8861d0c3e1d8c3e2929708e60d44483869d079609543c087710ec63afc75095a71282396c1888b61193e4f069ce8c54a77b18745e093bb27564eb422486db0ee24a5c6d18351120e1e0c1e58d2d273a32129ddd3ab275f1d8c51a53aba75611229d6c44906e64eae99e87f2a7331dc41a9949907964e0a9c6c2e5074a0c529c5cea11d6609f47135383849e4a629bac61d0c3e4cfe037806d0d394cf630f933d0ce6199c701533d8c3a187cb798dfaa6571c9475953299b1635a42f58d92a64718743119692a56b0b943c4826304124cb498e8314a3f31f14239924c8893187c6ff86c30d961dc430e86210ec647e434c92b306e64ad41e58c89252e1f141aa84730d3a01b49919329028236fcb06844909e63612994c6c30d96050ca7585a309e6379c2f48d84a64703340639387004a050c2d1920b25c7379c96cc5e31bad4ad630f861d23f21a641b98771252e0d428fcd1f925693ade0858eb6a56b18746fb861f1bfe1d8c3e186ad0cd23be294bc61d0c3e1d8c34c824f25171f14239869ca3f318746fb861f1bfe) (q (ReplayFast.packedGroup 6 0x2b9e12583df06ad26364c68b74954b17845b2498d931a2dac76c85e916c926365ba8ed916ca26345b995370bde2da24c6cb751db22d941e78b310e0e1d944c68b6d0f1e2dc42f78b6925a24abc5b193b116de64d427d8a20931b2d9c3708b751db22d943bb8765131a2da496887f9255e2d8c3888b6f082611dc27d99350cce54ba4c6cb751db217bc5b247c789ea18222bfc6e32aad107e2ee8c7f0bb10d0e26d84d92381078e15780c682c70fdc215408181c2078a005ced52d623b5430e86212c1e02040b1823b0016107c2bf808102c609040058233068e0d0c20f87c71d2e06ec72f47c78c3a188c109457f8afe3a9473081b11ce206e40dd8e2f08463aa22bfc2330c3a188c1a382131c51058e040823300161874311821302c5108e0758ec482c7107c7148343068e3b3c0dd8e688103002c20f80810846058ca568e7d0362569c733442381023a1c76e8ef1083e3b5477a8e111dca038c777861d0c4256ec72980352986213421184c3182e3882040cef11daa18743108bc91daa3bd4708841f01023bd476a8e111c2e002c2bf8e8715ce1f1c20f815506b635ac6b6898d1c4e205402b882311522a946e98e4d2e3e39da6e9ce111ba6058ca568e809ba713447278e3f0a1e13543928e2d26ce39126b6ce431da935ae77a8ed51c22385c0058e870f8e107c0aa861d0c4200d440c884d182e568c7134c17883e067c0f14ae78f8e107c0aa835b1daa3844020861d0c42561c211806100e6130cad2898d102a015c41188a90a123b6c70e8aa51d3a39e40cf80a52c56000471a856d1d6e3992552c1952bfd263601a80370066384c70647c79d560d1c731408181a2305cad280812c1115fe76a861d1412107c76a8ef51c223b9c0718ead02aa385c30e86211dbe01242bf8e250066263440a8057104622a4ac3842300de1264052962b0a1201e471c84d1019115fe76a8e431de9002e76a8ef50c3a1884573800b0afe568c71245eb81fe56e22bfced51dea2b9c00587630f8e107c6b58e111c2e18743108423141212642618e1b1c42387470a80490f5617f407181e10b9a15fcad38e0d006a17aa2bfce1b009238843b7857f1c1e15b4552963095cf1874311823315ce091c12082131d252b9e75e8243047e3ac49918e9e80173bc420f8d6b1daa3bd47088e170016263420f80db00663b5430e8a092c3e3b7a4c6c41f1daa067c0ca8e5915ce39fa005c41f1daa002c4c6819f032a391c5738e72931b3b5477a8e1100163bc420f80db006635ac70b8d6d2c3e3ae2005cef1083e036c01987630f8e35ac76a8ef51c22385c30e86210016263472995870846282403984991dba52b4a618e7d104a065471b498d883e036c0198ed50c3a1eac4c6819514120784708861d0c42561c21180730932173474e85eb0092398cad38e4c8bd7187430f80572c6222a42878509253217ac6e952998cce17ac6e74e9d9c9e52b473c498d8f56263420f400b9de2107c06d80330ec61f1c6b58ed51dea384470b819f1ada002c3d5898d931a2d1a005cedd048e107c0cf80db00663b5402494c3104a00cc40a882f0c3a188c3109587084601d424c80a5001604941098e9c9de3107c76a8ef51c22567a743cd6d1da938de052962b00fa38dc7438e7c9c27384cad08e149d871e24c374ebb88b6142497085989d5701240238eaa9ad705540a98eba982f038cade4bc98932108a20fce8d1daa2f2494c841f2d621b0c365876f0c3a28242bd84e91dc23bac77884d3182d107e30e862126524a8c6b58ec3083d4ca6b588608a6074cac77c4ec38d961aec07b956a97933b54b588ed51d862f2494cd2991da92f2636186bb0e7e4cd45e453018a7a157a721c61d0c42568a6b8cef926563baa6b6c61d1411305e2b385f7182d35aeb2081e88cef1e0433b4c179daa3844b588d6b1c8635c46b683b3182d35be0ad94389adb1b0c30e86bb0c3e35b46b78d710dc21e043ef895311c218a433286670cd21cfc99a86aca53311a4ac3528982d207a28fcc0ef03d13b0e30e86212c1d2b9e082958700e604ba430c46515cd0d8e0a58ec306c6218444751f5897e5a62869c02529bd3a1e0258e86a0d703a40f4504f8b3251b42ce4ecb80fa03740514ec9829e5712763c6e32a5d3b16157938690af0d8442b820a9d8708e410f4ebf8cd2199c3564ea78e5249ec2834e998c3a187c3b191f90f853a1e01e86230c42022408280309d0b3a141d883a31a693a165e783a516e939be8278d3531e233aa725c4491659390e30e86210ec64da42114e179c2e117c22e8ee49c2f522c7774e118c3a1884ac24d7f8dc21e04b2293c699bf0c94ac049418f0e35fa366cdf723ea339a278c44918922cb41d58c028893112469a83b316e911261d483a7179d014e3b1844900a64af474284f104b60dcc8358e8689e311240298763257a3a1435d87ef0d864e6486987450d9a41aca08912509e2250472192d507e1250622486bb00a61d8c3f786c3257a434c74287450d9a41aca0884f1273244942388cdf0c461874c82821717e2285c5b08cdb164a287407981df1c211b362248053320a1d8c95e8e85273248d4869839f0c46187410b86cd16821dc4127835107b20f2c7218bf118aa327c5b0800702e2226c424894119b6077c72581aa9283014c2248763257a64143b88e85049e0d447218b6117e2) (ReplayFast.packedGroup 6 0x278c01d82e113824ec416280a115a219b47af496185322ba456a806700c625fc0c889e3007a174cc778a85140e0b844e08123058a40fa14ccae903220194031803d00ce01a414c89e912c225d4351898313b6174cc7789dd13aa0b844cd81231bea40fa4c1c19112ea279c4f6953713c2277433986d9007a0104b82991508260664832497583224abc4f6429985322c1c957829913161ab4548806700d22ba4351819100c600fc02082e113920b144b88a5d0ba6461c8bd8627225925c601d80411ba50a6614c897112ea261c4c18a96930f4a04c778a8d073e27ec33990eb136925d614c897493070a645258299136a1b8c67289710532185412f8a8d14fe289438083a70d6d25c614c849da55e2a5a14cc29913261274c828e63142e2c2c530449d93262ba401e803b0082019c03486a315fe19cc24e8e6920ca3df487f81a5077a468a24ec03d2a36174c87f907285332ba40c88063007a00ec0338069053263bcc8286a305c2127473384130ce626ac4b882c5077a41047af81a522e5127603182990322019cc8282e100d22ba4351819100c6005400c804100ce3b6406593b1046229148b1917d052a3fb214ccae913ee4abc20986e309320644031803d0076005400c804100ce01a43518ed9019614cc9d88231148a44548328ed31efa3fb48e591631206261c4c1849d0532593a522c6730cd22bb24fbd2af00ce01a457486a30322018c01e80151db2032c3fc8e7714b227dc522867301763e7273bc6c70d7200ec02085d3099929fe54b953714fd1ade3e786b69ce71d0438589ce9ce31bbc3a24e6994c2104c54b4e67951a104c52c4b338e1a14745994e65874e0824c6b95209cc7174c98a49f793ee292a730c1992179397e00192209cb31bbc3c687f09ca700fc020978c9c9f4824b4a98969c9b048cb9c48098e122022723c6ed007e0104c6c4a0d86e61f224c1c983024628324fbc971024627da722c4131c5d283e3c78a0e9c871e2c37298769c7f000c1bc87c29c7314048e64a0f807e010437a8646930f283c09189869c6f1bbcc904e3584d60f44b7a4e2fa4123abc8fe4e2d8dd64ae2714c0a102463c6a713c41304124512712c04526d9388601d80411f16475424f91e89c3b0824c874e1ba5820be48ff945a9c2f185497c4e1584125ae2709c1c91f45384685994592111383e54b90ff13262ba45728a170f1600f401f80670412348c9208a612066174455e8e0d07722902706c3ad02ee564a6fac03d007600fc78d827d2065374e20980a11eb135ae789901d032a40420c8c06700ca018c0348190959b100c70f4a438f0e4d52492d4bf045e1efc1ab4671a83e0e84bea46558ce2253a322d46d1be906460c8892500ee0f3caf695ef159a290c32280c91ad65afc32a8a609ad729d42f88aaa8cab0f3c029892f148600f402083cf21fe195458785cf15d2418c2098ae4925f000c17881ee8cab0f3c4c9803d142e43fc14f83b11296255491488490caa4b04520890582e2613c9ed465582de061c0d483d10382070c7ca4645abde57b4492807703222b3452183cf120a19142a3920b268605bc0c3899300a62c3c2d992150f061b9c1cf80030fbe43fc4aa8849035a02844e74645920a0644247871b2bde57b44928077159a290c00d83cf02862aac29e8d6b0b9e2c3c3c186e70c8a172c0c385b307a20e341cf943d0fbe111457a895312a213a43cf89151172147457f86fd1ba6000c49790ff043619542ad4dd380a64852322c3cf0b9e2c3c3738783132657bc0a1848f0fae1d943b985bf258229041d587df12a623846e9871b007e01041e7933b15ea13a428e86011c1e1f043228b070c822b926b5c3cf1556123c3eb803f0082171c2e187650ee6383428e8aff1ad64cec57a8e0f0c8a2b942098667238615bc8524e0f8d420f2cb1a4d6b9ad650f2706c71b003613a42228dd3879650f2482c92500ee0644af795ed159a290c48283cf14c1241601d8041120935ae1e881869607104c8fe4a43879e290c0298ac90bce2aac905920f16061744c108ae914c2264c50b8ae5161749044e74b0382de0f3c5648053161e273c0c3899328960eccc3181df12aa000c42490ff03512b364928077079e2a5a521ca750bd22b220c8c92500ee0f3caf695ef07962b345218191152e0f3c2f78a750bc62b240c492c1148205f487083cf23fe2bd45818aff079e29040be8b0f0f061c6c01d80411616176c2428513099213a430886f529d658f41df90e896172c3c36d86fd00760104302860332c2264c24284c9075613a437a87df084e273c57289531296098c333891524520e1c3ab864c9607628416c851d261a1d1ccb086ed0b461a7a0c8c3cf124a01dc5668a430bc617bc564819114e9290e2f68aaa8323249403b95ef2bda290c0c88acd079e29040be83cf15d22b9454b91ff00824d7cc9b8a610d3e4ebc20990d095d31e4cc6f4acd879e2af20eec2f106ce0772521c189258124961e7804d009601445ec8d6b14f213ac915848f090a1afc6b68ac114ca0f4452185ed0bc605f45578acd0b06249428e9685276655d45818b0b15365c145744d6b879e35aa6b6c04f00961b4c36382c09ad7014402685ef0be22b0463e8aae98ff0fdc02b88a7295e10aa60bc0eb306d2f2612784670cb61a72230c461317d0b3e392845d059d2cc6a3d80032bd5)))) (q (q (ReplayFast.packedGroup 6 0x7047f349f787660ebc5b049eda42a5e0a4f4c35906a2043cb6b49e78f1651ba4f1c015030a1b1c24797de870b05c41c249e1a15a07147fe49dd83663eba4edc1b12159275635c86bf09d9273e20991c8939301440268c7c9383144c9ad84eb01ce53223b7c01504de599a310cbeb0a2a121438686210c3e002cb06840709da53ccbfa459f802a2fac4f982590a2a1c3424290cf09d2601c075846724a21d8c3b7859f0b5244942be49b583363a4219cc003067126ae00a92672549266e3429308932709fc0ce8eca9317137c06680c90a6e14c4045870f2cd5261e00a95fa93073d947c587ab1f0d083e097802d00da01d410796812eb525d601980d3100d25c627280c892c31bac0bb826324e124060858900927301bc03686a0912700540f292d68fcb0d5ca0483528fc31de43c28cc48f6700d40198f0c8d4f05945984627802a600c0f745eb811224e22b0c6df04be0b1414245599b4608243c486e505ca098c1d08559283e61bc481890d245221bc1c3828b03322e8a2acc5591b461b946d7837f15324cf41d0826305ca08243c486e512a625444a588e110d6220491491fd050a6544145938d06320e1c22c82430332053c2f545598cca0e8413182e51b4608243c4830300a61f4c2ac8e89252e1bbc384874105860b74996821910d2219c44092292e020c641c38ba303323d4a2acc6650aa31e3451a449da0b2067c7b8442981065c44a51434384da031404942998a0213ec67f41dd9eee5c2c8bc41918f1a19943e0418d8ac21d3c2ac40a787a21c3c034c26b0571019e00a8077031a09643e14065802a03e491c818d0f85018e376868b2d1501660cc95cc807b1e0c9b996ee80771a0c39f40178072127c22a88a0802b0774b24803b00b2005400b8b0f15fe29d43c2803d159213fc00b8b0f0db606444f6870124da254c46980a70e55010636984c8807f0b14b60403d80b2005457f803b14ea0d0c4a98a9711a6005c58786db00ca018c01e803f00ce01a414c849d160e01042148a61141e173496e8abd132643fc29f93a70c4e40da214c191085227b2020c01515fe00ec53a806300d20104530853309f6479a020c01515fe00ec53a834312a6234c02c8299093a2c1c0328063007e01040338069141e4b748e98627229d12760c889ed0cca19cc5728e5314c210a605392aa8533005c5878785032227b4380829924f90d0e00a8aff002e2c3c02c87850d4e264a19fc78524d900ee00a8ed915fe016414c803b1592273c00b8b0f0db606444f6870124125adc4a98ae511a61cac39485010cca394c5304299832227b4053c2c5139d00ee00b8ed9161e06444f6805900ca018c01d804100ce01a40538a610a26121426489cf0dea0ebc12f92092d6a4b72053c0151db22bfc02c8017161e06444f689cf1c9e264a02cd649142d0066a9082092452252200ac01700ca018c020806700d20a6400a876900b21bc49578b0f139e4b745308e45152d00569578a9712ea029c19f92af139e097c4c98b07002e2c3c1e282f905320e7c0c8806500c600f400a803f00ce01a487f944b12a62544470886b122a22e446797391556031c00c8af51c8e4b74104932d205e0a5c7c8401992ea005c9578b0f0f0a2c1c0c88019007e010403386490e0a1e6cc29823115ca0d4437686432fca0d6c33287650f665524326433f8532029c00b803f00820cfc9578b0f160e2b9452087cd0dda391c32197e5152e2bd4332879b06862af4358899286874abc583879b12ea1c1430b8017161e1e141cf83432e761f821a1c265002e2c3c3e6804107820f5ca0e8899112e233c1a1930d065629d4bd58a6086872c1c9008ac8867f4abc4ba8299014e29041328017161e1b841cf83c309f9029e0538299002e016437880410ed200ec01f92af139e2b9453082092d72264a053c0a7255e2c1a053c299255e029c01f804100ce273c19f92130d82191c691433f939e005c58783af0efe2904172819113da097c00b8b0f0dd20f0c44940a7a55e0cfc52089cf1326005c58786e90322029c4f6433f807e0a6495789cf002e2c3c0c889ed00ca018c020806700d2484c1e286c1067e4b747238643152e2bd4332870513265ceca25433f807e273c00b8b0f075e4c3a14cd2af142d032e8ba8f61050244c200dc78927fd005eb24801b01962c1c00b8ae915ca018c0338069320a546c351853915fe29843398e2081971f9400dce0f139d005e3e98191002a006c14c965912c2185400b86ef3242173c214805313da29847348abd0dc61f3c19f8e1914ea125c38380cb09ea48b412e825f2ace39ca065d55901950cfe4b082992cb210a453086e3002e1bbcc9085cf157a264c19f806500c61994c8a80a113a5032e0c88063002a006c0208069019629d422183431fd6134c7f44429a55e005a19fc49d002f258414c965915d2018c00d806700d2005c54b8a4b151a3b649d88a690a662a24221869d09f6199c7fc91d7085229ea00bc961053259640c8806300ce005c4f68a6115fe264c4e782e1058a25c200bc29915d2005c00d806700d254dc9d8869d1ff21544956878d0fa61fe43fe86c3067d2586574806500c6019c03492dd2a6e2ad476c85ef14d90a66574806500c6019c034829925ba4abc4b0497f800654724b0cae90532019c032806300d24b744bf896114a61a8c56a8adb0322) (q (ReplayFast.packedGroup 6 0x1bb44d487cb06fa273453989eb14be1ba412f84772d92219c45d8287256212921bec78f0d16626c9c48e670b5a0df24d4c68b056126263328a3492fb168cc964977ac922c12449c6ed0a3a3864986868d112654d473349618546230c4b09649161925be1e0837307d5258601b80391afd230e01980370072230c4b08ad912de296c2e994bd250228441cf83b9138e47f451d86e5121a098c745496f9186258456c896f1576173cc738a11138e2a3c920898892df258456c8033006e2bb454749618f264e3cc3893690b9e284452d8a8f13862aea461c037007200d4461896f135225844bb89bb156648fcc38839f077227fc53e923314521e2c440938092c3230c4b789a90f1a185c3e78a0b140a6414c388a85137e2b4c4be8a8314621bf44b04a05806600d4502896513f248fc1cf83b9288205dc4f84a0b938600cc01c89b312e62a0c37583ad247e51141dc88bb144623a491482631269270e23c803300721e2c76988d511a222fc47484a90dae1bac3f8895d07725d5c4d249a9acb200dc01a8a4f14a248fcc38839f077227d45248a1b05ca3b924b7d65912de1b8c37289a892df230c019803712de270c4dd8aed1365270e4b788c3006e270c1cf83bd0772282c4068a7d006e00e491988ad1dbe18c476d89f0941700cc01b8a0a938725bc4618033006e39644e18a0b92ee2bb44b949c3806e270c53e880d24820e9c4ff8a851451270e01980370072511457688bd151622b44c0496f918659644b78a4f1352270c72c8a57149226043c393511da5270e01a83bd077227d46e98a1a918759643c680350b9e54dc9c798e71c6e648490886d7073e0ee44f288c3143627d452889c314ad279601b8035133e26fc4d2878905ca61b476f48c3806a26144618a1515fa270c5714985806a26144b6896512fa270e33382e5182d260601b80390cce18b2461c9f11462490451147f782e22912151caf31302282c55b89e515e200cc01c80352a6e2b0c3fb839f05462bbcaa38a551db229bc27c84a31186212c6c342a394162adc4f28af12a6e0a8c52a89c3150e00e401a946d0319270e4c087f7073e00dc01c88b92466270a151c9e515e20a8c567879314164d3455b42a385462baa3fbceed15de1fdc575d2af15d53bb64f28af1153f1e34c7e87f08fef282c55b89e515e254dc5618039006a0a8c56787930fee295454386dd0a0251b4bcb939f03190a8e5058ab713ca2bc4a9b8ac3006600e43bd95110ce6242c47088c112860a8c54f98dd14aa3b9e28084a29417282c4c04ee58a7e1e2cbc8978706313b7e01b80390f1218c276ad52d23f9282e4f28af11daa3b7cc9a89c3075a282c1ddc3c507753b7e1d389c29dbb211429f88b92f213b564f28af11daa2a1c3c38acf0de63b6cc9a878b282a282a76dc7510e9e00cc01a8177035a5d4c4204ed5806600d40b981ad108a22e45438ed38a7e5e42762c319263a0a2a4f2c9c30dd226041d98033006e3b143ef895310d60a2c12f89e504c664d44aa8849006a5e840d64ed191722204bc8875d06313b3e37093211d5e3b3a4a2c033006a05c44a2838486fb0df43e44ecf806e00e43c086309d9700cc01b97f69d8b1e0c5434dc98ba2616a00ac0151b913ade00a8eb69bcb00546f24a1d802a2872444c015111128be00a8a2e9d870054b6f4ebd802a65623a4c0150e913ae600a93f68833005420c4eb1802a4a42756c0152939080600a82008e6300543984eab802a4ce22bcc0150af13aa600a96da9d4b00549244e9f802a4bc2592c01516492ce600a8b389d3b0054b374e97802a59a2749c0152c253a4600a95dc9d0f0054ab14e81802a48e273fc0152ab9100600a84009cfb0054a414e79802a4cda73bc01526b10e4e00a83929ce700547684e6d802a4b6a734c01525c9243e00a890e9ccf005496b4e65802a4a72731c0152525394e00a928e925700544954e4f802a4942018c015006101de00a80769c8f005491e4c7f8fb21f5c0c5444d889a31fa38ccf7104fa44fa388c7190e2208c2710c01508de4b3a70dd2cb03a206fc849433b87620cea707c7872e7d38363c399549beb1b74bcd4a8d80062a32544c70115112a16c388a84941f041450746758f9e19d26e9c7891c1934ae1318e6486c708e41b144fd874a13f22f9c3c30be5348e3bc997099ff1aacc9c4cc58f0a621a63ec7832739305e3728ec28edf023c3b74b318ed61a9a587c7d9279919c6131867096170e8495a4b0782b607a247ac62311e92bfe3c3994c95eb1b8cc8a4aed8dc65de2574c7791a55294e3c58a52948b0e845224ae58dc654ca4dac0ff136925c6076897082c711340b1434389220d0a0f1c0eb03c52b6e1558c1695ab0f4470d4ad18a926202564c5d32e0d045617e8114957b000c9ec4ab580064f2219ac00306690cde00183368f33000c3cc4aab8f0e597254bc7872d992a463e8972a951b0bc4ad44a898dbe54e2542c3bd28a929fe3cd953e94f71bc4c7b4a758de25da2536c7831cd929a63e7927094c3561c92c4a5da45e527a52cc7891dd9294e172988a94971e2ca294a458f12564a520c7852d551ac63e786b0944b1f3ca0147218f9e1c8250bc77b2a25105636e9784801b0054239825925c9001624f8415104a0294002800d002d283e0b0812d27d2061a503cc99075a2db24fdc9fb2212075c7e649fb8386) (ReplayFast.packedGroup 6 0x1f9e2f1915c8eab0c0c67283b912e6497c3208d5917820eb409180a1288119061048ae524362e0a21ac37d19ca30f46198435187225cc6098c29165a048c57f88d111d25c640b79450886b33941be85e318650df61dc87e706fa33941dc85cf0ba210d46a08ba31b3648fc6d18c29240a31ac32092bd0ece644450046419b560eb46d190eb0cca154474444358ba2173c67280530c8210d46a88d590f26618c2f38d44886b190421a83b9247e33941dc83bb1bf510d61be898f024619042e8830319ca0ee421a87670f260f14c888c3d24be621221ac3b9257a173c04b87a306fa33943aa8df7168216cc280825d142232141d684348eab0ee495e837f0a860df43c581230b9e51b4379875511f6025c28081df0bfd1d5645c90130eaa156a4c7c64119ca0ee491f8bc08c8351443208ce50b9e2ee4511898f31b5288e5dc8a058bce2e9a4c7c5c10c8233944cb85d10c4a263c568876f168119062e8837d19ca19045028c128c83104c1be9241024618942e885cf19ca0ee461c8a231cb21bbc623946d031a235447091150c82199462098fb0bce30aa511cce50b9e30e45088a0b87720eee3c694290fe10df61bf837d077664142a143bb86fa0eec1dc923f141633945b08ce719c2396495e985b082633a43b385cf28da025c0ef8b6109322fc4c8880a114465fb421292a31e89288e7bc98d51e810df6672837d2f8a2afc66d4a1b8b9e639a1becce51436282c1dd85010bea1c7c1dc923f09323394be28bf119c202842098787094622f445688b92ebe0df4ca58ce919c633243c689df242e14bc8e64a1faa5a128a1ddcce50776331a50dd7c516c128466148c3d188a5f9c6234a0b99ca282cbe28caa94170ee4c3a4a058c4a0ee4c3a92250166339418183ad0412281410b96b914ca3ac40c1813324323502502c26f1681280610483ad060618942fa80a12d7208649ef8f3c93ff1bdc7b8969923550b0638a826b07a208bc9608ad52dd6022416049f98ffe1fec94587c293eb01cc9ee49f184aa096c19c49d593aa1d124f2c2e51c2d0c8e191821093c703fc75049df8a8e23fa4ebc26b25820f446b689e2939718743c78774938f0bc419a42cf848a0b3a4e1c67f137f1e3c3e1481d82ee20724ddc78d255a1f1400683ec933f3964377899e93670ee41de8c9a934b0ef45ae499f8d024c2c1f092ac9333234443f878b0246294ca8f855a8613185418983092e1a18c24c7c4612b9e5fb42bd4985959225e650489c092e70ee4940496d82ae57224b2c70d12bb1bbc39f495b84925e7a4a2c1231ad11cde1628670892308a434289de845b1c4cbd3929b087e5094116824f11fe1dac73c8491277213cc23880ed011601dc49d94d71ef61bd439b48ffa84a4a6c127822d087e1c4cbd38ebd0af662a40a0815f1cca005427948c3814222fc43598bb094521b666482e51856098c1d08ba710da226c3a1486d98562e9c379992119920b943c982630742362c091886d1b6a17446a280a112b521b60bb853f2d4e0e1c6a2889711364da445c88491b6e156c2fc81a88d2329ac276455d858a5c0a252c7cf32110a8e0198037007200d48198f0f098640c2143c2a3050e12942ae83b7007200cc01b803506e60be448383c52af20d4c91a90331e1e40c426185dc8c5b05bc943455d8aba0a8a139c033006a09ca2aec4a5073e00cc01b8035077e000c2ae8ac5131e28f44e582630c5a2bec36f828b10da21246c3462d84c628d40198037007219943458adf0dca18b4760828a8abb15744ae89a5139a0f3c4a289988abb1574131825f13ae0f3c51f455d8dd200cc01b88c30fc512961cf8033006e00d41de83b90aba1a4447f8e3732424e3c36b89e5130a1294131828b10da256e42481710359129650d8a2d146e129451848ff873e1fb4019803700722a045248973136627e451192330dd6098c4568edf24062a0c43688c1137e128c95d8a8b09ea23fc5334691806e00e43488a1b12da27c44d2878b12b648ca348c037007200d4348878b05ca0c6444288d7031a23662c294108d2300cc01b8039006a27d44b2899f140248cc13188b9240606344368849118206bc2fe84a28abb1e349a6869113fe27e44b2855d13e11a4646c86910bc600cc01b89bb145229f455c86df04c61e2c145895b10d1236651689791502157455846918d22236451689790aba2a02348c037007200d44dd8a2914fa0b943c583191106221447088d723fa06343488ab291b300cc01a88d912e626cc511826302ee0b9413948d9807200dc01a853f0f16157c46c85e1110e0c641728a1f2d4a5252252c4a52a5a26fe01980391dcd23fe34588fe93031e0c76993a524d925de079853292c3020c0c3495b806e00d476848c3ad2a0a2a348c585265d193e019803908f21b74c768ed28abb00cc01a81771db63b740d644a58db226021bec7872a190a1e15188c312c225dc1438adf0f1e2c3476c8a7125da168c2f88aa6857703c4170428792ee258414396492d462b8a143c2870576592457142bb8f1e592415d8a7306e61f142d185f115510aeeb2482a3325a256c34986910cca1bf401c80350b0a16b42d18e731d222a5455487830a7a15743cf88d510d62454327864d0436109c1be89eb0e3639dc06182bb2d050df636d8ecb13990a1e15186172c921f34019803700722b8c4ad8afd0d16))) (q (ReplayFast.packedGroup 6 0x1d745a88cb931564aec2d198ad1995103e2a886650dde641440e8a5b001e18544758be117c61b8c5f291151556240c0428bd085d31544332881d147e23ac724800f14b6267c1b28899149e102458d83651136212444b8881117222644cf8e59147e23ac40e8a5b001e154433282e91c920b942c287a3050e0e7c2048c07024606341778a530822081c97a81710351102647087d10dc6445460a8bd5184a11dc132977286cb1544332881d147e23ac72482e5001e296c72c839f320a1bbc1c093db0d5654645328b1f15562c72174ce490092011c4d889c5135a1c0c328891111ee44544db41458bd2179c6b9409d8c0263e2007c3730f1a28d4377851b0b0a20744758a3f1c6e39641cf86650d2e29bc27a85210c020264371800f028a0ba43c391150826290c481952f0eba0272174d90516a2077c65e41458cca20744758a3f1cb20e7c7248119163e077c61041198f120b9437191150826240ca97809da4521ad41c0409994b6207430a88eb0fa228fcc82899f0f1a299402c82e51c921e244d78c0f00ee16a46038c090a7a1e7c43d899880b3296cc8292af1955003e53786970dde146c72c8a5b133e003c1ec8a3c801f003cc82947b2055003e71b8a6f0c02148439e881d0c4a6414a9486650dde396452d870d305a146ca3d88eb147e1e8c4cf8287073e1e343e98a7107b2003c02c82e90f12392417286e30bae123c36a825d0702226444b922911c222044a491150c520c441018207163e26dc204840f0232026404e811d12b1016631295290cca1e8c4b3814500b2222c41a889106c9259e34b8a1d12ce02844d1488b91162d421b2c625082660c487b90e7047e0d9202cc5850c4a29cc88a8413148660c448190f721ce1d749148059070529ce095888b81422f92007cf3b1e6e053c11f831106ca222c417885314e604a400780ff298a21640954a738c4a104cc188f4094e31cf434b851b07e228f60b48b25147929be40e99050dde396452d870d305a51ec51f874507ca0f5c3ff910920c21894a94914123223dd4188819f16c129965a68e491635296e40e8625292a641451f88eb103a596471b85d10aa21994957980f0bc6296a0c7d5ed2bde063a527ca4f0aa1296e6198e4919a12076b52881d255e2f0240ed2af146e23ac51f8a6514b6207444d8849113222fc1318e59073e1e345378de126d23564bb88da294df17846c08a69292a3562534c0a10dd6642a532ca3711d628fc71b8e59073e64143c6934d14ca173c05092af19c237846d195210246226444b889b117e22e442492bb14cf279c0d68d81303e36ea532d2af1ab1296e9578dd08d6f098c37586b694af02840b9944091d715443458e59077223ac9578d2c91d739641dc990511d64abc64f4a51a6d2173c6479967192923ae2a886651cb20ee452b941f1216235c5288787073e5044957858516ea048c4758c1694af4abc6014a4f8d2e1bbc527941094a3396495783b91a1d0ace15984df0da9293e1e58a4e947f39641dc839f320a1bbc4cf878d0fa60f043ff941106e628d41ba96a508e6199452787e5009a449450e8e6707e203dc73886c324ce28fc0a1932529fa0b8c6878d2d1806327c7218b74947f1e341ba899f07820dcc3779411146a293c3f2804d08e644947338a1d07e203dc73886c313761994b5287ff1cb20e7cc8287d314a248bc99294fd05c6295451f83c317b929561e18c54947f0f0c51f8b4894a30f04b5287ff320a331c2ac8c28949f11cc1b98e1f247603dc592816906ae013c50e4a498246374a51fce43190919d60bb8675318d28f61b983570fca013c16c8e1f247628744d395e49263546c5f2462185ca24c22cfc59f0c426222200c5470802172a51dc70d161128deb248c3c924b0d5c492824f0d3928c6ad38a22945b44ec8c68311209928a683a947b23d51e5e3cb904c94475304889897294230bd410949bb83ce07944dd8a1d0b56181c3a449bb83ce079473f8a1d0a56557a4b9c2f106da0ce2489c4070826191c6f0464d9bc219941be8d251872098c17283a10dca0824a0f8c1712062434914886f070e0a2c0cc8bb88acb199ca0f43bb8f3a244c467940f0c9a15943d6437daf8a0eec67283b9198e0df491f8ce086fb33941dd837d19a226ec65589731403178c66d49bb877633941dc8b410d820df46688bf10dca18942d98c5528a205bc93784992e32104c57289bb11de339c45f981d32be51124ddc7010dc618541be8ce507763344534825f17e1263e0d08f4a886b407c0d18f1487770ee491f83b9077610d23d2c9bb07d51d3e29f8c13165a11e4091817315fe490c2de443586fa339421a874f1ba22ebc6c9812306060ee45a083c504de497c81647558a7e11e420993fd11f6242c2fb88c109411d3e21a837d19ca0ee43aa874f0eb21d742a2853f1b4608246c58b41078a514417c85b304ba31ac3d28883174652841d6814128260c523d2c6e511c22894a0f8d690cca509494b475599ca1d546d18755086a08244c784350dca082430a8ce507722d04a2885b304ba05bc3d28c6b17460eb45008a1111de21ac5128285302235a2508c5bd08fa52546b44a019b563a2487547a58f4a0df42eb498f860633941dc89731a822e8c5a083c5075a02841378b43042e3d3247dc41326a64ff23aac43519ca0f14a288b4104de0c0c10b816f0eaa) (q (ReplayFast.packedGroup 6 0x10443f886bb247e4bec00787d300b20a8416883cf1a5a2f042ac8de10742548405081231132225c44d88bf1172212493f8a66854310443c69211040a173c97d805905ea1fc435d923f0fa60b141508b6d140e3424050812324c240f2150c2c504be10443c69211040a173c97d8059247e0b94a90989111322f044398ed9054202ec5c642d198b22cfc6348c850742048c76c92610a5e4142102c78d247e1fc4007851111ee08143a782d1060237146e6850117560eb405089fe86031d3c47b82050a220cb417a84110f1a1fc4360923f25f6003c46c8d2b0602248c68c4301a9ca0e6c10b83010f2e51eca9148d98e9e23dc10284110f1a1fc436b801914162da2168d9370f1a1d3c10288f70a220cb417a84110fe21b0491f92fb001e23645d58db11b1e37341d680a10a7a048c1688d172a4248a44cc42d1a5520b4463882c5207923663c6874f040a23dc288832d05ea10443f886c1247e4bec3c48209124e2e645d2853d11b223ea493cd2b24823414a7282d1042e1e5a3a7c2050f1a1fc435c87f9186509ce29e9775260108165058511065a0bd491f800f0e9e249c1028d2d1a4e0f3c62c84790f9e2db450380a102e639d45444205924e1d3c288847911ee0cb4208878d0fe21b5c35c923f001e0b941d082632a42226444d88bf10d621244db80a102ee216490199190a365ca42538e7504e6566c0d6814d040a039426b872315ae17524dbc7f91781249e3a788f708221e343f886d700321d3c4db88f70a220cb417a800f124e2d9a4dbc74f11ee14443c687f10d72268e92087f916e9249e49192411a15248e1d68209247e248c8d99529227d248e3c687f10d7248fc97d86650322199ca3d99350f2e444c330474f91ee48fc51b8a9f0f1a4bec3a78c2891ef0bd43c687f10d7223dc3fc8bf091ef0bd447b878d0fe21ae43fc8cd091ef282c28882f50822003c47b8cc31936098c5ae98b12ee123de28882f5082248fc4db892304c6249c65f8b5911ee5dc2493c2f50f1a1fc435c923f124e1fe44e2492784c614fc3c384130e42235446c8556924711e417a878d242248fc64b8c99192614fc3c38413169629447168191117a1614bec45118a2250423cbc3ad0412377c85c9573032651ac8724641843254a41bd87c88a230bd43c692fb0a22329c69e947b16f2048c49190588a2314441be878d0fe21ae497d87f919f205dc5c1451185ea1e343f886b9247e4bec1be87f9195635646098cf9103a2e0c0918a44865b0bd43c687f10dae1ae491f92fb02de56bca0897ed065a1fe41be8cd1103a2fc46708cab16c25c6448c988e865b1e3490892fb0bae1904196878d0fe21ae43fc92112822570c91f92fb2fda1614ad7816f05ea1b5c30185a30f2e249c4d189c52e32048c48c8510938b0df440e49a3946e0eb40508f130246368a493cba30f165c6429f88ed1172155c2098bc08f2f1e5c5cc8ba517562c843c5853d041223ea3cbc9270f2e28da493c3ad0142249c4d14641865a1e343f886b90ff25044ae192fb247e190469e8b791a8e486c605464182de35046ac864118250cb617a923f0659006617283a1003126de3c692fb0bea175c90849b1a5f6175a4d7d8ff08263b524d6c2f508221e3497d805917c1268e65d8b991b1e385469e479797ce302c60f879708263da24cfc0eb07dd25be0769387078e062a4b3c51f0a3201da484c7870f1633823cbc923183e104c4844435886a3cfc87e81a5203d10d63cb81a10869256628084f9172125265d98b7b09f62e2a17ac3790f1a1fc435d923f0fa6256417a8949066d0bd617a84b5255925661bc833312931a9c9f6492398160eb46534919882623bc47688bf117251140d28afe9213048c78b81a32041006e00d890923f9244651b8cdd075a2ef2208c78d082228d247bca37074262da208c96f0f1a1fc435c83c1247e003c12c84110d3a5e9c207441192de0f04007841111d701bc03a82e085330a6467884ff19d9222e85e90d90e4a438a41ac27d1ed51ade1d386b6903b331c61485591a1d1e961be8d308ca3179c2f18db48c53075484145518bf617e48f24411a47e003c3c6941106e628d49c287a5009a2492207c3730f491026abc821905a60ae2174c2e918260f3c1e18bd285d3282c5f9409986e6270a02cc05905d20df42048099276233e204cc3030e2602643c682e507425484914836527623562204c2e9081e0b94204440f86fa3b6467c440985d2102476c8d5c88130ba400784091db2357a204c05905d23b642079521112e220445c83a10f1a35643798b8308125042207c6671c9110262c28d4102460bbca16818c86cb1b949bd42e980b20ba469b800f1a9a0df46a88cf1079e098ca908c5f11320b1443993e685d317a4b248d3a813b0d6c0ff87c50c8e1614203818c813319fcc834059981a01642f48c0480b33b64609400fa822154433286970d2a0ba406880990aa2199440e8a3f11d6016472486ef1c6e296c00782e901a2027470f899f06ca102444c4059801e1544332899f320a28fc40e805911d50ba62a8881d320a19944cf8a3f001e23ac1748059881e104402c451b909229a2208c2630b0a38dc72c839f08222d3c6568a9714862264b54441188ee10446608b5b222a54b4716441188ee1b9413186150fa21c0cbb9976d123222644778903117624441c091151246) (ReplayFast.packedGroup 6 0x1d54914890b175a0e1c460816f31fe482c5c84205835a17d404e8085077a1e343e9861d0de64e3c10285d68a230b94282c2630967048c0d74301810a0ee41808385ac922dd2180c123035a0c0404e8093010a0ef41dc800f0f1a504451a947b2a520e1492080a11a4e1404230cf1f2d3241b21c2cd7719e50c060d685f5013a02141de83b90f1a1f4c30e86f3271e175c2a381ef282223d438b8299adc600a4b998730835b02740498085077a0ee4007878d0fa606b4c9b8cf116d6325c6908d1f0142048c30e86f3271e49842eb854711ea5b8c01497330166482c14c8552835b64dc0d642f581421b7c13184792eae05dc47788f3117e21ac96684a72e521c8c54841ad8126098c04e8085077a0bd40d68ca916ae0c042eb8ccb271e5d5c669872111dd0c0604283bd035a0274654809305ea1b7c13187d1073e003c3c6830119a618543c38413001607bc171838513be482c66a816f30ae54321c2cca9195e60bc37f922c8603151c04283bd035a280c04e83b90f1a1f4c23041ad8126027404283bd07720e7c007878d0fa606b44bd83010a8e0e14230c6f311ea5b8c01484932e6624aa1c2cb7b05ca098c3c68bb1242e08241b284132452006c1c3835b02de4ab490595290a5e25248a14301810a2dec3c583bd0f1a175c5d4938f0a7e2ec490b8209082623ec8a285850c8106b609182e50126098c04e8085073e05c43a1889b109206b4050805907821ff46a842f5801e619a04ec085077a0ee41cf800f0f1a59649a682f5070a02746e38cd70542348204ec08507721e349a6965905ea027468a8385077a325c0918301031605cc80c409d81261b7c1c282f50dee1e349a69659010a0ef41cf8461199602741e18dcb079e31ba04ec2e502461e2ca908019112e371445c888114a6027418c4461870a0bd4b2c8093010a0ef41cf878d0542336c1e78ed918a20cb4657438585ea1e349a69659012602141dc839f001e2ecc5d48b6b17720f3c76c8b3d065a2e2a17ac78d269a003c17a83850bc62eb21c2c78d269a02141dc82f5070a2da45ba8ed915490e16049838505ea1e349a68461079e3b642f18b8916760f0ca1a8e9b2a41118617a878d269a10462f18bae881f013c1278076870b0bd43c6934d012602141de83b9073e003c5aa89a516962d841e78ed9165e2d3c196c2c50be50bd61b982f50f1a02141de8301269a59641dc800f0f8a16a4196818b070a178c64a438583be05c480c90c1216e00d408f83e503d203a407b90bd01a20cc486c85051425001e1e78ed91922001c626432d8bc63332180d47b19be1f12174c2e505d2024a17ac2f50f1a4d3404283b90bc6347476c85e919f90bd60918093010a0e7c17282e984c606be0ef81712b2e1d0a049c0932c922cb2049c1af0f1a02141dc8093146e64dca088585146a1994174839f0602235446888e12452445410a934d054230cc1e782f4860306bc091878d001e02141dc8093146e64dca088585077a51ec51a866505d20dcc1cf8301042a4d341508c2f185a30cc1e78ed9079a2f5c60c89f909fe0f0ca63905a8603104c0c642e98f162c645fc812305d2156c0c6853f08262fdc9a68bf285d32354470911517e64d342f18bf6812702141dc80932c92300a0eec57506a9024e9c786f30c7e18740d7878b010a0ef41dc839f0f1a1f4c0ee934d2ed650441b98a350b0a16a434982e911ea5eec20384c309660c04590895f0a7e28bc03b85570126234458a922928610c061cf8123054206344de88d1145e01dc914809305eb0e145eb409384da02fc0c5809285d316143c5853b0ee615d41aa83532af20f041e58647080e155c468922912364f6c58a42a185ca14fc0bb975313310856174805883bb4e3c379861d010a0ef43c687d303ba08162a381ef11ea5b8c011802913da1cc20eed9370bad06be04283bd035e64dc5f441af810a0ef45f88ed90bd22f8a042c00f0f1a1f4c90887f125f648fc35d82f5040a173c0428a37135a06bc5f48b1717ca2fb42098501242e498483391cd234a5a640d28f7e835f48fc0428a370f1a484410285cf135a0bd43f886bb25f61f4c0d7895f163e104c0ee81ef242e498483391a5061e0c4c8c98215228d06be3c680850fe21ae40d787f9185107763c69211040a173c007941106e628d420783cb245e51e41f9825905c106be091878d242208142e78085135a48fc51b841305ea1fc435d92fb0fa6485c9309066810b06bc04284110f1a1fc436b8019082208140d78a0b010a1e3490885cf25f601643f886b91346282c3c687f10d721fe468740858f1a0bd497d8085153e32aa042ca0b035e18543c69211040a173c17a87f10dae48fc97d82a103ba2d445a58b570f0e104c2808301127e2d841e78b2f1db202145a74301a34a5fc48d541dd8542282c0d7878d242208142e782f5247e4bec00780a103ba0e9c18041dd993e325c64983cf0a02104c62592171db20b1429781dc860305c4b4b42d188c2609c21242a1941606bc17a923f001e326c5ae8cc33162203454f86cc835f282c3c682f5082248fc97d800f0542337469389111aaa2ef46cf82632a4202840918899112e226c435888110925ca45298ae1035d0a86102878d2422173c17a84110fe21ae491f92fb0602016415082d10a0237841e78c7486031fe467042d18f1a484410285cf05ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa66131853d05ca1f44091878b0c2e0a9443d86751bc221fc4688dcb0de60bbc9a681ff1aa2244c2af41f983f208561bd853d001e0b943e8801902461e2c1b9878d1872161c96488d10bbe30cc9a6821505321e7c9568c410cca270c5218a36853321ec4288617146e270c62042738c8e101c13941f984c6003c172837b0032048c042839f035d00660fc80850772001c1b982a1001e0a645ba878d165a2f0436f87c5255a4e1400c85b10cca0f040b4867105860fc2152c61505ca1f443cf970d0ac907e6007808507720ef4003837306f60a645ba82e50fa21e2c1cf878d0de6270c5968ba717722f1c131853d0b0e185c3cf973d10f6225c46883810aae0f0420386472f7655e40fc8350853302141dc8b75165a003c17287d10f1a4da41bd878b05420dcc00386df04c60a642e7878d17062e9cc708baf08f20a945e389c30f8a4ab45e085850cca290a152c6170dfa5e2a14cc263001e0b943e8878d26d20dec3c582a1000e02141cf87ef271e1b045c18ba71782104c29e861523fa240c486922910f621bca90879f007e4cb41e08bc705d218ba007c37b0542001c04283bd07720e7c3c69411146a1614332800f17e2327c5b08cdb26d20d24655938f05ea173c668400f8f1a28d433294110b0a0dec0038085077a003c3f7938f0dee0d22007c0070bea016404287ed28220dcc9c280070bea16c40b48071001e48bc15282e107e2057c3c68a3525660174332858506f60ef41dc87d3269a0a641a4cce1199232ac29e8a4285330d241aa82fb05310d26abc83492a750a96a088373270a001c2d8815f02d21e3451a800f2566017404283bd0fa60f2c49283f106ae1bcc9c79579054a08ac156864713561b5420e84930bad0dee04283bd06f6331a288c62513890dee5d180850772343c614878d146a504417282a106e6001c04283bd07720e7c40e8d8b1386369c30b86fd06f6364c35b851086f720749c786f304c611cca3d934d0b9e350452e8d9b245e16c4050837b0a0202d40b488991e323d0c0c983868543003c6d58085077a003c673800f188a18fc131878d001e1b5c38b812305ca001c04283bd073e5044a3d82a10e6214f44cc92290e851cc66dc8db3271e4d342e78d43245e028405a8f1e8e2f003c5e546d7801e2f2c31f82e5010a0e7c007878d024628d43328c17188918fe00787a48be7173c9b145599b7636d4920934d1a8914466a096590bbe366a1bdc81d1b361404461436582460824819432da20e417c0c990ca860356bc07d4137826e2c4c0d881b91f750ba616196f4813b185c37e86b68127177c615406581d601da02cc6511b6e17b46e5400780ca02141dc809d000e1ff4687400785d2098c049805901421bac0328085077a0ee41cf8171060247cc4238841117e48a4913838705ca001c6634301812601641748065010a0ef40079937197a365c6cd82e5079e319c1e1989085d3027403287fd1851027603280850f1a0f543e285a3013a30846148ed90bd2305204ec00f010a0ee4032805901260f5c1ec878d07aa1f142d182e9078202740b881df10b1027600780850772019402c809307ae0f643c683d50f8a168c17483bd013a32f2174c49917ea341c6858d0f0a02077c1e78ed918ae14bc16290f0813b024c042805907820b943c683d50f8a168c032800f1b2e62441e58c668127019404283bd07720e7c0078b51163e2d9c5cf82e517460f3c76c8b37170a0f0cc608e9b28690166c9b8093013a019402c83c10ffa3502102c0e901d60fc20d6c4850e2613b2080c04d009e0d5a04ec0650f1a4d3404e8ed91b2659642f18d9a813b02743c6934d2cb20194042839f001e04046c68c211ace365c6cd83cf065a319a080c0650f1a4d342f185e91ac902763c6934d2cb2019404283b91a0e34146878ed90bc233ea049c065010a0ef41dc8c930126019404283bd198d024e0328085077a0f3c76c8ca3010a0ef41cf800f0f1a4d344988cbb1986313c1968cac80cb02141de809d035a0ba403280930bd23282049c085077a027417480651db232aa032c2e9035a02740498085077a003c3c686eb040a485c1808787082604040328b5d01420d94a228ccd241656bc7bf4065812606b43c682050602104c3c3850100ca02842518365917a22b44c4977e80cb06b4280800f010a0ef4049809d05d21e34102921706f60c0420985f512d6451c8e689f52d3250447bf85a700ca09f48bf4101882617d42978e390bea14bc209800b0fa62d744d98cb301421f4413184f902023ddc4e786fb01661fb4aed4301835a0ba404e8093010a0ef41dc800f19322d641808ed919c10c0613187d119ba140437585f50a5e32c493f86ff08ee22ec774891685d306b42fa809d012602141cf800f0f1a0c0410292170a220dec17485f30a020d94297863f0ab119060be96a68c7f0824209914286cb485c17282631db218fc905816f070e48a41b28bc08c7f17d42eb8e27178117ce174820506f6144404981ad013a003c5be82090be63b645c145f38bea14bc5bb84ff229115660d682e9040a2f0476c85e91719154e131888310fe2214435922910925ca4a90947505860f04aa5437b810a0ef410c952906f64ab2174c085035a048c1cf82e9060114463c68085073e0c040d6809d001e024c102851105ca098c3c58b7f177a1bac104836527fa) (ReplayFast.packedGroup 6 0xba41ff95ad294e26fa396c8bb0e592b3e23c803c9593068c0d08f1e958b3f040de8a1288a7116422991c4958705340a9904a957f07347fb4927837a420a48dd0e120ea06647c441b99236249c0cf81b895773e9c88241b99e4606e47814ab99506067c53e4ab781aa036c7844ab3833e3d82558c2ff00612aae041838d030d13fe8908f8923ce13fc83a4aa98e4a4732553c7251ffd2a960c981a1218d153690e84cf2fb6153423593d2953f176431f4a918bb25c2245dc0e111752a3e0cc819b1ee12a2e80b81a51e652a260cf8f34950f42bc84a872521512a1639291be93c327848704a3fa36243840ce8f88947b28fc51e910095032a0485b9093038e4422541cf611f161c947c14a81950243340dd9082950306d49cb4a7da08641dc392906c93b7000c19287c28c7f479c8c4872523dd06c631f81b113b529cec0b912094e311bc29c49dd800e17724edcfbd0372420a0d8c1b303623ec23cfc79f224126264c490bc8f3f276c87041378f3e04dc4ee8b128e631cc489046898d1201da537d0691f02066486b4a69a49e43d218fc31f2751299e3b9835494c3133ca6d848508d629841fd84e880831b040204a65899e00a42459646947f28fc7b68195218928fe0cb8a3e93874ccc2e5494993862522503ca071f35284619b8a1106652976178833694b755e49d4835089ff067c27f49b7889e26dcb1281b91fd1236602288d894af11acb3b4a4f80ea293a528c06f00d616d2527c0710b691e7e09b90808e2307d43884731a48e40540ca8f1a8e331e7c38c87311e5240324e1d7171ede067c82b494d93861cbc36d894d0fc528fe0d18f30947b3d1c0ce90b494273c940cf900894174dbca598ef292f758cc058495992f62564813497bae4e068c0d08f1a92b35c847a34949a20640a40d28f488f6f19cc3368d528f6b1c7c3da4149829225ea27fc71f1292256427f8b768f6b2eec5e2474b8f6a1d2c3db4a07833e3c1a501c0fb2bd927fe178833893f307dc10b48778db21dec43b8b44939f2094b1549c3b27a38046f74975a6d611cc4ba49bd8de65b724d6c035007200cc78b493f927e26b246cc04911b126de2278455214525ee4bd90010296406a005c4070016578c9d149b39cca13a249fc0e1127d26b649f80e501ba3d0a4d2c035006e00cc7874717934a08fc123914c8daf1c5c36b4927924e3f1a4bac6a10d320954bf4448d89de13ac24684448daf384436b8fb303a241e20a4c14d029120ae11f8247225d02f64ba882b0179269689a82412331268e027824b00ed266687a8fd5037242524c4d0f5036242524c3ce1b1fce44240dc90a0924b053c0a891968e5f1cbc0f040e381c624924bdc14f029a051c84240658096019238bc6d70e2e06fc0dd8fa092bf257c8f4845323b1257e22e844f23bd24fe49f80db01c63d6a49fcf3901be43c2396c72d1f7e034c79c4931926224fc06f80d91df924fe7a180d31f8d24c606d80e301aa3c0a493c1d3211905260a981492005249606a8ff68e5f19b46ee472d81b6035477f46a58e5e1a9439649238db61de4753491d8d7a1b3c265491ba046401c0dc8f9692274de407d49118976576247bc6730cce30fa46cc0431f5522ee06b80dd1df922ae07e81388ab303b42ac412b829e538409545b788ca15dc0af85b685d7178c17541038206537a44dd235000619d2436c86d22ce08f489a486d847e090c896423b90da08ec122823722b108ee4369153047645a2436c239048e090c8aa4859a2b608dc8b54851861e0c4c89947a585f23aaa3cfc719034624723cbc0a128891d3e17283a10ce24b9c52c4731833606747864719a5de35aa38bd07d216606e47db46d78dae072c0da81c71f451b5e70881b303623ea233ac575069519360ca81931e3d18fe31f81cd1c2518fe7d981d320f118e677f8f9303323ed2317d1e71f12127c8e945df89b2134c7f9400588aa0012065c0cb268a1c622c3ce611ec1157ea128b948ab311a429c45538f16510a216c0030c3e52d21bdc16701ee261a1a4c00703c10ba60019828802b012c00a42a587ee228c455841708590a860fb821085330094063408f8112023c15e42738c72444a0fcd4f52aa502160b485b08033104c51b400f80e2620a003c007079a1ff4003c08507720e7c3c682a106f6003c3c58019024607e400382730532300c67c86df2482028469686f3271e173c69292c90a02517a14cc27306f607e40078019024602141dc839f180633e452b8d1c84e707e404283b90f1a59649a682159a4a178c68e400783f202141dc80071a2507e63c681f926d2003c172837b0032048c3c582a106e6001c10a8c2b182614f436e8273146e104c2af88d5255a23848fd42738a7a1e349b48c130fa24e3c4e185cf188230ccb9e88ed2ead08563c681f926d2003c172801906f60a841b98085077a0e7c131821505320a94379938f1386173c1398d4b1aba185c3cf867484e70b943e881230f160bd42a98dd505de185c3cf81ff04e50a96029878d26d2048c3e992611ab20bd46e885cf20e90a661728123182e199495642158f1a07e49b4801906f6003c3c58007010a0ef44368dbb248235120fcc00f06f60064091878b000e02141de878d03f230ac4368dbb1ba615620fcc019001e0dec1508373010a0e7c3c6821503f20a946f1879f05310a964e1864d2559)) (q (ReplayFast.packedGroup 6 0x61c1c681ee8793001c2ec4253809a2b4a05fc5750cea2d6c47a80bf01161c744d540a997521ff2040c1b301521c7c23780812bce16e40af816b233a5864569846f0a7212f427383c918fe094a1e4c4e7097a482c2ec87d304a72ae41f840a98102579c12981b3015215d494483c92946175c1fb80b0879306cc04082530152569c53489bf0792070c63f85dd17361fac2fd867523710fde04385ca84a7094c5de80812bce4d1c1e44253815202042db815f3012539c32f87f92b4e579c944871f14d226fc5cd85fb1c0e47a2070c199111502a60408a872bce4a240de8a68810316a404092d501022ef41298577010202a44af89db14fa1e8c54180e106830f6456840e195120cc401a80e103ae0f8c1ec9191260e46fa19ec3e30f85094e54380810152094c152c1d31fa9094e0e980e1954e3fda054c5a920d502062d485a703661c7c2b18b430aea15dc0408a690682276c38f8a69299a126425b80a90e5a443c3d98f4b2056448c87a911722223f3412284db067a2d14152811f139d02a6534801504661c7c58e84d1221e1ecc7a5902b224643d488b9111168a037415280e1104a053c08f90fb0152094c6d2434194e214bc07687e30bba1e34a5592ac867b012440a8057114a229c1fb423b8482091c11d833d224d0386024844c81031c7c0d98901168615dc0408a710a5e03b43f18341255a1772040c71f0b4e06cc48094cd168615dc4ed8563093212f425b89d9127e02040008eb50382070c7ea842f22ed020677d81c103863ffc21791be8003114c12280e1009226b4a618807102a213441288af114a0fdc7bf9067033e020405285e90001276677181c103863fcc8da842f963a03b42738ab8882f3dfc0cf906687ef0fdc20b842e927f15d40a68ac31cba1ef4a554901968615dc0d989db0ac60f2463f8341255a177424c893f29e624044fd493f92be29f4541893f137e2f4c4ec9183175a46024ecc0350f46091439291d9232a01244ec4bd3a3d2477c5d6c5fb2bd12d0e0d9871f124e2d0c5d68a689687249c0d9871f16862eb65d68ad318fe12f458e84e70112574c4b8838f0b061d94c004bad8a5e175c2ee87d70a8e1e343f6858329722c6c2719860968706f454349db93b651ea56fc2c5180506ce77a81b3175a2b7c239961695bf2eb40d98b4317a6579c12b94a302d6610c56f4bd383662eb45e2c25702be249a56fd3d707e12b4e56f8ad296872eb40d98b4304ae0594bff8d7b17352d0e5d681b30e3e2d0c12b919d02ca3b64bff8410977b03bc9444bbba24207047fe4bad8c7e06cc23785b902d205ac1f8815f0e3e467490793d7124d2aae0859460953f44840de90ac907352dc416c82d0f3f20e441544ffa8461a64127929a836706cc2ba8a9f0f72001c77b921529fa0bc41df41b383662a7c3df83f10b5207a407491bd215a07447fe43c994d206dc44541b387b206cc2d3879f0fae151c90786a7153e1ee4a828bad15560f2427f4bada43a06c4a7984fe953f06cc31f479f87b2001c0d98a9f0f723bdc33a93d70f3d2eae756835297531f5433a4b9b9736025c0f0441188222ee2002c0df000927a63b989e8974b1f3cbeb42878f460a1a2aec6df0ab92b9e0ad906a846b0dbc5734221846a0882455c14729d120ae0a388aa890f090c4154483890e120a067c70d019d2e7e2d194268647094c191471184921c425bdc04b1d6d26ae08089aa8a833b3c2a04579805615e223fc77d08fd2c861e88ea89443059418e401781be005a322c77d0c890b3e07282ce90af08fc42b496f8f0a31e22a6c6fd14410f263eb854d14ca2dea0d9cef50b52169c1e4920f164201340d980ed1c8e25ba5ccd0e1039e46f25c6d177039e42f25c5ce8f036e3a0a4b7d2d507e225bc5b4d121036e43820d9cb210aee0f2490785a90fc60d040d949e3a33641d487089e3229d06ce96a83f127ae06ca590c3c9241e16a496a8b2109ca160c2a58b68964316a496a83c9241e2c825c2c38b07e12c8609b818b07162c825b4d45d0f3d2c867e081c3037a427a1e4c71f16861c7c59b8b1d16421ff41e48b6896433bdc353871f166e169ca658b20950b2a148dc43418682647a5bec1c11f752aae3ba94b915552deea5c8b1b030d2de658d818a85d70bacc074b7780ee3a744f84b69831606ca5adc04d0aea28ba5acd73121dd2d1688b95d122212d0e90798430a5d2d0602480431fe12cfe3e986a68fc71b1436784f28cbb1f8c3c1865c967b1e3c34987c28367438489081b31ff91526ad68a090a92160a59dd3b32c06160a59bc46f165f03dc29b4b21affe2c5258ec0ed22e12c6e3ec93f8962b2ee45ca85e1175d2aa68ea8aa922fd2986b9694c90d7a2982589d0ad237a071c8704b0d83a642b2571d5150c551ede3db8ae285731ae436082b88d234f0c1ce41ad835a1a42582c14d20912bee01a89d895e73e6c78381991f752bc601380ac87334f0c1cc4691890a532434884ce924f249c85b81c921252bbe0769386924f06dc4934aeba2423e240ca90e095c7356c6ab4ae188e655d434c48bb88de22ea55fcabf21b12b7e0e081bd1f61177e2ef8c8095b31d9c1aa4ad7877e0fca569d09303a63f32568cfd503ae45da47bc8f7146d2ae6159893a9513037406f9182893b127488249bf957229a2326d3110c9a2a2480c48bb81da14ca1ffc36d12e6) (q (ReplayFast.packedGroup 6 0xcf44f982571b3635a42f0892f1b25095e0c689f3073e16a405786a70a2e0cf400183790f86195c12b83ff0a524b544e982a710e90ffe0c6833d015e001c37887450d4e24bc1ff8a9084af24bc12b46718f0651dc9a086598dc228da32bc68b0cca2e8c5968bc12892254c47096cb03fe25ca323ccab12823382313cc6112823212311cd511282378230eccdb0bd232da2dbc6650d1615264a08bc08a2f0634003839f1b5e37b45e78d35067a000c1bc87c318921a2c1318dfd02e2145c6b18a97108e47ca28bc9f310e113fe6b18daf2fda23f46fe444dac8615d490a418d831a1132229d46b1f11113600385dd00020e7c2c28e091b56357c5e587830dce1f7c4a98951129622fc45c88e9089a375cbab853f1a62156c1db90f2889b2f2c6af8de7241e361495d8c4487ef0dccab0433d800e0efa0c6c00700020e7c2c28e091b561e0c19e83b721e6339c622920912a222e4440818d0ab6101c3ae831903fe1b3437a9416867b001c0008e091b561e0c5e585a7073e16146988171067a000c1bc87c3188a06cc1319449078225444a5895507e222e4914884903b20e1c0d581a90eba0b8c04a81170aae07bc1a989f1080e176459284ce867b2f2c6d580071c120e7c8798ce7067a07641e4c2e503522104425922912ae202a19ec2e5000e38241cf858507920cf41f8835b0f7a292c4b788850dc2235c6fb818d080e5e5219ec0071c120f5419e89290f850f2617280071c12379c3df83f1067a1aac0d7433d87824e4c4a5922927b50c7e6098941146d0aa6031878f0ed20c7c9da42a7878248da12bcd251a3a178468142059a620f0c64441b39c1234c46d59477188903e66448ce71c1234c462286e92c75000600080f90e3e0f841f28e990366187430f871f1d1a1fcc77585fb0e5d06ce38f8e9908de16e40af82a881f306cc10280f900020b0c38f83e5000e0ef41dc833d04ae4e3c27f94251af6078404b872f1b2a341c65e86711841095e3e987ed0e36095c2eb848f054e2c2212bc485054e1aa20d9c20501f200041f28007077a51ec0d98d7b04ae2e6a0d9c205000e579c38f8001067a1f4c3f681b326660a9a12bc2572ffd0ba621c803084af59fc539420580020f5c1f282050bba46f42ee81c32241081600082e901f2095c10285d929e62982102c3e107ae081424287d7241659f404482d30e360a9c27486f511120fdc2d4879884af0ba400083d707ca03e412b8ffd224206fc8de42578d52000438f85d90fae151c9058b0909d659fca7385770a92095c1c689cb0679095e00083d70e3e095c19ec8eb001e16e2174c00107ae0f941f082e92e1606cc10287fd26ce4ccc2ee85c715d62c52174c0f903660ba4235800126ce526c05f84ce85d3000407c81b325864d9ca4d80bf14c9095ea8583be836700041eb83e513f503e638f800108de533c0d980f9077263d40c540f981f2000423783e5153e1c7ca678e3b090a12f42ec87d715a6139cb3040f98002057c23780f90b72057c4d1804d07ae0f8403382178ece0d420d9c1b300020f9449341b3ab4e000423781b307ca1c7c71d8a7324163b6420841b38e3e00042378e3b07ae0f94a678485097a06cc3e980070b72003c0af82a70dad06ce38f800108de38ec90585d8810307347e240018102000438f82571ae211bc0d994cd0c3a187c3118007077a085c77c938b11ed00060d9808104ae35c423782e92606187430f8763073e161428b80011df20f244a6833d1d190f260de8e6a80031c7c6b8846f299a5ac436186cb0ac621845bd950109e6126459b8eb31df23a3472d8ee1029a0002174c9db2b61095e38f81b301025ac43b186bb0c3e2b84959847326ea55fc03b8771000e095cae189f10bb2189c1df425783660204b58871f0ec61aec30f83c915c102a68b08293052e3f42040c1b3015202040b482570b6e1ee422980070bb2151c58d93df05d2113231ac1d503ae3ec22dbc081015205a412b80070a2d161e8308f750332433229cc5872085145e05f81b28907120c28b81c703963ec228bcfbd03a2420a241cfe721420714866444d92e60efa054c48301521134af39346889b06cc054808108e61c7c12b974b00e2057c28b85d70bba2cec226451789060204054825702d60fc41c5871f08e601c4350815f2e961bd463f93d70a8e12244ef8583233a195c26486353001136e06481b0890702040548bc4889b151c3f587ed05d2191a060cab3208502ae12a831e815302a44ee81b2815302043dc87bf08e606cc38f80a9015612f4060869d089a31fc1fb96750cb2195c241867507e1120e5338582815702043dc85a908e60304055844d8366113449340c1836602043dc845304aa120c2ba80c116f22c6c4b9934d077d03062418575018206ca241cad301021ee4493808907ed114e5108b3f25d110be242933281570fdc041842e815302043dc80a90d2611cc2d481b31c6202ac1fb83c885d31f5c0f782e927510f2600380bfae461762054c6f5010219fc34987b90f7e16a423981b30e3e0f2402685750aee02a403b8483017e005428b844d18fe0fdc33a967529520adc38e444d8aea0306003841e817f16a402680770aea10bc07d841f0fa62d6c06080be8793020434985a90792005456943c98366020423986930f7216a42178e57079110be1fb808914050fde63f94b90312) (ReplayFast.packedGroup 6 0x21da519c55b14631ea452946b387460b943c586b285eb0e9c17a4a13b12e4a5493f474d8c2a655a2dec74d0b7906568828f71032a431a49fd8a7127e1272503cf892362069483a43fd87460e9c5f742d187fa0b423adc7790f591d6646188988ea74bdc2ce45bd8eb21d4c3ad86b30b79277617289dc933701dc733899a94074fb4353936e93cb07fcca84305919e1dfc36c8673060a385a4eec12330d1276e1df83ec93b328c4a8540cfafea29ac06747118e220ce21acc00717350936126835893a719cca0f49cfa35e15ac84d49ab8f0e15fa359c7d10d65264e3368922931f569c19c498b883e17124b7c7792a9e513a27fc4ff0e89257e88989fe92af028479a494d868e0ada49fc1a5131d064e82c91050326431a494c1652b69030606090f4834306848d846cf891256fa17fc26f05fe07f205ec6c50d9e13a2021c0430179240635f86c70e7d13be36286cf09dd121e7b19045033242fa11dc487047644dc11e916891fb2a148bb40e194fa038454148f78fae1afc36384892e2523ae85881c9210d22ce2b58567211514de0808baa87ff08e4121915681a72adc0698fcc851b119c146840e8477091411d41c780e601ac29b41c5838e3f9484f81c52195071e1ff8fbb038e3eba41ac8b3106a42740e28fe2906b071c0e58fac8aa323ac2a8883491d7154488f48a5914a4372463c68f0d1a01da459cfb92192074483f48a789be1cec39a9660914b46148d791971f0e41c4450c9b5288e264a442c6811c6521c6274968d09d5218656c87c4909b11b420740d781ba035c780484b92e200a4b0e484185b259f241ac5f7223504960a88124901742dc7e681cb2211188e39a86228b2736dc2f88d7c898f0d9cc2c89c6835b131c0d6458b8b26162c5cb472d8e5a44f441a916e8d871b0c5e747f3a3d642b42b691dc8c471cec31147e396e62d7c1d08b2a834344840d090748f9762c45b747bdb1622ff41d68c9a8f672f3c4fb8b2c8f033a1464f83ab19d503ce07994a28ee301bcc8047698f06331a3b1c22f06ad1cbe00194b48e5b1cb47ae828122551cb613f827b1ea11c761628c6a8daf1e0c3c08785197d1b361b38a8c8d870aa45d146598dd2196235dc73d07e51aae1b8836f00ed1a861d98bde8cff0ea41d78b4a8ceb113cae446718c2a1f44172970d23f919be3e889e48cd70bc41b698252809195e32b85f90bf6478232bd11d0bee4462323c1f704a24fc2313d1210bf247aa311c0f32e25145635f86c70e890bbe386851505de27ca043d4f301665a6404384ee8c3b1de49a045b7942642422a0ca071f9514a682f90cb03323dca28dc70d1ce1145e7cf8295207513fe384847a89db0c4413e8be088f70d94ca7444d81da262a1ffc1cb03a242021fbc70d09e50d96239846f0e8d0c8e8e995d123b90b561e18a4084af089c1ab40f98de2095a031c06300a71b0c3fc805280c7169c2d4806305aa03e4000806307ae1ff46f342efacc213b20c7c04b00a213aa07cc5a70b52018c0c780f91cce0b6e0269642831f018c16d83d70b52169c1f2818f07ae0bbc905831facfa27ea177c3d7187627ea16dd64900024b6207cd64901f2018c2d485a705ab0f841eb81011ccd06ce16a82db00ed03e600380630b52169c1f283d701f2063e1698e7700ca01344c340f98002169c2d4806307ca0f5c0c78205125e03e20c7c1b305ae0b4c73b818f00ca013436b41b39a62375c102817d03650b8e88485fb23710a9e2f185e91ae90a1e378981484af539c3a24063ac92018a0c6cd790bde371a08ec2e50965018e0c680af0d4e001c2d3839f0b0a095c1db82a700c6177408e874709ea5a6414397ed05c630a45d18cc71a82368c3749209014208244a988bf10d6231c25342e385520b8c6098bf113a228dc2a0816f14650b8e3c1944b12a6254445f88b911020b8c6708cab0826028425142e39c520bbc6ac42a9965a2d845c18e4517810a1e057878f0dda0aa44598b3c823b001c2ee811d1852331c9048eaf05c5047634595290cca188c08e8647063e512c4aa884902460d940ef94751ab104762db8b8280c70e7c003818d04ae0edc15387cd015e1a9c2d485a709321bc44f9930b050e018c6148a9b1746331c6d38a991b3635a437492090c2e254c470886b05c61d1c3e5852918d601dc723825f17f608cc59e847b1b460824717941f32a219ac96a92ff1142077c05d811d1f1d0b8e332868b283e368a031c18d13e61bc41cf800704ae0edc15380af0d4e16a42d382e307ee1d1c3e5852907fe018c3c787c31c8e008419143ff876e16a41cf858525aa4bfc1ff8c3917e2307409181df1f1e02ec5ee43ff8f06512c4a888b911020ffc30e82ef824608242ad875d05dd0ffe6f085e91b010fde12b87b908990b8e5968b612892254c47082e30e8e4b541fb42e38cca1a2ca0f8bc0854f02bc3538daf179e33ac7968c49054e17746b184ff1c525a64c9d42a7979e37b405786a70b5227cc6c485e11bb6151c244866f191a077c05d82a70e8e4b5497f8f8e854f199434594fd1bfa0b8c60b4257800e063405786a7073e145c19e800306f21f0c345865704ae17741538d0f1852366c6a08da32642254c4aa88bf0a364aec6c9920f1ad10a9e00183790f861a2c332839f054e0ffc31383cb14450ffe4978a232f860f0433842a799f225046964257831a)))) (q (q (ReplayFast.packedGroup 6 0x7e602981f89443014c5104b0f80a62c3a226c053089927b602989ec9663014c598492f80a624ba353c0530d4d32fe0299700997b014cb304a2f80a628ba0f7c05303dd32ee0298eb89973014c953457980a615e265ac0532ce932c6029965e995f014c9294ab580a62ad2656c0532bb532a602995ea863b014c18e4ca780a6559a651c053295132860299214993b014ca7d4c9b80a653da4bfc05312fd326602994fe992f014ca824c9580a653f249dc0531275324e02992668dab014c36a477580a61dd2640c61118ea12fc29185270a2632042dd8c918316323e3268c85ab4e249a640cc6f0b760afa63cc4911d3d31d62dd85da98e314b42958c6f85f20f1435583f106a20d4c09f89a290cf219c9368d5f053e339a634cb2d24122d8262cc77918b105060a08b3698cf3664bf94c5f8de2556262cd84d15d11da63bc87831b590cfe936833f0ed1315e17293ed16c1302e3ee8c0b1b51314636d86e716fd30be9368c2f269e0eac67a4c3d80a630f22dec1770b79124e014802f092624aa319c6330869313e09d8356989b375c2f68dbe9897042ca138142987f123cba84c3d9fba618a55ec3b715792c5e1f883ef06ce0efa33fc67f16320e9458b4c2fa89e5064a1d8d3e985b4efca1d480d83fe2032612cdc30bda376a281c90706e60f1496087c90936221211bc77924da2544467895311a61b6c61b8ae90a9a5c74bc78047046e140c0ab8b1a89b72e9c2f68bae8267569c09a81332b1a01ac012854f317a136a3afc6fd0ebd308684781c1037a3eb260fc08929d92fb63568dbf19ce36ac5f693a51c99306e62a8c6d1c9a31aa60cc04715d22bda60bd0531ac250bc6234c158d824fc2607c7e124d92ce6363849516721982606c48f2f65301621e8b3891d723ac0db81bd20f52fd693d97648c67070c0eb8bf48697014c3eb834b0f3218cc60297d10e31302e93687830ef22e825facbf51f8512ae3e89341095631ac62a89dd18d902060da8c0b010242ca605c1b703823eda604c36714b9301e70597251b5d3016029834b02161e64319986098032f345e78ba71706195632a8ba297fb014c1a54b1d80a6618a287c7670f89115622a850e836b0f040da49b78a262c72338c7890ce10c2602a89b6841f1e24184407180e2083a204c9f9081126162e989848eab1e1c3aa4b218a9e2c824bac79312e92466371891891f71e1c47d450f893e037cb0092f30a1d00560b58014829b05345a340638b46018a5fdc0630b611ade1d386b697f3042c4b04bf7803e01740974bf59f1e069477e4bf386ce271a553cf87154e41c25f7d29b29e2022cc1d4bed8d5a513c7044b4589122d1226ad60d0d0a393a227c4d5089d17f68dc85fd23752ae6876903b033e3d5239cc7330e7121661f1925c90173e1455c90da87ff0ffc42c419ba35e41c40cd90dc837f4f0c94341b5901606fc0da8fbc94e72cfc5394be381ea0b825d5c6ed2db909361268352926b24d41d883b317c512be25e84af16752a96014972e8327064c5528bab20552fa6bdc87ee97cf1d1ca68874497cb49e49b58211005e10725f0c7450e8e1c2434f4bbd809a0d2c09f8bbc8c3f187c3eb848f28c50bbe1ef83d70e31065ebfa848514d60bba0cac19703292f7e1d683a317fd2f5e077987e966b050c015810d16692d0eaf39288890f2d0c2434bd58ee60d4a392c72523c92bc6578823097a70eb4a204a91999e36445488c30882f105c8884bc5827a193201cc0350072419a0d1d23528f6523a0cbc197313e42da0cbc19703463cd25dec8c70f312eb6b3c8ab69593595472787c88f0b1e147058c8b268234ca552caa5033642da55bc49d15923d2c0d2902a81a72adc0698f4a9757065c80c47258e4a47b25d4d07521c2066c8d84b978296389256fcadf18b52dee2a891f50c4d2de6c0484c896df174cc4c4b5f8d823a8a5adc70d1a5e1d125a2c5152ab662925a1cb43033a06948074b439e22066c7954a8b9516066c0ce8f1c967f04d4099806b2c212c1659f815316092cfe87c814f204d2cee3ec97f891ef067c80246cb8d9623da174c18f05d213aa59bc58100a239f258ec4cf2e1253ccb8d4ae19eda2b848624a658f565f32350c6a1163a478c22c91c6851b0a3432d89388d43116c59b43fd87fa299435048519e0a21447e44b3788aa11748e74b2b847e09047eb4b1d88ae117c8e5422d8c3e08b2344c5a90b4e01da343c6870d1121460cf8f98861b2144817830d208d2c6e22d881a827b04d4099947b02792b8e22d859c95c3066482a4ad982c25782561c2090dca0a2a55cc19920dd2ace13187d12ed92a9e0cc90dc8a1716bc8f2444f889e142a350c3ab0d411c766d5871d18510ff653283fd193929961d683a307623002520ca65186527de52089f707622fc254fd59912352a6e73383ea952f1b645714a919b9e49046a44a85816602d4b4c970b305a00a4013806f00da1d1c38496e30d3d29c6099864c81e7528c0798a510c21299e398838b2631021e38694f3219e021a532c0a11a951c1630b870509491abe357829e9367259c4d94a61a97e360a529c6e917f5292e29286f10995290667583ad189124d665a83ad18350af638a82bc90cf1de43c2cce90f0a382a35bc2632e52219c4749229126916f623c86b7074e16f249fd58d294624fa144c6df058a097c14448778ce6) (q (ReplayFast.packedGroup 6 0x12fe7329231006112be209867085631bb4158867d261a1a3474944ab8e0e1d32216c71327724bac21f94650a96399217ac17d0f060b941d287df007a252c35a940083471b743758b268233592406085cf023210b40d18baf0182046421681a30ba664145ba817d17062e8c5b08b2d05ca0e84c6441a38b9e174c0d186ef1a3a364cbe18c3314820e9c1318327281633420d1c4ab0ba6068c67c8c1304c614fc3e79905000e521c6558d610246194c1728dd3112e503c6ac921f1ab9068e25581730b9e174cb8c88ed117214fcc828007290e0bd4091855b034623b44408c03188e28c435942f5800e6414b8c88ef117e11e45f880a10dd638b43cb82f519c112ae2e98d0f1a821bbc61499050b7a0e9c13186b7103a331c37d865305861e4c44c874509ea230a216c37d01810bd6377923f0f260bd41cf8a851e5e1554a2042f5a51a5af4b7141a381422f4a08cc0c10ba6173c308837d034604640c58d4b0bda3514b4c8195077a2f1208cc119031636ac6eb8d3102e65c6447992cd05ea0ef46738c4504c6194a17ad699032904660c5800705ea37646c98d1d02e2046421683bd19a204f48fa8a4102463c2a216cdd909ea48fc0ca8dd1012a5d7c2098a1e85eb1b740c584f5000e05cc23c82f52d3206541de9487085a14fcb8c88ef11da22fc45c8881094e02846018bf10d62048c519442d92ae30a217ac0071b5a34cc17a8c4686972eb40c941a3800e2e0c5e68baf17962e8c5ba817d2fde5c144798bc1259a48fcc38839f16c250ac59641198fa236d4c7085892fc639ec6e889dd31c50306b2480c1179e030463a8ddb0956151c08c86110afa509c23181a30a5a1004637816c8347118c4978f2d19d6068c2e68d631c121b741a58d890a66550423b86ff01da10b469a84af077e55c2257c7d107820f2c9ed8c8d1132099405d8e2b11cd10b66758393078a2e14624834714260adc646434b9c12118c49781a30a8e382c2e6851f2416277c2718c6f0d5659e4702842d13b619b41a589488957030463a8ddb1b8604646038e0b0b9a358c30884ab1b5e33ac0998f2d204a394472a81c313ba41741e28d3489571f5c001941b05e234d48fa8c4902e2028479785bf0ee90e0e9c38ad28233030463a8ddb0c22046428e8383092736242f88dc28233030463a8ddb0b9a358c6d787d70c2213d42498547173e5f049f68ceb06e604fc28787c91d02272c3328bc907e20fcc6fe890707820e7c08c8d348927030463a8ddb0b9a358c6d78dc327da0dcc6758f2d0f8a1f243c5878f0cca37f4209911526a24c020b6d7330925030630880c102da14942ed84ab09261002255c611018205b429285db18e25ccc200c5470a3a14aca13857d088604fc63c43838a3a14ac2968e472c9a10045cf87c908861cf45c2973282db1844060816d0a3a0aa65d385f1172905b61c186110182149428e852b0a5a1aac154816c87273a1c94342a9827616fcb3c87d705522b4c4fd95a717fa2adc00183be855359e4be28b852b1a1cd439d82a887071844060851d057d0aa62e0813b16760e4c31940c198ea0aa42e68baf0c22030415485cd097e148c2938c6f19210cfe72387c88553030430884f5055231442ed833f1816254c462892f0346509c213960307062e0c5e58ba3172a1bfcc8d8477038213721c1c61101820aa42ed833f0a8e13d497584ae867f03042ed82a90c2213d4497833f0182176cbe08611055204fc5cf84630a8e314428f92eb317a259c723816f0a1e1f2459e840f249a0d441e08e470f8a1ddc63783f3131a0e7c3ef894b2452315c1c1433f98a22e0c5e58ba3172a0cfc94186ff12a62f04469878f0e4e19944d0442d98de0efa20bc0a118890aa606086110552176c49781a3284e118c299897701da27ec55b83c5077d0aa606085db0a8e1844c5e851f0a3224bc63783bf127d030630880c10b9a144c15f40c1818231442fa82a91816254c4a888bf11a622e44678991170626545d38bcb174630045e685892dfa19ec33c9739223e053c6fa8b46855303045d193ed06e61f143c782a88183184406098cf082e249cad381430c9a0094a4b4417827650e4569438f93f604ee07693648183184428c851f0bb604ec060816d924e569cb4c864c8183176c247838f2e6610742df967902de1da4617895111721f5c0b68781026624fc5f684170db610b40858187011227ec1e083cb069e0f5c3c28ab90182306c25582950a2e343c2aa8850885b1aac56993870796276a0b6c003085a11140b68aef13f62ff4569438f8bb613d435597c5078a219c8fa89f71d860fc44a9895517da05bcac682c311a6212493b86a5182e070c43c416d8d560f2c91583f10556307c6278e7682771f5c28f85191c8e143c3e49657317a4fb4ac687c513960e3cb99861f0e261a1c0b6813b0df2332a1c7c3c5071e0fb25c2cb8507e5187e28796570fae272c3e4844524ae312c2078860871f0f141c786f907e2187c9264c759902184463a85130a9b17bc5ca44af97062f2c5e6854d178d014e02984ae99af014ca6a4bbd80a62ef239cc0530e71065e029819699ab014cbf04b3b80a62cea669c05325bd2b660298ad8999f014c9bb4a0380a6280a453c053114d333602997608c47014c311472f80a61cba665c05330c1330e02995f89983014cb89489b80a6226a159c0530565) (ReplayFast.packedGroup 6 0x7040db81c31faa42f48bb810b068a02240ec8b85030d1086302918886ab0c444b6432b8ad63aea18ec25b1c9d06ce3878e9f03661d120cbc1e703ca01da0bdc5ed02f5040636b87de81574abc05584210d16149462f86f1015e040430885a3032e29ec2e682be815702ac26280ab009e007c011804b009a0404210868b0b46581cad6835506560be4bae81b081571084b2c852502021a5c30986110b46581c03580af063a1ee4078868b19860fccb218301222602ac1aa46139ce61842080c9bb020224cc210868b0a4a008c26286032c1e5c22262c3730989040621086950d2e184c736873f0b46581c1ef81008e7f54c4309c4210f721eec4dd84c5809a013c43044218a4a626c480873f149613144dd8420898b017402f80611c811086c4d852512021cfc52586130b5a16ac210805f1c811086c4d85250e7e184c2d5890114961bc426280f11ce60944b45842100524d2239fc73f0a4a1f0a39fc5250de21cfcc4d85ad0b561d2416e80231c82539cb5284208f87626c30883e726b91efe96985c4800b155400247a58e361c549324797879655a20eec72f05e207721b8c3fd06e11c4608c860c812f078404b87108f0b449466147778f9a294a142c6e926e25a54142476980061e942ac4751809a4c9a3a6c7110b4636b22acc3b7242513ce279855909d11d0e03193ec8e2359246cd4663a47e28da330c715045e1984331876304b6119c48781671c9e03a415b46c58dfa264a0bdcd450d8a05ec1e687f930a20bc41b381590e211b163a68d430db61d0c6778ca51a8a60f4362474da55e35123a1d2a11a891cd66f58e1f09be32e2305c1190c151c1e17282630e851b161e78c5c8d6759246a246a583fe2fca348d3690ba61494499879314f65c243a387092c1e11b4014869f00da02b2346c3c316e9169e5b385a7173919fe37787d326d2174c4998793197e29ea2d4ce9f1cce1d122d3cb511c922c7a293c5a700c616a454d4517ac922d2225ccba70f3a2f32256c00306f24fb43e185a914390dc633f87e286bf12e425686d48373033c0dc8119049b16842d28e66837304643ed8277019e0d7c1b8860116be16840dc85cd12661c2428b82f9078a31bcb749287049a4a349bc810b325200c228bc9330d8a1f6c0c58b17124e15d41a2872f15ad0c061f989ff077d06e628a87db0bb6151c2e5937903720c0463741b98fb6176c49781330fb6176c28a85470b9624bc3eb8747077e56bc0dc83ef01f62ef21b8c6010a2a16844f999532772176c28b891e86bf0fa416c836f06e23a7c70f835f0e8e4dfc08c45178e1a277c6f98be700da4e1a271c7792aa110bebe18b7502e634721c1c15f13fa16d4ca984731201033eb2480ce86bf0b6470f83cb045e0ae2184cb0909d61c4cc99414994725a449ad40f3a68e1a42067c1190c0209dc07980cf0726575c2e085bf15a60e4c1e28a51270e052496286ab2dca0aac5c240cf84ee0464079860102da033caeb8ad302932944044938726ca3ab41e58df1326630fa067c2770232033c07985cd14a21804493815f13fa05640a185b5005600942a78473125602c4c5e86c726664e6c2ef8b110c9a2e445c9866d171d03ce52886010fb6176c07981492bae4a34569842f270e4d94160852682930f1494392c1010209c406340f38fb6176c528818b124e057c4fe81430b6a03cc51c82be81e70094217829901921c6c57c40cf8232180413b87db14a2033c2e6814901e60e4c28b8ad28293057ca1c81430b6a00ac0128473120224aa079c16d2e6e1acc5278a510fb617d41c180f30a2e28ecafb814903720f5c1df83e124b906e655d8c0909c505263a3868d1332581c0a48fa5048606e418183be8373236449889ad2b920d7c885888f111a0c240dc4517a70e21041f496070e8d0e0e3eb87db03622a041e580cd018e1c3424798bd004e24ec57c87730dda1aac1098339077e138c47540cf94a218042ed80cf0a2e06c40c583c5070655dcb3f86a48a2f29440af81432c22145a067d8a12b6e0334a4a931f019d1ace3eb86a68d630fb421183f28d4b05ac28b468d8e8e581c1f945178c025a242da94e708e655521c1c7472c0e2e1219fc383124d09de19f81190b5616b41b9867d2c92168c30087db0d1a1a9428b84db0d6209dc6c946b18d62344c2f68d1c8d631b6c1b9867d18fa31b463e85ed18e5145e19f81192c9216ac2d683730cfa1f6c30085a30d1a1a9436d85850fae173428b83c10d661ac46878d4118d605c49a08751312230a2359c7db0fae145c1e086db06e619f4b248b4916ea58ec5b080030e5e280c66185bf165a0f5c16289888d631b6c1b9867d2c921ac429e8d1318fa31b2358c7db0fae145c1e083730cfa59243588cf90c3e327c001872f1406330c2df8adf07ae2622358c6db10ea31f45ee46a59a6208146d58bcb19120eac63e82650dce29b46af85cd1bad1a361b987d9078a590c48383f1198650e40a189a30f1e3b0c943802d01e256b402085da8a2f0dcc28b89da8cfb39dc8e84671992a26fa30fc78324e60a7a299d109037a4282293d93310e1138e3ed83fd0cfd0cfe08c85ad09c61a0419f85ab0e910cfe300852d0a560cfa291c70d0919145e0018cc32a15138e08c86010b5616b473387490f7e0fc41f980af144248ec1e28c9709c60bc44b9850f92b60d52271c7db077d))) (q (ReplayFast.packedGroup 6 0x19f600e867c849b0074126416d803a05b2200c01d080109de00e82768b5300742d44393803a0e4a067c01d019d030600e80c08233007408c437b803a0dea343c01d0d0d1a2600e86888f8700744cd47bb803a231a355c01d0d551e4600e8b768edf00744b3475f803a26ea3a8c01d11251d2600e8e20801b00740064067803a019a39fc01d1bc91ca600e8a1c8e170074517456d803a3b0a0d3c01d034d11d600e87488833007420c43f7803a3ac2100c01d04010d3600e8b208697007475242db803a3a7a148c01d1d2d094e00e95d4843f007474841f1803a3a020d0c01d2445063e00e8e7882af007473b40b1803a39ca04ec01d1cd101de00e8e6680c30074731405d803a394a02dc01d125500c600e803080a3007403b404da36e17ec883404b8ef21b6c3ee8951119e254c46989150c2e1bf43368ae9186e1e6cb8e978f00460d34393815708ea5a6c473885b052207c410f40238dfa19b43af95450e4d0086c28895b131d007e1a581a0803b01840c7805100960134011858100b6007c00e870b029202c45da8791031206c4302943300ba15b401083f7154629345508a9d144e02744dc40b180a201340118581155e0144030870b031e008c02680b10c0a1fca058c02300a2012c0268c211166159c2b581c11f550186028804d00461604b24872880bb0fdc0b981711455008e058802300ba01844e485b08047008c030805d01625afc2da801f003a559416d818681635924028801d0046016c02e804d0096007c0c481b103d2052453c85ef1581008e129805d00b607a430386030e7e0074058802300c21074317473f809a012c569805d00b6014402581e90c0e13ac2ef8a468e5329e42f88aae8adb014402690db21aa15b484040218e16012c0108253009a1ca43028b0c8e530144385804b26264abc028804b0bbe29e2385c25300ba016c0f446d78d4e0cda129c04b04a51a5e38586d48bfb1b8c2fe43f7ac92265a137d20b030a060c24787d70e1a1bb436a8b0f0ede09bc21c84bf15de0fda34ac1111562061a345d109036e43322a5d4252536093c38997a728ce23fc02f854b0b4a26ca216d4252536093c3a8813f12ce10b2279ca6b09e519ae0018e9d0ee9197e33389aa8c27592467445fd8a7e11e49d045b9891e37cc3868cbd261915be44d81588a9b073c0e490988a4303a407a85210e1a01b40378be7087e275229cc71b26611316384867e893f09342d285a10e92629430091f087ab43ec0db90c0869b090c1238728868717f4884432b995a0d0a194c7d30dde32ea192c7850cd508b6bd687c8833f25cc9f680af0d4d02a6003809680bf47fc116404f8dce2b3a010c05d00c2017c02d8e31009e3f34784805d003e008402f80a902623e7c0cf896b064a3f84189849e864b0cac7ec804d1f620f540dd8fe681530cac1b38fd8809f3c241958fd9009e007c1a68f9f26fa0ca41928fcf1fc20a041f383dd01920adc054899c869b0cac7ec804f07c60f9c1ee8fe101920adc0d280a912c50cae0278fd1009a3ec40a5823906560d345fb8f9f2b8e20aa1a6c02100be0c0c1a6849f84223f3a1a6c30300ba007c1a6432b80a23fcc026856f1f610ad62a68bae8537579c031922e8193131487a80c9212a127c26290f5019242540e981d51faa45dca79868b1ec2410c14d81a506550a6e26290f5019242540e98fd50d16410c07e81d522ee0f748b59569056a0ffc1ec829b29c514d60b492a306e616e21aac8890cbd0d065fd85b886570f648ba42a58f8a47dcb2a429b861e45d2042c06301090326081904302b603248fc8f61160e03a47ea82a522d60d141a383e32496455c15b91750536069428b42a582b603248fc8f61160e03a4081904315a20f641e69175181206941878b60833b116c1aa40cb88e2103a064d18901924614301869481930a9484a804d0b0a046406585632b4e0a9484a8d6f217a410c06485351ec1032615290951ade42f40cc82a5212a35bc85e9553004a043c1a080e92c920324c5e84da81970a9484a804d0b0a0464302918301965acc0858d6f06563d84544819d01d202249b2968f2ad21e5c0c384bf04d653bcb7c419da086054401a845b0b0a0a9484a85f506623f5426c8ad1068a0d3c1ff963116365bfc8c5991d093254f2065c19d054a425402685850232181429c95a7217a3d8403e8a89230616142fa904302a22e341ec83dd22ea45ac4da8833106e209c45b95b3014a2b8c0658613231514e685e8535a9e60d060e68fd4833b0a9484a804d0b0a04640ce94f31faa0cac0e690bc8657042cb0280832e2235ba0cec2a5212a01342c281190c0a3d840ce9175065603a4ad383d90a72042c0448d6f26ca5a3c0c49395097e14d40cb432b854a4254026858502323d840ce834122e906760ce81a5065642f2152c2a50d2b131487a42a5854a127e0e490bc884300a44bd432bad66410a152d189065645fc21085f50c06461415296b32086460ca7995692c7e3d8438d84d11512127c24c960305a230fc0c5934b0bb5127e22d856b01fa051ca5d85088657101cb59832b323a180c8c4432bad66410c0a384212306127c2fa8695054a53cc7b08a892312180c19591848d2b1344b1f84d91fa9127e24c849f2c0a3d82345c1d303923f5485e95692c7e031450744c5898a06f484a46138932127ca48917e898b) (q (ReplayFast.packedGroup 6 0x2d6b248d9280f310fc065842d0b01008e2d18585004601e405a92a1179a2f2c5e780f12d7e30dc5e380cb056903c605a807900461f640da85a30b0a2f345e58991132a2f3c5c186db272230dc4a98bc7117e234c06586a7172a13ec20a9765255611dc253840d0cca19ec16180dd01e2180430388bb177503c62fa863f20da180c0a6911a816b01e401187d90b4a16842d192af00ee02d45ca851d0ea21c344f9851509d21e6436182f319a502d603c92af179e1f342d285a100ee008c05a96bf314214944998baf0a2e11d45af870908fa03c45e08b2d0136254c3b48c6881e31a3c0cb852531421bc4b5f83c5250e06e449b96f1031102d695781b3255e2e0c03c8bcf0b4a168403b8023036a168c24f80b52b8603c40d1868f032e0b6c0dc860e834719945e78bc12bbe250455e87b281e3151c2d285a100ee4abc03c80232daa2ad436140b58a8e498c2e586010a2901e61be80238b4a16842d1802300f24ec406580b50346145c5e68b7517962e5459680f10b9e06ce2f78bae81e3639c9c78b61178219cc39b40b580464ec406580b501e22e0a0d1c15717b20f2c6f896f50ae610f43b3876d04da1c2a078d6bf056902d601193b1019602d45ca81b52722254c46980790346008c9d88bcb165a5d9430d8665297e145a05ac02327622f3a03cc023092216942d0807700461c2449992af170606d42d285a100ee008cb6a870905b639c43a38665255e2f3c05a807902ea2db205ac175146d01e61d48548804716942d085a3004601dc03c870f016a0b6c5f340b587961c3c113836f05720fc4303874480f306cc01185a50b424abc03c84750a3a0ad203cc079073e145c0d981b5004616942d08077255e2ebc3468b7504ca17bcb9a8b9513e62e0a03cc0230b4a168403b807907d60fbc12d819680f3008c2d285a100ee1c7c2d185f503fa1474c5a89f30ea24c34078847b16b61484b0c83dd084a1af405a824f018e07741b88f6d00f246a422a91a083fb008c95782b50367008c2d285a100ee127cb5f854703fa1bb43a8868f0f76065c0d982db0a2a172cad7891283fb008c0fe8547093e16942d080770b46563caef806d04aa09dc30086030a2a172cae1830084ef151c24f85a50b4201dc93196c50b86570c04885150f22181c1df86ba83fb151c24f85a50b4201dc2d198af320a173c2f9982b271e5b142e187672b1e54a422186d30122093c2c181fd021600c2011c0230b4609c6b248bcc8047008cb248bca804709dc0da85a304e2008c3be85850c2e1e6c33683e90f5a24f4b5f846f2c92546c5d7862116c10fa633686fd0f3606d42d1827100461df42c287ad1286234c1aa86dd0fd25d9439384f508de59241f48b950a2e648c1328705175d11beb248bce87d316842d1964917822e544ba871b2c5d0d56b248b8280471df42c2898d16e664d43cd866d26d22c645b187ad0dbe1fa44a18b6d122a234c4ba97650aba295c5b285170e36008a138c27104ef59245e342718b0a30da0dad649174503c603b98ae819710fc2a5409d8d921b04076893a810b590c4838373078a0be43ec80f1013a02141f8824b0fe61f24b2b967303e21cf44e5822f24ad021607b815b01962834237860701090276078890706e60f142d983eb2ce6092c04e40f186e60f14078827103ce03d41f5829b06e60f1407889072c861f640da815b05f21f24b2b89cb179209dc156cc4b0ad909de1b987c9120e06d413887d905f2595c4e5933f078a1fec0788bc903ce595402c4271ac8603c40ad890706e609c49608227160e35bc0588ac884e3241c1b99643036a03c40ad83c505f260e41f5827700ea08a41278a0d00c635bc2d89433073a180c36486d304e2592c063848d057d09de0da964301e2056c4838373078a0be43ec8277073a126c36482310d0e0d545064277960e35bc05893250f921f144e58bc91fb906d61b983c52c8603c417c81b51ade149cb2689070ebe056c58393df25460b7c0748475159a2214a1b8c4b1476353a0dac39d072e0f945af40f1ac86241c1b983c507da0fc41258503036a283403180f107d20b7c4448809166903c60da83c506e60fb450680630a06590ca0d9235120e0fc41259579000e0ab405880f10a4609dc9508bcf28721932291d23528721cc438b89e2855b0f141b983ed036a2834031890707e2092cb21922f05c2575c96041b58a060dcc1e283ed2c861f640da80631932050a0dac373078a0fc448385030a46590c1f6824b000e0be43ec96570c22272c5e481b5109a0b8496082ad0456042c9a3869d099e1be465a8b3b00620184946469d989617620dac7d905f20dccb2b89cb120e0f141f885030a462f2456d86652c86506c1f69235073e03c416b87290c221a740da83428d3b193434e4729acae15eca1c469d8a2e2ec45ab8b2321d62eca291c2df0e51140e4838373078a0fc4b21807300d6057c09f91250f9218443c7869d255e140c1f4964d2cfa148c2a885928d3b092c170822f0d391fce0af8748813b28341b9846f013a0fb23f1d6f72bae153cc5e47dd92f226da137c6d727d9007600e826e8d2b007434a466b803a19aa24fc01d093d1c4600e8710832f00740cb4661803a1982194c01d06511da600e87688c17007430541b3803a06ca0dcc01d0371149e00e8526895b007425644bf803a12fa158c01d0561) (ReplayFast.packedGroup 6 0x33a404f8ce7142a286431280090f9e17bc2f68cb71992261438d93f319d6012c671409f8126327c6738c5506fa33ac5f88d23010a184a049c07d001205f404f8b61165a2f2c17286e50742098c2f18093070e2ee444c965911c2274c5e6409f86fe16ec0c5817d00fa002404f80a51492178c0518c38814b027c1bf85bb031605f40048a010147174c870409fb0ca0dfc2dd818b02fa0efc863409385ea2f3a03fc8e924525d8c009407d8c4a2074663800906fa36bc6148e1d0cca17b42f78d8b1ad250946d3866717d636aa02bcebf1c0500ce29f8552802714fcbe54011b15622743294009801201fc3c486250c2a1f3c008881d0a7e004c5318a5f182633e4372820905ca0e841318a4900ae024c99699510516091403e8033014a04844128319148a217c441887f02fe2384914887b0c625484205880503e60a4c04f409387420b94104853f0f1221a443588810cde254c18a87a7241235840038d6280fb292413183a105ca0824372853f0f122064412807d01260a2c43488810cde0c543d38afa813f192c1114093949200cc052407d84c60e8417282090dca1e245228ec50302029202bc53f08be116413b4033874201f4240849e80271894008881d001201fc04985f50026490402b89950065015e122824716162dd2019cb031216235c3c4820b0dc611e420988c1094214fc10488fb08be2bb404f803300ae22a42f7850d0ce617b4be640138c4a004440e84130dc611e429f800900fe1e244e689d1014639bc62487df009e4e9c00940a38022300c03f80090c4a207404987cf0146001c62340a38dc619943398669188a31043778709297e38644ae8bdd183a13d413284aa8127199408d8c390146178460e8093284a4eb43c68665284a31043338c451cb2018c3e0411b8dc6082408d87551bd20d2208dc2090dc639143aa8dec814730a46248e0d1871004e4a9895111c222fc45c93fd09525994105820700fa117406f92fc80231894008837d0d850046004807f0f120df44fb80111a82298c52f8c131ac614fc09186e5041205cc2f19393063600f44a9895112aa17b412386b510d622e442499510ab606a40aa8a6480231b8c008853f082649049d38c4880232a6454a8c291b5e02841048173053e0cec4a981db117e21acbd28ac30506097c167400980fe00240ba8d40801317b43e7807f0026064429f8af514861e2423c857f01be140422d9115120623a4b8c890b11ae2bfc10584130aa607b408d807d121a221c46684fb0c9e1b6405182372b66209441488211146227cbf782030012004430c88190862593cbce821d04cd080e10187570616083a101c7890c2a21ec3d483b5132a0c541018804846f064403f878908f215fc009853f0f9e2bd488a89031216235c209855309f61b6430a823704f2245cb278701172a2e9c5e391ff0a2d08de0c8853f00fe445448588d71486004c05189030f9e2bfc11b87890c2a29643d4887a846f08243ab820f860e285a051c7cf0a7e2bd4521878908f215fc06f850108b6445448188e92e32242c46b8aff0416104c2a9811b00fa243443784fb0c9e18542ce88e511ba237c4578823014608241078561048221ec173823708620fe44018a77155a2bdc8ff89ee846f445448186d9046d090688a859d11ca240c36c87a1046f1bf4b2782752e1d083e36c8279041e593c3d041ed88261b647229963128256cc10788250ad21d4a0c8c01300fe18940c889c51b5d06465d181730b761f6c14f86af0bb6254c29d854511a6178c2f78d8b1ad223fc6d38d9b1b162a5436c823719061d343e3401380fe004c0c88daf1c3a30a20c8c511002701fc009817582ea358c5c1812306fa33e46e98c1282eb387460940138a7e01fc3c486150f9e11e420986e315ea4454521857f1206242c22d85f711d2235cb8c8aff0416154c03e811b02ea2b2c00988e30bda413a0bac07f222a242c46b8aff120623a4b8c84130a7e154c4608a4308f21b8c31285bb21e605d4c6186ef0fa605bc0e682b5085e1c3416892c119aa3fba0bac1751e59004e06f8033116a209c28680a309ae134c48b83f904c2004a03fccab198e01fc88a890311d207b203fccab0322331c03f88ef03db5c640b98b6080ff19943128cc712121b8c2098479142a286447088bf27fa1284a22824101be117424d807f19fe07b44298855102a209410580a311a223a4c49449b998e104c37188bf288a11e425080df09ea23849fe85f50c4a242450a8a190c2a129439086fb09ae339c28685d512ba232467588231c1e082c46888b911d22544b7787df050256ca105c53f08262bfc0a8855683db07b467f820a8323331c0c88cab19b6178465b853f0c4a24242fe8a4309ea126c3328e0d19ce259467541919956331c66d86251212104c23c858528da184c2fb8e0d1d8e0644675449f8a7e098c17296af070d126e66d8501195512362428b0e88ab1f4c21fc59f05d510f637780070fa662bc386851d1c3223fc16e8cb1324a1a7a219d47b2b320462216c1730a2d109606284be882b150c68c440dac92316a148c18505210fa60eb85408603017c02c42f38316161a142c72111aa2bfa13bc7872f02155a0fec765086615ea0eecb3700b106d60018cc2834759246a0414d80761c243e1806d0b5100ee384852b007503c61d482630509032e5af837b1dad))))) (q (q (q (ReplayFast.packedGroup 6 0x57fc24c9603234e01242698047039e232c8cf850d068a1c7c8c782a5006e072c532913f296246ca0d0c825008f07cc8d781812356116c10585630bee41640a892f70b3a01ec86388312f2603fc982980b006a056c0e781cd233e3f841a280e9262e60cc02381a080f707cc0c091af20b2054401a91ab08b617dc105856302b6042c0ed8f7101be083c1988fe100f6075c412919f25ee20641a285990396602a107d5690b664d8203dc1812356037c0f991af02a200d422d85f70416158c1988fe100f6075cb159601233e12648d28345039658c4a9e9832808f463c8d7824904a209548af80c9236660cc02380dd08be49a2103c4e5234d06060c082068417554c6b790c7039e07348cf8fe101d20f2c14c420782b64b520f9c1f30407180c8d841f3ab4e416476681f30aea1cbc2bb815b160e4b5407484eb0bbe59245ca8945196d07ce6b790c703da03a494441ed839a3f820edc0ef085247e20e5d18f047e072c89f40aba362046405540d581aa53cc7f0405d80ba5efa0e5d18f0472091c8af8273236500de82c803703fe463c98b8333047e57344b493d4837f0bdc19a419188a2115c8d383fb2349060630291b082fb180c944417582ea06f40e08f2129e63ea20bad0891e7e074ca798fc482ab0c8466740f9a00a066479040e790ba2bcc57081cb1e62069480a40ab9646039c5b5826316ae02ac05d8bb30db613f45dc80e716d60f3c1e1851681cf02145cd40bba55e2ee205cc2fd0ee902de2b0892d0ab90266b2482b502aa11bcb248ba302aa1c7c07c8499013214bcca340998dba039c37f9649013203e49c8895311a61cac23b88bf094e23140ba8bcd0cf602dc05c842702fa151c011857a81730f0426e80b90176073428b82cd28ee0f1c5ba40b78e3e1b7407c80e72c9202640ba9391179a1bfc4a988d30e560b0c23b88bf094e2314703867b02fe151c011857b084e137405b80b9017607340eb8517059a51dc38a927516e90266b24815501ce2f3c5d18181178e02649418bc0830359245d180f901ce05fc23b865f178225f42f48bb882ff5924154417d8be22e9a0bac6dd17ea4e420aad64900fb001c5e6807d01ce48fc5e09745174501f603e8121800e09c203ec00701f2126438f807d0a5e5924090800123ca51b45d1407d80fa173cb2482b482431f6c055858b0a1501f600380e70dfe03e4b2483b9077a4e3c5e6812116322d2c03e8b6c824311dc37f86dd0fa22cb45b08bc104c6185442789d281f313ec073d6491729030637a848c81570d645db409f978200fc5d740938a9e00c203ec77f0ce6082454b404bac922e9a020c605023100fe020803f0b76002401e8455008316ec3128009007a010403e8173013e062c38f84990a4a525402585d30cfe4a043488a7b21ae5c2407392bf07c21ccc1f28b3f14123eec1518b050e2e42d45a090d501aa113a025c009007a1494025807d00821e042dd81730316024c1df9010813f02ac057843e80fb01045ba8b6105ca00f403e853f0c4a242400487cf0b762cb4a4a83a1162a02ac5e6809f179e4a0434883e516dd027e30a92451c3a33143d3887a812701f409185ef196d01061be803d001218942dd803f0a4a024c0f381e5013e03043648b5f008255542368076818303041ef83e5240d030629281e7013e1d1c07c960f251a4a1a04fd637037d024e01e800906fa00fcc5085250c4a01f43ec853f121218543088585313206e46248c8d1e5a167c372825f0ab6362451288d4809751ecacc8610807f00f400486250b76176453a82ea807b0484060804b000e00f401f93ab1c1100fe049804b0182001c04f812100fa14fc312890902aa00fa01ec09f02421b94025809300fa05d41d7920912a621ac996825d0d6a097c01e862d081905d6060800702ea178c6f6417581820024b2c81210096027c049807d02ea00fe5ba83d317962f3c3d9803f18d105d629f8625121205540428d3482ab048c1048e1d24120c6c332895106b622e411641218182024c0428c028183048404f807d0a7e1894484800902aa38245e590f30dc24e4c1d893a712a2255420388b9109205cc2f185ef0ab606a48ae8d850b0a076406089b682ab01f404f804b024205547058c8b2d6e311a0aac67302aa323470e8bdc82ab19cc0aa8bcf189227dc87541558e0219cc3e7853f0db218944848d23278e49f4c87867712a6254416482c711c2234c45c8881119e0c14393847f13a25894447815507621eca0aac75702aa15543d4831682ab1974764874a807f5a5401f4121812604841be8b748243027c049807d001218942dd812306fa34c4699842f031619cc08d85d3202a437cba681348237178c692404b80960df42dd842f012634c4004804b0dee1f4c04f86250b76300c10485ef1a06121438d86d513f2001c69986730796015c34c818b2175015ea5f96d90ec647fcba68df91926050a025c09f0126012c02b8d30814b144c63340579a6a300c70e86650cce65b2025c0570096027c03e92c1014a17bc60e40a582de1b841d792091c3a00f44a9866508fa23846c2856514c1015e3b0804b810a1c6c04f862500fa029496083d115aa1a6402b86730096312410484091e5a563481a404b8ce61f3c4c08c191c3a012c6204057988e382c02b8e1c814b311470486ad1c3a19a456a8dfe813f28040498c9f010a) (q (ReplayFast.packedGroup 6 0x9ba002c151000901fe0bb807e84470c04175421d8fae16e2107c9f70f65082e5338958840f31fc665420381562bca0aac76702a907f6030829083f732d419541f3af121efa0f8c3a10e0d07b64d482b0813b1b4404e40418c0201020edc3eb006e0fb20d6c485035907465f782b683431a24564416387460f220a6cc7f13d9040e012857880770b7c01d83d702060214094c0070335040eb5280af000612b4192403bad4a27641b9803707da021419e403787ca00dc01d80f507ce0f7c0d082352c720d5cabb987d14ba04a424182ab02060dc2094c3e707ca03d401d987d14ba06841ef9639251204a4abb8037029a48441b8414d831616fc2be98790bce012a094c0f5007661f494492a303420f9401b83e707be58e41ab8a5d2aee4bb40ed92fb257a0534b858adb02c6260c09481a51f3e074480541db807603d41f381a107be0f94c3e8a5d2aee0ff401b41b794aa327a0d0c15b007650320a6c3e5247e001cb4e400d801a07c4304410387ca4af45f1403d87fa51ac570403b836e0534081803d03ca0f941f383df026a068401d85170d1a2d840e5c30d145906de1ef87fc83370dc4021403b829a066c01d814d02060f94b859281028d066e01e83e707be1d7c5f1983904b24c6c1a8414d807a0f9c1ef82f903960f9490986c107be0be40f283e705ba0534c25835080770794081813507ca06dc03b81db03da00ec1f2810307be00f430183e700860dc495e87670eca48fc16e81e500ee1f9459a81fd087a0d44118802703f60f941f384870c06040c1b881630fa64a042e784970e72066a01dc03b0dde051a0f6c18b1242051a0edc1b702060f94c2d8146836f040c01e83e507ce0f7c0a381b724221d9c0e5d83906a106de1f283e7007a040c0a381e5026a180c2e7818b090e2f8c12c804302c6066e54587ab0335051eb2481468343040c1f383df04a2296a0a3c781008504a67ba81a520c10496015969e82070f941f383df151903fe0b981711a3500f601e83e501fe0f7cb699357024a040c2248c0307563122092c3e500860f7c9ab803d07ca03fcb698e4a81ff00f416981e507ca0f9c91f80fe807b0b6416981e507ca03d41f383df024a48fc940800728d6040c09481470b9e0df49ab81a1007a2f020d0c18b026a121c0b18aa70f562a2c7278bd90d310646c328d2d001234720a3c12903ca0f94092815707be4b1c0a341818f7a1f2a01ec03d175d058e5ef8612828f48443b286091242146423181398af60afa094c1e507ca04940ab80f507be16840be92c70fea248435c86bf15f20afa093c54d2186075483d412587ca040c2d9837082070f9402140ff942204bc0159693037d03f61df8042815753cc05540ed87f6108206fc0031951036e1558c3a815702ac57540d982ca5a22055c0ab123603a41e590d3018d02ae48d807bab4e2c4a02ac257032d0126239840e808f03fc0cc94e2808b26c42ec4043803e00dc0219104806f0114a79801f1ee203748ba803721360f7c06d401f803e011601b97fa803f007c2fa8047235e3b342fb91ab008a112c22882070899011602391af003e17dc8d580ed236217e48828037139e17d484d807b20b2051c01a80451d9a0124c058469096e529402a844d2c060fd440384d1277a469a024c047235e007c2fb91ab09be46c42fc9105006e273c2fa909b0156134427284e7234e160402484310856058c32483f5234a12dc279958303921bb406f90c68093011c01b89cf235e426c03d905901fa051c01a8045116222bc41788dd024e04a42cd8049231e0d7440340ab806e426cb1f80d880ab11a411981cb02ce014200fc047006e273c00f404980aa040a00fc01f009200dc02a81031575015601b909b03aa02aa00fc049003e00dc84d807b20b203f401a918f172e011c8d78037213601ec82c81470396602c2cc879f11b9007e02391af006e426c03d905901fa051c02a845b08ae117c0c891ab234a46cc00f837b231e04e441f883b112220bc0929317115616541b04125abb2244425b8a0681570f748cf4049808e02ac02480370b02012a055c047235e01ec82c8049030246c4c058037213603f4b018499096e130c8d58f7108b6068409283030156072486381b7104a232cb1585091fc21344b1f41b7806e426c03d883d20b102ae02380aa834301ec0249059006e20b484d4181806e426c03d883920b101260238037139d011e0248203008d040e03d94f30939011e01b909b008e00dc94480e92ff5037e01b909b1d9a58fcab484e70566036e0ea919e80f700dc84d807b01b3072486340d58c0a4b5203dd6b3009300dc84d8047837a4412021c0db01aa3dc201bc037220a60340e181b7233e431c1a286b0806f040c0c091ab006e3f8426c81f3235e41640a8845b02b6011c95193df03d2094c07a81d71ee2010c8cf4047830246ac01b8fe109b207cc0238608806f00dc82c94f3041e2a3c8634047830246ac1988fe101b2011c7b8804903ae467a024c1f3235e41640a88035030246ac22d85f70416158c1a283df231e0324121881b2c625bfcc05983309322a94b054047830246ac7f081f3235e41640a8845b03ae467c1ef804381920d141a7915f07fe0a54021403780f6431c01b8f7129e607b201bc1f30416158c8d781812356116c2fb905900f6431c07f93053016054401a80df0342) (ReplayFast.packedGroup 6 0xdc0b3804301160df4107408b80860d9c1b7868d0a2e06041b8804306ce02641b78373247e04d4b6c8699011641dc189821922a1060616d870f1ce2066a0b2d819099e09620a3c441088e5b149d882be80af059c02b4141ad7e123c3eb85cd0dea559496892b71382144c26596c50106044c20d8c9b0832443413495b68263132430284cc81c30c3c52e809881ab00dc1de837d2b32062ca3581d7039e18e406a871c803f079c1ec946b0fa608d400f837d031604d42c3818b085e207406ac1b703ae048c7c6408d806e015c06a81350bae180ca3587ed1c3e0f643f5813106fa062c3e9808d0282039c09c814702ca00a4b71869901c204a20b2d83b031e328c15b41478e3607ec25f413985f62b1a046c08d057e1a64b76871b09d2336436997dd2db904c63e98057006e08bc33081d11926554a094cdd7007e37da073d48106a502e6b1c80b8811b0384626405780ae58dc046803701960f7402b83e306e6481c0c5819b07c648fc377892100da61fa046c37301ce015c1f1808d031624840cd40af82462fc2046c0af011a015cc8b83e306fa484cb3d8043126a281c06a85de81cf592402b991707c600dcc3f92d501ce010c098814681cf039c0b240af815e03dc02b991707c600dc09c81810252039e02180e706e1060609c83e302cb0604021413987c604e4021814786fa310a09cc3e307ba1ff405780f700ae645c01b8373008604c64fb80e7a47e1dc40b240af86de015c01b80511c9e118cc8b83dd0ffa09340b28ce7075a3112046c05707c655a4074963f03d216cc0c581a50b7e4d0c0cd405780ae03bc04683e307ba0e640a3408d80ae2f5c1f18057250251aa02bc3e300860f8ca26837306de00dc02b92af06e248fcc2d86ef257a035403684ff0eca14543a3851b063a172c09c4057ab020f8c02b83dd011a0354073408d87c651341b8923f03020dcc1ee8057006e03843b8869903d24ec494080e7247e173c0c8405787c651341b9836f07ba00dc07481e9049a02341b8923f250204d402b983b04da5bd405782db0e1e39c2057c371006e07640c0869901c22a2c06a80af0f6d015e1b887d30ede146c0c080570d320382046c3dd01d207a4130824d07c6513401b80c728d20094046813104ca62bc1b8426586de1dbca2683730f0248fc0c080e1063a1a6438984e884c30f3caa19468849b0f8c02141a5831658fc044920d0226061a0bdc17b1a95059654181a514f902b62a18c4c81171ed45e186ac810f49549be8107072d01dead381b08077022c16c803b2cfa02aa01dc0ad255e00ec04582dd05be021c0b28b3100ee22243a4847309d624042e182ea810f021c04580372ffd02b6043803b01160b7416f80370c1e588cbff408785be4f0cb8580ad09161bc4126808b2cfe00dc2e3808731320baa126c7d50d2d00ee045803b006e4abc306862722b9022e01b82d905be022cad3833e8117022c01b82d92cfe59f412683d7156d093601b89fa811700dc04581b12b4e00dc045808107ae064a045c24d05b20b7c0638c3b004e0094045870d0652177465785d8849b00dc16c82df0232093413083d704ca09bc0d895b7018e24a438c426f85be569cb7b961105dd099613083db07ae0f3401b8119049a0b64aeb967d2b862aec13282bf124227dc55e84f084c300dc08c824d019e180401d82d90ffe0984b3f967d2b8618cc132849304cf0ee474a426598fe167c6f9818b06fa176a130c08115020e0c61d425d80760fc2004c0091ab1096631781a2848b5cdc20e84690c110506012802b0281090602085c281cb039406e8f82847f033c30742378cca157428b409b8136145a04ccb611db202645a985f1169d026676c8b4f013217a4c3c40999db22d3c9578b5d01322d34b5f85ef16a908d60f281e7006e1eec3a3422d833e068cc7a837d325e02d20cfc49931ce02bc0ec819f015e0764bff80af03b22bacc73958c833f56bc53940fd84c607c44098ac2815f02bc89080fd012a639c54f40fda242639cc8b80af012a03f41dc8a0681fb639c8909917015e0254503912129b2062cb9983e307b203f43f786bf23e235bc5ea85c281fb0f641f187650b86080424a810b0a6d02be24c8453224101b6037806d01ee03d45f0403daa4e5fc43a34005800a02bcb52808506e6001c1e581db077e4fb43538a22800b001c042803d045a0efc002403da55e0214003803d0d0238fc0cf8c8d081a0e9407e403d810a00f4003819b877e066a0cfc085081a001c6298bd1075203f201ec0af06e64fb417886d70e86067a00fc0cd0e1a24ea002c37300760fcc116875f010a5a94003828f003e5934b2b80050bba17643788489083e1f249ef973329b2583c11893e1160e2182002c37300760fcc3af80072c9a4f7c042822d051e0014ab494d904620dc47ef400586e61f24332964d00760fcc0578ad90ebe076c9ef92a307820214b528007000a03dc592886104622bc401783712c1e204457085a6800b0dcc01d83f30ebe001cb2687c9015e2b640ed93df07820214b528515007a01ac0ad8861141608c4578886d005e0dc4b0791ad235241547b68ae1000a468201ec66503d255b4a93803d06e220442d3401f86e600ec1f9875f010a001c94480d106e2007a116c0af06f208b40018a350e860a3c340819f86f2000c05782f1033e1e14287422d85e2))) (q (ReplayFast.packedGroup 6 0x1f4c219806d0fda1fac1ec808d05e6081406a888b28d2335406387130052009cb71869880db48fc0c8804280b701fc24c946a806701fc24c80070bea00cc01d819f00b602548fa851b00da51ac2a8406dabce16bca518547036d016e03f8033033e028c3f580070bea641401d86ef2c9212641be80110fa602540578b4307c64a8c1ec93df016a2074036946d03d2056c5f085310e1a016c2df80b9040d016e247883519aa0314666805a816b01fc24c837d02da4a8c20e93df0dde64143e996e317ca5faca6c9579054202d428a85cb0a8e27a205ac0f719ae123caad40af82da126405796e30056536453840af8bea126440e946d015e579c9f1836509fe16bc29889df0e1a563c3a040af83be04cc7a29025014202ba051c033320a00ec37785f52c920df40088007247e028c02180b527be0dbc1f940b584322074c32946d0e5a300a051d3e309fe2d0c39f816b07e500ceb248033188a00cc03f964906fa004428080a30bea300c6148bf130ca51b409181df02e206a407e85fe8147592403f8011077a198cbf38c288067028c03f8501002202840cf85f52c9212641be8095016a0e7c1de87ed0fd602dc1318033198e20743ac81f0806714042fa946d03be05c42ff803301fb210c47c40b79a1e327c09184612b3204ca05ad23f00860e9c69697e71a1d028e03f80a12c920df469883a704c636ac05183bd30e20d9c4e3880d1bed028e6738171064d025624c85d7033d01feb2480a3016a35440d1807f1ab21bcc04a940b247e32ac1cf8c1305ca14141aa40b58146068c03f8d590f261bcc04a923f28161fbc1aa8cab0b9e10cc09182672f864062051c07f012a02d42dd837d016e174c9c78bc102ee062c05140b780fe0254003915d0bc602d605a8baf30f62f0205ac0b50f2663d46e840b5816a001c9b4915d2a364d34c328c3304c6047466840b5816a61ec6d1409580fe0df46968cf90f2602549a68d1c812b1e4c9b4837d023501fe1be807f2c9233e4c7a8d1d012a63bc01f409586fa63d410a407fac9201fc05b80fd012a00ec4f998f505d50256c82803f0dde02645d782e51b921744244839f17d22cb40b78263070e2264470886b23fa2b0c20380950d9d03f6c828625000e4a0434884c500760f5c01b903901321d3c59640b786aa01fcc8281711956068c0918a45182501fe00880b706aa357c07e8cab02e201fc60940fd816e357c00883bd01fa352c50d81a306ce271c497946d03fe1acc3ce887681fb0ef405b8d5f0db2004433983550ef6068c6098367138e0e9c0ed81ff078218acbb38902816f001c05b80fd00060ef4bfe95170fce375a07ec03f31ea375a05bc62531ea02dcc35803e816f00443398625175e30cc1d380fd077a30241b389c72b4e07fc05b84c7079631ca07eccd12f8601fe17289d304c60e84c2b4033874e47ca008c007002200cc03f928103c2178cb248dd880ff001c138839f006600441be80072a36184c03f85d303c203f407f82e504c6178c25980b481ff178c68d40fd800e004403f85d303c200cc2f18c3080ff00441be80332a36062c00380ff0c2608b40919015015648d4acc8136806763d4008c007002200cc1be8b7080670df40198011000e33dc003819f0b9e346c23c8d0d01fe5c6447788bf00fe61c45ff8e2d1a5101fe0038d0d033e173c68d80ff2e3223b445c853f0c261e2c0918aff0ab634a42c2923f023234cc1ec87fc8067004400380330b760df42eb8b71033e33da019c01101fa00cc03f812081fb001c1be8d1a80ff001c03f8613075a078400880fd1a1a33dc0b681232482077ca3a8d29108e211437987932dc622fc45c94d92576279c680920b1a2103f61dc804280ff001c0f08011077a6414c3886ad2f8a343467b8d290142140420984a3117a22b435293fc8067001c008837d17fd00460088007003359246234011800e09c400c86eb0022001c1d380a1033e00ccc38861300fe02d42e7817103e256540f0407f8c260b941d3826306fe048c193878b1d8a03fc0ff92792fd611b40b6841c806700640cf80a1074e098c00880070066184c54882e50b9e078425983a701fa3682019c3a7049900661318011000e2e046a481a3074e00646ab8033049a184a019c1230fed00660038b8130e24e3c30985cf05ca048c0d781e08023001c00c8011006617bc69c8d608067098c00398710c260b9491f839f006619045d0403384c61e4c37980070ca616f435b88990df60b0c46184f50e4639c43564011803261c40038613184e2ca4608853f00221a6c1e78c468033001c12c826504d205dc00c83bd0cc630443528ae480330964109826504d2001c30982e500fe23440198019182109a60038b2884cb001c138826304b214fc00382650c2629240088d5684cb084c12642598426001c5d08da12d9e309c07e824d877a010a07ec0fd0c25084e003824d04262e841d38c26849b2efc1d38a3684270e7c003821304c60e841d38613170264143568249850a045c6044213800e2ca460889192ead07d689c914b0f5645420e8c1f50492256cb6a8212836f2d142e5418f806e03220c0c5a30e21059e08c91f0826b02244b8858081170da41b58050810f022c1b3809906de0f741f18167010e010c0cd923f026a08640c0408780860dbc1b39213010e0a840c0d06106264502045c36707c6) (q (ReplayFast.packedGroup 6 0x66c0019649165a254c4698a3502ae08da0bdd649165a07c41268bcd0ef24dc44a888cf01e2145c2b184b90e3e26544c883850fa205ec7038bc70eb61ebc37e86c515d2163c2c6823907760b2c17295c882f702ec0cd41598bce61e20abc3730796076c0d793ed1c7e27642d585ad0d26065c33e40ff879603fa022c00327da0db4178892f00c61b5c0228ef68297000c3eb8ca88267178cc3c40f197462dd412681f10ef24dc436f8701058a254c469872b10d60a244a888cf11b621cc491867b0cf219943628bc701e2265412f8157009604ccb7e814b29ba216c110868d0539055e5ba824d03e21de49b8895310e60b1438089230cca1b145e398350abd04ce02584b90a7a16242b8842709a65f1c5ca40198032592413881ef076604cc1628043019200dc1eb831f02a904ceb248c8a80431fec1b382f1004258f2083d6491b8103b60ab83f081b30cb4b7d820a80e309949bc839c80cf0a9c0c6402d805a03a407780f700de48bc3018b312d661714acc897f00cd00b60b096810059019e15f910d035a18bc0ac402db0fa0364058816124b60dd4c3e80d90c06537c01686070b5602c40b0925b2b32041c0388245166204cc033817b0c7e3bdc64a40719662133c48e8071192a58a206cd87d0c06181c09980d901da133c317835481db04ccc3e8b3101b2180c30396b301da17140be949b0bbe2e1c2f68b8881db11940768445088226dca7984ef1a5e1c4c660417da9e613aa0bdc62f16fd05660bd822e826705f4b598159026509a6181831100ae466a133c057010d099613593c484b3636cc3c405f80f2017a127c47302d60142049c7d7012619aa003c007065d066e003819a817f001c05f424d800e392a124c00706e1083e003820e845f001c612422d800e0ff210cc00713ed0856003898a8017001c0054213800e107a104c0071e59081e003996083ff001c62941fb800e36ba0fbc0071bd907c60038bce83df001c70541e1800e32320eec0071b8506fe0038d88837b001c70441b7800e31220d7c007077d068e0038cea833f001c2ee4191800e2f6a0bbc0070f31055634581c3039e42da0a2c0070bb504de87081cd1ff902e60b48048801b001c8f896c501720034c528799080214b42d287ba819b1f64a4d80cd26f24f1451e873100d605541ce413381562782097c60b2d8a1002091c007184637b2090c12102463d5c13d8f4e82470a0413f9128824344ec8b6827d1ecd0476b5e818902162cda08dc1450b2504460af8cc281ff1f5c001892f0f0a542a006c60f0c1214544808169001902e693180b903dd03f61a689d70b8503563a384670cb6093caf98be7005e53e2062c3f707b215b205dc36705e20f2cbac40b98ee60bec0888200816f03a4b1f89c2816b07540e19092815f06f447b40a983aa16da051c80b0bee29ba02dc5fb00b5027e2df872e812b2d640eb81c31f7d02360558b7d216901fe0ac8c0880fb094425882bb0c46329c39d84bb0c8d01b62ba872e80b717e47fa403f811217d40c596bd0312042c01f8657307655a41e3871b1002077201fc5f50067001c2ec401f96f6193200dc0230c1900461e281da800f001c1be807f2c92007c019801b00fa2dd404c8ba3007e2ee40088ba7097214f4036805b165a1bcc2578bc080db1d943c99343013d016e00f9649007e2ee45d1837d16ea00cc04c82e500fe1fc43f78b2d073e173c1318baf085e5a9a008c01f2c9200fc5dc8ba306fa2dd4008803301320b943bf87d1003601fc03e992300f22ebc5e384790a7e185c3cd86fd10fa62e4596403f803e59245d1837d002200cc04c877f003601fc03e86dd0fa61404bf38a7f17822f1c3798793007e145c36e850114fe2f1c5ba868d07122ebc4ef8a04807f1c4c0fd83cb23fe2f64117843b13d21c2a00dc01f2c92006c5e54029946e00fc619401b8066007cb24807f06fa004404c8ba30052027c5e0801b017651b459684130dc62dd4172826307422c0c10489af120609dc5ca92290a7a0e1cc0f804a803701fc20986e30c2a0df400f964916ea00cc04c82e50fa21bbc2e787f530562cb41cf876504c62c0c00d934312060d6c5ca922908ee2accb649521178e203c28b402986fa007cb248b75002200cc04c82e50fa22e8c377948500fe12649c7921f178e2cb430b879b0dd6098c01480410b9e387c5d7851708f214fca9240298022007cb24807f09320df490f8bc70f36185c9c7879316ea00cc04c82e50fa22e8c37794850fa602ec2eb946d00522e9c29e887b11a217942ab8b95080e1c3424797eb137a07dc36a402996ea2cb413186eb0c2e1f4424c854711ea07bc5d596e305fa101c014818724162e5427c8703245900ce00f9649320a2f2c019807f077a126402d8add0bae007c01998792c9224bc502405b8066592400f987900fe00445e097e7174500ce1de801f2c9201fc1be8a1b247e2cb45d78b7517462f041318248803f007c019807f033e173cb24849906fa062c2178c8f216e0704afa8fbc803f01fc1be819f0066173c0c5801e806700cc054401f80fe067cb24849906fa173c02081e500b664143778e1f003e01b202dc37d2c9201fc0cf85cf085e180c0f2804100b600dc008808d077a61c41b38c09025e00ac0df84b51116105c4c1408d86fa592403f819f0b9e10bc0f281e70082016c01b8499000e) (ReplayFast.packedGroup 6 0x45c08f8459048e311419c95c90dd2098c4f2401380fe02fc2dd964901562f2c0b980a506ce5f14698818b0756013c6af80d311e217bc009808d1b0a1ad408b851314da04541e082050d5204e438d8424811b21245e5807f075605cc04681d90351034e03f84f7188902365e581730a7e01fc055878311ae156c0468585023102965e581730a7e01fc2dd80ab0252339c87983b10d5e357c37a8c450dd2512c9d385ef12aa101c6c28849014902feb2480ab00fe2f2c6eb892f2d7e339c8798d5f053e252c4aa9229109201fc1d889050a8501f603e83f2815702ac63b83cf1bcd02ae03f8c350dd261e463e8d21010a025a051c5b307a2482c0c18185091e2c3c38d920f0a8e022c15c822b006212fc21c84bd080901feb2481bc80cf150c033406580ca43f40eb8fc280fb009c0ed4077804e02aa032c1c31fb500d62d18166804f00d42118037171600dc1ed80bf04a203dc01a842303c60abc61d806501d6009c9f68077114e0b8203bc60b01dd009e05f803503c6009cb4f4065804a03ac3f9815f2dee01940d0920b0b42025c0198d7a806b028c01b803501ee0f5c021807707b6569c070902a806b07041e58037017e3f3471e807d014603dc1a78fd10472054c198825100ee0f5c02180d30ade1fcc03f8f9f1fee3fcc01a830f0ce9034e01b8fcd1c7a01f411c83311ff6039cad38f9e80fb034c03e80e280ff15dca75807f024903de1e5803715a603ac19f407dace601f2077c551012d039e0a98035061e04acae48591111902fe1eb8043078a2fcc124407787ae00dc0738193032a02fc03b40e788460f5c01b80ef156e039c1e28bf881df569c21180e7806e2b4a05fc2af2b6d028e1ed803721f60f540e084231fb101ee0ed800f07e1016e02d8fcc805b01ec051815b03d203a40168127031900b6051815b03d203a495193df04a62c94ad3807b006e0d1401680bf012e22942fb8abe817f00b4051834525464f7c0ad8253164a569cb2b8213042a02fc1528164817f592402c402d8146056c0f480e9005a02fc09b40a382ae084c3b58765193a00cc06280a307ba0532051c07b024e028c13081c4814701ec09380a301ce498c20840a380f6049c0ed8bd7147d01ee1ec83e300f607a40ad80a301de2f5410940ef8ffa0164bc4811a81cf012cc3c856d0ca1028e03d81e902b600e41f183d901cd01ee01c83d901ee03bc0a780bf0ffa01ec05f9263034a028c20841a5b0f2080c0eb8528829f01ac1ec87fd029e050c0aac10f042a01620a7c3d90ffa053c0d7856d00b1053e1ec8858824f02fc01980c50096084c3b2876b03f2049c366822c829b1dcc1ec83370492010a0a3c62921990426b5994df004a0424c5e983a81b70d0c04b40b981d2218c06340b180061d0c08893ec801f59241eb800f015700dc0aa884113f5003e1eb803702aa003c05886510fae02ac1eb80372bae50e4313855100d627d40e389fb090a12f4b478cbc801f003c05883d7006e02d4a1c8154801f0f5c01b800f02be02d2007c09707c21f2401b83d704ba4bb43c792571bf2003a058c03707ae055404583d7006e02ac056c81713f502ae1eb80370169022e1f083d70116151c01b89fb0112036c10b814c8117151c1eb80370b96482c24a92c3010100e6016801100c62d0a016d4790023079c01c80b104661e8c1228603002202ac0258ef7005a181c01b808b0192466c83a814f015a18fc05c87b904aa45940fc914f03d642b41348363058a215a056c08b0c06466c0169075029e00d430391e70b5617d44a391dd028e3b6462694d303e606941844039815600b430186070bea00dc04581690b6a18f4239846b0c7e03248f3919b20ea477401c824301590916055803702d21d7c1b285b48157008c0088603015603ce497819a8157062c05581368093075c7de4011802216840cb8233006e079c30186070bea022c0b48585078a0be4be2835106a601242bb80c90c7e28a48f3919b23ba00d4056c14f128d004695081e70c06181c0b48011010a0aa426d848f2f1218f4438401180220f640f382f901e600441ec808b005a00dc950837f03ce180c3038169123635bc1ab80490e8e18fc056423784aa0bfa008c011011714d430181e707ba0f8c3fe8267010e0ddc045824f0b4211ac0168237276e0e5460a8e5e846f2ea450389612c0a062c08992d081eb03dc07a403b8076079426a874681eb03d40748b5a845f275c65c4221821e554a105c5471be6087490580890dda05dc0a641ad83b6099c1f7402f85ae030c29c4021879a0082015c6d3005600bcb638637167104be08c812e816b02d42994157a15a0724870404b82ae012a06dc0db01d60aac125805f2b8106360c68fbb039e3f920c6c1d7039a432a0bed85105e20d9c1a995a712bd01160ab8045009503c60ab804b01e22f34022d3f5008903c60f887a30ef22cb412680f126e2145c4a9891501760bc41b383cb2d5a2f1a0bdc16d2c1a30fa0abd649165a07c412681571796066c0028bcd0ef24dc44a8800302f61bb4bd88ba282f7592459681f1049a055c5e5819b000a2f343bc9371129648a44a888cf06060e1413186e902f60e043ae82ed17465bf44a78589291219720bdd64902b2055c5e5819b03e200145e6868d0a2e628405d8b83207219520abd649165a07c41c2815730822e8a0abc15902f6)))) (q (q (ReplayFast.packedGroup 6 0x66c03680f880bb00b400d801f00920044035819b2542017413282bf29020e741ec839a80d7006c012806b28d20f3c9f4842e80d700b400d801f00bb004408b80e1040d012601280490ffa0174432806b085e006c088892f044101ae024816c80bb012400d8025039e07340cd805d1fcd0126ad3801b008f01b4035402d803601240cd8047005a569c036402d8036011c1ec83dd0092066c01b801f03ca00940e481cd005a3ec40649097008653cc79388a101be402a023c049003600940e781c9003e05b4a7990a10ffa066c18180372b4e03247ba90610b0e021c8c88243008d012600d8037003e079c01281cf039a4a841e28049046a120cad392851f2a09ac9e180ab1e020b140cc8b2c80930f1402e801a804b02040a38025010201248664025ab4e020400d805d0336302400d808100ba066c0128b9880bb4b0405c4025803e010400d83e329e6569c0878081006e04549fa802530a227fc0be814529de08cc02e81411115009600f81150006006c01695a7021e079c0088025021a040cc1d8149040d0456001801b005a07e2087c081003615b40cd892f219a051c0eb95531f7a043c088d8bd016d0206035801b00da000c0168c9d003501b61ec8c08805b3a0c3ec87d70faa10ba00dcb8b003e1c4400d8081036200b4035c3c5033500b60af800300da330a00dcc8529e6007c03580410e6200b400f8041003501ae01694f3003e182c3268022805b00b4088806b03350446088802d0336007c30583c5250a02144fe8240822300b40cd884b04824a1a016c02d29e61cc4be2804a805b249c00f81190006044200fc02d003e00cc5b4406b8fb24a1c1e292c10d821b245408cd50905007e016892700d600b42e5854f0a8e569cb7b83930336012c9f6801f012d01ae016892700d60e4c0cd406b80d6043cad38115091e25fc08d406bab4e12241c9819b125e050c025955300d61b2c0cf87308273137c0e3402780f6009c5c240bd80a604e204ec07b2aa635bc0aa4063ab6e057c9c3943926f2042c57795692cfa15dc04e993102be50e42bb80bd00da15d490392350536481c0318ca100be05dc0f6802302f226fa04ec6c90da602749e242418d921b4c132826b013b02742744239a4aa645c5c241ff8e221f8c528833e808b01140cd419183fe0ec41d6819083ff2f441d981fe842b29f406941d5950e075447e80d282530fa498c40c781124de409480c682db05b410a42359fa6073c7da42159f7a073c7f3416d839a075c86640a1800a012c0b680370046079c0f29427042a004c0698e4f08ce063422140698dce1f340b782190142388c7b6838b046a01a419d81ab196e3154a398846846b070c7b9406980ee047c0f183c700d258fcabc8dbc83c30d5c1558986836f06dc16281e082cb159c855401da41e00740b2819e8417067c07e411780ee045c0b840ab8e3e02aa051c71f0145004e1058012845f08bc009403b8076004a07ac0f5002504be0978012801b003400940d581aa004a065c0cb002507460e88012807b00f40094005800a004a119c235002502360468012843b0874009401d803a004a116c735002506e60dc801283db07b4009407780ee004a115d953002508562008012842716a4009420596be004a101c71f165d07ce38f828c83d71eec00941e39bd6004a0e3c5150025071623d801283830a1c00941bd8e3e59c2005c71f0015069644a801283431d7c00941958ea2004a0c9cb33002506362488012814f029c00941798e3e24e20b9d62d002505c6499801282cf11d40094165a92a004a0b1d2af0025055eb6a801282a71c7cb76414f9be6004a0a6c2db0025050638f94b082731c7ca8041378e3e207a095d30d002504a64d38012824f1a1400941258d06004a08fc70f0025045e386801281ff1c2400940f78de2004a075c6ed0025039e38f86a281c71c7c34c40e18a3a004a069c747002502fe6148c33036e49ac60940aba54202ac0428013017e034c63985ef18ca17d40f08c8b0ef21b6c4f789eb18d649b44a9895111a6233c070849927e6321c37e8c3715d219b4b8e978f0b2a165c11c81790e4d038600980852542078405580bf01a631cc6358c61085a49aa069d2a103c2322c00996bf125e145c6308c0f18aa254c4a883b1117e233c02180d318ca49fc5ee40d385f2078490589df0716316464340bf9916078463d85e30bd231cc63289df190e191463540aba542078404292a101564a846458c7318da179c2f88c7b18ca31ac28b804f0b1214f4630861f2f8a3152055c5ed18d9016e1a1829700b502962a78240811b01dcc4d407f84b6093a033cc6903e1008660281428027004cb248daa8027019c01080130bc6375c49785e71b7d019e033802100fe004c6738bcb21e6077c0b8816280cf004c2fa80210a864b8a010c0670026178c20a83cf002617a403f83cd0042550c65982d518c5019e1bf80130bea4a7c0334013ac92004a027c5cd02821f72009c04f00263132027c04f2f8a2f2c67380131b7e01fc1d8808d0d5a393445c895128923112046c085009f34c45e5804f19ce43cc03f8013015605c40b181d9019e0eac0d7974300f9013e03f8d311796013c35680ff188a081443a404f802636fc03f8d3117960d9c1788303075614f457e8b010f0616243ce984512de254c4a8886b1172233cb9c85570f62) (q (ReplayFast.packedGroup 6 0xf2012d63f0e3609ac07496f9004a010c01f8096804b58fc26892a30fb2138401281bd017a00ac24c981906450156ac680a880630754069401787824a849608017006200dc02a88170a72001a02ad3e90006015cabb4031a582005c1e085b3003a00c405a88171299012e1e094f31556261a018c3c1258216cc00b8b85003b0f8405681e0802f005c950808503dd005e00b801d2542007c022967d0061011695083c113f600dc018c1b70191005e3d1801d0782000c13593e9001a007c0c28183008a27ec023833100ae00dc9ef92a32c6e645c6b78b07164a056c0ed9275057a0324b73800102f20ab452d80310e4a260c10a81f503ae1e941fa946d124a2cac7fb801715510116950801d0f46003400f826b0782009c01b963f15ce03a494496f9008604d40914043987e07cc0ea4027a9e6003400f93e904d60f040018027016a49540ae8347156e0b0404580a303865be4064813b02f2493a00ed2a100065f1410c81a3001a007c0fb816f03be08240fd81a9108a22e472681dd003a17a40df400380060172011c0cb2425000e0118163008a008c0218bc701fe000c5d780770f9a05c40ab8b83178211e4596804b2f8a02640338e1d12a6199406980e1172a38d404d404b80862f1c001804b00f20ad2021c055179a010c5e0806130f217245d14061965a010c5e080550c9240e470e80990dd22f343bc8003175e008c03b80610a2e097c0358b9501c2045c1028b830e0a254c2608559070901ae00181b280c3000c9f4804880872cb430b8003175e008c03b80eb0086066c0338953008a04ac5ca847d0eee08b428b404580061042021d7c5165a1ba402a8bcd0ef2000c5d78023070a012c13184c112a62e945ca81950265000e0118005000600345e6802300ee2e8c0cf946d00862e540e08665008a00740794045979a12e427186e91659010e268800d04b1000e001800d241e0962001cba702b2000c15440238046012c9508ba702b2010c001802300964a8426d404382fe008e0118045010a008e030806b25422cb4107804300ba0264904895311a6008c28b83c712a2233c5e682f9058231645e3402380ba1b6c38082c50e5603240c784f5001e008c305406b8ed201860cd964901e10176b2481f080ab0214022402b82ca429c2b591da80271f843ef400d801a5f14009801f001a24bc6b7836700aa4972006c02b00ee004c0d0819b00ba003458e8041046605da02ec013003e35bc0cd80032c7e0f14023c6351fce074c850402b808e00ac02ac19b003e004c1b383d92d662972015c0470336004c015801f1ade58f2023d7c5002600ac00f8d6f078a4a8413395768057004c00185f50ac624bcb2485472d7e56640cd8b1d05f2007c05b9605005605dc01b83c50022099c61e83512c0655e40f989ad0c861afc20185c30082063c350833114fa2aa454180dd0e4a02ac0a88555058e206a015c92f00b9004e0098181002624bc0cd801f03062c742a3800302ee011c3058c3d02325b148f8820100565942023c013125e066c02383c5003e0614b5f80b3027a000c02a802301fa03341e28129004501562d085a50336007c17c813d00820f1401189fb00e203b49b38df1009f04dc4df4047802624bc0cd8b1d02ee007c0c296bf0166151c001812f01d616942d0822f26f2011c2e1804102ce05dc0f5807701f5011e009892f03362c740bb80eb025e16842d2801f0d8e018402382ff041a084a023c2250425004eb2480470026000c00f93650276182c0028a50808f004c001801f26f2011c2d98089009d011e009801f0112011c027d4d92e66024c0cd404780060aa400f838d0006004c09d860b26ca4d9ca4d87d7008e16fcae1867114a1011e00f8003002603f49bc401380262b4a01ac1b129b2012c5628b31020a0802009c01f2bae1c42001d64900aa01ac01a801f03fe5acc023806d002601ac02a803503fe079c00f8d6f006e55a4027848f161234bc43887130006054c07181d48007000c133963880db01ac02a803503fe07942478041014a1dbc90687732f79015638d806b0026007c247805500de01cc03a851915f221c47279439181a182c01b879703a9015638d801f00aa483407e854f0336061c05d85ea80ab007c0208c0d01860f2c355806d1ade0152036c1192bae02d2035c035003e123c497920f272a066c020818503062c740bb806b0e362c3c25f863b2da101ae0cd83c5008201acab48267032e0ba4112821680d7046405a806313f5004e0a7819301c2007c01a821d00261b04075806b0c1655a407a806d006e034c549802d2df20f1c0bd406d81c201ac0f2860a80d700d4009819301c201ac31e81690c1d01ae0a7801f006a004c52893870fae03840c980890b7e08740758a4f02ee01ac157860313fa02d2035c1c508761a543ba4035803e0174001803514690176042819a806b01b42d585ad0102066c01a804100d65b140fe4035891e017401a806d0f721f5c2d680810336330c30785bf192a0e4405a408180da570c02e87d70102027c307408180da010410f920d0ee627c2036c05d0e2101ae28f876f081e08da02ec085033624bc00f8d6f003e5acca8583d926dd01460c5801a8093062c00f402d824e0494028402589ca118c226401f804a07240e680491f62012400f802d003600940e781c929e6017406280a10212) (ReplayFast.packedGroup 5 0x2bbc031967d14d206ec5434007800a003400083c100ee007c00a83b70472001c1f887110012034c04696fb15de004a004c16b003e003412d807f26fe05340638987155603ea003c3c1003e00040f29569000e50e40234007a5420f0400a83b704ce01dc00f838d001a5ba4002800106a238cc06980e1000e00041e0801500ee007c95083b704ce0e341a881d1000a0034b748e3300224a34118807501a60384221857b0eca05cc04680412c6e07641cf816f000619640808955109206ac950802900d20024520401580ee4a840ed83ef035a032c9db4005802a001400083c1002e1e540f3899e802f27ec95087d903ca099c0d381b5008d0056002800d07820f8c00f89fb07c6205c05a40138006051409440058782001403b83f103ca079c01680d3031a0532002c01f00020f040059569008e001400f83c10002002cab481e5071a05bc00692a11ade0d4402f8229031e065c21b800f183a02fc1a585de801f0b14055400b863e0fc2002c3c103b50006000800b00060b042d992c1002e4fa41e08005027a004c00e804b001e06e40208119009e2e12009c005000209ac9f4813d010a002c2d9839f05824b0400b83c1006e00440f3811d2df2022404782272af2078c20186fb032e1b6c009895311a6005427a804108e211a439398190c86367200ac01727d2000404285b3073e4b04002800b04d6004408e808903c61b6c00989551092063c01b83c103ce5be41138197027a58dcabc89a5011e0244950826703ca07640b7800301ca06a449282070662112c1e084030bea1264098884d0f4a106c11d85df03ae5bfc7fb400580020214960800b251a0b0400b93e907824a840028015006e00440f382671ade095c023819726ca146401880e30182081a00ac001002e033c007c00b00064b049f483c10096003c09495a71c35003e001881700a9001600192c100ee078c0538227027200143888b85002a08fa002c1e503ce58fc3b7803b04550006960800b251a0f042d992a1001e000408f81e3000a023c40b8189022601641e0959d0a6d000696085b30016003c950802500020474044853905d5009695080590017021401583c10016009c4fd400b802e16cc1cf802b0db64fa43f087df12aa2124001800d001e03244eb92c102de0b041e081d927be4a8c02b80392c6e06a40d5800b2c7e080cb738403008e08440ad8c4b03ae49947e78fef1fb23fdc2648c2d09d9002e2d9803927d24b04006800f005608e41e0802f0a722c1c00580248057003411780f70415002e95193df04d60f043ec8047003e58fc38d802b001603040de962e8017039c005835f006100ae11681a501d6))) (q (ReplayFast.packedGroup 4 0x46e411e819c800f5f141e282f9000a000c02b83512af2645cb1b803700024a8409081cb17e100160028007001a2aaa003d5a700060f140009276800b00141e280012b4e5bec93b8002800b00240198005010a00241e28001000e057403d40078b8204fc58e8007012e067c0bb83430dea2de2003d34700de0d0406d4005810a5f1400195a7000e0f1400084352b6e59fc9a38065012a579c0024009810a0f14000804d012d001e0428007078a00041718096800f16cc00195a7078a000406c800700a6067a003c71b071d001604b805b0322000a000c007078202d400383c113f6001c0028009010a00041e08aef00c603ba004c01b000f00dc003800907c6008a004c01302b60f040038037000a4a840ed8039003e07a496a838d01ea02141a880d5055a0baa003c3c13092001c02b8002800f00041e0801f2ad2011c1e081db003e0e340009569000a4f7c01c839f2542056c085808506a2086c022818f0fc2141c00c800f12a62454bce8007030a0ab40108c40800f088ca1b400580020f04950800d000a001c00481e50022007cb74956900160edc1c683e3025a02141a8895b1c66063c00c800f03ea075cabd8bf080270f04000801f2ad2011a005c03725425f140d640098e220f0400f8007000a00040048137001500261e089fb0782) (q (ReplayFast.packedGroup 3 0x1cb24801f000205bc0cd818b06ce24bc03d83c10796002c04b85e70246041c6368d1318561ba430e400b8002066c00f818b125e5364b998c7f27da1cbc05880930b7e022404180348013001c006800100a1001e00383b7001200340244009800e0edc1f183d92c92007c0c5892f013a4972003c001035d00160cd8001803e0014be283c505f2000c000805706a5000600280032f8a0f1400081752b1a02bc8844005af8a0f1417c8001000a58dcc8b800300ae0d44abc89a5000e002c0068817031e46f406b80410011002ebe295790006015c0ad83c500022b9c0f492d501a2002601c818f228246ec19890612322) (ReplayFast.packedGroup 0 0xc00297c5009200140038001181205840a5400780020d9c03e40018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38383 : (runProg 6 (evenMask 217) (s38383,get4 s38383 0) p38383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38383 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3263 u111 111) u123 123),Z7038,(R u1 Z4 1)⟩,⟨Z869,Z4285,Z869,Z869⟩,⟨(R u65 Z1698 65),(R Z5113 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z5866,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z202 65),Z3566,(R Z7184 u46 46),(R u65 Z202 65)⟩,⟨Z1093,(R Z4561 u106 106),Z1093,Z1093⟩,⟨(R u53 Z1891 53),Z5300,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2697,(R (R Z6290 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z404 1),Z3763,(R Z7449 u46 46),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R Z4719 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,Z5539,Z2044,Z2044⟩,⟨(R u53 Z2810 53),Z6722,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z619,(R Z4029 u78 78),(R (R Z7672 u64 64) u128 128),Z619⟩,⟨Z1469,(R Z4846 u78 78),Z1469,Z1469⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z5742 u63 63),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z2951 57),(R Z6870 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3372,Z7074,(R u65 Z26 65)⟩,⟨(R Z941 u27 27),Z4380,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1762 u106 106),(R (R Z5150 u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6010,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z248,Z3613,(R (R Z7264 u64 64) u128 128),Z248⟩,⟨Z1153,Z4604,Z1153,Z1153⟩,⟨(R Z1945 u46 46),Z5352,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2717,(R (R Z6398 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z456,Z3809,(R (R (R Z7485 u46 46) u64 64) u128 128),Z456⟩,⟨Z1320,(R (R Z4760 u78 78) u86 86),Z1320,Z1320⟩,⟨Z2066,Z5568,Z2066,Z2066⟩,⟨Z2865,Z6755,Z2865,Z2865⟩⟩,⟨⟨Z664,(R Z4126 u86 86),(R Z7744 u46 46),Z664⟩,⟨Z1505,(R (R Z4865 u78 78) u106 106),Z1505,Z1505⟩,⟨Z2273,(R Z5776 u106 106),Z2273,Z2273⟩,⟨(R (R Z3024 u27 27) u63 63),Z6901,(R (R Z3024 u27 27) u63 63),(R (R Z3024 u27 27) u63 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3451,Z7116,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R Z4418 u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,(R (R Z5186 u63 63) u86 86),Z1813,Z1813⟩,⟨Z2608,Z6110,Z2608,Z2608⟩⟩,⟨⟨Z311,Z3677,(R (R Z7352 u64 64) u128 128),Z311⟩,⟨Z1181,(R Z4648 u63 63),Z1181,Z1181⟩,⟨Z1966,(R Z5377 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2741 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3861,(R (R Z7538 u64 64) u128 128),(R u91 Z535 91)⟩,⟨(R u91 Z1370 91),(R Z4779 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2091 57),(R (R Z5671 u63 63) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2907 u128 128),Z6785,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4166 u86 86),Z7797,(R u47 (R u15 Z714 15) 47)⟩,⟨Z1553,(R (R Z4893 u63 63) u78 78),Z1553,Z1553⟩,⟨Z2330,(R Z5815 u63 63),Z2330,Z2330⟩,⟨(R (R Z3099 u123 123) u128 128),Z6935,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3503,(R (R Z7144 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u53 Z1030 53),(R Z4510 u63 63),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1848 68),(R Z5257 u63 63),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2661 u123 123),Z6182,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z351 4),Z3727,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1231 u86 86),Z4688,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2007,(R Z5407 u63 63),Z2007,Z2007⟩,⟨(R u53 Z2758 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3982 u78 78),(R (R Z7604 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R Z1418 u27 27),(R (R Z4798 u63 63) u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2162 u46 46),(R Z5706 u63 63),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2931 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z773,Z4222,(R Z7833 u46 46),Z773⟩,⟨(R u96 Z1643 96),(R Z5076 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u47 Z2403 47),(R Z5842 u63 63),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7000 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R Z7049 u46 46),(R u1 Z11 1)⟩,⟨Z882,Z4291,Z882,Z882⟩,⟨Z1718,(R Z5129 u86 86),Z1718,Z1718⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5871 u63 63),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3581,Z7193,(R u65 Z212 65)⟩,⟨Z1100,(R Z4570 u106 106),Z1100,Z1100⟩,⟨(R u117 Z1905 117),(R Z5309 u63 63),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2701,Z6306,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z422 65),Z3780,(R (R Z7460 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1294,(R Z4727 u63 63),Z1294,Z1294⟩,⟨Z2052,(R Z5545 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2833 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4037 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z647 u78 78) u79 79)⟩,⟨Z1473,(R Z4851 u78 78),Z1473,Z1473⟩,⟨Z2245,(R Z5752 u63 63),Z2245,Z2245⟩,⟨(R u57 Z2955 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,Z7080,(R u65 Z30 65)⟩,⟨(R u91 Z952 91),Z4389,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1782,(R (R (R Z5156 u63 63) u86 86) u106 106),Z1782,Z1782⟩,⟨Z2581,(R (R Z6028 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨Z254,Z3633,(R (R Z7282 u64 64) u128 128),Z254⟩,⟨Z1160,(R Z4617 u63 63),Z1160,Z1160⟩,⟨(R Z1949 u46 46),Z5356,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2724 53),Z6414,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z464,Z3829,Z7503,Z464⟩,⟨Z1328,(R (R Z4765 u78 78) u86 86),Z1328,Z1328⟩,⟨Z2072,Z5574,Z2072,Z2072⟩,⟨(R Z2881 u64 64),Z6764,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4141 u86 86),(R Z7755 u46 46),(R Z675 u46 46)⟩,⟨Z1509,(R Z4876 u78 78),Z1509,Z1509⟩,⟨Z2278,(R Z5783 u106 106),Z2278,Z2278⟩,⟨Z3062,Z6908,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3456,(R Z7124 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R Z4473 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,(R (R Z5192 u63 63) u86 86),Z1817,Z1817⟩,⟨Z2613,Z6130,Z2613,Z2613⟩⟩,⟨⟨(R Z329 u79 79),Z3690,Z7365,(R Z329 u79 79)⟩,⟨Z1192,(R Z4670 u63 63),Z1192,Z1192⟩,⟨Z1973,(R Z5389 u63 63),Z1973,Z1973⟩,⟨(R u117 Z2745 117),Z6562,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3868,(R (R Z7556 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u91 Z1378 91),(R (R Z4783 u63 63) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2123 121),Z5684,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2911 u128 128),Z6791,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4178 u86 86),(R Z7804 u46 46),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u96 Z1583 96),(R Z4898 u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2346,Z5820,Z2346,Z2346⟩,⟨(R (R Z3103 u123 123) u128 128),Z6941,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3530,(R Z7159 u46 46),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),(R Z4514 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R Z5271 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z6226,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z365 68),Z3733,(R Z7407 u46 46),(R u68 Z365 68)⟩,⟨(R u57 Z1245 57),(R Z4692 u63 63),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2024 u111 111),(R Z5416 u63 63),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2762 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z3987 u78 78),Z7641,(R u68 Z590 68)⟩,⟨(R u91 Z1422 91),(R Z4818 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2195 47),(R (R Z5716 u63 63) u106 106),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2939 121),Z6840,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4242,(R (R Z7842 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1653 96),(R Z5081 u86 86),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z5850,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3202,Z7009,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,Z7058,(R u1 Z17 1)⟩,⟨(R Z911 u86 86),Z4301,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1726,(R Z5135 u86 86),Z1726,Z1726⟩,⟨(R (R Z2505 u111 111) u128 128),Z5970,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3586,(R Z7198 u46 46),(R u65 Z219 65)⟩,⟨Z1130,(R Z4578 u106 106),Z1130,Z1130⟩,⟨(R u117 Z1913 117),Z5329,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2706,Z6350,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z430 65),Z3786,(R (R Z7467 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1302,(R Z4731 u63 63),Z1302,Z1302⟩,⟨Z2057,Z5556,Z2057,Z2057⟩,⟨(R u117 Z2843 117),Z6737,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4045 u63 63) u78 78),(R (R Z7704 u64 64) u128 128),(R Z651 u79 79)⟩,⟨Z1485,(R Z4855 u78 78),Z1485,Z1485⟩,⟨Z2253,(R Z5765 u106 106),Z2253,Z2253⟩,⟨(R u121 Z2976 121),Z6887,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,Z7087,(R u65 Z34 65)⟩,⟨Z966,Z4397,Z966,Z966⟩,⟨Z1790,(R Z5169 u86 86),Z1790,Z1790⟩,⟨Z2585,Z6062,Z2585,Z2585⟩⟩,⟨⟨(R Z277 u86 86),Z3644,Z7297,(R Z277 u86 86)⟩,⟨Z1165,Z4621,Z1165,Z1165⟩,⟨Z1954,Z5367,Z1954,Z1954⟩,⟨(R u53 Z2731 53),Z6486,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3835,(R (R Z7511 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1334,(R Z4770 u78 78),Z1334,Z1334⟩,⟨Z2078,(R Z5583 u63 63),Z2078,Z2078⟩,⟨Z2891,(R Z6775 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z706 15),(R Z4147 u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u15 Z706 15)⟩,⟨Z1519,(R Z4883 u78 78),Z1519,Z1519⟩,⟨(R Z2290 u106 106),Z5790,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3488,Z7131,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),Z4489,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5201,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2636,Z6149,Z2636,Z2636⟩⟩,⟨⟨Z334,Z3707,Z7375,Z334⟩,⟨(R Z1208 u32 32),Z4674,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1977,(R Z5396 u63 63),Z1977,Z1977⟩,⟨(R u117 Z2750 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3876,(R (R Z7566 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z4789 u78 78) u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2131 u106 106),(R Z5692 u63 63),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2918 57),Z6801,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4187 u63 63) u86 86),(R (R Z7811 u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R u91 Z1590 91),(R Z5057 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2382,(R Z5827 u63 63),Z2382,Z2382⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6970 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3536,(R (R Z7166 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z4545,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),Z5286,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2675,Z6242,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z372 68),Z3739,Z7428,(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4701,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2028 u111 111),Z5525,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2782 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4002 u78 78),(R Z7648 u46 46),(R u15 Z602 15)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4823 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2213,Z5723,Z2213,Z2213⟩,⟨(R u121 Z2943 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4257,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5087 u63 63) u86 86),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z5856 u63 63),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨(R Z3206 u128 128),(R Z7018 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R (R Z7067 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z916 u86 86),(R Z4311 u63 63),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1744,(R Z5140 u86 86),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6000,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z237,Z3594,Z7248,Z237⟩,⟨Z1141,(R (R Z4587 u63 63) u106 106),Z1141,Z1141⟩,⟨Z1924,Z5334,Z1924,Z1924⟩,⟨Z2713,Z6370,Z2713,Z2713⟩⟩,⟨⟨Z446,Z3803,(R Z7475 u46 46),Z446⟩,⟨Z1313,(R (R Z4754 u78 78) u86 86),Z1313,Z1313⟩,⟨Z2061,Z5562,Z2061,Z2061⟩,⟨(R u117 Z2847 117),Z6742,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z657,(R Z4121 u86 86),(R Z7728 u46 46),Z657⟩,⟨Z1497,(R (R Z4860 u78 78) u106 106),Z1497,Z1497⟩,⟨Z2264,(R Z5771 u106 106),Z2264,Z2264⟩,⟨(R Z2998 u106 106),Z6896,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3422,Z7096,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z4408,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,(R (R Z5177 u63 63) u86 86),Z1802,Z1802⟩,⟨Z2602,Z6094,Z2602,Z2602⟩⟩,⟨⟨(R u15 Z296 15),Z3665,Z7310,(R u15 Z296 15)⟩,⟨Z1177,Z4633,Z1177,Z1177⟩,⟨Z1962,(R Z5373 u106 106),Z1962,Z1962⟩,⟨(R u117 Z2737 117),Z6506,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3854,(R (R Z7521 u64 64) u128 128),(R Z517 u27 27)⟩,⟨Z1338,(R Z4775 u78 78),Z1338,Z1338⟩,⟨Z2082,Z5660,Z2082,Z2082⟩,⟨Z2898,Z6781,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z710 15),(R Z4156 u86 86),(R (R Z7786 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u96 Z1530 96),(R (R Z4888 u63 63) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2294 u106 106),Z5803,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3092,Z6927,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3495,(R (R Z7136 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),Z4498,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z5229,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,Z6162,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z341 4),Z3715,(R (R Z7387 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),Z4681,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u47 Z1986 47),Z5400,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2754 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3881,Z7586,(R u68 Z574 68)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z4793 u78 78),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2158 u46 46),(R Z5697 u63 63),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2926 57),Z6821,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z758,Z4198,(R (R Z7822 u64 64) u128 128),Z758⟩,⟨(R u96 Z1635 96),(R Z5070 u86 86),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5836 u63 63),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨Z175,Z3550,Z7173,Z175⟩,⟨Z1084,(R Z4552 u63 63),Z1084,Z1084⟩,⟨(R u53 Z1879 53),Z5295,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2683,Z6270,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z379 68),Z3759,(R Z7440 u46 46),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4708 u63 63),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2032,(R Z5531 u63 63),Z2032,Z2032⟩,⟨(R Z2805 u86 86),(R (R Z6710 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4021 u78 78),Z7661,(R u15 Z612 15)⟩,⟨(R u96 Z1433 96),(R Z4841 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2230,Z5734,Z2230,Z2230⟩,⟨(R u57 Z2947 57),Z6858,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4273 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1680,(R Z5108 u86 86),Z1680,Z1680⟩,⟨(R u47 Z2461 47),Z5860,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z7027 u46 46),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z7042,(R u1 Z7 1)⟩,⟨Z873,Z4288,Z873,Z873⟩,⟨(R u65 Z1700 65),(R (R Z5114 u63 63) u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,(R Z5867 u63 63),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z206 65),Z3568,(R (R Z7187 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1097,(R Z4565 u106 106),Z1097,Z1097⟩,⟨Z1893,Z5301,Z1893,Z1893⟩,⟨Z2698,(R (R Z6292 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z415 65),Z3775,Z7451,(R u65 Z415 65)⟩,⟨Z1288,(R Z4720 u63 63),Z1288,Z1288⟩,⟨Z2046,(R Z5541 u63 63),Z2046,Z2046⟩,⟨(R u53 Z2818 53),Z6725,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z644,(R Z4030 u78 78),(R (R Z7677 u64 64) u128 128),Z644⟩,⟨Z1470,(R (R Z4848 u63 63) u78 78),Z1470,Z1470⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5746 u63 63),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z2952 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,Z7076,(R u65 Z27 65)⟩,⟨(R Z942 u27 27),(R Z4381 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1763 u106 106),(R (R Z5151 u86 86) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6013 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z249,Z3620,Z7265,Z249⟩,⟨Z1155,Z4608,Z1155,Z1155⟩,⟨(R Z1946 u46 46),(R Z5353 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2718,(R (R Z6400 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z459,Z3823,(R (R Z7488 u64 64) u128 128),Z459⟩,⟨Z1325,(R (R Z4761 u78 78) u86 86),Z1325,Z1325⟩,⟨Z2067,Z5569,Z2067,Z2067⟩,⟨Z2869,Z6758,Z2869,Z2869⟩⟩,⟨⟨Z666,(R Z4128 u86 86),Z7746,Z666⟩,⟨Z1506,(R (R (R Z4867 u63 63) u78 78) u106 106),Z1506,Z1506⟩,⟨Z2274,(R (R Z5778 u63 63) u106 106),Z2274,Z2274⟩,⟨Z3052,Z6902,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3452,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z4420 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,(R Z5188 u86 86),Z1814,Z1814⟩,⟨Z2609,Z6114,Z2609,Z2609⟩⟩,⟨⟨Z317,Z3679,Z7353,Z317⟩,⟨Z1182,Z4653,Z1182,Z1182⟩,⟨Z1968,(R Z5378 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2742 117),Z6542,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3862,Z7540,(R Z541 u79 79)⟩,⟨(R u91 Z1372 91),(R Z4780 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2093 57),Z5676,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2908,Z6787,Z2908,Z2908⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4169 u86 86),Z7801,(R u47 (R u15 Z715 15) 47)⟩,⟨(R u15 Z1567 15),(R Z4894 u78 78),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2342 u111 111),(R Z5816 u63 63),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3100 u123 123) u128 128),Z6936,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3505,(R Z7148 u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4511 u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z5264,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2665 u123 123),Z6206,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z352 4),Z3729,(R (R Z7397 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1235,(R Z4689 u63 63),Z1235,Z1235⟩,⟨Z2009,(R Z5411 u63 63),Z2009,Z2009⟩,⟨(R u53 Z2759 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3984 u78 78),Z7610,(R u68 Z586 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4814 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2189,(R Z5707 u63 63),Z2189,Z2189⟩,⟨(R u121 Z2932 121),Z6829,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4230,Z7835,(R Z784 u32 32)⟩,⟨(R u96 Z1644 96),(R Z5077 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z5846 u63 63),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7004,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,(R (R Z7052 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z885,Z4293,Z885,Z885⟩,⟨Z1720,(R Z5130 u86 86),Z1720,Z1720⟩,⟨(R Z2502 u111 111),(R Z5872 u63 63),(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3582,Z7195,(R u65 Z213 65)⟩,⟨Z1101,(R Z4573 u106 106),Z1101,Z1101⟩,⟨(R u117 Z1907 117),(R Z5311 u63 63),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2703,Z6310,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z424 65),Z3782,Z7461,(R u65 Z424 65)⟩,⟨Z1296,(R Z4728 u63 63),Z1296,Z1296⟩,⟨Z2053,(R Z5547 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2834 117),Z6732,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4038 u78 78),(R (R Z7687 u64 64) u128 128),(R (R Z648 u78 78) u79 79)⟩,⟨Z1476,(R Z4852 u78 78),Z1476,Z1476⟩,⟨Z2248,(R (R Z5760 u63 63) u106 106),Z2248,Z2248⟩,⟨(R u57 Z2956 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R (R Z7081 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u91 Z954 91),Z4392,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1787,(R (R Z5164 u63 63) u86 86),Z1787,Z1787⟩,⟨Z2582,Z6029,Z2582,Z2582⟩⟩,⟨⟨Z258,Z3635,(R (R Z7286 u64 64) u128 128),Z258⟩,⟨Z1161,(R Z4618 u63 63),Z1161,Z1161⟩,⟨(R Z1950 u46 46),(R Z5362 u63 63),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2725 53),Z6422,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z466,Z3830,Z7507,Z466⟩,⟨Z1330,(R (R Z4766 u78 78) u86 86),Z1330,Z1330⟩,⟨Z2073,Z5575,Z2073,Z2073⟩,⟨(R Z2883 u64 64),Z6768,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4142 u86 86),(R (R Z7758 u64 64) u128 128),(R Z676 u46 46)⟩,⟨Z1510,(R Z4877 u78 78),Z1510,Z1510⟩,⟨Z2285,(R (R Z5785 u63 63) u106 106),Z2285,Z2285⟩,⟨Z3072,Z6910,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3458,(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4474 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z5194,Z1818,Z1818⟩,⟨Z2622,Z6140,Z2622,Z2622⟩⟩,⟨⟨Z330,Z3691,(R Z7366 u46 46),Z330⟩,⟨Z1198,(R Z4671 u63 63),Z1198,Z1198⟩,⟨Z1974,Z5390,Z1974,Z1974⟩,⟨(R u117 Z2747 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3873,(R (R Z7560 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u91 Z1379 91),(R Z4785 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2125 121),(R Z5686 u63 63),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4181 u86 86),Z7806,(R u15 Z719 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z4900 u63 63) u78 78),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2347 u111 111),(R Z5822 u63 63),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3105,(R Z6942 u46 46),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3531,Z7161,(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),Z4520,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R (R Z5276 u63 63) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,(R (R Z6230 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z366 68),Z3735,(R (R Z7410 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),Z4693,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2025 u111 111),(R Z5417 u63 63),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2763 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3988 u78 78),(R (R Z7642 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u91 Z1423 91),(R Z4819 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2196 47),Z5718,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2940 121),Z6843,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4249 u63 63),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5082 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u47 Z2412 47),(R Z5851 u63 63),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3203,Z7010,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,Z7059,(R u1 Z18 1)⟩,⟨(R Z913 u86 86),Z4303,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1729,(R (R Z5137 u63 63) u86 86),Z1729,Z1729⟩,⟨(R Z2506 u128 128),Z5974,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z225,Z3589,(R (R Z7201 u64 64) u128 128),Z225⟩,⟨Z1134,(R Z4579 u106 106),Z1134,Z1134⟩,⟨(R u117 Z1914 117),(R Z5330 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2707,Z6358,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z431 65),Z3787,Z7468,(R u65 Z431 65)⟩,⟨Z1305,(R Z4732 u63 63),Z1305,Z1305⟩,⟨Z2058,(R Z5558 u63 63),Z2058,Z2058⟩,⟨(R u117 Z2844 117),Z6738,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z653,(R (R Z4046 u63 63) u78 78),(R (R Z7711 u64 64) u128 128),Z653⟩,⟨Z1487,(R Z4856 u78 78),Z1487,Z1487⟩,⟨Z2254,(R (R Z5767 u63 63) u106 106),Z2254,Z2254⟩,⟨(R u121 Z2977 121),Z6889,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3417,(R Z7091 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z4398,Z970,Z970⟩,⟨Z1793,(R (R Z5171 u63 63) u86 86),Z1793,Z1793⟩,⟨Z2597,Z6074,Z2597,Z2597⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3645,Z7298,(R (R Z279 u78 78) u86 86)⟩,⟨Z1169,Z4625,Z1169,Z1169⟩,⟨Z1955,Z5369,Z1955,Z1955⟩,⟨(R u53 Z2732 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3837,Z7513,(R (R Z491 u78 78) u106 106)⟩,⟨Z1335,(R Z4772 u78 78),Z1335,Z1335⟩,⟨Z2079,(R Z5585 u63 63),Z2079,Z2079⟩,⟨Z2892,Z6777,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4149 u86 86) u106 106),(R (R Z7768 u64 64) u128 128),(R u15 Z707 15)⟩,⟨Z1520,(R Z4885 u78 78),Z1520,Z1520⟩,⟨(R Z2291 u106 106),Z5792,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3076,Z6917,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3489,Z7132,(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),Z4490,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z5206,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2637,Z6150,Z2637,Z2637⟩⟩,⟨⟨(R u4 Z335 4),Z3710,(R (R Z7376 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),Z4677,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u47 Z1982 47),Z5397,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2751 117),Z6623,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3877,Z7567,(R u4 Z563 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z4790 u78 78),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2138,Z5693,Z2138,Z2138⟩,⟨(R u57 Z2920 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z4188 u63 63) u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u91 Z1592 91),(R Z5061 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2388,Z5829,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6973,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3540,(R Z7168 u46 46),(R u68 Z172 68)⟩,⟨Z1077,(R Z4549 u63 63),Z1077,Z1077⟩,⟨(R u68 Z1864 68),(R Z5291 u63 63),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2677,Z6250,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z373 68),Z3741,(R Z7430 u46 46),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R Z4705 u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2029 u111 111),Z5526,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2784 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4009 u78 78) u106 106),Z7650,(R u15 Z603 15)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z4824 u78 78),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2217,(R Z5724 u63 63),Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R Z6852 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z833,Z4258,Z833,Z833⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5103 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R u47 Z2422 47) u63 63),Z5857,(R (R u47 Z2422 47) u63 63),(R (R u47 Z2422 47) u63 63)⟩,⟨(R Z3207 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,Z7071,(R u65 Z23 65)⟩,⟨Z917,Z4373,Z917,Z917⟩,⟨Z1750,(R Z5146 u86 86),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6002,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z242,Z3595,(R (R Z7256 u64 64) u128 128),Z242⟩,⟨Z1146,(R (R Z4588 u63 63) u106 106),Z1146,Z1146⟩,⟨Z1925,Z5336,Z1925,Z1925⟩,⟨Z2714,Z6372,Z2714,Z2714⟩⟩,⟨⟨Z450,Z3805,(R (R Z7478 u64 64) u128 128),Z450⟩,⟨Z1314,(R (R Z4756 u78 78) u86 86),Z1314,Z1314⟩,⟨Z2062,Z5563,Z2062,Z2062⟩,⟨(R u117 Z2848 117),(R Z6744 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z658,(R Z4122 u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),Z658⟩,⟨Z1498,(R (R Z4861 u78 78) u106 106),Z1498,Z1498⟩,⟨Z2266,(R (R Z5773 u63 63) u106 106),Z2266,Z2266⟩,⟨(R u57 Z3001 57),(R Z6897 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3424,(R (R Z7106 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z4409,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,(R Z5181 u86 86),Z1803,Z1803⟩,⟨Z2604,(R (R Z6098 u64 64) u128 128),Z2604,Z2604⟩⟩,⟨⟨(R u15 Z301 15),Z3671,Z7318,(R u15 Z301 15)⟩,⟨Z1178,Z4637,Z1178,Z1178⟩,⟨Z1963,(R Z5374 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z6514,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3856,Z7522,(R u91 Z522 91)⟩,⟨Z1339,(R Z4776 u78 78),Z1339,Z1339⟩,⟨Z2083,(R Z5662 u63 63),Z2083,Z2083⟩,⟨Z2901,Z6782,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z711 15),(R Z4157 u86 86),(R (R Z7790 u64 64) u128 128),(R u15 Z711 15)⟩,⟨Z1533,(R Z4889 u78 78),Z1533,Z1533⟩,⟨Z2295,(R Z5806 u63 63),Z2295,Z2295⟩,⟨Z3093,(R Z6928 u46 46),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,Z7139,(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),Z4501,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R Z5234 u63 63),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,(R (R Z6166 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z345 4),Z3719,(R Z7388 u46 46),(R u4 Z345 4)⟩,⟨Z1218,Z4682,Z1218,Z1218⟩,⟨(R u47 Z1995 47),(R Z5402 u63 63),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2755 53),Z6630,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3970 u63 63),(R (R Z7587 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1394,(R Z4794 u78 78),Z1394,Z1394⟩,⟨(R Z2159 u46 46),Z5699,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2927 57),Z6823,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z759 15),Z4206,(R (R Z7826 u64 64) u128 128),(R u15 Z759 15)⟩,⟨(R u96 Z1637 96),(R Z5071 u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5837 u63 63),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3158,Z6992,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3555,Z7178,(R u1 Z176 1)⟩,⟨Z1087,(R Z4554 u106 106),Z1087,Z1087⟩,⟨(R u53 Z1883 53),(R Z5297 u63 63),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2684,Z6273,Z2684,Z2684⟩⟩,⟨⟨Z384,Z3760,(R (R Z7443 u64 64) u128 128),Z384⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4713,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2033,(R Z5532 u106 106),Z2033,Z2033⟩,⟨Z2806,(R (R Z6712 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z614 15),(R Z4024 u78 78),(R Z7663 u46 46),(R u15 Z614 15)⟩,⟨(R u96 Z1438 96),(R Z4842 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5735,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z2948 57),(R Z6859 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4274 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5109 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u47 Z2463 47),(R Z5861 u63 63),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3321,Z7044,(R u1 Z8 1)⟩,⟨Z875,Z4289,Z875,Z875⟩,⟨Z1706,(R Z5127 u86 86),Z1706,Z1706⟩,⟨Z2495,(R Z5868 u63 63),Z2495,Z2495⟩⟩,⟨⟨(R u65 Z207 65),Z3569,Z7191,(R u65 Z207 65)⟩,⟨Z1098,(R Z4566 u106 106),Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R Z5302 u63 63),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2699,Z6294,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z418 65),Z3776,(R (R Z7452 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1290,(R Z4725 u63 63),Z1290,Z1290⟩,⟨Z2047,(R Z5543 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2819 53),Z6726,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z645,(R Z4033 u78 78),(R (R Z7681 u64 64) u128 128),Z645⟩,⟨Z1471,(R (R Z4849 u78 78) u106 106),Z1471,Z1471⟩,⟨Z2242,(R Z5749 u63 63),Z2242,Z2242⟩,⟨(R u57 Z2953 57),(R Z6874 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z7077,(R u65 Z28 65)⟩,⟨(R u91 Z945 91),(R Z4382 u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1764 u106 106),(R (R Z5152 u86 86) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2560,Z6022,Z2560,Z2560⟩⟩,⟨⟨Z250,Z3621,Z7270,Z250⟩,⟨Z1156,Z4609,Z1156,Z1156⟩,⟨Z1947,Z5354,Z1947,Z1947⟩,⟨(R u53 Z2721 53),Z6402,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z461,Z3827,(R (R Z7500 u64 64) u128 128),Z461⟩,⟨Z1326,(R (R Z4762 u78 78) u86 86),Z1326,Z1326⟩,⟨Z2070,(R Z5571 u63 63),Z2070,Z2070⟩,⟨Z2878,(R Z6760 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z669,(R Z4133 u86 86),(R (R Z7747 u64 64) u128 128),Z669⟩,⟨Z1507,(R Z4868 u78 78),Z1507,Z1507⟩,⟨Z2275,(R Z5780 u106 106),Z2275,Z2275⟩,⟨Z3060,Z6906,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3454,Z7118,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),Z4470,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,(R (R Z5189 u63 63) u86 86),Z1815,Z1815⟩,⟨Z2610,Z6122,Z2610,Z2610⟩⟩,⟨⟨Z323,Z3684,(R Z7358 u46 46),Z323⟩,⟨Z1186,Z4665,Z1186,Z1186⟩,⟨Z1971,(R Z5379 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2743 117),Z6546,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z546,Z3863,(R Z7542 u46 46),Z546⟩,⟨(R u91 Z1373 91),(R Z4781 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2095 57),(R Z5679 u63 63),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2909 u128 128),Z6788,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4171 u86 86),(R (R Z7802 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z4895 u78 78),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2344 u111 111),Z5817,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3101 u123 123) u128 128),Z6937,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3517,Z7150,(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4512 u63 63),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),(R Z5267 u63 63),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z6210,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z353 4),Z3730,Z7401,(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R Z4690 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2010,Z5413,Z2010,Z2010⟩,⟨(R u53 Z2760 53),Z6654,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3985 u78 78),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),(R Z4815 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2191,(R Z5709 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2933 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4233,(R (R Z7836 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u96 Z1646 96),(R (R Z5078 u86 86) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u47 Z2406 47),Z5847,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3183 u46 46),(R Z7005 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3333,Z7053,(R u1 Z14 1)⟩,⟨Z894,Z4294,Z894,Z894⟩,⟨Z1723,(R Z5131 u86 86),Z1723,Z1723⟩,⟨(R (R Z2503 u111 111) u128 128),Z5958,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3583,Z7196,(R u65 Z214 65)⟩,⟨Z1102,(R Z4574 u106 106),Z1102,Z1102⟩,⟨(R u117 Z1909 117),(R Z5312 u63 63),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2704,(R (R Z6346 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z427 65),Z3783,Z7462,(R u65 Z427 65)⟩,⟨Z1299,(R Z4729 u63 63),Z1299,Z1299⟩,⟨Z2055,(R Z5548 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2835 117),Z6733,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4039 u78 78),Z7688,(R (R Z649 u78 78) u79 79)⟩,⟨Z1479,(R Z4853 u78 78),Z1479,Z1479⟩,⟨Z2250,(R Z5761 u106 106),Z2250,Z2250⟩,⟨(R u121 Z2973 121),Z6885,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,Z7085,(R u65 Z32 65)⟩,⟨(R u91 Z958 91),Z4393,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1788,(R Z5165 u86 86),Z1788,Z1788⟩,⟨Z2583,Z6030,Z2583,Z2583⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3641,(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1162,(R Z4619 u63 63),Z1162,Z1162⟩,⟨Z1951,(R Z5363 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2728 53),Z6442,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3832,(R Z7508 u46 46),(R Z487 u78 78)⟩,⟨Z1332,(R (R (R Z4767 u63 63) u78 78) u86 86),Z1332,Z1332⟩,⟨Z2076,(R Z5576 u63 63),Z2076,Z2076⟩,⟨(R Z2884 u64 64),Z6769,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4143 u86 86),(R Z7759 u46 46),(R Z677 u46 46)⟩,⟨Z1517,(R Z4879 u78 78),Z1517,Z1517⟩,⟨Z2287,(R (R Z5787 u63 63) u106 106),Z2287,Z2287⟩,⟨(R Z3073 u64 64),Z6912,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3471,Z7128,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),Z4480,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z5197,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z6142,Z2634,Z2634⟩⟩,⟨⟨(R Z332 u79 79),Z3692,(R (R Z7369 u64 64) u128 128),(R Z332 u79 79)⟩,⟨(R Z1203 u32 32),(R Z4672 u63 63),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1975,Z5393,Z1975,Z1975⟩,⟨(R u117 Z2748 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3874,(R Z7562 u46 46),(R u4 Z557 4)⟩,⟨(R u91 Z1381 91),(R Z4787 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2126 121),Z5689,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2916 57),Z6796,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z4185 u63 63) u86 86),(R (R Z7807 u64 64) u128 128),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z4902 u63 63) u78 78),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2376,Z5824,Z2376,Z2376⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6945 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3533,(R (R Z7162 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),Z4530,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z5284 u63 63),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,(R (R Z6232 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z367 68),Z3737,(R (R Z7422 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),Z4694,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2026,Z5521,Z2026,Z2026⟩,⟨(R u117 Z2780 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z595,(R Z3993 u78 78),Z7643,Z595⟩,⟨(R u91 Z1424 91),(R Z4820 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2198,Z5719,Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R Z6844 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4250 u63 63),(R (R Z7848 u64 64) u128 128),(R u1 Z817 1)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5084 u86 86),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z5852 u63 63),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3204,Z7014,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7064 u46 46),(R u65 Z20 65)⟩,⟨Z914,(R Z4309 u63 63),Z914,Z914⟩,⟨Z1734,(R (R Z5138 u86 86) u106 106),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5986,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z228,Z3591,(R (R Z7237 u64 64) u128 128),Z228⟩,⟨Z1135,(R (R Z4585 u63 63) u106 106),Z1135,Z1135⟩,⟨(R u117 Z1917 117),Z5332,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2709,Z6362,Z2709,Z2709⟩⟩,⟨⟨Z436,Z3789,Z7472,Z436⟩,⟨Z1310,(R (R Z4751 u78 78) u86 86),Z1310,Z1310⟩,⟨Z2059,Z5559,Z2059,Z2059⟩,⟨(R u117 Z2845 117),Z6739,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z654,(R (R Z4047 u63 63) u78 78),(R (R Z7722 u64 64) u128 128),Z654⟩,⟨Z1495,(R (R Z4858 u63 63) u78 78),Z1495,Z1495⟩,⟨Z2256,(R Z5768 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2979 121),Z6892,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3418,Z7093,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z4400,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1796,(R Z5174 u86 86),Z1796,Z1796⟩,⟨Z2600,Z6078,Z2600,Z2600⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3647,(R Z7303 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨Z1172,Z4626,Z1172,Z1172⟩,⟨Z1959,Z5371,Z1959,Z1959⟩,⟨(R u53 Z2735 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3839,(R Z7518 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨Z1336,(R Z4773 u78 78),Z1336,Z1336⟩,⟨Z2080,(R Z5586 u63 63),Z2080,Z2080⟩,⟨Z2895,(R (R Z6778 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4150 u86 86) u106 106),(R (R Z7781 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R Z1524 u32 32),(R Z4886 u78 78),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R Z2292 u106 106),(R Z5795 u63 63),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3077 u64 64),Z6920,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3491,(R Z7133 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z4493,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R Z5207 u63 63),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,Z6151,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z339 4),Z3712,(R Z7379 u46 46),(R u4 Z339 4)⟩,⟨Z1215,Z4678,Z1215,Z1215⟩,⟨Z1984,Z5398,Z1984,Z1984⟩,⟨(R u117 Z2752 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3878,Z7576,(R u4 Z564 4)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z4791 u78 78),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2151,Z5694,Z2151,Z2151⟩,⟨(R u57 Z2921 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4190,(R (R Z7817 u64 64) u128 128),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u96 Z1633 96),(R (R Z5063 u86 86) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2395 u106 106),(R Z5831 u63 63),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3543,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1079,(R Z4550 u63 63),Z1079,Z1079⟩,⟨Z1871,Z5292,Z1871,Z1871⟩,⟨Z2680,Z6253,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z377 68),Z3754,(R (R Z7433 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R Z4706 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,Z5528,Z2030,Z2030⟩,⟨(R u117 Z2785 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z607,(R (R Z4010 u78 78) u106 106),(R (R Z7651 u64 64) u128 128),Z607⟩,⟨(R u91 Z1429 91),(R (R Z4825 u63 63) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2219,Z5728,Z2219,Z2219⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z6855 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z840 65),Z4265,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R (R Z5105 u86 86) u106 106),Z1659,Z1659⟩,⟨Z2454,Z5858,Z2454,Z2454⟩,⟨(R Z3208 u128 128),Z7022,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z7072,(R u65 Z24 65)⟩,⟨Z924,Z4376,Z924,Z924⟩,⟨(R Z1760 u106 106),(R (R Z5147 u63 63) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6006,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z243,Z3596,Z7260,Z243⟩,⟨Z1151,Z4592,Z1151,Z1151⟩,⟨Z1928,Z5338,Z1928,Z1928⟩,⟨Z2715,Z6382,Z2715,Z2715⟩⟩,⟨⟨Z452,Z3806,(R Z7479 u46 46),Z452⟩,⟨Z1316,(R (R Z4757 u78 78) u86 86),Z1316,Z1316⟩,⟨Z2064,(R Z5565 u63 63),Z2064,Z2064⟩,⟨Z2857,Z6746,Z2857,Z2857⟩⟩,⟨⟨Z660,(R Z4124 u86 86),(R Z7737 u46 46),Z660⟩,⟨Z1499,(R (R Z4862 u78 78) u106 106),Z1499,Z1499⟩,⟨Z2267,(R Z5774 u106 106),Z2267,Z2267⟩,⟨(R u57 Z3002 57),Z6899,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3425,Z7108,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z4413,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,(R (R Z5182 u63 63) u86 86),Z1805,Z1805⟩,⟨Z2606,(R (R Z6100 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨Z304,Z3674,(R (R Z7342 u64 64) u128 128),Z304⟩,⟨Z1179,(R Z4646 u63 63),Z1179,Z1179⟩,⟨Z1964,(R Z5375 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2739 117),Z6526,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z523,Z3859,Z7526,Z523⟩,⟨Z1340,(R Z4777 u78 78),Z1340,Z1340⟩,⟨(R u57 Z2086 57),(R Z5664 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2904,Z6783,Z2904,Z2904⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4160 u86 86),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u96 Z1539 96),(R Z4890 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2320 u46 46),(R Z5810 u63 63),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3094,(R (R Z6931 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3500,Z7140,(R u68 Z161 68)⟩,⟨Z1023,Z4502,Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z5249,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,(R (R Z6168 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z346 4),Z3725,(R (R Z7391 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),Z4683,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2000,Z5404,Z2000,Z2000⟩,⟨(R u53 Z2756 53),Z6634,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3977 u78 78) u86 86),(R Z7593 u46 46),(R u68 Z580 68)⟩,⟨Z1409,(R Z4795 u78 78),Z1409,Z1409⟩,⟨Z2160,(R Z5701 u63 63),Z2160,Z2160⟩,⟨(R u57 Z2928 57),Z6824,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4214 u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u15 Z760 15)⟩,⟨(R u96 Z1638 96),(R (R Z5072 u63 63) u86 86),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5838,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6993,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3560,Z7179,(R u1 Z180 1)⟩,⟨Z1088,(R Z4557 u106 106),Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z5298,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2693,Z6274,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z389 1),Z3761,Z7444,(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4717 u63 63),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2034,Z5534,Z2034,Z2034⟩,⟨(R u53 Z2807 53),Z6716,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4025 u78 78),Z7665,(R u15 Z615 15)⟩,⟨(R u96 Z1439 96),(R Z4843 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z5737 u63 63),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z2949 57),Z6861,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z859,(R Z4275 u106 106),Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5111 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z5862 u63 63),Z2472,Z2472⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,Z7047,(R u1 Z9 1)⟩,⟨Z879,Z4290,Z879,Z879⟩,⟨Z1712,(R (R Z5128 u86 86) u106 106),Z1712,Z1712⟩,⟨Z2498,(R Z5870 u63 63),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z208 65),Z3570,Z7192,(R u65 Z208 65)⟩,⟨Z1099,(R Z4569 u106 106),Z1099,Z1099⟩,⟨(R u117 Z1903 117),(R Z5306 u63 63),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2700,Z6302,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z421 65),Z3778,(R Z7457 u46 46),(R u65 Z421 65)⟩,⟨Z1291,(R Z4726 u63 63),Z1291,Z1291⟩,⟨Z2050,(R Z5544 u106 106),Z2050,Z2050⟩,⟨(R u53 Z2822 53),(R Z6727 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4034 u78 78),(R Z7683 u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨Z1472,(R Z4850 u78 78),Z1472,Z1472⟩,⟨Z2243,(R Z5751 u63 63),Z2243,Z2243⟩,⟨(R u57 Z2954 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3376,(R Z7078 u46 46),(R u65 Z29 65)⟩,⟨(R u91 Z948 91),Z4388,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1765,(R (R Z5154 u86 86) u106 106),Z1765,Z1765⟩,⟨Z2576,(R (R Z6026 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨Z251,Z3629,(R (R Z7277 u64 64) u128 128),Z251⟩,⟨Z1158,Z4613,Z1158,Z1158⟩,⟨(R Z1948 u46 46),Z5355,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2722 53),Z6410,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z462,Z3828,Z7501,Z462⟩,⟨Z1327,(R (R Z4764 u78 78) u86 86),Z1327,Z1327⟩,⟨Z2071,Z5573,Z2071,Z2071⟩,⟨(R Z2880 u64 64),(R (R Z6763 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4134 u86 86),(R (R Z7753 u64 64) u128 128),(R Z674 u46 46)⟩,⟨Z1508,(R (R Z4875 u63 63) u78 78),Z1508,Z1508⟩,⟨Z2276,(R (R Z5782 u63 63) u106 106),Z2276,Z2276⟩,⟨Z3061,Z6907,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3455,Z7119,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),Z4472,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1816,(R (R Z5191 u63 63) u86 86),Z1816,Z1816⟩,⟨Z2611,Z6126,Z2611,Z2611⟩⟩,⟨⟨(R Z328 u79 79),Z3686,(R (R Z7361 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1189,(R Z4669 u63 63),Z1189,Z1189⟩,⟨Z1972,(R (R Z5381 u63 63) u106 106),Z1972,Z1972⟩,⟨(R u117 Z2744 117),Z6550,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3866,(R (R Z7545 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u91 Z1375 91),(R Z4782 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2121 121),Z5681,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2910 u128 128),(R Z6789 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4177 u86 86),Z7803,(R u15 Z717 15)⟩,⟨(R u96 Z1581 96),(R (R Z4897 u63 63) u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2345 u111 111),Z5819,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3102 u123 123),Z6940,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3527,(R (R Z7151 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1044,(R Z4513 u106 106),Z1044,Z1044⟩,⟨(R u68 Z1854 68),(R Z5270 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z6214,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z361 68),Z3732,Z7403,(R u68 Z361 68)⟩,⟨(R u57 Z1244 57),(R Z4691 u63 63),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2013,(R Z5414 u63 63),Z2013,Z2013⟩,⟨(R u53 Z2761 53),Z6666,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z3986 u78 78),(R Z7639 u46 46),(R u68 Z589 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z4816 u78 78) u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u47 Z2194 47),(R Z5710 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2934 121),Z6839,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4238,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u96 Z1649 96),(R Z5080 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z5849 u63 63),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3201,(R (R Z7008 u64 64) u128 128),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,Z7057,(R u1 Z15 1)⟩,⟨Z905,Z4298,Z905,Z905⟩,⟨Z1724,(R Z5133 u86 86),Z1724,Z1724⟩,⟨(R (R Z2504 u111 111) u128 128),Z5962,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3585,Z7197,(R u65 Z218 65)⟩,⟨Z1129,(R Z4577 u106 106),Z1129,Z1129⟩,⟨(R u117 Z1911 117),Z5328,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2705,(R (R Z6348 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z428 65),Z3784,Z7466,(R u65 Z428 65)⟩,⟨Z1300,(R Z4730 u63 63),Z1300,Z1300⟩,⟨Z2056,(R (R Z5550 u63 63) u106 106),Z2056,Z2056⟩,⟨(R u117 Z2836 117),Z6734,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4041 u78 78),(R (R Z7696 u64 64) u128 128),(R Z650 u78 78)⟩,⟨Z1481,(R Z4854 u78 78),Z1481,Z1481⟩,⟨Z2252,(R Z5762 u106 106),Z2252,Z2252⟩,⟨(R u121 Z2974 121),Z6886,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,Z7086,(R u65 Z33 65)⟩,⟨(R u91 Z961 91),Z4396,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1789,(R Z5168 u86 86),Z1789,Z1789⟩,⟨Z2584,Z6050,Z2584,Z2584⟩⟩,⟨⟨(R Z276 u78 78),Z3642,(R (R Z7292 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1163,(R Z4620 u63 63),Z1163,Z1163⟩,⟨Z1952,Z5366,Z1952,Z1952⟩,⟨(R u53 Z2729 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3833,Z7510,(R (R Z488 u78 78) u106 106)⟩,⟨Z1333,(R Z4768 u78 78),Z1333,Z1333⟩,⟨Z2077,(R Z5580 u63 63),Z2077,Z2077⟩,⟨(R Z2885 u64 64),Z6774,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4144 u86 86),(R (R Z7762 u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1518,(R (R Z4882 u63 63) u78 78),Z1518,Z1518⟩,⟨(R Z2289 u106 106),(R (R Z5788 u63 63) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3074 u64 64),(R Z6913 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3477,Z7129,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),Z4481,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z5198 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z6146,Z2635,Z2635⟩⟩,⟨⟨(R Z333 u79 79),Z3696,(R Z7373 u46 46),(R Z333 u79 79)⟩,⟨(R Z1207 u32 32),Z4673,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1976,Z5394,Z1976,Z1976⟩,⟨(R u117 Z2749 117),Z6594,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3875,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u91 Z1384 91),(R Z4788 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2128 121),Z5690,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),Z6797,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z4186 u63 63) u86 86),Z7810,(R u47 (R u15 Z721 15) 47)⟩,⟨(R u96 Z1588 96),(R (R Z4903 u63 63) u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2377,Z5825,Z2377,Z2377⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6958 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3534,(R Z7163 u46 46),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),Z4533,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z5285,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2674,Z6238,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z371 68),Z3738,Z7425,(R u68 Z371 68)⟩,⟨(R Z1256 u27 27),Z4697,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2027 u111 111),Z5523,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2781 117),Z6682,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z599,(R Z4001 u78 78),Z7647,Z599⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4822 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u47 Z2207 47),Z5720,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2942 121),Z6846,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4251 u63 63),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5086 u86 86),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z5855,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R Z3205 u128 128),(R (R Z7015 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z7066,(R u65 Z21 65)⟩,⟨(R Z915 u86 86),(R Z4310 u63 63),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1735,(R Z5139 u86 86),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5998,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z236,Z3593,(R (R Z7247 u64 64) u128 128),Z236⟩,⟨Z1137,(R (R Z4586 u63 63) u106 106),Z1137,Z1137⟩,⟨Z1919,Z5333,Z1919,Z1919⟩,⟨Z2710,Z6366,Z2710,Z2710⟩⟩,⟨⟨Z440,Z3801,(R (R Z7473 u64 64) u128 128),Z440⟩,⟨Z1311,(R (R Z4752 u78 78) u86 86),Z1311,Z1311⟩,⟨Z2060,Z5560,Z2060,Z2060⟩,⟨(R u117 Z2846 117),Z6740,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z655,(R (R Z4048 u63 63) u78 78),(R (R Z7726 u64 64) u128 128),Z655⟩,⟨Z1496,(R (R Z4859 u78 78) u106 106),Z1496,Z1496⟩,⟨Z2258,(R Z5770 u106 106),Z2258,Z2258⟩,⟨(R u121 Z2981 121),Z6895,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3420,(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4405,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1799,(R Z5175 u86 86),Z1799,Z1799⟩,⟨Z2601,Z6082,Z2601,Z2601⟩⟩,⟨⟨Z281,Z3651,(R (R Z7306 u64 64) u128 128),Z281⟩,⟨Z1176,Z4629,Z1176,Z1176⟩,⟨Z1961,(R Z5372 u63 63),Z1961,Z1961⟩,⟨(R u53 Z2736 53),Z6494,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z3840,Z7520,Z493⟩,⟨Z1337,(R (R Z4774 u78 78) u106 106),Z1337,Z1337⟩,⟨Z2081,Z5656,Z2081,Z2081⟩,⟨Z2897,Z6779,Z2897,Z2897⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z4151 u86 86) u106 106),(R Z7783 u46 46),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u96 Z1527 96),(R Z4887 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2293,(R Z5801 u63 63),Z2293,Z2293⟩,⟨(R Z3078 u64 64),Z6923,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3493,Z7135,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),Z4497,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z5225 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,(R Z6153 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z340 4),Z3713,(R Z7384 u46 46),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),Z4679,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z1985 47),Z5399,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2753,(R (R Z6627 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z566 4),Z3879,(R (R Z7577 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z4792 u78 78),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2157 u46 46),Z5695,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2922 57),Z6820,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4197,Z7821,(R u47 (R u15 Z725 15) 47)⟩,⟨(R u96 Z1634 96),(R Z5065 u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5834 u63 63),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6990,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3546,(R (R Z7172 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1082,(R Z4551 u63 63),Z1082,Z1082⟩,⟨(R u53 Z1874 53),Z5294,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,Z6266,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z378 68),Z3756,Z7436,(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R Z4707 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2031,Z5529,Z2031,Z2031⟩,⟨(R u117 Z2787 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z609,(R Z4017 u78 78),(R (R Z7659 u64 64) u128 128),Z609⟩,⟨(R u96 Z1431 96),(R Z4838 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2224,(R Z5731 u63 63),Z2224,Z2224⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z843 65),Z4266,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5107 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u47 Z2459 47),(R Z5859 u63 63),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3209,(R (R Z7026 u64 64) u128 128),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7073,(R u65 Z25 65)⟩,⟨(R Z938 u27 27),Z4377,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1761,(R (R Z5149 u86 86) u106 106),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6009,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z244,Z3603,(R Z7261 u46 46),Z244⟩,⟨Z1152,Z4601,Z1152,Z1152⟩,⟨Z1937,(R Z5339 u63 63),Z1937,Z1937⟩,⟨Z2716,Z6394,Z2716,Z2716⟩⟩,⟨⟨Z453,Z3808,(R (R Z7482 u64 64) u128 128),Z453⟩,⟨Z1319,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1319,Z1319⟩,⟨Z2065,Z5566,Z2065,Z2065⟩,⟨Z2859,(R (R Z6747 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z663,(R Z4125 u86 86),(R (R Z7740 u64 64) u128 128),Z663⟩,⟨Z1500,(R (R Z4864 u78 78) u106 106),Z1500,Z1500⟩,⟨Z2268,(R Z5775 u106 106),Z2268,Z2268⟩,⟨(R u57 Z3013 57),(R (R Z6900 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3428,(R Z7114 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R Z4417 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,(R Z5184 u86 86),Z1808,Z1808⟩,⟨Z2607,Z6106,Z2607,Z2607⟩⟩,⟨⟨Z310,Z3675,Z7343,Z310⟩,⟨Z1180,(R Z4647 u63 63),Z1180,Z1180⟩,⟨Z1965,(R Z5376 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2740 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3860,(R (R Z7530 u64 64) u128 128),(R u91 Z529 91)⟩,⟨(R u91 Z1368 91),(R Z4778 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2089 57),(R Z5669 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2906 u128 128),Z6784,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4165 u86 86),(R (R Z7796 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4891 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2328,(R Z5813 u63 63),Z2328,Z2328⟩,⟨Z3098,Z6934,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3501,(R Z7141 u46 46),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z4509 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z5251,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2660 u123 123),Z6178,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z347 4),Z3726,(R Z7393 u46 46),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),Z4685,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2004,Z5406,Z2004,Z2004⟩,⟨(R u53 Z2757 53),Z6646,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3980 u78 78) u86 86),(R (R Z7596 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4797 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2161 u46 46),(R Z5704 u63 63),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2929 57),Z6827,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z762 15),Z4220,(R (R Z7832 u64 64) u128 128),(R u15 Z762 15)⟩,⟨(R u96 Z1640 96),(R Z5074 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u47 Z2402 47),Z5839,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3180 u64 64),(R Z6997 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3563,Z7183,(R u1 Z181 1)⟩,⟨Z1090,(R Z4558 u106 106),Z1090,Z1090⟩,⟨(R u53 Z1887 53),Z5299,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2694,Z6286,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z392 1),Z3762,Z7445,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z4718 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2038,Z5535,Z2038,Z2038⟩,⟨(R u53 Z2809 53),Z6719,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z618,(R Z4026 u78 78),(R (R Z7666 u64 64) u128 128),Z618⟩,⟨Z1447,(R Z4845 u78 78),Z1447,Z1447⟩,⟨(R Z2239 u123 123),Z5740,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2950 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z864,Z4281,Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5112 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5865 u63 63),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38383 ok38383)
