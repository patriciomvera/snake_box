import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28061 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 102260219002924) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 6936669407425293664276) (lf 1695823) (lf 1695823)) (lf 8389500973)) (node (node (lf 10403029131) (lf 15033491552) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995749) (lf 8855364995867386429492) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586579) (lf 8560181047596826542106) (lf 6107586579) (lf 6107586579)) (lf 2056371)) (node (node (lf 14161240211) (lf 131950321729620) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 9371954909019137376334) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218701) (lf 104466221613116) (lf 139103322218701) (lf 139103322218701)) (lf 115457101795695841518534718)) (node (node (lf 1318945) (lf 131953878499386) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 6936642381429482881036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1892455) (lf 3473723))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 97318524510351) (lf 139646433181740) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 990893083023835156) (lf 122609439694991) (lf 122609439694991)) (lf 8523735119)) (node (node (lf 112159649513604) (lf 17046683653) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819161239) (lf 918836584605384762) (lf 12819161239) (lf 12819161239)) (node (lf 103367511405016791359471638) (lf 103364830920736) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8523817079)) (node (node (lf 118207768879251) (lf 1144046255673950320) (lf 118207768879251) (lf 118207768879251)) (node (lf 174830805049390) (lf 1144046255204073556) (lf 174830805049390) (lf 174830805049390)) (node (lf 69825364451407) (lf 14765555780) (lf 69825364451407) (lf 69825364451407)) (lf 3293449)) (node (node (lf 88253503491431971867082756) (lf 123159127523406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 990879888347234316) (lf 7047028805) (lf 7047028805)) (lf 66527500755017) (lf 3260743))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 11216124826914795094032) (lf 9150422825756193669166) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843418185) (lf 127553281785876) (lf 62127843418185) (lf 62127843418185)) (lf 62129722499121)) (node (node (lf 2214731791) (lf 918833288956182580) (lf 2214731791) (lf 2214731791)) (node (lf 12416622745) (lf 1144016568389894202) (lf 12416622745) (lf 12416622745)) (node (lf 999917328870719638) (lf 103365099356196) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905574121688)) (node (node (lf 10805780631) (lf 98967723868206) (lf 10805780631) (lf 10805780631)) (node (lf 12685090993) (lf 9371981940512506298464) (lf 12685090993) (lf 12685090993)) (node (lf 53332287299617) (lf 127557308317776) (lf 53332287299617) (lf 53332287299617)) (lf 3293463)) (node (node (lf 3825541159) (lf 126458199326806) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 81373390077966) (lf 6107537483) (lf 6107537483)) (lf 16712016041) (lf 3424597))) (node (node (node (lf 1646727) (lf 13691314252) (lf 1646727) (lf 1646727)) (node (lf 12148170915) (lf 8855446057362144362542) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 6936696432321592819738) (lf 132506252353741) (lf 132506252353741)) (lf 1085497268139327664)) (node (node (lf 11879587985) (lf 112159112249420) (lf 11879587985) (lf 11879587985)) (node (lf 94905178115550791936065562) (lf 9372080998813587701818) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043081) (lf 107763951239216) (lf 136903762043081) (lf 136903762043081)) (lf 1711436586065690684)) (node (node (lf 12483518610) (lf 12080283700) (lf 12483518610) (lf 12483518610)) (node (lf 14161600707) (lf 16845635616) (lf 14161600707) (lf 14161600707)) (lf 8302034753247350751392) (lf 3359023)) (node (node (lf 15637881001) (lf 131956831289446) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 107761669537806) (lf 114912724082829) (lf 114912724082829)) (lf 1958125) (lf 3473755)))) (node (node (node (node (lf 286731) (lf 3375473) (lf 286731) (lf 286731)) (node (lf 90673421238057828838834188) (lf 1116994970222805036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784527) (lf 8191048004439824875540) (lf 52232238784527) (lf 52232238784527)) (lf 16175177933)) (node (node (lf 11476787339) (lf 16107044869) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 1144013269855010868) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486623812) (lf 8191327230915257237530) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8389599349)) (node (node (lf 5704687637) (lf 139646903238740) (lf 5704687637) (lf 5704687637)) (node (lf 68723570810925) (lf 117653784674388) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295948) (lf 990910677894496316) (lf 138553499295948) (lf 138553499295948)) (lf 1148555359906676926)) (node (node (lf 123156108083344) (lf 113263388508236) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 8191020978444014092300) (lf 127008023109831) (lf 127008023109831)) (lf 108203214782563297027211302) (lf 3211583))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 96218744414351) (lf 1135033558256893996) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 103364025614356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114734831)) (node (node (lf 81605370723237347941498886) (lf 98964972404780) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 104465954029718) (lf 9371864826031473524794) (lf 104465954029718) (lf 104465954029718)) (node (lf 119311441748119) (lf 108862389141536) (lf 119311441748119) (lf 119311441748119)) (lf 8523800663)) (node (node (lf 1253401) (lf 12482723884) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 1144031961552732246) (lf 1564847) (lf 1564847)) (node (lf 140202833862871) (lf 118760544075846) (lf 140202833862871) (lf 140202833862871)) (lf 3211535)) (node (node (lf 10846892702916925472774) (lf 138552290541646) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 101164465455116) (lf 13490512069) (lf 13490512069)) (lf 16175145191) (lf 3375437))) (node (node (node (lf 1368199) (lf 1105925) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 8855364992568851546158) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 7305631311597431685142) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 111225344864161882050265136)) (node (node (lf 3288473613) (lf 1116991672560844852) (lf 3288473613) (lf 3288473613)) (node (lf 2039993) (lf 9298122885732774887482) (lf 2039993) (lf 2039993)) (node (lf 53332287348809) (lf 122056797306916) (lf 53332287348809) (lf 53332287348809)) (lf 136904768684216)) (node (node (lf 12416393365) (lf 11677630510) (lf 12416393365) (lf 12416393365)) (node (lf 855787295642878112) (lf 9298276032309361573990) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1585320401054597152) (lf 127557845188696) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522845)) (node (node (lf 3825606697) (lf 139652339056726) (lf 3825606697) (lf 3825606697)) (node (lf 99739700883462732043010058) (lf 7305631307199385174030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 909421) (lf 3359063))) (node (node (node (lf 1646725) (lf 13825531982) (lf 1646725) (lf 1646725)) (node (lf 1466515) (lf 9298276001523035996206) (lf 1466515) (lf 1466515)) (node (lf 132506252353681) (lf 8191075029336124031002) (lf 132506252353681) (lf 132506252353681)) (lf 958515)) (node (node (lf 1204243) (lf 1117004866700378188) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 1144026463994544204) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117015867454570696) (lf 118759067680816) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104127525053)) (node (node (lf 2214813709) (lf 126455917625396) (lf 2214813709) (lf 2214813709)) (node (lf 11953832472922519257092) (lf 16845865020) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1013430876934635680) (lf 3375413)) (node (node (lf 3959791659) (lf 136355548954736) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 8191291195521168441358) (lf 114912724033677) (lf 114912724033677)) (lf 2056431) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 117653516222508) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644899552838074382) (lf 7674566191972782178324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1957999)) (node (node (lf 7453250302387237781643) (lf 16643981317) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 1144013269855060020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486509076) (lf 122056126218266) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 8389566517)) (node (node (lf 83572884127876) (lf 123154228576346) (lf 83572884127876) (lf 83572884127876)) (node (lf 16980091067) (lf 131948912263252) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034775) (lf 122058407919676) (lf 53332690034775) (lf 53332690034775)) (lf 3326211)) (node (node (lf 3422871587) (lf 123158993305676) (lf 3422871587) (lf 3422871587)) (node (lf 8486466157489772093574) (lf 7674539165976971395084) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 130857454854342) (lf 3547567))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 8781505959783715651726) (lf 1144050653250650156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 108861583835156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16040911055)) (node (node (lf 113811198697611) (lf 8926167084) (lf 113811198697611) (lf 113811198697611)) (node (lf 66524279119897) (lf 9150512904345811009594) (lf 66524279119897) (lf 66524279119897)) (node (lf 122609976631495) (lf 999920074293493792) (lf 122609976631495) (lf 122609976631495)) (lf 66527500640313)) (node (node (lf 5972893719) (lf 14362001452) (lf 5972893719) (lf 5972893719)) (node (lf 17114325179) (lf 9298239994716249522262) (lf 17114325179) (lf 17114325179)) (node (lf 139653010940118) (lf 122059079008326) (lf 139653010940118) (lf 139653010940118)) (lf 3178773)) (node (node (lf 11745419427) (lf 15033172052) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 108861046964236) (lf 14027399365) (lf 14027399365)) (lf 132506789404873) (lf 3440975))) (node (node (node (lf 335879) (lf 11678031918) (lf 335879) (lf 335879)) (node (lf 1466419) (lf 1008901980485746734) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 103364159832086) (lf 123709085573325) (lf 123709085573325)) (lf 132507057856721)) (node (node (lf 5436219409) (lf 1008908577555300357) (lf 5436219409) (lf 5436219409)) (node (lf 136901614280857) (lf 8486511182484352008250) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865737) (lf 103365233573926) (lf 66526426865737) (lf 66526426865737)) (lf 1007675)) (node (node (lf 14564139161) (lf 126455514972206) (lf 14564139161) (lf 14564139161)) (node (lf 104465954111648) (lf 16845537300) (lf 104465954111648) (lf 104465954111648)) (lf 123710025179345) (lf 3260709)) (node (node (lf 11879653543) (lf 16643981402) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 8191102044336818536462) (lf 13893198019) (lf 13893198019)) (lf 909411) (lf 3178841))) (node (node (node (lf 1384601) (lf 14362386518) (lf 1384601) (lf 1384601)) (node (lf 31339638579221) (lf 8855274923874838855732) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609772716176) (lf 96767358402586) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 811091)) (node (node (lf 10134659219) (lf 1008919575154917454) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 1144026463994593356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9150593986187843141784) (lf 990895284463042616) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1139548160517701820)) (node (node (lf 4093861901) (lf 139650057355316) (lf 4093861901) (lf 4093861901)) (node (lf 918844288368394372) (lf 16846094424) (lf 918844288368394372) (lf 918844288368394372)) (lf 16443580581) (lf 3522869)) (node (node (lf 3959775243) (lf 139654620758136) (lf 3959775243) (lf 3959775243)) (node (lf 121509793800333) (lf 999920073085534222) (lf 121509793800333) (lf 121509793800333)) (lf 2056363) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 34637770711055) (lf 117653784674348) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 87970862596116) (lf 114912858267791) (lf 114912858267791)) (lf 7584210991)) (node (node (lf 81000834017446539126980612) (lf 16912449541) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819308695) (lf 9298239976024551850036) (lf 12819308695) (lf 12819308695)) (node (lf 48934106488855) (lf 96767761055776) (lf 48934106488855) (lf 48934106488855)) (lf 16712114357)) (node (node (lf 1237015) (lf 1144037459580928096) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1144037459110920276) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 108864805060676) (lf 69825498701911) (lf 69825498701911)) (lf 3178761)) (node (node (lf 11476983971) (lf 139651667968076) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 84671790792716) (lf 5973286983) (lf 5973286983)) (lf 1908841) (lf 3260741))) (node (node (node (lf 1351813) (lf 3539325) (lf 1351813) (lf 1351813)) (node (lf 62125695688749) (lf 7600896323561772761134) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 118757188632596) (lf 62127843434573) (lf 62127843434573)) (lf 16040714415)) (node (node (lf 927837190414786694) (lf 139646903238700) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1405189058262794264) (lf 102260621869114) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 999917878962176198) (lf 990888686051000356) (lf 999917878962176198) (lf 999917878962176198)) (lf 113643491687329514818043960)) (node (node (lf 3825475609) (lf 16107044908) (lf 3825475609) (lf 3825475609)) (node (lf 12819341473) (lf 1144037459110920282) (lf 12819341473) (lf 12819341473)) (node (lf 1843297) (lf 999920077514719312) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 8486285992611741450374) (lf 16912449620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 14765096972) (lf 15638077641) (lf 15638077641)) (lf 16712081641) (lf 3260753))) (node (node (node (lf 79791760605869320014184452) (lf 12482723845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959840803) (lf 9150548926545760272430) (lf 3959840803) (lf 3959840803)) (node (lf 123709085573265) (lf 118757322850326) (lf 123709085573265) (lf 123709085573265)) (lf 1085498367919587504)) (node (node (lf 14026940559) (lf 1144016568860000314) (lf 14026940559) (lf 14026940559)) (node (lf 34638576115755) (lf 9298239979323086733370) (lf 34638576115755) (lf 34638576115755)) (node (lf 103972048137830297584074776) (lf 14765309990) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2072701)) (node (node (lf 6107127819) (lf 139649654702126) (lf 6107127819) (lf 6107127819)) (node (lf 13356277955) (lf 138003474497562) (lf 13356277955) (lf 13356277955)) (lf 123709890961569) (lf 3309863)) (node (node (lf 12416524453) (lf 131956428636256) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 96766553096206) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 811083) (lf 3342681))) (node (node (node (lf 1006739467) (lf 1089626) (lf 1006739467) (lf 1006739467)) (node (lf 33538661720085) (lf 8265060178308352278580) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933443) (lf 103364428267546) (lf 5704933443) (lf 5704933443)) (lf 2056437)) (node (node (lf 10403111059) (lf 1117005966212005966) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 9298122896727891165262) (lf 1548349) (lf 1548349)) (node (lf 12765696389844703002650) (lf 990910677626060856) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 14093884496544902529118)) (node (node (lf 4093812749) (lf 117660227125306) (lf 4093812749) (lf 4093812749)) (node (lf 98530627489893313900199942) (lf 5460875833932270125068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 134156258181284) (lf 3309881)) (node (node (lf 12550758563) (lf 963869282075574316) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 127552879132686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389533805) (lf 3424615))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 548869) (lf 548869)) (node (lf 90671650296583557193433100) (lf 102260621656108) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139655) (lf 7674539170375017906196) (lf 44535523139655) (lf 44535523139655)) (lf 7315497005)) (node (node (lf 11476770955) (lf 15436128358) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 98962086985780) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 8560226083593100328986) (lf 14430134467) (lf 14430134467)) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 131950455947348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 9298194954321929224270) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295948) (lf 107764756545596) (lf 138553499295948) (lf 138553499295948)) (lf 140204511707358)) (node (node (lf 1297089471455625232) (lf 136351925076026) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 118211393167559) (lf 7674512144379207122956) (lf 118211393167559) (lf 118211393167559)) (lf 57731273252903) (lf 3506491))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 97318524477583) (lf 1080987063388209196) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491847) (lf 101165002326036) (lf 131406606491847) (lf 131406606491847)) (lf 8523735087)) (node (node (lf 112159850864772) (lf 17046741118) (lf 112159850864772) (lf 112159850864772)) (node (lf 104465954128038) (lf 8265060181606887161914) (lf 104465954128038) (lf 104465954128038)) (node (lf 103367511432038389123694614) (lf 7674728328156437577760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121147495)) (node (node (lf 14429659287) (lf 1144052852743716988) (lf 14429659287) (lf 14429659287)) (node (lf 1564859) (lf 1144050653250650196) (lf 1564859) (lf 1564859)) (node (lf 69825364418639) (lf 990906280519008326) (lf 69825364418639) (lf 69825364418639)) (lf 3326217)) (node (node (lf 12148088997) (lf 126457662455886) (lf 12148088997) (lf 12148088997)) (node (lf 5973352521) (lf 8191075021639542636556) (lf 5973352521) (lf 5973352521)) (lf 66527500754985) (lf 3342663))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 11216124826914660876304) (lf 9297996778346138517550) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192781) (lf 7305604289999667413014) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665)) (node (node (lf 3288473615) (lf 98964972666932) (lf 3288473615) (lf 3288473615)) (node (lf 16711622837) (lf 8265105217603160948794) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 990910676283883556) (lf 1777753) (lf 1777753)) (lf 136905574121656)) (node (node (lf 12416393367) (lf 102266258800686) (lf 12416393367) (lf 12416393367)) (node (lf 12685090977) (lf 9372026976508780085344) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401457315920) (lf 999920078051590232) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326231)) (node (node (lf 7046766631) (lf 131955757547606) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 82472901722126) (lf 6107553867) (lf 6107553867)) (lf 136905372803273) (lf 3473749))) (node (node (node (lf 1187973) (lf 13825064965) (lf 1187973) (lf 1187973)) (node (lf 12148170899) (lf 8855473078959908634670) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 7674566195271317061658) (lf 123709085556881) (lf 123709085556881)) (lf 974965)) (node (node (lf 14027071633) (lf 1008918475643289676) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124557991190806554) (lf 963882476215369804) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043033) (lf 108863462883376) (lf 136903762043033) (lf 136903762043033)) (lf 14020088513050675347516)) (node (node (lf 12483518602) (lf 117659824472116) (lf 12483518602) (lf 12483518602)) (node (lf 945866985711370435) (lf 16845766704) (lf 945866985711370435) (lf 945866985711370435)) (lf 1013431976714764448) (lf 3457327)) (node (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 990900779202691086) (lf 112713566560397) (lf 112713566560397)) (lf 2056429) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 90673421238059478307602444) (lf 1144016568389681196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232104501263) (lf 84672327663636) (lf 52232104501263) (lf 52232104501263)) (lf 2072813)) (node (node (lf 13624270987) (lf 16107217008) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 963869282344288308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544182333624451366932) (lf 118757591285786) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8121131093)) (node (node (lf 83418980840614172431630340) (lf 117656670388310) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107765) (lf 1008923970718318676) (lf 8389107765) (lf 8389107765)) (node (lf 16913244364) (lf 118759872987196) (lf 16913244364) (lf 16913244364)) (lf 3162371)) (node (node (lf 1335331) (lf 13690896460) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 81373255860236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407277777095) (lf 3244351))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 1144040757645852716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 104463537258516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194319)) (node (node (lf 9961593105863934074886) (lf 102263507337260) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 104465551376534) (lf 927843783457488954) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610110881991) (lf 7969930276531855818784) (lf 122610110881991) (lf 122610110881991)) (lf 7986798679)) (node (node (lf 1677910037) (lf 13690830892) (lf 1677910037) (lf 1677910037)) (node (lf 2089151) (lf 9298167937122211463254) (lf 2089151) (lf 2089151)) (node (lf 140202833862863) (lf 999920076843630662) (lf 140202833862863) (lf 140202833862863)) (lf 3244303)) (node (node (lf 10847144904496058220550) (lf 139651802185806) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 990895281510252556) (lf 14027399367) (lf 14027399367)) (lf 16712016103) (lf 3457357))) (node (node (node (lf 1630343) (lf 1089580) (lf 1630343) (lf 1630343)) (node (lf 16174686377) (lf 9150512897748741242926) (lf 16174686377) (lf 16174686377)) (node (lf 101553901283135817486237712) (lf 87970996813846) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 13577312605488510795824)) (node (node (lf 5435957261) (lf 1116991671687872519) (lf 5435957261) (lf 5435957261)) (node (lf 12416622761) (lf 9371909862027747311674) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769431) (lf 8191147093527231856678) (lf 66526963769431) (lf 66526963769431)) (lf 1024123)) (node (node (lf 14563877013) (lf 117659421818926) (lf 14563877013) (lf 14563877013)) (node (lf 104466222612656) (lf 16845488142) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025212121) (lf 14899970142) (lf 123710025212121) (lf 123710025212121)) (lf 3178785)) (node (node (lf 7046832169) (lf 15033172058) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 7674566188674247294990) (lf 13893214411) (lf 13893214411)) (lf 893027) (lf 3408215))) (node (node (node (lf 1253521) (lf 1089620) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 7896044232040197341236) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 87971265249306) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 974947)) (node (node (lf 1543675923) (lf 1135019265209892940) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 963882476483821644) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905540248) (lf 14765391920) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1139548161054703836)) (node (node (lf 4093911067) (lf 131953475846196) (lf 4093911067) (lf 4093911067)) (node (lf 11953868501719538221060) (lf 1130525565012131902) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 843875) (lf 3424565)) (node (node (lf 3020251147) (lf 138554572243056) (lf 3020251147) (lf 3020251147)) (node (lf 130306960662733) (lf 8560226076996030562318) (lf 130306960662733) (lf 130306960662733)) (lf 1958091) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 34637904994343) (lf 6040485932) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 7969714097152671875092) (lf 114912858300559) (lf 114912858300559)) (lf 7584211047)) (node (node (lf 1155085) (lf 16644087928) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8855446060660679245876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 127553684439066) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 810731505810817156) (lf 126452763508826) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021045) (lf 136347495645268) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034767) (lf 127555966140476) (lf 53332690034767) (lf 53332690034767)) (lf 3416479)) (node (node (lf 11208532131) (lf 131955086458956) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 7969687071156861091852) (lf 1646665) (lf 1646665)) (lf 130857454854310) (lf 3178821))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (node (lf 8781505959783715618958) (lf 1144052852273938476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 990906277163565076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040911023)) (node (node (lf 783705509597364358) (lf 8926216236) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1405154423310975000) (lf 9298086856935755857978) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976631447) (lf 14765260832) (lf 122609976631447) (lf 122609976631447)) (lf 13872496543863466164312)) (node (node (lf 2214797333) (lf 737324) (lf 2214797333) (lf 2214797333)) (node (lf 140200551866543) (lf 9298276023513268551766) (lf 140200551866543) (lf 140200551866543)) (node (lf 139653010940110) (lf 127556637229126) (lf 139653010940110) (lf 139653010940110)) (lf 3195157)) (node (node (lf 127005338427555) (lf 15435874388) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 114358605185036) (lf 14564270277) (lf 14564270277)) (lf 132506789404841) (lf 3457359))) (node (node (node (lf 598021) (lf 11678048302) (lf 598021) (lf 598021)) (node (lf 3959857203) (lf 1080959575597416494) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595533) (lf 990906277297782806) (lf 132505178595533) (lf 132505178595533)) (lf 132507057660081)) (node (node (lf 9731956877) (lf 1008908577555300359) (lf 9731956877) (lf 9731956877)) (node (lf 16711622825) (lf 8855446063959214129210) (lf 16711622825) (lf 16711622825)) (node (lf 66526426865689) (lf 104464745218086) (lf 66526426865689) (lf 66526426865689)) (lf 2072827)) (node (node (lf 7969822190145161576596) (lf 131953073193006) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442483872) (lf 16845553686) (lf 103366442483872) (lf 103366442483872)) (lf 123710025179297) (lf 3162407)) (node (node (lf 12416524455) (lf 16912449626) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 91268994875406) (lf 13893197963) (lf 13893197963)) (lf 1007727) (lf 3211609))) (node (node (node (lf 1646745) (lf 14362001415) (lf 1646745) (lf 1646745)) (node (lf 33538930286629) (lf 9371783757939645825076) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 101165404979226) (lf 1728595) (lf 1728595)) (lf 811059)) (node (node (lf 10403094675) (lf 1035941172919189582) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 9371954907919625748556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454455960) (lf 103366441533496) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 9335178535360133824700)) (node (node (lf 2214764557) (lf 112162668904506) (lf 2214764557) (lf 2214764557)) (node (lf 1630279) (lf 1802339) (lf 1630279) (lf 1630279)) (lf 15637979301) (lf 3178809)) (node (node (lf 11745452195) (lf 139654889193596) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 14765113358) (lf 130305886822541) (lf 130305886822541)) (lf 1663147) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169894) (lf 1008923970718318636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606508239) (lf 990882087907393556) (lf 131406606508239) (lf 131406606508239)) (lf 8523735143)) (node (node (lf 112709673787531) (lf 16912523388) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416508055) (lf 9372062981116543303732) (lf 12416508055) (lf 12416508055)) (node (lf 52232641372183) (lf 7969822190140798730272) (lf 52232641372183) (lf 52232641372183)) (lf 2072821)) (node (node (lf 1252013892092182534) (lf 1144037459715145824) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 69823216705583) (lf 1135033558256894036) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 990906280384790596) (lf 69825498701903) (lf 69825498701903)) (lf 3211529)) (node (node (lf 1351717) (lf 13825114190) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 6936696424625011425292) (lf 7047028807) (lf 7047028807)) (lf 66528037642343) (lf 3342661))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (node (lf 62125695688745) (lf 837765193840148526) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434569) (lf 999920073488187412) (lf 62127843434569) (lf 62127843434569)) (lf 1974385)) (node (node (lf 927837190347636870) (lf 1080959575597105157) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11511308765289616048152) (lf 1008908577555513402) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 999917878962176150) (lf 96768029491236) (lf 999917878962176150) (lf 999917878962176150)) (lf 136905641238745)) (node (node (lf 5972959257) (lf 16643981356) (lf 5972959257) (lf 5972959257)) (node (lf 12819308721) (lf 1144040757645852762) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018385) (lf 14765654096) (lf 53332690018385) (lf 53332690018385)) (lf 3211543)) (node (node (lf 1384489) (lf 17046683732) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 122055186694156) (lf 15638143177) (lf 15638143177)) (lf 16175145161) (lf 3342673))) (node (node (node (lf 1187975) (lf 12483338298) (lf 1187975) (lf 1187975)) (node (lf 3959840787) (lf 9298122879135705120814) (lf 3959840787) (lf 3959840787)) (node (lf 132505178595473) (lf 14765178902) (lf 132505178595473) (lf 132505178595473)) (lf 8892402629997261095088)) (node (node (lf 10805715085) (lf 927853682350473292) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665770) (lf 9372026955618059157562) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509769) (lf 990893084902883376) (lf 123709622509769) (lf 123709622509769)) (lf 1711436586065756268)) (node (node (lf 6107389979) (lf 102266661453876) (lf 6107389979) (lf 6107389979)) (node (lf 13624713411) (lf 10335576090) (lf 13624713411) (lf 13624713411)) (lf 123709890896033) (lf 3375405)) (node (node (lf 15637749925) (lf 136354475212896) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386380) (lf 101164599672846) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 811051) (lf 3359067))) (node (node (node (lf 1812062219) (lf 737287) (lf 1812062219) (lf 1812062219)) (node (lf 93091568025198314593337364) (lf 8855355988668131672116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 104463939911706) (lf 5704933395) (lf 5704933395)) (lf 2007251)) (node (node (lf 12013723795) (lf 1144027563976278094) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504365) (lf 1135020364117262414) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696389844702937114) (lf 118759604551736) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 14093884496544902529086)) (node (node (lf 1279055281669750804) (lf 12482986042) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 98531217785703672605851654) (lf 78074720927756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 129757942939812) (lf 3359035)) (node (node (lf 12550758539) (lf 1008905279020367916) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 7305586274501646270484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194637) (lf 3457383))))) (node (node (node (node (node (lf 548871) (lf 3539307) (lf 548871) (lf 548871)) (node (lf 90673421238059478307651620) (lf 1008908577555300396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 7969687075554907602964) (lf 52232238784583) (lf 52232238784583)) (lf 1974509)) (node (node (lf 13624254603) (lf 15435874311) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 1116991671688134708) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 114359544709146) (lf 14430134419) (lf 14430134419)) (lf 137455329755314)) (node (node (lf 1220629) (lf 136348368306260) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 9298239990318203011150) (lf 8389107771) (lf 8389107771)) (node (lf 15034196172) (lf 108864268189756) (lf 15034196172) (lf 15034196172)) (lf 140204511707326)) (node (node (lf 15100813465) (lf 138550948364346) (lf 15100813465) (lf 15100813465)) (node (lf 118211393151171) (lf 7969660049559096819724) (lf 118211393151171) (lf 118211393151171)) (lf 108203214782563847118798918) (lf 3522875))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 131403519221927) (lf 1135030259721961516) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 7969840197942238478356) (lf 122609439662223) (lf 122609439662223)) (lf 7449731119)) (node (node (lf 9961448974183116652550) (lf 17046683655) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 104465954128022) (lf 8855355991966666555450) (lf 104465954128022) (lf 104465954128022)) (node (lf 122610110882003) (lf 7969876233336327274528) (lf 122610110882003) (lf 122610110882003)) (lf 8121147479)) (node (node (lf 14429642899) (lf 11677319212) (lf 14429642899) (lf 14429642899)) (node (lf 12819325103) (lf 1080981565830021206) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393756520526) (lf 8560226107782356140102) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3195149)) (node (node (lf 810740302977712260) (lf 131955220676686) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047094345) (lf 87970325725196) (lf 7047094345) (lf 7047094345)) (lf 66528037642313) (lf 3244363))) (node (node (node (lf 1171591) (lf 3506559) (lf 1171591) (lf 1171591)) (node (lf 11879702697) (lf 9371783754641110941742) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192777) (lf 990876590483390486) (lf 62128917192777) (lf 62128917192777)) (lf 13577312605488510992464)) (node (node (lf 5435957263) (lf 98961684070407) (lf 5435957263) (lf 5435957263)) (node (lf 1515689) (lf 8855401027962940342330) (lf 1515689) (lf 1515689)) (node (lf 53332287348821) (lf 118758262374436) (lf 53332287348821) (lf 53332287348821)) (lf 136905573990584)) (node (node (lf 14563877015) (lf 112161863598126) (lf 14563877015) (lf 14563877015)) (node (lf 12685025441) (lf 9372081019704308629600) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401457315872) (lf 14765719640) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375389)) (node (node (lf 3288670245) (lf 136353804124246) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 8559982882616152113166) (lf 6107521091) (lf 6107521091)) (lf 136905372803241) (lf 3490133))) (node (node (node (lf 1253509) (lf 13825515598) (lf 1253509) (lf 1253509)) (node (lf 1532083) (lf 9150620984139798331438) (lf 1532083) (lf 1532083)) (node (lf 132505178579089) (lf 7969714100451206758426) (lf 132505178579089) (lf 132505178579089)) (lf 958563)) (node (node (lf 14027202705) (lf 1035940073407561804) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559979) (lf 112156226519116) (lf 105016045559979) (lf 105016045559979)) (node (lf 136904298930377) (lf 990906279042613296) (lf 136904298930377) (lf 136904298930377)) (lf 1711436585663037500)) (node (node (lf 102264984453258) (lf 12080332852) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 16845832248) (lf 1613893) (lf 1613893)) (lf 1013431976714698912) (lf 3178801)) (node (node (lf 3154485291) (lf 138553901154406) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 108861181181966) (lf 121509793849485) (lf 121509793849485)) (lf 1941707) (lf 3539291)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 1080976068271767596) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 6789122476433113088020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1941709)) (node (node (lf 11476885643) (lf 16107044871) (lf 11476885643) (lf 11476885643)) (node (lf 9002857885867424759972) (lf 8265105214304626065460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308436063486623764) (lf 999920073890840602) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 8121131061)) (node (node (lf 99516071190675) (lf 1080981567239487574) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107757) (lf 1035945568885194836) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295948) (lf 999920076172542012) (lf 138553499295948) (lf 138553499295948)) (lf 3195139)) (node (node (lf 2617548835) (lf 117661435084876) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 5903651734897633214476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407277777063) (lf 3277119))) (node (node (node (lf 106501) (lf 3375485) (lf 106501) (lf 106501)) (node (lf 8781505959783715651750) (lf 1135039055815114796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 990899680093700116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16175194287)) (node (node (lf 96216999387275) (lf 112159112134700) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 8265069188806141919290) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 114359947362336) (lf 122610110881943) (lf 122610110881943)) (lf 2039929)) (node (node (lf 2214797335) (lf 13825065004) (lf 2214797335) (lf 2214797335)) (node (lf 17114325167) (lf 9371954913417183887446) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579599) (lf 14765572166) (lf 140202699579599) (lf 140202699579599)) (lf 3260687)) (node (node (lf 11745435815) (lf 14362001492) (lf 11745435815) (lf 11745435815)) (node (lf 14564270279) (lf 103363488743436) (lf 14564270279) (lf 14564270279)) (lf 15638257865) (lf 3490125))) (node (node (node (lf 139271) (lf 1105964) (lf 139271) (lf 139271)) (node (lf 16174686353) (lf 9298086850338686091310) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 96767089967126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507192074449)) (node (node (lf 3288604689) (lf 1135006071070359604) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 1135009369000984634) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 96768163708966) (lf 66526963769429) (lf 66526963769429)) (lf 1040507)) (node (node (lf 12416458905) (lf 11677679662) (lf 12416458905) (lf 12416458905)) (node (lf 104466222612640) (lf 120956211978260) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025212113) (lf 15571058792) (lf 123710025212113) (lf 123710025212113)) (lf 3244321)) (node (node (lf 7046897705) (lf 15435874394) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 87970459942926) (lf 13758980291) (lf 13758980291)) (lf 893003) (lf 3424599))) (node (node (node (lf 1384593) (lf 1106004) (lf 1384593) (lf 1384593)) (node (lf 1482805) (lf 837768492777685044) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 90170288537626) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 974931)) (node (node (lf 1812111379) (lf 1144026464464650316) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 1035940071327088716) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570648) (lf 122057602613296) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1139548161054703804)) (node (node (lf 1812111373) (lf 136351522422836) (lf 1812111373) (lf 1812111373)) (node (lf 13758931139) (lf 16846028880) (lf 13758931139) (lf 13758931139)) (lf 811075) (lf 3473717)) (node (node (lf 3959808043) (lf 139654083887216) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 114358739402766) (lf 121510062301325) (lf 121510062301325)) (lf 1958059) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 131948912214060) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945543) (lf 990879888884105236) (lf 122609573945543) (lf 122609573945543)) (lf 8523751535)) (node (node (lf 3020038157) (lf 16643981319) (lf 3020038157) (lf 3020038157)) (node (lf 9002857885867424645268) (lf 9298167918430513791028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 91270202834976) (lf 52232775721031) (lf 52232775721031)) (lf 16980582645)) (node (node (lf 98966046916740) (lf 131950321729626) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091061) (lf 139646433181780) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701915) (lf 14765506622) (lf 69825498701915) (lf 69825498701915)) (lf 3514795)) (node (node (lf 11476967587) (lf 136353133035596) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 990876589812301836) (lf 4899528773) (lf 4899528773)) (lf 127558852591782) (lf 3195205))) (node (node (node (lf 1155205) (lf 3473789) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 8855247898978539700270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 114359142055956) (lf 1712209) (lf 1712209)) (lf 17114718415)) (node (node (lf 927820697673220230) (lf 136348368306220) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1405189058262892568) (lf 9371873833230728282170) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 118211661586583) (lf 122056528871456) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543863466164280)) (node (node (lf 3825410069) (lf 15033172012) (lf 3825410069) (lf 3825410069)) (node (lf 12819341497) (lf 1080987063388209242) (lf 12819341497) (lf 12819341497)) (node (lf 1144037465621446862) (lf 990910679236673616) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3277077)) (node (node (lf 15503515811) (lf 16107044948) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 118756651761676) (lf 15638012101) (lf 15638012101)) (lf 136904835915977) (lf 3178833))) (node (node (node (lf 598041) (lf 12080685108) (lf 598041) (lf 598041)) (node (lf 3557187619) (lf 1144009971320127534) (lf 3557187619) (lf 3557187619)) (node (lf 123709085573321) (lf 114359276273686) (lf 123709085573321) (lf 123709085573321)) (lf 132506789224625)) (node (node (lf 10805715087) (lf 1080966174076698682) (lf 10805715087) (lf 10805715087)) (node (lf 16711622809) (lf 9298167921729048674362) (lf 16711622809) (lf 16711622809)) (node (lf 103971162662587912732344344) (lf 114360350015526) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089211)) (node (node (lf 1269787) (lf 136351119769646) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 936833391532834842) (lf 1597507) (lf 1597507)) (lf 123710025113761) (lf 3227943)) (node (node (lf 15637749927) (lf 17046683738) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 7674638246268285353998) (lf 1679437) (lf 1679437)) (lf 909387) (lf 3227993))) (node (node (node (lf 1646761) (lf 14362402902) (lf 1646761) (lf 1646761)) (node (lf 33538930286613) (lf 7600977391653600460852) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 990895282449776666) (lf 5839167571) (lf 5839167571)) (lf 679987)) (node (node (lf 12013707411) (lf 1080977169192976462) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 9371981929517390020684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909905995) (lf 990896383974686776) (lf 52232909905995) (lf 52232909905995)) (lf 2089087)) (node (node (lf 4093911061) (lf 113262180548666) (lf 4093911061) (lf 4093911061)) (node (lf 56630151028807) (lf 2056412) (lf 56630151028807) (lf 56630151028807)) (lf 16443285669) (lf 3227961)) (node (node (lf 12550791339) (lf 95663149137964) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 8560289127390813863950) (lf 130306960629901) (lf 130306960629901)) (lf 1126030764565676202) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 91277957880799342247591950) (lf 1144031961552699436) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 122609573945487) (lf 96766955749396) (lf 122609573945487) (lf 122609573945487)) (lf 7449927759)) (node (node (lf 79174300680324) (lf 16912449543) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819259543) (lf 9372080995515052818484) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215151174) (lf 101165807632416) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16980549813)) (node (node (lf 10256777027746147745798) (lf 1080990363332509798) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 174826577149998) (lf 1144040757645852756) (lf 174826577149998) (lf 174826577149998)) (node (lf 52232909938767) (lf 114362363281476) (lf 52232909938767) (lf 52232909938767)) (lf 3227913)) (node (node (lf 29140078338083) (lf 117661569302606) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416069) (lf 7674566187574735667212) (lf 5436416069) (lf 5436416069)) (lf 62129454243913) (lf 3162439))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 62125695688721) (lf 7896044228741662457902) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192783) (lf 14765162516) (lf 62128917192783) (lf 62128917192783)) (lf 62129856716849)) (node (node (lf 1187857) (lf 1144009971790233646) (lf 1187857) (lf 1187857)) (node (lf 1515701) (lf 1080966172667183162) (lf 1515701) (lf 1515701)) (node (lf 972895731106496662) (lf 990893084097576996) (lf 972895731106496662) (lf 972895731106496662)) (lf 136905641107641)) (node (node (lf 5973155865) (lf 16912449580) (lf 5973155865) (lf 5973155865)) (node (lf 12819308705) (lf 1144050653250650202) (lf 12819308705) (lf 12819308705)) (node (lf 53332690018337) (lf 8560289163674697580624) (lf 53332690018337) (lf 53332690018337)) (lf 3227927)) (node (node (lf 2751782949) (lf 14362034262) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 127552744914956) (lf 1663051) (lf 1663051)) (lf 16175145129) (lf 3375445))) (node (node (node (lf 1253511) (lf 12483354682) (lf 1253511) (lf 1253511)) (node (lf 1482931) (lf 1080959575597465646) (lf 1482931) (lf 1482931)) (node (lf 123709085556937) (lf 122055857782806) (lf 123709085556937) (lf 123709085556937)) (lf 1085498367919390896)) (node (node (lf 11879456909) (lf 112159112200268) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 9298276008120105762874) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930391) (lf 101166881374256) (lf 136904298930391) (lf 136904298930391)) (lf 14020088513050675347516)) (node (node (lf 102264984453258) (lf 112162266251316) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161584323) (lf 16845586458) (lf 14161584323) (lf 14161584323)) (lf 123709622460577) (lf 3457325)) (node (node (lf 12416589993) (lf 138553498501216) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 103363622961166) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 614443) (lf 3391835))) (node (node (node (lf 5033385995) (lf 1106010) (lf 5033385995) (lf 5033385995)) (node (lf 93091568025196665124454420) (lf 9371864822732938641460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107619411) (lf 107762474844186) (lf 6107619411) (lf 6107619411)) (lf 2007219)) (node (node (lf 14161207443) (lf 1144027564110495822) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 1144027563506221134) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388194831515674) (lf 14765457464) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 14093884496544902398014)) (node (node (lf 1279055281267048460) (lf 123157785346106) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 98531217821732469624815622) (lf 5682263784414951669772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 134155989450916) (lf 3391803)) (node (node (lf 837765199679471754) (lf 1080962874132037676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898132620) (lf 82473304375316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194605) (lf 3359083))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 1080966172666970156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 990876590349172756) (lf 44535523106831) (lf 44535523106831)) (lf 16980517101)) (node (node (lf 10403045515) (lf 15436144742) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025301) (lf 1135006070466052148) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 990910675612794906) (lf 48933972254741) (lf 48933972254741)) (lf 2007157)) (node (node (lf 5704458261) (lf 136347495596039) (lf 5704458261) (lf 5704458261)) (node (lf 4094074925) (lf 9298276019115222040654) (lf 4094074925) (lf 4094074925)) (node (lf 16913268957) (lf 114361826410556) (lf 16913268957) (lf 16913268957)) (lf 140204511576254)) (node (node (lf 15100813457) (lf 139650460008506) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 990873291277369356) (lf 127008023044291) (lf 127008023044291)) (lf 108203214782563847118798886) (lf 3162431))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 131403519221903) (lf 1144037459110920236) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491791) (lf 990895282047123476) (lf 131406606491791) (lf 131406606491791)) (lf 16175194343)) (node (node (lf 9961593089371192508422) (lf 17046757502) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101167016493206) (lf 9298077849736501100602) (lf 101167016493206) (lf 101167016493206)) (node (lf 119311441748167) (lf 107762877497376) (lf 119311441748167) (lf 119311441748167)) (lf 8523800679)) (node (node (lf 963853893275631750) (lf 12080021548) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325179) (lf 1135024762163773526) (lf 17114325179) (lf 17114325179)) (node (lf 123710025162959) (lf 114362497499206) (lf 123710025162959) (lf 123710025162959)) (lf 3162383)) (node (node (lf 1368103) (lf 136353267253326) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 96766418878476) (lf 7047159881) (lf 7047159881)) (lf 66528037642281) (lf 3293515))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 11879702673) (lf 8486430111093989425198) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192721) (lf 84672461881366) (lf 62128917192721) (lf 62128917192721)) (lf 13577312605488510992432)) (node (node (lf 2214731789) (lf 1080962875541815348) (lf 2214731789) (lf 2214731789)) (node (lf 1515673) (lf 9150548933142830039098) (lf 1515673) (lf 1515673)) (node (lf 66526426882133) (lf 14765293604) (lf 66526426882133) (lf 66526426882133)) (lf 1121530463204868280)) (node (node (lf 10805780629) (lf 113261375242286) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 9298240003512342544486) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401457250336) (lf 122060286967896) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490077)) (node (node (lf 3825541157) (lf 138552827412566) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 6493974567954688507918) (lf 6107521035) (lf 6107521035)) (lf 9150666052579047833768) (lf 3539285))) (node (node (node (lf 1384581) (lf 13825064967) (lf 1384581) (lf 1384581)) (node (lf 1466531) (lf 9298239972726016966702) (lf 1466531) (lf 1466531)) (node (lf 132506252353737) (lf 990879889286758426) (lf 132506252353737) (lf 132506252353737)) (lf 958547)) (node (node (lf 7674638256168252850316) (lf 1080976069681348684) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105016045559963) (lf 1080976068271833164) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904298930329) (lf 114361021104176) (lf 136904298930329) (lf 136904298930329)) (lf 139104664395965)) (node (node (lf 2214813717) (lf 123157382692916) (lf 2214813717) (lf 2214813717)) (node (lf 97926090784102505085681668) (lf 138003474776124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1013431976446263456) (lf 3309873)) (node (node (lf 3020251171) (lf 139653412798566) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301381) (lf 990906276760911886) (lf 121510062301381) (lf 121510062301381)) (lf 1941675) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 26941189349415) (lf 1144026463994478636) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 6936696429023057936404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980484301)) (node (node (lf 13624369291) (lf 16107233392) (lf 13624369291) (lf 13624369291)) (node (lf 9002857885867424759956) (lf 9371909858729212428340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 14765211674) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8389566549)) (node (node (lf 810731505810817156) (lf 1117010364258517078) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107381) (lf 1144031961552699476) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 14765490236) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 2886000675) (lf 13690945612) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 6936669403027247153164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108608413863) (lf 3350935))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 8781442908838841073806) (lf 1135043453861691436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 107762072190996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718439)) (node (node (lf 113811198713999) (lf 113258623778860) (lf 113811198713999) (lf 113811198713999)) (node (lf 66524279119913) (lf 8855364999165921312826) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441649815) (lf 118757993938976) (lf 119311441649815) (lf 119311441649815)) (lf 66528440164409)) (node (node (lf 3825410071) (lf 688172) (lf 3825410071) (lf 3825410071)) (node (lf 12819325103) (lf 9298194958719975735382) (lf 12819325103) (lf 12819325103)) (node (lf 123160269340878) (lf 8560289158177139441734) (lf 123160269340878) (lf 123160269340878)) (lf 3326223)) (node (node (lf 15503532199) (lf 737364) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 104463000387596) (lf 15638012103) (lf 15638012103)) (lf 136905372803303) (lf 3359055))) (node (node (node (lf 204807) (lf 11677319173) (lf 204807) (lf 204807)) (node (lf 1080961229026295952) (lf 9371873826633658515502) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553901350691461164236816) (lf 101165136543766) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507191877809)) (node (node (lf 5436088337) (lf 1144013270325116980) (lf 5436088337) (lf 5436088337)) (node (lf 136901614280873) (lf 1144016568389943354) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287332377) (lf 101166210285606) (lf 53332287332377) (lf 53332287332377)) (lf 1007707)) (node (node (lf 14563942553) (lf 123156980039726) (lf 14563942553) (lf 14563942553)) (node (lf 104466222547104) (lf 9932922900) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025212065) (lf 127558247841886) (lf 123710025212065) (lf 123710025212065)) (lf 3277089)) (node (node (lf 11342766245) (lf 16107044954) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 90169483231246) (lf 13758980235) (lf 13758980235)) (lf 892971) (lf 3473751))) (node (node (node (lf 1646737) (lf 14362001413) (lf 1646737) (lf 1646737)) (node (lf 31339638579237) (lf 8264979113515059462196) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906933904) (lf 8191147086930162090010) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 974899)) (node (node (lf 1812127763) (lf 113258623877198) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 1117004865827717196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117012018962432152) (lf 127555160834096) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1139548161054572732)) (node (node (lf 4093861909) (lf 138550545711156) (lf 4093861909) (lf 4093861909)) (node (lf 13758963909) (lf 14496325720) (lf 13758963909) (lf 13758963909)) (lf 16443580613) (lf 3506485)) (node (node (lf 3959775267) (lf 138555109113976) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323533) (lf 118756785979406) (lf 130306155323533) (lf 130306155323533)) (lf 2056395) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 34637904994319) (lf 139646433132588) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 8191075026037589147668) (lf 131405666967751) (lf 131405666967751)) (lf 7584211023)) (node (node (lf 5167751181) (lf 16644104312) (lf 5167751181) (lf 5167751181)) (node (lf 12416606359) (lf 9371954894725486215220) (lf 12416606359) (lf 12416606359)) (node (lf 52232775720983) (lf 7674638256163890004000) (lf 52232775720983) (lf 52232775720983)) (lf 2040053)) (node (node (lf 98966248267908) (lf 139647037456474) (lf 98966248267908) (lf 98966248267908)) (node (lf 138551150198964) (lf 1080987063388209236) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690001999) (lf 122058542137406) (lf 53332690001999) (lf 53332690001999)) (lf 3383707)) (node (node (lf 12013838499) (lf 138552156323916) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 8191048000041778364428) (lf 5436416071) (lf 5436416071)) (lf 130857387475110) (lf 3227973))) (node (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 9371756733043346669614) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 990910675210141716) (lf 53331750412365) (lf 53331750412365)) (lf 17114718383)) (node (node (lf 7600842263877932630150) (lf 138547391594540) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308765289616048152) (lf 963872580610719802) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976533143) (lf 127554087092256) (lf 122609976533143) (lf 122609976533143)) (lf 13872496543863466033208)) (node (node (lf 5972893717) (lf 15435874348) (lf 5972893717) (lf 5972893717)) (node (lf 12819341489) (lf 1135030259721961562) (lf 12819341489) (lf 12819341489)) (node (lf 139652943757518) (lf 118761215164496) (lf 139652943757518) (lf 139652943757518)) (lf 3326229)) (node (node (lf 15503581351) (lf 16643981396) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 999920072951316492) (lf 14564335817) (lf 14564335817)) (lf 136904835915945) (lf 3244369))) (node (node (node (lf 598057) (lf 12080701492) (lf 598057) (lf 598057)) (node (lf 3557187603) (lf 8855401021365870575662) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353743) (lf 990910675344359446) (lf 132506252353743) (lf 132506252353743)) (lf 1085498367919587536)) (node (node (lf 11879456911) (lf 1135009369605242938) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 9371954898024021098554) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 118758396592166) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2056379)) (node (node (lf 6107127827) (lf 138550143057966) (lf 6107127827) (lf 6107127827)) (node (lf 4765294659) (lf 972862188551864346) (lf 4765294659) (lf 4765294659)) (lf 123709890961617) (lf 3260711)) (node (node (lf 11879653541) (lf 126458870415456) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 8191147080333092323342) (lf 44535388872717) (lf 44535388872717)) (lf 909355) (lf 3277145))) (node (node (node (lf 7379454317793767374980) (lf 737285) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339638464533) (lf 918833286070501428) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 8191201130125690634266) (lf 6107603027) (lf 6107603027)) (lf 111830139851395718072385586)) (node (node (lf 14161191059) (lf 1080977169327194190) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 1144027563506171982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844703002698) (lf 114361557975096) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 69826975096895)) (node (node (lf 4093911053) (lf 12482936890) (lf 4093911053) (lf 4093911053)) (node (lf 56630687948871) (lf 16846143582) (lf 56630687948871) (lf 56630687948871)) (lf 134156258181316) (lf 3277113)) (node (node (lf 11745452171) (lf 1144009971319816236) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 122055320911886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941613) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 97318524510375) (lf 123151745499180) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439695047) (lf 7969822183543728963604) (lf 122609439695047) (lf 122609439695047)) (lf 7449927727)) (node (node (lf 918813498284261508) (lf 16912539772) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12013854871) (lf 918836584202731578) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038939215151126) (lf 990895282852429856) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007221)) (node (node (lf 1252047977019793414) (lf 1117019160351539302) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1432213954964701230) (lf 1135039055815114836) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 69825364451415) (lf 118760409858116) (lf 69825364451415) (lf 69825364451415)) (lf 3260681)) (node (node (lf 29140078370853) (lf 13825163342) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286981) (lf 7969714092754625363980) (lf 5973286981) (lf 5973286981)) (lf 62129454243881) (lf 3227975))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 62125695672361) (lf 8855274920576303972398) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434513) (lf 122055723565076) (lf 62127843434513) (lf 62127843434513)) (lf 62129722695761)) (node (node (lf 1140973581) (lf 837768495663366196) (lf 1140973581) (lf 1140973581)) (node (lf 12416622761) (lf 1116994970223018042) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962077846) (lf 990895283120865316) (lf 999917878962077846) (lf 999917878962077846)) (lf 136904835801273)) (node (node (lf 10268893333) (lf 17046683692) (lf 10268893333) (lf 10268893333)) (node (lf 12819243169) (lf 1144052852273938522) (lf 12819243169) (lf 12819243169)) (node (lf 53332689952801) (lf 122059750096976) (lf 53332689952801) (lf 53332689952801)) (lf 3277079)) (node (node (lf 3288670247) (lf 123159664394326) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 7305577264003856629774) (lf 5302231115) (lf 5302231115)) (lf 16712016073) (lf 3391829))) (node (node (node (lf 1384583) (lf 13691297868) (lf 1384583) (lf 1384583)) (node (lf 12550840499) (lf 1144009971320176686) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 127553416003606) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367650955440)) (node (node (lf 14026940557) (lf 963882479369502796) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550600218) (lf 9372062984415078187066) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509721) (lf 103365904662576) (lf 123709622509721) (lf 123709622509721)) (lf 1711436586065756220)) (node (node (lf 10403070090) (lf 113261777895476) (lf 10403070090) (lf 10403070090)) (node (lf 13624729795) (lf 138003474546720) (lf 13624729795) (lf 13624729795)) (lf 1013431976714764496) (lf 3522861)) (node (node (lf 15637815465) (lf 139653010145376) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082885) (lf 104463134605326) (lf 114912724082885) (lf 114912724082885)) (lf 109412288176133264657432618) (lf 3440987))) (node (node (node (lf 9597722763) (lf 15033475168) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 8265069185507607035956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107586627) (lf 990900780007997466) (lf 6107586627) (lf 6107586627)) (lf 2056403)) (node (node (lf 12013756563) (lf 126452763508820) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 8855446074954330406990) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825607806998102042) (lf 122058139484216) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 14093884496544365527102)) (node (node (lf 1279055281669701644) (lf 126456320278586) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 98531217821735768226848774) (lf 5903624713299868942348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 134156257886372) (lf 3440955)) (node (node (lf 26941055131661) (lf 1144013269854748716) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 5903651739295679725588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389501005) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p28061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dea742c4a70d09211e4238dfc9d07092419482c906a139b634c8e6c9d0317b432e4d8d9b1a19da73fc5270acd39b601b803904ba39b273ec62b08ae195a73dc2c91cf30c8c1514e7788a6195a73ac6290e0939ce31385928fb71f6c41e87eb0a851fe631682490cb11ec63fc88250f6139c634b85b90aed39be28a84ec9cdb0b2414840a7807a029a735c74f030539a630d85848e3b207438e80589ccf1134723ce4700b11f463e8873990521ce2732c4e700ed398e3fd87e09cb3053472c48179062205c33b4afb95f61cf2399c82b0e6539864ff82ff14152d1609c8db6966f03ac08e4b2b968a2cdc28f8b2a9cbf11a403b4b27808e01241554819904a206433b47d5903a1f52393c8290e4d2bee40e874c95f32bec57c8b2695f7147c2918afa9cbb0b2436247cf8d5612743e785848e4b20ac3924e5b829e396607080769caf0c0c17f88a89ca70b2436146799cae17a433c8e530b72196432b85770d8615e40ee80e5007601dc00e81dd059a069272bc5e90cf2170c32b83b70d81395607180769ca716e433c86c102a21b0a728c31906a1393e2838b749c9b1ef4246471f80b21c7c3eb4e479c8e1c72725c44f1c931f54723c81d0f6d391606c80768fc7054403b41638d52147c23e84f90fc61fd43c1884505be175c380416182c6007c0b04af98a422be2721c24d049601da720c1e906060b7a36dcd550d1e173436d4e3f85560a8c07c8143024d37de36a86371bed38f63c287910fc938ee36a862f0e091f3641287cc9c73039403b4d918da2056c6c84e378f221e123fdc8110ff538d61c48590907720ec3bd86fb8d9a1bec33782da9c6736144164e318c8e08dc1164e2f88fa144427b4e2d90621fb23d7c82d107a1eba6e3c56b1b8d38ae353861b0df138a606b80b49c4f07d46f04e2586ee16126f1c7f31bc5388e30386ec9c4312dc1554e1f876a01da70ec71f00b11dd640e87748ef31fa43bc4e1b88fa127a38bc7170eb5386630a8dbe9c2f103c37c4e158c2a1be2709c62d0cb9200640085de9c2318a438146e18d961b82389c713105d383e21c864a881f1b3c41d883f0e2e1c4c41687dd081e17343704dd38d9e0f042ff8dd285e71b5c0fa832505e538360fa85f49c170f342fa4dbf8d9e1fcc6f187db0df21c5c3318dbe9c1320f43ed4de38d9e13ec27c85d51bc51bfe36686fe9c0f01bc03981889c0b0e246a84df98c421bfa3f9c6cb107620fc38b8713105a1f746fc47158e2a1fca6aec6d71ab937e627d84f90b9a199c36d44ed8c0237e437c44e989d201cc2764e038dae0cc43844e0187a60f440154dff8d9a1b6c6e58dfd8d9a1a9c30d86fa8b1315ac2c44dfb8c620e242cb4a858d1e2a12372c68f0dc937e66e586e09bef0ccc3824df583aa073c2bc4df3830a0b1c1a647a987b636f43d486710ffb1c5c3fe85de9be31c543f14def8bfe37b629086cd1bd61b6c41687170fb620ec6b94deb8a420f0c31086cd0cc6199c37c8d8309ed37a641887dc9ad31b5c1328d68879b0f3c1e6802a9bcf1be46c1cd830fb93796013815e9bc719b437c4de186461b5c13282f69bbf1aa429186f88f5720443d54ddd8a02183c3784ddb8bfa10e46ecc3bf012e0f6a6ebc6471bab20bc418880a8ec3354c404421b8bfa086c3238761107a20226e9c83f0e261f7441d8717105a1b6c33384f69ba318546e7c6cd0df5373634d860b0af1372e6dc883a9b9320943fc421b83ca08e410d47ff8ffe177a6e3c3770b111f3e3fd88110f9d35f66be8700881f1b3c27b86670dbd08462e785dd0c9608442074dc588ea12726e1c5f91b831b2c36d46f98d9a1be26dfc82d0db536f627b83db0fb620f43d44dbb8fb636e641e882c8ec720443b14db7857201643bb871f900e1c7a2c6c2690d0a03f415242958092163411281b885170a2c33e829481eb03dc07a86849b6b097c1774db384ba0a92087c03704ba09a40874db1806e1a6408b4daf8aaa19726d6c4a50d0936ae0c981a5083f1a7c147435f80960d7c1e5838a83fb107c1af838a833306640fe4da98c62369e1e585f49b4b03cc0874da383920aca6d0c0f30292043a258c4b10d09367e1d5841508dd367602583af00ed366e65b86431959027601a809c8f3b20a43ce4d938daa364a6ccc45d00ed365e3658d9509f60b743ed86690dc71c5c41686e29b2b1b2c3bd87830e2e1c5441687e309f213ec33385cd0dc5364e31b832d0e093646170867509f90b56369860b0d361bb2169c2d305aa01da6c7c68f0d9a1aa423a8d8f0dc620b438b877b102a0b6c2ed86769b1f172c2e7867705b6363640c88250efd362e07881149b1301ac27547ad8f5a177c38a88029b0f18e42194d85907a1dea6b5cd6b0a85360e389883e9b030efc1ed477d8d9a1df43c187130e2a20fc3f186f90baa13ea6b0c6031ac135fe366831b0c4607b437f8d7d9aca0b7a6bdc477021212326bcc60f0a0935de12f82929aeb1cf440e872a9ae71b3431083c30df219b427b4d71859a0a3a6b7c3b30d8135b613286849ad7354c3f54d6986460bba377c6d30ddd359e348860106121b726b2c83f1ac720c43be4d61812e08226afc25305b5357613281f505dd356e1da85c69ab31b343ed87dd0e2e1c4c416883f0db6172437c4d578e4e20a43da47ff90621ffa6aac6cf08ee13da6a9c83d1075354631981b70b2d) (q (ReplayFast.packedGroup 6 0x1e443db4f318fda1fac3898d531b82172437c4f2f9aa613dc796c5d50df13cae2cc86c09e5316641b985909e4f37c427c4f259b961b72791c19703493c86084830b091e1b7478fc7c5106d3c761ac838a9dd714047754f1b9bd213da78cc30b0db93c5e3478eda9e2b0d9c3c780589e27182c34d86ea9e23022c2164f0f903a3c3635987c9103d3c2e3e085990d6535be2df8d6e9ddb182c7764f09810e02ca783c6951d0e0eec3624f058e262082781c1e10b8d3c0624e87cd0fbd3bfe0a481129dfb07d41774efb810e02ea77cc0f5022532de65b8caf0d6232723b3c71b0ece090277bc83f1bd22e3a6c8cd911a9d3bd66dd86dc9de7180436e4ef1839a070440a46db9bd21c4c36d4eef823a1ce43884eed8d3615da775c60f0dd53ba604380b49dcf03e40ae4ee588a20f2c2144ee38d56210c7718840848b091c12280769dc71fec3e68805093a3b862cc84c30d910cb61968edf8c6e1c2276ec5050dd53b6e2ff8dc09db336ec36f4ed786220b5276ac6891d8f17fc7638ed39b763702768c0d901713b3e30786ec9d9b13342a14ecb81c60622764c4ab09e13b1e23e8ec5878213da75bc6350a561c0a743c6950d8539ee1e184f69cdf1e6c3ef4e699be23552733c68b099a1aca72cc3c109f5090e38d87670485395e26586b29c8307b41714e3f83be171a717c6350e0538963e6849c9b7b035c05c4dab83ca1fa2215c5eb0855364667f86b11a8d35ce1ac838e9abf131c3594b8f878235523d4c6cf0f512cde0218e6684231894108483d8d9e36f2276c6cb09d9022e022808a906309a472b47cf8ad61f3a415c6cb1cdd20a61e08d90904b2c9c71f41638da2058a36dc6cb0db5086e11c821a904700e46d5481d8d56389240dc5211ae520562b58eb6902305d45c7480f8da2357a403c03f166d20162b58e689007077472c480184ca39ea3fbc6cd1d0d1fd63688e408b0b1b3c71742df8da20b7a0d0c56b0b0900c601881a086d300cc1b4436780660d9a1b5c03306d502660168098823b00fc08e411f807e047a08dc03f0235042e017810a814b00f405240a9807a02a2055c03d015506ae02081aa835301040d4437b80860dea1bec04306f90de602183788703010c1c0437f80860dfa37ec6cd0df9161e2b585868f7f20c43df47a5907a1e923e4c83d0fed1ee641e87c88f33201c3cc4757900e1d5a3a8c8070ea11cb6403872c8f43201c3dc479f900e1e82387c81d0e1d1e5e40e87968eab20743aa473d903a1cf23c8c81d0f3d1dc63c887708ebf1e443af47498f221d223e2c7f50f891d1e3fa87468fd3204440047d99022203a3e0c82510451dae412876a8f3720943e0478f8f1e1e6a3ddc78f0fb11e9e3c787ba8f471e3c3d147678fd21d9a3acc7e90eb11c36415870c8f2b20ac3ca470b90521c2a3c3c8290f0d1d4e41487528cef206c33b47a5902a19da2efc8050bbd1c8e40185de87931e9c1e447218f4a0f2202cc72300b11c6e39080588e331c6c02c47118e320162008c71100211c3e38780108e1b1c340084d7d8636188c366815b03da35f23eec83f10621f7427f4df98d9a37e216dc6d105b50b8e36882e285bb1b4416e42e18da20b82380c6cd0e0113ee36784fa89ff1b3c27f44f78d9e13da27cc6cf09f113f636784fc9d6b011475a4e758daa39d2714c0451c513a7e2298e9e908f18244234e238da6388a708c6d51c210a560e882949d87037404e4ddd8da637726efc6211bbd36d636b8db483fb012c0fe4da1806e36826d2c0371b493b06040809c837301240dc438f80960e3a1c6c04b07190e2e025838a8723012c1c847078daa1c1a382c6d50e091c0e36a87028e131b5438442f78dae0bda050c0350141045601b8114822300dc08840b7808a02da05dc0450175362e01b8d8a824f011c09340b9808a02e2059c045016502d602280b4813f00d404f40a3806a028a089c0370225045e01b8116834b00e40d2437180760dc2177c6d705dd0bc636b82f085eb1b5c17a4d678d96359a379c6d30de51bc636986f08ddb1b4c37646eb8da61baa209c04508252b363658acc967f1b2c59f4e718c0a39c2385c70b0021399e06883971ccd022e0598089011617d275fc38f06c21a1275ec1fb03f21a1475dc483090a00aa75ccca11a0e15046854eb78c36161a209c0d908263ad604580b49d6707d419782309ce706dc7394acd8d9e1b445664eb18d2e16e43604eaf93ba14544e94b3f8d9e1b3459f4ead8c5616bc71a4cd3809612fa597c6a70d522cba5efcbdf042a334a6b7c6971ade15da755cc7102d22e9a754cc2302ce31ca753c4bb1d4b19ec3624e6589ca3992751c16702e62e52750c14502861b1274fc62b079610ba72bcb27004a03e40dc82aa9c5b006400d815e908f18ac229865c88b718ac22d865c8f0b1e143c888468dc71b2c371482f807639c22a4c5491c5a20ba455ce57117e0c244554db98d9636e23bdc1351b6d1c5e38b877a9d3b19ec25486c48dbb1b2c36e4e9b8eda1d76408875c9d3319f43614e97998230a413b8cf29d2b0f0c6aa4e938c56115c21846df8d961b7a6afc1ed1abd39ce2d78e729d233064747cba502da31aa746c62b08ae1972745c5af1d13189c32c4e8788fa147c27c4db98dba20ee6dc883a8f6720443d94c618a3e1be25cdcb8f173605b46304b8f82ce05cc5c746e38dc6) (ReplayFast.packedGroup 6 0x163c75f404d80822f4c150804d05362f6a026c2ad009a2f340a0804117a6010c5f28b4b053e1634093804f896a1a12026c04117a6010c5f28b4b009a12d4819404d97de40c40208bd300862f94026804f00a20d842c78bf905362f6c35882b90eea43463a6818286c301045e9804317ca2d2c1b082a105361634093436180e60d841c7503180822f4c0218be51696150429e8bed17ee0eac818836186c240ca867c19303490bbe13581f905dd43362bf81db0aed432e06a8f089c0718a470150c98cbe0d1c36450c785a601dc2e286c89e5b11dc2908f2ca18b0f2c2298f42a1870c4437650c18c4e16bc32b4f9b8c0e0c4c7cd50bf8d5211f479b50bd9e4a1be2330ce430cbf19842f0865e903b15ac40e50bb8c523ec285cc141024d42de6dd8d66a16b37046dd8e7a8fb71f6c73d50b38d4a132c782cdc11e0a1aca858c1a10d660dcc26184b8a15f0dcc21a84289e1f185c2b5859b1e1d1c2631a8708a15b1f2441650ab864e1c1a854c389097131863548c609e9b17e47a650a7862235a2852c32b1c75428e42087c10d6542860dc82a2a13f1ad43e0880ca13b16a43138656a13740246e7509989ba1b1284bc35d06e20d6425c50959cf637c441b86e0a12736ec27c509186561c12847c2ad09861b12846c3770f9d422e36a9038a11318542fd84430c89421e0f482daa10b183c7c850838b3208dc3235081859a1b22409c75f102541fe18286e0a0fb1a4417f86dca0f71d8437c4f898dae3e2283cc68f1b8141de83a8145024e12a414e9072a0eb03ec07e90738d761a12090c025003e04848065071843206a27f3c38f07160d7c7f3506f81fa03ec342506d80fe034c04e506b8c6608b2834c145095e049a833c48707ff03ac08543f987fe17941fc506587ea0f942fa5063828e0442830c3711b4f18346d3505f805a032c388505d8bce17cc1fe4651829a035470f464d877211c4328864d0be941263029048a0b71e8c3a14431890e0d5c1b3442b885610c282cc62f0e11415e2a08d46a0ab0394238505387da11c2828c0df08dd003608d800d0351413e1d78390a09b17842f583fca0971e3c39b4d4f8c86353a824c6bf0b8d1a667fe811109e61a6407a50218bf24082823c39b0e39411612e82a2a08718cc0db8592a0830f841f785f4a07f126408e503da0361eda81dc0ff0d0940e612e8684a06f03cc0885035852e1a12819c29f0d0940c620a84b7071540be040809ea05b02340af502b84d200aa054c07901514046808872aa05301fc06980b48df7354c6c286faa04f19ac33990259b9e408e6b282daa043375c6e0501f9c023f9a80ec12d202603bc395901b8e7a047270fc03b1c3d003e70e80590e7e1e8c08e800f06f1406628f8f4ea02f1e9440f50158cde0b6a64bc0c30182325a809c07b014d2f1e06780c5178d404639e811aa01f11f423a8b1495372a2454d869316452a26345868d1511403675d84ba9e431a44790500b8d0612ea6b9c3a91ae540263e08840a00f008c04e42438392090a802c3730945400e18690018c021b827ffc6d71ad93ff60a581169ff7053c275806f03113fe66e586e09fef025c0bf4ff5898a04247f9c47509193fc606d80a29fdf035405c4fed8c623fae0da85969fd31ccc39d4fe78c6217d27f2c08102bd3f8e043815e9fc3034c0514fdf836e20927eec6230e013f6e13282a49fb30c447ea4fd78d121b7a7eac26506460bc27e9c30d1fa31a3c7794faf84ca0cc47d78fb09f9f17b43824fcd84ca0cc417843dd87820f727e5c109091d3f1670e8fc49f9338243a24fc78d421bf27e2c7d709ad3f0e75e82ee9f831aa437e4fbf836e0aaa7dec5ff0dc13eee07c81269f7320c40dc802102bd3ede33685d509ed3ed637f86fd0b923ece3318dc09f630cc43824faf8bda0bda7d6c2f9033609fa7d5c10902f93ea603581109c6b18c471a4fa78dfa175c33782e29f4b0bfc4074fa38c461bfa7d0c323057a0c3c1a64f9f85920d327cec68f0dbd3e6e34e86ec9ebb0c9c1888f5d1ebe1bb27ccc2c91f2f1a543624f958d4620627c9c0e103113e4634e83150dd93e3e13381b89f1b173c1704a0d8bfe28327c5c47709f12a0653d843715013e2612f8ebd1b693e1e17486849f0b38042fa4f83891a1efe3df883e9f0313747b94f438c623d0a7bfc60d1efb1a7c2bb4f7b8bb213da7bcc6011b81298e3118a6282c7056c0b14f71864a3dc278cc6911e313dde3118a48893f131c24f4f75898e12227b9c699059a1b126acc6911ab2378a506c601141936ae3128daa9ee307d479e4f6f86163db634886de9ed71e944164f698e3a1caa7b3c07500e213ca76dc6891db535c634c8d7095333d9c54c82fd15b13d9e185830514e13d961e5852e9ec701b403881889ec316642bc4f5f8bc21c127aec67d0e0a17b41774f5b84be0a3a7acc2e702c13d5e39987189eab1a3c76d8dbb171d3d4e12982e09ea307a416f4e478c7217d2138c79b0f82206424682710d6d112e1d281cd1c8e112a7a7c6a10d123cda7a6c83f1e971c4c6e04f49811202ea7a3c08301393d1623b8f2c9e870e242144f418c6219ec1c485910d7612e279fcf310a893cf61878db49e771a141aec35d06e11c0e31787029e7316642c84efd864a3bf279bcd5909ee17342ea8dc11b961be279ac69310313cb634786db1ab213dc41f8f2c9e67))) (q (q (ReplayFast.packedGroup 6 0x1fa471b87e110513c6e630847d0a3e3c6c41f51e9975a31e48f3c081014147960db91bf05560a8c0138143024d478e0db90430546166415686b4a10718cc11690830b2536d60fa8db4a3bf14a41964d9988c63662588cabd02b62c42718c633208606dc2cc8e30a3af20b42eb91dea37f354482183af071546d6010802502bd0b8e366862303da0c6c3f487810fc20b8c33a84fca13f427c323475f8ebe20e2792cf251b9d397e2338e5ea35741f47198fa4a10f094c17d9086a2ff077c8df501b8256406a7e1c6d71f851ea61e087a8801f0e6400740038086000a84ac51321293af636b8ebc907b0f0441e51658c1a475a895c06b206d0a7e1cc829ea22f0e8c8d551118d424592090c0650241409e2e890268437186410d4823839e208a72ac0471ca943a60629110a07f04c481f40b781ae02da328c1e10ca110c61cc8430a0cf04c483350498776412286cc3af23690c4e189917e827f04fc895509d8766445a822c2c32089207630e881c9de3181484e40a9817e02a264bc0c5192d2f1e0688bc6941b1a9c77848158bf22832403c6a71029201609588068ecb1a9c40242418186090486c87649e3b051c81b404d807a0132069c0d321d119e61d48f1c84c7178c33c426184c609828f0ce3710721b7a8efcd8505b547760ad84faa3b744fc2c851d98a4213ea8ebc5a9213a0f9c2bb51d59c7a0b828e9cd830e0147462e485cf2049473e2dc91cd8d2e394a8e5c3ed0cb947261dd84f29c4335440db8e208fc707743f151c783ae069214fc13106ae12641b5829f09ad0a1e0a48286a2b345641b851c58746034438851c381be028a8e0c3ab082a0e428dfce430b8d0a1e143911ea37b18e405951bb8c723c22007c0430932003c001800121c946e601f81310e393df67be81a4a36f1a5c2bc51b58b1e0e32055c409015546ce06c841d1dd146c62f2842ea35f137425f51ad8c7210b28d5c53b081211228d4c0dd1d81469e06b8f089aaf355c224429580420a5488a51a58bda17cc21951a381be0fb4817435b86b60dc2046c08f011a17d28d0c3d5227d467e07281df0caa093a8cec0e308e10986130802aa33712ac29751998c560f2c8cbc6090be90f662ff83c107b139560a08e54a32b18241e58e9f2327089c8c8c0d70115463e6ea864aa31b1a54775518b897e3a7425c5189939226ac28e89d4a1a303048685011a02603bc80842338e4e1ce40538007023508ae11985ed0455461e2b586130ff946162d59042a30714a4295899ca303182c378517f9b6a1a742f386f29ae3097c1878d70a2fb16bc364517b86561c1a8bcc32b1ce945de30683fca2eb09941919166a2e703547745171857a36ca8b7c67d054945b617e82dca2d7036c7604f0f8d56131c78751698cf639728b3c2c90549459634490bca25b0e741ab84052259458e25b8126a2c338743eb84d886bf10ac6b9913f06be18c4217515f86e244fc1ad8428a2bb18142bc515ba26e046a81dc101207545663068578a2af06340d4515580660e7470e5153875a01da888c07b2221454621290289ed33da480950ed81be43b287fc27721fd453e0a784f2a29b09b4085514b829e44328a4c2690d09451e00f809c95f72bec0c1514581b60fc404f514381b6027a8a0c0db013944fe1ac83a906e144f62968708a277078403b5139825e073408d82b9226f1de43a0513580f202fc05351338b72181432c5131a0de049a897c3ad071544b624d8378a25703c409351299aea404a893c8a7114601da892c0f321f9411e0219046a247005400d8076a243004c00c8076a2334464088511f81ea044288ec397080a112288dc06b00de13ca88ccdb101e9445e1f883709b430a146d05115810602142fa5113895a443a80dc0eb2035433e0e790cea223101c053510f828a3eea886c03501b601da885c52d1c5d39f63028e7c844f088411385f4841701c4039858f0b8d080e10185cf041544262a78188a20f05142568126a20b1c6c881c7790565440625980fd024d43fe0e382b2a1fb052c0884d8980de362287dc1e103b215e25f0c4251dd1000e3cf8e1d00060de25bec0cd17c102de11181b9004202da143c287206120464088b7d02d62e0280ec0c120391f6e23b87da86f71e741bd50f9825603ac08d50f781a601fc05950f5803e0442879c14b09e543c614782a521df04fc0788110a1db0fb404f50eb8032016c04f50e980fe02da873c151075a13ca872c73f0239438e0a38116a1c31d1c3c150df823a1f4426a50dd81e6045286dc0bf1c39436639380a4a1af04b408e50d585c2177427e50d39cde1232829c15b0a2211f427c50318292045a799c3b101be0fa4238478586361e144074ebf81be414a5f0c71d21a12f6e06f846a979f148c4d04bc38fca38dc16e4907878613ea465c0e508dd231630a86a11b9d1e6628f85151585013601f804d17851c7e38f84d48aeb3ccc22440518bc2179c118404d809a1a7c028456f828a12bc1b0c3ad09dd0146026804317ca01445f78145095e0eb434b84ee80a3362c5e0804117a60a6c5ed804d06c2121c0288be086c3231413b8bcf0ae21a5c5fc86b1120d01466c58bc1009a1a5c2b7805117f10a7e3cc87d680a301340208bd305362f6c35889071196121c13b8be10aea2f3a026c04117a6010c5f28b4b009a051425783ad09de011c14f829b0d86) (ReplayFast.packedGroup 6 0x288c383850f09f20b5417c89670cef056c23b86cf021219da97fc14703114bf6511831504ba1a7415e90f0a5f74bd45115225860207a42fe9224a5f3094c80bc68b08ea405a97bc4ad054949ee23a927a984b02048a14ad78d5a13a45118a9715ae289c5968109060e3f6418884c721ba3092145c32305154bd618a82d4a1c314147894e138492384a0bed0e102f94bce35292eaa5e3094c3509024a5df059c61c50258636188c0f69024a5db02340ae52eb8d1611d426392e98f4a39327c1c4770d16131c7c18c60a5cf20643ef84f69cdf123473784f6a5cb17cc11852e38c0e1bc2970c25d057a0a8a917d22f2499497e3cd925ea5bf1d2c0c146598b52196296ec18106a11fd618187f51fa118961e18624a5b71c1438386350a5d363623b81090d16094c0ad82fd0cee13f42ee85d91b1a0b8296cc2490455389671288409447288c4ee52d78c024b563119110a5a7042485b52cf8c0a15da965c1b105454a8e3009110a16f20cc3cd848c9f631a2c26982b10d6d288e7d8832314452d3628f89be94473ec4511868b0a0e272c23b89df0d422d327e6c61b0b112d3613286cb051624d44b38fd3021220b495182a5054643bc8678b4d1842306c13787a49f63141c4be81611396056c6474aff86364ae2511ca2313b929fe6ae82ef03710a2e132830f057a45c415190ef0515288e53f833114461c1c2978a938c6a3ec2511ca7f06623f3438383311cea44f4345850f259e2cd45498aff144642dc74a4fcd86620c3c8b88f3d1f9a0494816529d9da63a5253fc32b14fd439e25d90e70981490e12981ed05c119de129868b0fbe1f946f8879b0ed638dc246827b05c21abc2ed867694ff277453f897c959b056c7c54a7f959a39d494e868b25a620b4704913d248641642878a7f1395490e89e868b25a620b4965894f13b217e492189caa59744f434592d3105a382496589caa5a737048f085f915a5478618286de9e531a9426384750f9a1f0424e8f291abd41f617f91e09ed7094c7b5907ca48707b44d0924313ad4b466dd8f8aa59f17e44e58dc1105a382453f40b783a202da966c0d501694b2e196850f14fd4b2607081d1049d29fe74a89a094f329fc53c502b84ce40aa963cd0b1a261ac46794a7f952610e453f4e338c0e1baa3face330fe90a4e01c803705254b1677b86fca3b7189c8ed4de79bce2e3a8c0c50523014b0e2d48e34a3b716a48ed8576a58330f46a284871a414afe2908e94a57b323c0b38c3ca577147c7a252b98c46373a93cc45324f24a625e7cbcf137d4ade34d8ffea56b18542fc8f24a04f176c81352b3821230f2958c615222147868f0880ea55f277c4e58521134138363168e0ca55b342c68184871851026603c80bf01314aae1d984f2a48715ac1e19242a32b465442352a98daa18dc70652a78d3615fa952ccfd254740c461e52a1996630f40b98bb8a53f0bac2fa529d8d5a13a416b8507139605844df815b098e321a94dc5a90cb54a66304845320754a5e4d0852d137d4a5622983cb07f54a4e0d38586a1ab37a46b190d4a52302340b24b8d82f22e32947c62f0b21405e35290171abd4a363ec87f0a5171a6c944c60b0afd4a1e01d80390afd4a1606a808aa507144c74a522d88ea48b224fc475093d4a060d8822ca4ff15ac30e83c30fd1040e0928485020549f62d490429f2b15ac7ca527b898e357c933d267091149e6836842ca4ef44540505225a44a0b8293ac15b09f949ce3188590a4e31a3c3658475246142062cc9080a107024c10341b38366420a937c60d07f549b634b91eaa4d7042446752698c7210ba933c59906ca15da932c51d1d29189631287e8a4c710140d0526182b648aa92fc167091949762cc9042a4b701240258596a4b306a43ab873ea437184c90d52578bfe0f041ed5255832606e22c3c6130b361a8c2c352538c1a15da928c02f0066123a927c7b70f2e0da2926c59b0d461ad2925c60d0af5086e0d3821aa493185c32352318ad648c2923c0f5022949163e286768517208c14552438c3a1ff21b6c02906da47aa6afc68b1abd490627e85dd05bd482634592089eeb11d47ba52358c2e48d291fc5dd05c148f60db82a2a477056c90c52399c12361486a4c3387ae30ca6afc6a51abd48de409864a9f9348647e4817ca46b10e4322523382b62752918c6ab103148be0d382ad054548b6263848ca45711dc1e184fca45314ac38443f387960fca24fc6a5093d489e1da8370a0770f2c1fe4165a0760592912c6730fd1488e04b8603040d48866138bab02e6327a90fc179193d2cde2028b36a43b052481b44ff878613fa707c6171c1d486e2cd864687e7114421743e387c60fcc2fa521988ee485e1e084fca42b445404f521381ba028a908c5e10bd60fda907c6190c8d35761978d5ca3e747ac8f983709bcb008c6f2520da22a3b0a905c0590f4e11222bec5790afa0ea41ac860d06e1482635284c70d6d481e02583870055074e0e981b8a40b037c7604f118bda17cc7885203828a049a900c1b720d547fe81d815ea3fb11dc27e51fba27e15dc1d790cca3f308b47148234a3ef09ac8da82f6a19b43342e38576a3e747ac03a83b523e537d66fa81b8a3eb06e415451f3834a15e28f8c5fd040d47be3678477102d356e2bc8d5b0afd47b603881d302220a428f5c57f219a06922efc3c10bbe)) (q (ReplayFast.packedGroup 6 0x20dc0ad86dd0cd20b829cec60106061b729cdc26b03f20bda146c2650d3e0af4187828c9b8f18746e34f3788fa147c3548f36a3b30f0c8ec539983aa0aa29cbc693021209f29cac5ff1e31475e194822d048a048c16382a8a3a304941554b43a3a22d0c8eb86dca7271a7c01c8037052147b60e791eca7230cac8b8531787964c5a9c7d17913d54e3633a84f89caf1a9472b50b18d4642c29c5c30f02c1472e2f6860901063b0c8e55389a22a0272766c4351d994e1e821897ea70b261418d89569c37046470d5383935e147c4d6538184120324102537f81a2032c1035103a2061d02797ce091e5d4df62668156a6f70f0478d5379857a0d329bbc385085128e6310862314714dd68218a5a9ebb3d744a553738c461be29b8c15b0a2a378a6e5cdcb0dfd3fce2628ff2a6df0c6c37f536d8a16157a9b5c0dd205d4da60f287fea6cf0e248ed8f431fda049470053658a42269a80ac6ff0dfa175c80a536383da18926cbc3051b2d1d463a88776a5771aa495d53618516260a9afc6150dfd4b469689078a4c7498c322535d849e0d429adc32926a94d662fc9078a6af48646dd8f16a6ab19f491e456f9f7e15bc6a853538a3a42d241dc62303da0c6c182883b23c13f3602180411f994d4615e8350a69f0c3c178534d834e4b82786c6a31e1a201a9a5c62d0492196a9a4c6a30bf2166c78250ad8bf2161c8568dc0a68f188429086f8a3a7147c8e987f6a68b255c11c893c949f185c30c8a4ea68713747cc4f3f8d1e13343508f3e9dcf021c7735341875a0e3a769c5ff0cda198c7698ec4a67f0cac96d47a983ca1ea289dc3b922754cf630a8f1a907b180c04b883ca677146499cc6a91c294cde35086f8a1a74a0c084847721a5026e04d80e6a66b14547a25333870610aa998c53108510a3e34585f9051e357a997cd5f20123182006c73d0eaa0032996c07901494cae34a86eaa6531af425486849eaf33a460e848719c1329e6538caf090e30626d2c1471b4903b609b80ed1ead4c9e011802123e54c961e5845307ed0bd605091e703f60bd2991c01f00d6044a723c1f51c8d4c8623e851d1cf54c7e1cf83a307b1241e0ad8513120d4c6e304931aa52f0f043f44e0d8dae38328f0c68f23c1460e8c19296a43f05cc90f436d8c1a0db28fbc1f923ed445e06291168157031405550bf8a2a42fa090c05d02414a6e302929a9f9b1a9c7e652958c124a52328c0450ca13e463038f9084e31a34138531d9aea02926aac2fd060227fa32cc9bd24e227322e5c4770cb21b742e585cd10321f7c6aa531b88c2197298cd06d1ae64a522edc7df0fca206471b85db05c14c5e2298428959b0bec51946ef8a222b322c2cde90b091a7634e83150ddd4c5697a8a90a62711dc23a8b28a50f182c94353118b5215ea987c06b08d54c3630b843d0c894c2e3bf82e0a61327942cd89eaa60f0f0c95b5267a4ce399a982c5291c21383e2fd8e0ea60718ac2165301887a192a97ec4430bf6192a97dc6150c894a6e313929a9e633cc42a14f858c563e1286fc13121bd4bae21f840ca2db056c8b652b78da207a42fe87e8a4f7146c2a14a75888629d277bcef70e0141260f09048a4cb149c2af49fd86020bf44fe522d88ae384a873c46121cd360604b86031b013d5e7ab810aa42f166c40e51f182b6485a8edc389098139de31586091ced1fe630387f8a32b18842908700a14f188c85350e78c12384a86ac1711749429e3108a4ca11b118432f4f8388c215927bdc6150c4226927aec9471c6a25427a5c9751c6a25fa792c5f10461386e1b984a09af31a2c93d4c89860e1c5e0f2823924450b6e0f68301012e08e416d871723e12d0e8e88f2496030c5434e8f911af21bba569c15b13952b0e31385a90b2109ee08482fd04f52ab631591949447006c51141598c4e0562551d2070b2d29be345922c94470174089491980d6093a469c10918750d8e1c2836291a308045dc47b9829a06223ccc4f309791ae60ad84f88cef181c34d91da8cb320cc41688191c123dea0d9c1f303650a3e7a5882082b3181432c41578cee055c191897c82af055c76b8a2282af2c0448c86a1139619dc23b86cf14461a2c46888d315861e64263828f14de042424687bd0f8a38246a987b9104e49943fb84f7171e2b4470d8aad02b2055c2ec83c515462b4c975860f08a618ac12a86570e1a166439d86b90562046a147c9cb0cee288c12e869d057a0c54711828f15a6041430a8f829603246437a8a230d5a2c048538fd9062209948168125090a0a9415582c5058e439c53f85331c6a0e248e484bc965b166c0d04ad784723072568c6a11c29246633b89cb08ee288c48c92fd15ae3d748bc8ac30e0e38ec3828ad3098e143c56886110c6a166c8468aac9233288c58090a71eba07ec0fc891912363aec95b4b018cee25f2579c69d057a0c548784a8d8fee360c630467793961b3c35682d725f619dc274815b15e60cac5464af39396056c356867709d24bec16b86cf26022a3657986a11b1a2a34263851f02c214c46444af38d9e2cb454b86a51b1919de97d89cb0d9e2bcc195867695e74bec4e586cf260219de33b86a11b1a259a33bc15b08ee1b3c54b825305fa363486a86770d46202c915923b09f213f45a08b0115e6143c2e683bd0baa38d47a190c50b3210d43228b42a603272c0ad92fb08ee) (ReplayFast.packedGroup 6 0x121c2a1488390d6005434788e1253a236a438c8a3002a21ac9ac882d1aa64cec41a87d90bf2185429c888310e2166432284432242237c7158e0511c921c6451801510d64d644168d53267621c2487c01510d6242c7aa88de9107005429c86d9006a00ec44189058a0e0fe2441c8a3002a21ac9ac882d1aa64cec41a87d90bf210d497d859910e3005443588a310f221c499a8e350d4e220a475c4dd26aa1b1246ac2c90d91233608488c0918f39b414948b7852622dc473869711e922de149803b1ce120be304882e802b0054149869711ea23ac46388b71ee2233446a886a802b231c18882f3002a004c0af48c790d60a4c9438e6d118e233408488b7006e00d418b8b81012e1a5c47a88ea9203210c47fc7d925f523e634f82cd0d8523d601c803b0c1a15fa479c6150c8d235e303932a91ab00dc01a93b8919321fc85e48c7852639b446682f91aba235c17d88b6917f0a4c45186150c36245473989128527228c032806300ce01a443f8293105a354c715806700ca018c034887f1192228c44d8293105a354c9e28ad110661f0434486a1118e23e42cc86b30c0a49f447f88f3245a4df2149c89b1096180446486890dba0be46ae8293117d231e033806500c601a443f88a311921a843668ad10df21bf49e288f9120224742e8831911ea16640db8fdf1c0a4b8446a890d25f2231a47cc0390076410c48e86050af523a630a85f92179232645a806500c6019c034887f11361804482868f11461b3401a803b0652232436e8835105a1f646a98e2b123e410c2cc927d13d2185499c8e151c621914487866b03c6179c2f984351c0a1ff41fd88f9077e23a2464c2f906120a4c464489ba50e226a619c09702122e1a616c037006a00ec5c38c33185922fe6b386dd060622fa8c3c06500c6019c034887ea24700fc7774fdf9c4e09947028fde98cb14545684c1f8a36188485e4c0f8c0a15fa5cfcc13173e05b46324bc38bf21b82484cbc309f1236634785f92539233e0ad885a83ff180436583c124ae07fc8c348a39b26228c13682bd119d228e45188d9250e0c5a46ccd9311460a4c46c9123121200dc9358c2898032e04607816918012b3609c8c1e919f233c12e8acca2470be414988cf05f622e26fbc6a30b36399a451cdf7114542ce34490b280a3014470948f191e2244428d88eea243238c28a88e091e3145429088f091274df49a4487fa846143c196941700ee448c8908879282a449c28a852110fe2194449941f10b5224e4358e0511061a9c2b5889b0d9e11dc4499425111617e46e0883310320944129939310a9509612486051d19508ea0b8077250f1a6c943542184ba4e4e15e9392a83f057c71342938d3e097414948938d161a4c4498e6d10a9505e287832d282e449aa0ec049008a17cc2f58234a82f505ca0c541b90ea148c434541990d2148443e54178096354402280470a1e10ac6c383cb0bca505c2608d3906ba21f428a888108ae46bc866541790ea147c43e5415a24e21e428f8870a1b700b401e90daa827190c1d28766a8233ff434f911e9c3749cc70d82a4a81f0cac9d2540d88a23f82a05c35706f1496692c811aa813078470f4e498746112472484d4a80f03bc86f424180f20902a02c4010a364aba9fdc55527f5123e23a848ea80705047dd540181c64ffe0a78188a7fb036c0c453fb828e3b2a9f8c1c1056d43d687a809c8eef04bc9f882b90eae1dda9fcc3ed23854fde06d809d27eb007c83153f381aa062287fc4d526fa13623a8c13521fd00c615b875100614fc60e081a89cc30114024823495c3191c6ea93a0959b4e4c4674a9d9cc22b845668a9ca7df448c08853ed850a40c2519d3ed14660c1450553ed86020c3457053eba2420272730ce6106120c0c53953e184924f829f4c32904920d429f3c1d106a132fe13a8277197d4f961948350a7c70cc49d24f898d3e0a4c7c453e18c5a3aca9efcc2b183a085c5e053dd876e397c2794e45876e39128ecd1d9278933266648ced04022eea9edc5f91bd94f660ab89daa7af32cc69d853f1a954f566598d450a8234ea8d8c5e1236138ce7198bb891a300d401c8cc711a233aa9dbc3b522bd406681586848b8b11f480c45c38b86171403b4e33996605cc0b48c3d206e323a69cc67b276d34ae23685571c652fc669c8bf1080e34aa9e9c3771a594f46228842aa79f2fb42058d26a79b1a249a453cb9a7e34c42038bf6a79318d41e58432a78f2ecc642816d18694f163109336a78718bc92d53c187863c6a9dfc3ad076e10a29dec5af0b214da63009368a777009c1c553b9812e04245c553b7808e012c26053b584ce1a129d8c32b27614ece083871ca763143c38353af844e022a9d6c495093231728a9c04b22a54eae4e8851513e14d3e12f934ea2db144427c4fe384a645b27a8c3011ea1398e07c8fe29b8f398c6e353a982863eea84ac6cf212a19c431253a7860607a418d8f8d8c4636e2734c7830b9a39a278ccf8d1e3147a618a91e883bb077412753a58a521c1a8ecc83f1bd247622ebc5d70e0113fe23e84fea4d30f2c93452378bf6186411c9237244505f6129810902fa0b829d1c2370455371e3558dc6a0471a9c3804f3588ee3cd27a9c2fd02b63d4a371c6e305c136e66dc93a30cd2408a9d1cdcf0cc636e2579c32b15e54e862fc86dca73f0c0c30081e90f06)))) (q (q (q (ReplayFast.packedGroup 6 0xf3600983cc9b3b004c6ce402b802600aa03bc01300ed0b4e00982d29c1f1b5c0b04e0b8c462df26e9c32302b936e676c84f89b2f372c9d0462f8c6e18bc0dc4d8d80260edc71c411b825e046a6bbc15b1b2d172e36585ca92171a7c48540638746018a68dc6cf1e691dde0e087769913097c7c44c2d8d964da25c0c615265d2df635491d296f31b3c9b14b138d1e4a7247ec62b11f923ee2f888fa95e71a7c8f64ad78cfe22aa542c6d71c8d293e37a9404924705040c449218282442248fc68b1ee9247634490ac84f71a4c13d48bd81b222f248dc395281516c61e985b0922f0cbc7ef41bd837a455a48ac25d15e50d8e2418362922718545274269817e4cb2081c2690205244634f8f5a921f00fc62e490d8da24892485c25d21e12416046815e91fb0f2c93c48fb8bce3c4247ac61725d509ee129827a91e31a4483e48ef8d9e3632312c6cf0c49003e098800e91db0a2486748eb83922df2473d1012065239609580eb0936230487240638a76018a46ec6931fe9229e022804b11ba10ac29888a7008a012c46e88e30856143c472886110fa239c44f8ed311d5239e02e804b11cd23ae6e98e2b0df2221c308925a91cb23740258045079610b431888e3114e2204030805d0096011c43e888710da1a9c99a88e5113d239e023806111c91e6634a805d0096011c030879891cb4cac37587998cf61e62471c5e10bca10b2470c67b0979237e09d81390d6d237629988dd2832012c02293cb10d1237602580451236245c47e85132795233e36b83cb08a6182431590c507123834467842c853b0a74342469982961a6246dc427084217d2148c69f05212346468937d13b613144e248d1936226b426589b68287050c8809034919f36f42139190919b004c2c68e0a8b6716cc74448c9882602e405a846f08d602243169196918f1004a0292af0a262752461c01322752306396879f014e002c1bc436b86ae0e541b548bf805a02fc38848bd883202d245cd2db0a6122de037806d0b8d1ec6352861706ee166c0d087b1081922d61548f8f054922ce344868f162522c63448691150922be29189bc9157052ca0848a988fa4d4a42dc5fd03ca08e41024855985205cc5d647e3826204bc67c4649826204722d8c1f701620242248cceb24262ee2245c4910cce122a0efc7831c6e37c441c84fd0b9a1b82034c32f0c5a07d41164067802601dc3f181df0d85019630285b9236d018e09b849721fe00ee3e8880480731a3c77a91fc802f16c432b4013a842004c0318017007200ec7af857a802f004c0318e3b00ca005c01d806700d2171c38285e124d9018e1958012802b1664324401380262154032892100c623ec45788350fb222ac0098015117a166442d88ed1152383a455d2870026248c3488015117a18644559020915f004c0328921250e248c42a88ad8d22370a031c0131146018a455c013002a22f4454c2391171228e717852b0a5a4cfa44dc43d06ee349a032d1790026018e032806300ce01a4893488b8d3e422a2efc6cf0bbd21e6303865c90d70bf4376485182da31c2425c69f1aed004e009889a8ddb094c812428d84a61a8417e9024806f181c34a86ec802700544288037051a004c30a884b047240842cc885b807200ec925482f85fe0fea146c68711e900de009885b11460a3431d801500c600dc033882f10d622b412788cd15ad20be417885a90d7004c42d88a3051a3c5c41a875d10d622a40f28239061a488a435c01310b6228c1468f17106a1d74644884a851b00e446e828d118622c46b3875f1911216e00a8851002617e442d830507f521960848a6e87f70c6c1fd40358d5200d242fc62727790fee0f68f8c85270c0c6dc4013802621aa01ac5190df1004e01d888b1ce200d400986a10d4e247c3028292806b00d401d883f0e263c5c42f929507f5217ea1088c11ace22b21fdc8450e2a20fc38994210d1e00d401d86091f3a0be44558d690be60fec21a84611ef24f6445a84cd24f622ba009c0350076004c42f929510ca3cb443c4013802a004c95c885080273c5c41a875d284200540318037006a004c451885501660424185884b03ca025c911821716f1228e00a885091070c6c7d2482f806e00e434f830f1aed0a4e01c803b26210056463884b105e0a4c451885511061aa435380151222242c4598912802b00546b3882d1c1221ac032806300ce01a443f8f8b02aa389c467488391060f5445b80150c022154184886b0d1e228c032806300ce01a430a88c89107220c8c3882f002a21ac14988a31e8a4aec3538f5511c6237c47288b386520b244754883a30e238445f829305920ca44178911002a21ac4518f17105a354c71586f912261aa49aa9099121521c67a68e14905f005436c88a30a7221c44418515122a22cc4178502910721c4451801510d600d401d888311a24a5448a92bb266a24343538e0513c1234644188711146005429c86d910d60a4c28188b325764cd47aa890f0d4e239c75688e4916721c448a824911a222ca441c0150a721b6403180691106140c46d846b11e234ea46dc883002a21ac4778f5511b523c64388437116d220e43883d5116d20be417829290e3005429c86d900c600d401d80690c7621c4237890500c601a431d853910e211bc45188f1002a21ac9ac88370e2a17e436c803b0a06220c61684431a36) (ReplayFast.packedGroup 6 0x432258dc1ed06360b7a582c25d05860a42581c311159314149714ab383ca48da11ac63303ea0cbc0db8e27122e47e4043823494e33d3499d4a699e5e20b2532c5a9259d298e30d861514c50a0e14181a494b703545f047d1826213643e8864894b314540ad825305fa47743be923e94af1a8428a86f8949b10e43d84a4b87824cf2225c0cf0d6e1acc46f844a948f185c21e908a948717542e892e694731a5c34249fd8d421a9c4f1832313fa1a9c52186a113c628e44e681550d4e19b401b8fa513ad290e35486a7138100de01b85151e4d28e635086a90d4e278c1328319164e28e434a89c1062239b251ec6630cda36e251cc6f706321a8435486a713c627f40aa8265164e27944e08a3912d20c3c6444a39926e359c4168e0913663e2c4e649fd90020994713939b05ee4d3c0dc85e7219e07548db49098dc21b7c2e486631c2d1bf628a80370dfa1bfc6f88fb6801b1f843f28e37121900260e59412800f06fc006872b014a001c00492588cef0c6c7ee40378a2a211437e8515108a00dc37f45d78b561a5c36142dd83ee3bd201bc5150bae21147d3935f05ba00dc4f086210d5228e22ebc515108a4d7c16e80370c46254a16ec845106e14547da40378a2a21146fc85d705ba00dc28a88451f4e2c0c7398a568baf175c33b82dd006e211428a89090b5e3f049ba49098cee00dc28a8845165e1bf233bc2dd006e14544228fa71d5a27922ebc515108a3e8a16ec0370a2a21147e38837121100de01b8f1283f3056c7a840378cee28f434a81f90a2a21149af803705ba175c30790c31579175e29c850485bb28f429c8515108a4d7c33b803705ba2c044fe42dd8a2a056c422878305b900de4228fa70f0600dc17c8311148625fc58382dd85ba19d42eb4a43806e181c5324a418cea0b7251ec1f90a2a21147e389b692131bf435489088cef14544228fc10a2a21147e38677106e24267d38df90dfa1bfc33185c90c46370452046778a2a21149af88371212290c6fc86fd0dfe198c2e486231b8228f433b8b051c0a2cc2521c515108a3f0251eca67149a3ab452d49098a2a211437f8845106e14542e489091f661bf2484c515108a3e9c58d81f98a7207e428346778c4616bc9ba8ead1ce6429a0fcc8450a2a1bf437f86230d5237e451e81f912124d7c7e380370cee14547e38fa713c519de33b815b14b129065348b48947b145442286fd108a1aa428a935f1f4e27846fc86ff0c46254c51cc9c31c0a2692467c311062a29c20fcca39106e0be47ce8515108a4d7c7e38fa70f06405437e86ff0d5207e4564897f147a39cc52041f98c461844200851526be3f1c7d3853913c2496c46786d70a0a2acc28383cb0dd207e42fa48cf919e28fa51cc83705f23e744228a390a2a3e9c9af89e11566290a51cc83705f23e7448481550a2a21147e38fa70f0640546fc86ff0c462ccc51c8a4b1c4e291a525c6e90a2a3f1c5598a65149528e64bf8ab11ce628e2599c5390a0d2c1e0ad897e921314e4484850694af429c37f4a439bf23ddc37f490994861454484831114ad2b2629c83110a0d2ace8c2851526be3f1c4f485151f8e14e41068df90dfa1aa453486e722ca141252bc8451f8e3e9c4bf935f1bf21bf437f86a9147a233c7398a56948338145634a3d8c4628e451e8a411d5a28fa532c5af1d160d047434a43921214544228fc714ca14547e3935f1bf21bf437f86a90b92188c872867714b22b245218e051565296652c8a41006e28fa52cc8cf006e295e5638e051561233e5578e05158919de30886230a72141c6ae8677149200dc52546778dae496c33b860f1b5207e401b845314b2233c32e41f983f207ec36b89e914ae1a547328d6c8cef19dc4f48a570b5638d2534cb3314d238145834a658a2a21147d389090a722994811861513c200dc28350e58a2a4b42811c5150dfd299628a88451f4614545328fa78c36408a532c97f1aba2992484c515108a1e0c7d38515108a1bfa2ebc90905be19bc2eb508f8f7a1da4349810904f6423c24650c7827a4412862ce9f21ee4a62326c50f22f61932856c105055a107a326c5150c9a279a84cc4cd24cd35d60e792548c9b4264856820d0a2a144429c850f036a27221e9cd75226906d6318925b1bf60e2471a81b51e6a19fc73283d31e8610cc06c8089011618343264f359c6a37ec0ea81b5071218c492d8f350972476c09281451c02004c21950ad8a2a14444f3909912b238144e450998a2614544d5508b8a864a34322507d891a3e2c29e817aa05708e4907501f8d9e4a5a7d4c0a10146007c7d44ff98bf23fe499d4f1f89863e62758c4dd1d613a6e3478e9b1e3e370a80cc08102b940361d8846c9feb180c1ee4fdf81ba093a7e1c5b91cf93e9626e8f8f8d2e39727c6c67505c13a6e23b925084fb09f474d82089f131b846dd93209c8b00b401985ff07b9368e097811b226e368a009c0131c893e1600993dc8b87004c2e14f758026454a7afc01320313d6e00991d69e6b004c9b3466180261982788c0131f092a8e0098aa29deb004c8154ed98026481a6ccc0131b31397e0098e5e9cab004c72a426180260982769c01322fd3af600990c69d77004c80f4e8980264032736c0131f8539960098eba848b004c1224e5b80263af2723c0131cc9390e0098e5a9007004c4014e398026390a700c0131c01)) (q (ReplayFast.packedGroup 6 0x13ac0a78071239e36240d8824f06a20c640a282d5062a3ff426187c306221ab416d81610a62243c10f89ff14e648cc51b823918dd087e6b58ced187e32d467f8447088a07240178b4483633e641648f07002a13ac0a2814f0d2a0174369832906a20aa43058f13043e06c411288cd0a09082616a831512c21f0c164801505aa0c4417c8791156e280456086a90bfa18542eb897f0ede2ae4525847d0a3e2a7c8c683cb15764cec78d8f2f151a3b8c2ee875b0fd620241b987a5086a08242cc902b147618e499842098d923734261819b0a8a05a410447a58a863b8432247918f8600543c88a11142e1f2c509479184a61f0c164801505aa0be40f48791161e175c58e856b0c262c54807815b1cda1e923c8c2c9002a0b5417c87910bae2c342b586a7161218540f4825302b639b41708ae30f0646346f88a5916151e4616a82f904a607a43c889ae8f87473c4da87c3239e0b5418a896a8f871f0c34a91cf002a0b5418a82f91f323ff47d38b2513da1db6084869304a61b4423a86a90eda423a3e1c2c9239e2b6c2eb8f990986473c16a8311002a2b143548abd08ea233c34981090d9a25fc2b587ef04a21a5472985991f32130c16486d3091a1f0c3fd8807034e0a9c83b82a28fdf1a4c97447cb8c2a2f3a3e4c377102e1f2c6e247a585c22ba43c1918d1be245b458c479182b60b8471e87f68edf185455b8aab27822ae23b6cb4f0f491da60b38c3e8e7b321429f8c6a8e43056c4c046c1a466261a22cc6f50a22116450f45118a22145428c8a188a2328842888a1c89171504642447b9832302c0b48b8a88f32b4c4be42db9d7a2d344ef4091993a33ec2a08cf680fb2edc646816d1875005600a807d268626c203ed1cf002a26d416a82f9012221b403e82db012e0f5429c844315663e64164894909c2138c12283511fe206240718bb285b700544974091802a24bc8e782d50622005403e809112ee0c6418a8961136a26ec1298d9305b62522048c2d5002a0c44497897705aa005418a896105aa0cd47438599063201f400a91cf210e1e043ec8091211226d2048c2d500fa0c641298695066a1b1426e8015239e2c5c16d832914a101f623c807d002a262a03ec48b05aa0c4434a816108f60c5403e918d002a0be47cc8103012226c44d7815b0a2a35fc4a4466f81aa035c1a8466d879613de318842c8123138c27082c9065202441b6c04700920aa2048c329048a0d440c480d501b608ac1b681b1079a0244015448b802a122c88589ba8917463400a89b1002a473c4da82d505f2005423d825309ee364c24589ae89ef285c58a8af703d2056c8ea89068917266c0ad8617120e0f0c3f087e51c6e243417081ed13e911ee00a8d6d05a911e600a82d5062a25821edc1e90eda1da43b7875d1b0a1d1c91190871fee08dc18c92dc802b4d0c00a43c9812e17f40f483c12476056c1c0c7e10fca1eac3ae8e3707b6488c31e890c802b438416a8311231a00544be8015231a272c00a918d05aa0c5417c86951f4e259a0fcc04903aa01da00ac2c9002902b661f81671969005600a869505aa0c54056831105f2473c3698e870d8a1664261896b0bfa256c0f4896502c2056c5ad83c903f225c43c0910b070218944af43c982b617f428a8fa5148e35fc4b4895f1c0a25021c0cd93128107e60ad81e90d8a07e4170831904a225c46d68706802b1a5416a8315002a01f67fe93ed0d89005600a84f7239e273c084801509ee19bc05682d50d2a17f403e86c10d8a30e42cc82ad068609ec60c876d0a8223fa03ec2c909860b5417c80ad002a042430784f70cde18542fe8b4f04a607a434a86cd07aa124c3568e87184616643f7866d08f211ec2458d530f9236143fe8e1505c201f428d83c90e421de43c8873d02362ff42578c3107020de450680550571122e08487690f7a4e5c245819b06ca15fa3f7c61504a61b340848693211e12343d286fb0f861e6c18c86f70fb21fbc3238545046e4b72337c2d5062225ea27bc2c905aa0be408485150d2a3e9c23b86cd0d260c448e786c5098612343de8e091aa613dc2ec866f0f4a1a9c2eb897e8cdf19bc70a8980802b3ecc34a80ad05aa0c448e78693130e25ec4c08d93221617f44a189750c3208e421e90d32506130c3f086c10fb200527d9c60f0d2a0b5417c86d31f66364c7cc82c9065638ec38384ad094a0aa49da8df49f673e9c4ea40ad85aa0c4405689289f4712a415340ad9f460b5434a82f91f4e24ca048c1f7015a05840484fa784a611dc0ad9239211d3e9628a8be1107e38aa7d1c2d5062a249a475c13911d5123e23a9245091d35ae6b5935e949f14e45274a1b9d9e141222cc51f1435115622c845500ed3e362f285e1008a012c2194b4d969a272a7bbd0571a7d3c9e0378075049d324e6388c850c86324a736c3011cd92b6e76b8ada9d7b3af44ea851113913af628c851513793ab629f853d1a6d39862f385e11cc12f3e0ad8a8c8a2f2f3c4d589df0a2e27225e7cbcf0a3614644ce4a4f949e14544cf4e8ba21a00648a04e7380ea01c42754e6d83d2180c2ef4db989ee0f044b94d6d862225da68dc31b129132260ad8d1b26152f866b18de902b6477427c85dd1f192d262e6866709ed2cce34990d2966330f47fe8d44965f0c6c47845c3830e061459785c309ca15743304b2f830e061475e85c308ce) (ReplayFast.packedGroup 6 0x1af48928c66961706542fa46bd98ce2c2c35e8b411d81320e5de817318812c2e585854b0aa64a82585c4e90d7b319c0b08c671906020436a8b0b0d7a47fa585cc6722262c2a641cc830aa6152c2738e3296f703040638b7a9ad738ec9cc8c88992b05cc5d3400799322f346258007192909ae135802a997346a41a84c839ce642946339113197132060948352976732b45d981731869319e6338d6a978b320c5e28407190135ae6b58c6f8a9631ba5fcc64317f135ae27482c91ad5361e0b3817518f135fe4b78d6d924e0c0c4ad4d6b9ce6364c6c4863b049e3fec0d84d33879646b25e5c50718012ede5ce8c93176e059c5e54cff8a0e48422e5c68f0b95317e309861912a111ee23d8c5f1d1d33de0b6816f1759336e71d8c8898bf11ec0b38c5582e62e62627c12d0272313a52ccc5f189a190c62a48bf94b222fa66acce719aa33dc62a8b9117d9333e13b8a009723030c5c84cb985920cac6444c9786560d3a59dccb31a1e05ac6474b3996762ce464f4bbd974e2ef43218bb29913364c45a4c4198823072210c421275d31be2a98bfe988331043218c3498cf1b544554c0d8d3e0a143614c019a7633ac3218d4c97ff4af46594be5802a14325eac1db1e452f2e60e864318812f1e6568c3502ce3212408c81119652ede6498b9d02ce30d22dbc5b700ed2e8660e816718e12e766cd8c9897370a047914b9587f241741e583b320c20d642144b91825e001a5c6c3cf22ed2cee59d8bab02d231d259dc16b16752e1e0b0821496ff059c0b98b9096b7097420f4b4fa19e3c8c1514b4d82de319a5a2c261083d2b865458ae1087226825a0c06f00d613ba487c145055118be0c9862e90233a8c6038169170d08564088215121e2e345ff4b3b82ee2e5259ccba102e2319a592cacd05512c765928b1d18292c96910817702ea2e1a58ed21f17412c661d68390962f05b45ce4b0d84ba0a42585c3311fb52c2649482ff12792bd634893a094db3bb41dd8a6c95c32a2c4c84a758c7629e421e8a7495b738042144ad3875a3b22536c5c703b64a221c7c42f08560f441c74a59819a29b245fca6d01a22962054c8bf0e4e02a2566c04903a201da55dcead1eed2ae606580bf17d92ade2478acc95572aac6a0839b1a4d2aae1d283971a652a7e5ec90e919c52a5e7008d869517110c21e898894fb44044454a6d992e2f1c5ea4a6b8bf21a245704a5981862f2a528c5c7278601da1d4c04b075201da523c0df08e128ee0778da2946f182499245778d2e15da2a4c5491ef113c61d684af028a13c250fc0331e29287639c90f894330b147ba4a138da6141a508c6d50a61283e0789062838b283c66d81c51979283e0e381c91971283666781bf19b90dfe24c903f20b60dfa500c12b220643e24fcc2651cb527d69ec8b169233025c49d403788ee00da408c21502ee20421eec09707b9243e0b7817116fd08565cd8c00800f0854003429d89520a72486c16902ce2e2a472c40b11c91cf639e8c9091ff0e5c20288e4919f34ec5dc83d71a41230e5ec840719c5205e9e58409080a2f923fbc1c7039232ea3f7c851174d1ebe21e8617078610343d78dc28fd70ec423847cb88fa3c0499041dd81ba07723e3c59b21611f0e26e8e7e8f7f1a4c7e547a5829a038c46147919f1636ec7e8429383d20a4a3c2c601274d1dc60798fe480270114009476f825e03ac13a810a832b06540d2476d81de0e8ca03937d0fa11bbe0e6802f026a411a247c137027604f460643db87e240ba190c39d249e112215cd06f217108960a784ea843f1b2c7b542098d164262094c07112310056094832b059204a478386950d8a364c00a91cf0e0a1c1c2f0932b0a9636242758071029e4d720d8c32b06a104a609482d5062225ec0d882b9044a082423a812905aa0c4428f8db90fbe08240d88475043e0424349879b1e3e123215cc225041204a410f810905aa0c4417c8a0b15522b3c04b86c11f91089609482d50622261c8c681b10252087c10481090d261f0c16a83110eda25f20d8c2d5062204a400a8978833f10e441e41298d2a0b54104821f02520b2418a819f091e1b120cfc69505aa0be400a8209043e3e9c4de41298252087c12982090d260b2400a819f143a11d434a8eeb141e1b442eb8a2b144248c43ef923a833f1a540948eeb043e094c10487c305920b5417c81e9033e182c2eb81b115e22bd42b586ab191106c612986d102121a4c1e483db16764e5c2b586ab033608920cfc015139104a600a81b1139206c410f820905920b5417c86ef0252175c5a086ab03d2094c2b58c89167104a637782090362087c12981090d260b5417c8ff30f7a1f1c6c28771210e09ec9cb819f06320b2400a91cf0d2a1ab43628f071b1213ac0388129029e0ae41a88773049e1e1c10683208ddf08240d8821f02121a4c5138ff30f7a38243778a208edb4cec3df8ff2836306c4104821f05aa0c5434a8f99091f3ff43b642258afe0d9424741b18592175c10f801505aa0be40d889c10f0a252a10fc2090f860b5418a831105f21a5410f822513fe29cc54b8eeb14fa0f245484225843e0b5418a8695044a1dbc775895c844b08243e1801505aa0c5418882f9044a0b543e18209062a0c4417c8791149629b23c8c927079225923b7c2d5062a259a112c9f914d60f24545421f9f320b2478380150a72))) (q (q (ReplayFast.packedGroup 6 0x26ac65a8d3f0bf236fc87781550ed106562fc918f1785019e0ca8067121b0c440b04067808606548d4834500ce052c072c5072541019e02183b700ce0cdc1a080e51649019e0218145076e03942798145159a011c19b834100ce232e33e82a2832b065402183451a42010c1db88cb01ca2b340218341066e0aa2465d0ef008606541a28bfe832b18ec02183b7119641541e583eb07ce141c36986e7002a0c542798071025218e42fa81950afd13c630a861313cd0a765ef8213042e2f4a021c043053a053c27891c891b730ac5d7816d18f51fbe3f78c1c853b0a7402184f1239205447ac83508fb70e24336429d8fb613c488d80a3053a1f6c278911b07e20fd446d86e7062a027401091ea8ed314fc3b4873c86fb0d5c1ca837c91b7141c14e47db853a11ec78385068e530f2c75a47258a261f6a278c29d052f00542834099895a236c38340438c76010c1db829d0132446c23883e71dda141a021c0430a0a0a72021c29721de31043928be7173a04cc0178099028a4aac27884ad07aa13cc1c989b1173a2efc29f906d19ce350468e8d27117e072c0214725852e0264877911b27fe315214bc29717ce026488d8f15173a3b0460a44a582da324a14bc297053a2ef4252809922364ffc5e586ef8a0e1b9c646429794b20a5c14e83f107aa02642498be713622efc5ce812d007e14fc8368ce71a82347445f81cb074200cc0218e1d1a4e1cfc1d6880521e6310214bc099177a446c9ff8bcb224a3152061d30913dd0266271890d1d960a745f2890d17ce030c25784ad121a30c440b8aab08560f546068c41177a02646778bd9095e338c5b18855095a205c89a872b0dde0a5c66e409990aa01345f6802f226a1cac3948725013208fc9d9899a818724340618be717792fe640288c10e7d030e48680c317f20a746068c4102da33946494bf9898219ec1a186c28187296414e890d1862303462084e309c2124c02584ab177e04ac01f802f0186339c6778bd90812318c1d288050e7e1cb470e9135037644345de40c387aa2fb40618e9117792fb65fc8bec9863138c9f9404380861c643ca835706d12ec6618817317612436486829d1d7e141264acc9518393afe1f583e70aed243614e8c0d121a31548f38e9187e20fd42bb490d853a3034270890d0c762e7475f8e90921b0a74606863b09c22edc75f890c981b30347fe4ce5894a141c34a8c8c97972e740b48c92910b22947e68884853b0a745e58ce50776453a672cce5053a3c7c88d8ec09e3f2f2c14e91c91a43052c5ff4ce5853a2f2c8e4814b25412f9e06d93fe9797300414e83b709e6053c0a883510296348247fc0f91fc9105e398873910090a7614e84a917961aec00a8b751ffe3c7c839429d882e0a745e586bf06a2138c0c480db01aa2dd44558b7f0d76323425284a711fd2f2e20b8c00853b0ce419a8015082e124c5e586bb19662dd467e8ce51a7633ac455829d17ce072461e8c5b005e00fc402873f0e7238743a5844503053e1e77a82a491b71b5414e419991b6066415449b193b6055e0ab89b0918f231c9578a4f13553dde34490209b2f18546cb4ab782662ada7b5c6cf24fd047e096811e9e6717f48154f2382824fca780c5f9261922be29088ae833302240cc43ff82560ffa317c14727f90f4631593168507076414141cf839e18ba1b1c3d106c523361b688cc9a573bac69540ed805e03b2764c14b2231224e3458892801303440044031838e00c220bc4e309c2105c0238ec901b20b4c7914ec9882e12bc2568ec909c63c0414b8f23a1de3b2c1a88d219eb22ffa20bcec909c63b2c20b841d0832130456b906d2541105e76484e10926105a523c2e706a1105e200863b16ea316c4558c3d07a6201406f8f33148e0fbc39f8d2127121e7c20b891b1a593c7e12e83169d932dd4455863b1d92138482892a0852f0a5c9944c8d991a058278dc5e90b21339606680cf19c93c560a590f49e0f1b4c4554f018bd217bc2194ee38dc21a3c85b4ee18d2e17043614ec9876e353e071846e99630ecc8af4c9f881234ea1e9cbb9187a2fcc62d83d31009323636b8f868003000486b40c3900a1cec39f87250e5a026411c8268800f32645e680c3000d2e5681d904d0bc62e5260acc9302ce31025dfcd3f1a9e33b2513c63925ca46b247fcd3b187a2fcc6968ceb18b6352c06188fe8a2310142048bbe88b311642888a26833308a40cc47619ba21d844794c078bc2179c1164be9819e03045f44b4d991a2d3460a816b180d2d366468175169932366138c9f02ce31d261dcc8d1876059c6584ead8bf24ac25b3cf4705ed2d665b3816b16b130861e588e307ed306e8d48b1c84e7309c610827318351dee017877a9d4741ec3254e8f92e2249c4b7895b0f0a2502743c305060224f2087c10f0549396e0cd885a9c7f03647844e3d99662ee4719c169191d2e0e5c18d229b8b0fa48064dad859a0d4a570cae11a75368e1dd8e3e9b372e8464c4c83933e26844ba815b0e79205e40b93cf2795319e33e82a698c703140688bd88d7b1af48bd48558192032c673457990aa32820d1c1a30af131566418b9c921b243462a8c0a982324ac180897298070f0401c4bfd82ee05d45c54be7826604b45fe4b8388162f9a5bfcc8f187a05b45dc4b17962e300c5bf8c62962f2c5c5bf816917052c5e58b8c108d7b) (ReplayFast.packedGroup 6 0x167c8dc8b791ed61cac0f880a4894320fc3898fd686f7066c9c0435794020acc250877306ae0dea27fc51d09fd3aae23e815b0a3a38a427f4e9182124bca520ca41248139c60ad86e30b9a13ea0e7c1cf05211b8e36e882d1c12056c27d84f90bba19d43714b1b86362c6a737d0cf1991390608c90049aaf03146ab901283a7074c1554e339a16314424b8d109c53094c34685db8da2176a27fc15b09fd386623e91f087a3182474f931907a137ae0db92e09baf18b412491328ecb17e43448615274242f441a88330ff61f042cd8765092a1aca10fc691043d36fe877829087c7028c04e8c7b20ca0f8c304808507ed368e78588409aff179c6f04ad382962b4a6b2cc291942059c63c480f82b62df2033c31b00ce203a6a0ceab19311b9618285f90dc9349e2e486e09a430b241b640ad815a324258dd2b91aca2c6a606cc0d1a1d00f601e80a89997085c10c8cca9a3b17942f586569883028c5dec3f52711129662084a51779343662d8cfd19d628ec6474c49892e12546244cff86da3e1a672c0bf202128166578a05191533360e081c9199932b64bd82ff12c92aee5e18a8b9f3a26d2105c3af041607e20ecc1d90349047e545811e952b2a54656448b891631aa54acabb152932b655d8cae992716f42dd807686b70ec41ad4c6798d614f46484c5593f635fa595c429237610aa584cc670d892b561da81f8952b32d429d8cac940b05a45da49fb96120bec184898488b3315451289fb18aa2cac22c830d1a1d27ee502853118aa0a2c4fd8d0c940b0b6c62a8531140a3432512c015136127ee54a830b061a27ea502ca25061a0c145024a25944a0c0456a4a95944a0c1c54a4c8d80e23eea641c69104a61b8a63dc0df23863d1c8204c699a8a316c24c8d2c98bb40b46b44c558a622f2a5fcc49917f130c618d8e40982b343c65981771771133634784cc981b32cc0ba8c3c920324049af4c0981be40ba5f6c1b705512fa657089ec97cb1a7c81c4bdf8472295258ec2bd1215133635084cd1e61119686e8b1c85a30b1c1628076859f0b44167445f88ca117c03b4bd380e64c3a5e5ccb31a8a14f46a54baf839638723eec3c30fba46525d1c5e50bd61972361c62b08a61b0c4234b97a0da02848e18085085d2e5661f8bbb02e632d25c6cc91177605b461f4b89865638ec64493e705512d2658f8c17174605b463448798c5621e258fcb1f181205a45c44b1f82e6059c5cb4a878c1a47aa531d0871aca3f1a464c0d9119128563158432921f052c955490387760edc32f4769835a0aa204cc68d0d162a1a032c4e109c60194487809900862762361d193085916e6022804b0855026627084e300ca02644818e39008e45d22a2c4771cdd026600a809912061da4261804300ca240c18784e109c6285428385b905f21b0c7a089e113da27ac49c89cf14c61512361c34506821b0c8cf93d692070264481806509c61384487c341066e0db471c4903802a019427184e10086240c17c804309c2138c487806495c3260418d8952921f243c50ac88f0489243e4f589ed1f3a20b46a98981139e254c18d86fc92072c8458f8abd120609145298785142916e62dc89b490731b845a486de859f0b3c03b481b9bd61b7c4168e091aa6206a3b4c4ad22e90196032809981320b241958e530e0e19f497b40998d761afc04c832b1ad516e64b589a51666273a2a2c6a71055090610b824080cf359433b40658a8a138403282630d2e181403390fb1dc101962a284e10b72197c23280650d2e1b0c169801d050516e62dc86bb0ed116e62a288390d3e0b342dc86c29073005418b4769a2ea12a47ff47459fe22ee22a2c74500860be426188390ed2243c0c089b513b23e7441b871508421512487c2cd136a0d4418c8f9d105a354c6fe85d713c120e60218ffd136a00544b581090a0e30f23b4c043002a27aa3a2c04313d910de129817b0e8a1d246c288391e31108628a89ce823f264c21b89a480cf019434b8e7117363cea021c769023e019c021863b002a2b847898639002a446c36986e9121e12ac2108d330a09243e28283cb044e49a23b4c11f0ed2010c31d80151b262b823b4c533023e010c1a283151ffa243c3b44a6d9d6a089a487c11f0dce0c540218337002a0d0431d8b8d172a29b46e692ab219e243a5cac11f0c76010c00a904315c12e3608f86e90dce0c547fe8015223618ec0218ae106220d1436980671b4618cc9c492911362320c21e8b168ed31da49504b25870a00aa3b4d1a917fd047e0218345023e484c2868b7511564a8208fc043023e0d140338b250a0e32cc5ba906d0ed241741fc8bb9076641846f28e32964b047c1e5840100860d1403384930a0e2fcc6598b8d095a12ac62d842d203a2c946474b8d96ea2e548d488ab17fd2b86793812909e5047e08f80670a1a2b8208fc04300ce047c71490290a0e2e325ced0ef17fd047e021833700ce047c1d98b9d19fe1c125cec5330a0e231c6a5411f80860cdc1a28067023e1b543828b251156141c5ff47698bd617843b44b258bd617848d487698a0e0ff208fc53300860cdc1a2834100ce1da408f4a598bf2375c5e1411f8e0e124c4638cb51a7e31745fb8be9189e047c39c874b030610f44cf89a913564074489c5f91c311da602183370e0e05140238245122612bc1a28067102e231c4cf89a91342)) (q (ReplayFast.packedGroup 6 0x37ec7ac8389219e0d7447192a6950f05842e384a5150d1df68c08b9e8333001c2998b9f0da6381c7b185310c1e0f2c16a83390332106c20a8b0b11c21bac30786e707ce15fa0cccb9f0c1e1b4c29885330a1e06640b087db0b8e12944f089e913da24e44b58981139e1a8c3be4879800e01c429989f527fe2e7c49185310c0e21e44238415097a19ec76e4bcd8a0a1bc25cfc161062e328a4fac071000e06c2038d2ff00e2362c5c44071a5fe0d4c4fa8070950f27844f689d913023e944e740718a62362c33f8533062e3ff47ac8115022e009403980710b8e06946e649f58a62362c33f853325fe0d4c18b8ffd1e8221e23d4c33919b50a0e82687048363058423d41978c72106c2528be8823f01ac08b400782c2143c04980071826065c18b81b106860cd471d828301be364c8bc92db116e442c3828bb70bc218444fa899313b2254c49c89cf0c06047c3d449f582c2037c1a183351c7622dc037911b13ea1b9c1f890cc8507065c0d88c13013a028c010834302c20a0c5ff49f5a7aa2edc4fa4283862e1b9c1f88a868363065c003828303612a060ad89d0836306c400342839ec6036c19c892319b5065e14181970957036c3dc4283800e0cac1a54197992e001e0b085330a62001c7b1862f01b61ee49ff89231fe245047a383cb0042069409c86d30c1e36a40cb83390bea18e445a41978c1e1b4c1e58ecf0cf63cbc2fa4139862e31545c88b691d2e0fd488a86391d1d020e0b08c4a800f14cc0b08a81062e304c5f18007027243ac05180a10042007c041828300da1b4c5ff86e70dd23aec6ad41398a6214cc0b083170da6304c836849308022ffc37393f9028622fc3ed8bc71362065c09c8540832f31ac5e69129173d001e2998a81062e2f8c6098161000e14145ff4007982614c4299816117fe0c5c609906d0dce4fe41f887db062e001c09cc4ab008634cc4f489e10d463cc2003c60f0da604e495390cf032e001c2598684800f001c4d84be390f2211c8e14a8185aa0d4c0b08c552062359245dc1c511a22a02087c10f116903ee093802501f64282087c071021d10962128be305491d9e45d87668f1b142462a878c9eb30e2425e4f41882a12f279dc41b18f53cc64f6895312d621ac4c04f2f884612f278fc01f1f0d3c66350909b0d6d392e1d18e4b09b13aa61a1847a9d1331546b24e81860e3f22617c02f006630ba6c3d0dd17f9327664e90d518d532760b5817717312ea664e8c7302d22ea268ccda50b3d33e67548c9c99af468c5fe4cd59b0e05bc6354bfd8af22ff45d28179183105ce0b98c38998705ac6054c4b8a0e2e425cfcc4b100a30625c8cc3d191e05bc6874b61825e448a2dbc5b7173d2d4654a93f9179515062a092ef191502465a88b5d02ce2d82003c091000e33542a08bef19d231645c88cd68cff19ec33f9246848333ac5f98bb90482345265bc5011f0532ae26e8ea6994b05a465b4ca398aa3c1a64dc29d0fdd31d62f38e80988718ac8d8865c97f72fec0b38c4298af316c66c8cfd19d62e445f94c3787320e7c68c4c2781ba2ef490a4c13822e04540359146980b1ac489c4be38d0612f25d5c6d7253d2e1610b8766800300040c14b838b722c942154b33897e012c7444ab78812404a3c6cbab184e31d23abc7570f192a0661b8cf91986333c62b4001807e1d2c3a6873900021c72530cb83080a10245f1420b8416163c45b45b78b6e2e140b48c048b6f05cc0b38b92891f123c655839f1945123e1d1839d194904e655b848f193604d409c8c128b6b16d42db4197832e2a1a3b6c5410ed91ebe28987ae949327a45308a5314ba2ccc5244a7987461c7a090c117022a3ff409044d98746136253aca790a7229d45404bbd81ba2ef2613c16d184d308e6118c7302da2ea2783cf0718f13be60a38ef89e17076c585c60d16153c1e67b8c2896674df45994be197c220fa776c6a311dd348e0b68c8a98a7348c24c8c529dc3166c6e18dd51e01161672b90b3104217342c24d27847206525efc6a10ef921c6350868910e129a6693847d14d12c865908bdf142d3afe7978e4c8efb0c1c0f4825302b61df41704d598bf21b8a51eca3d1ab139b67f88e6d17fd349e6938e16981f303c5104eb5a1c62dfa755ce3906953a7e909847a9d234c9c0504e6d81424c8c0514e4180de02726d5c62b20da3a7c5cb4c0f812e2bc256dc45515b52de630b859b24c529ae3448dc2940318046d543fd88c218241fe48f58c5a4c6a414c0cb24151d6e180823903d2488c3ad8e091b0a20a21c0c5fd03d2056c70c83c1012e0e02208c3c11cda0c0420847178eba1c5a40ec521257e1d666f8871b908a4f12339c69b05aa3eb460742078bfa08e40f282068ccb1abc13d45db85fa094c34985da8c7f15ac1ba461d85fa18721e4c301079118763528eaa8823199420845b399422eb40b48c78859f1a7c167459f9772343c0bc8c3c89ff1a2435942cf859e1b12251c68f0d122afa24ec1a7208910fe6a88e411f7d1046338866b0ce6176c27e440389424f121bac2531d2107c603b8e390b6507be2b586cb0bf21a242cd86a3274229ac41a88330ff61f643e085870342191492686b3037e0dd421f8403027a1c6c3f4875903da07bc0d440a586ee1874355856b08fa14741e184ff0fc21f7c3d987fb0f9a104420688f5103a1274251863f0876) (ReplayFast.packedGroup 6 0xc5417c826d0a1e0cd48e58d9b19f201340e48241178e122c2a08c19194e123c0768cae88cb2ffc0b2c00f0bda17c42f39115000e0c3c34f8164801f001c00782ed862a141a116c3e70a190206003830f0361003e71e8007061e17b42f385f1011a057407992a0800f001c0408fd5001e0c44003400f801e11920e2cccd14190696183896e801f02040038faf000e003c04081a501b607120d2c081000e003c0d280dd038b3d1c6f041a5801e304c11684bd038a0be4007800720da02046cd81a507da2f1c9cd835103b20fd41f283f10a1e389c6f082c71e8e01bc1768bb70c7a3c0c2c7857f053a13cc33d84f6897b069400781c50102001c8e58de088cb02047ea8006838b001c00780810389069600381a501023eba0e2c0a103f637820d2c007010235fc00386d7001e02048368e6d0a663cec45383e307960fdc191939b0a621f6c2138e071ec6036c8a0914b0b8e06944919389004607148ac442798262ffa1f1c6090c56483442341c58a660f8c2984081801e45ac007800701020c4419191a9069d02060e2800f000e0c9c65c8e3b0102364c162883102bd074e3c392de838b07140aa800f000e1b5c287832323ce46a47609205069e0be4175824103a63f9483285330a62246407c81010846010c25e424191ce276a0e9d11b27a90716007917923ce46a44238532801f003c0038fd503a6001c1168343038a074c00783450482001c18887ef06860be47b18e07045a1b5c2878e271bc23ebc7ed85e70bda395494293c705da18f42c7823927be249c084892e85db27a44f589ed12724b5c4a942e788f6362c43c8fda8483001c0078fd5001e001c11681d31c0e3d8c1a283431bc23f6c72a8c7483a7003c43c8007045a003c23d81c59b163f6a0ccc1d30549023e047815e81cb0664072400f800e0714007422d8646001a0e2ced70a0d066636b832705da466429940e59606140a054c0e31b3d01c6185830d124d003e0078d1908ca003e00383110a0e03941a2800705ce01c48b9842721960bac11690cf080203549ff8f2314b646cc1a18cfd1a8a1fdc5dc8c5b1a7634b4065800e80e306640728343068a3d8c703800705ce01c471d85c70152071460089e919fa35143588d4c838b001c1a2834301523d8c7038da50dae46743b78e551a9e0f2c585852d117502a600382e705d20712038c19901ca0d0c1a28f631c0e369400382e705d21b5c68a8cfd038a3514120813d009a30f45dc8ceb17e634ec0178ab90392085c1d18e1d01522e143eb8401087a01c487f4241a33a1dbc72a8d4f07962c2c3fb8c5b187a333c66341c5a2260a920ccc00705ce0bac18886d7038a066428141c581ca0d140e291b322e6109c29a41c58c7603941a183451ec6001c17391b5034a071412049259eca10b248cc50f12d6273c4f58a3d13d9239e4ec89dd1d5a277a072c00721ba0c44072448b8916322a3bec3ab0ef922de0119226916b359466a8cc31831163e4ab892512b24a8c4aa44f78536163c27b4879a06211ea3c6c14101f51df61f68bda8a6b181432e44f7897a13dc29a476f8836353a3b3c30b1ad91b0e5e98eca88b313a422c433b96420a0e68d897683bb1ccc3b74083a7aa26c2038c4930a69001e0b0800700e20d1c1a0811f000e01c419d80831cea364c0ee4199a3321b0a041c00701ba01c41a0834702c214cc04e8f470146008400c801f1dfe2d341fa80830da6309c788863903b9020e0b08e8880e301c41418007068a06643be40718506001c07089231ec6020c0388cda82732a044c140838506001c0708f630332020c0b08533013a3d1c051824f0042021431c91c702721b4c30785f487c7108c47042b180861af2141c19902c211ec0038071069a06640b08bff24260c5c3078ec300421b9c1f891ea8333001c0cc80e125fd06666c58b890a6601c46098161033216c46c581151446009c7c341999b1601c400380830252044c013801b1e3d01c6003833f066e01c40b082d51d1101c60038337067e01c2041c00702c2020c14182b107c60d140cc86c325320b5428346c39cea14ca1f1c16101060a0c23d42b1867e0cdc10a42838106040c003824d02c20274051860905060f8c158834518aa2da412685b3813a028c304911487c709340518609013a040c1a6831705631b4c88a4283849a3d1c081833f066e2d3450983e28107001c124824b1b16020c19b9179117214cc33f88b51ffa3d620cbd295079635cc3614083800e093497f80719826065a003c161000e01c41418ea905060b540414283a06201c20cbc161023f32742d941038c5218ac2994071800e0584038806d00d602f408f878d0efa0c5c081847b01c6035419c8e3b116e058425289e91c76364c36987ef18464f1c02681c925b6322488584b71556065c53a8b7f05621b9c3b388e71935065e36982830dce239c64d8a491469040e0038071023e1e343be831710f2038c06a83390a6214cc02d816111b6040c45b87db21c1040e252819717d216c41188a2703e6040c5924879800e047c0d8477d82c21df208fc11f00e11ea648c89948f1b01c48bc853308b7181422d4199959205843c6407193ea248c7b1819900e2001c0b087a90efb3c1c212c2d518a90d7618382fd14110666038800713ea3d8c703892327fe21e40cc84710efa0ce429985310efa0be45cf8425150e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c41f840f0db60c3449746e39c561b8c35093c51e8a266a371cef113c50a3e01c81971f1e1e442b3407180e220fc6f487130f96269495f89b480e31b8c0388521134901c62fc8ded0c2a1f2c4d3899b106a20cc34488c508ee1d743ec87c1063201c40fa8e3104ca0de44d140718f821a84433899b10c618542fc83d50a72251c145895f00e224b40848f211f623b8c1cf828e901f034486347cb85161f2a3c8c50f0a4e1b8c41f87130db626d453589b68dc71b8c2fc8ad11bda269a371c9e9278a2692357cf790dbe0c14501449d905a354c41a87fb210237f4403831909391a1e34b86c48bb33a9451c45c58c2a2962269c6af0a89065e0cb89f286f348bc48e4371860a1b8a0cbc9d50072159c293850f032e17744dd89ab1d2a37c441b8f79127d065e01c8f810ace1f0c28789d5137625c44d58f6f1b763a5201cc50b0072065a008c0111166273c4e889af137a370c419879b0f82247c4328d5f06ca25942cc8f7e8023174c2e285f906e237b49c1851f08ee1a3c4e28dc3106a20cc416875d0ff61f643cd87c11c12354c6e883190022122424684ff06ca04242cc8f7f12c500464e28e9b0d1e11dc30a84d309a200448fe815b0d0e25e2008c7c110e6271430a85f90ba617641e283c7103209443438979060a0fec12d8259129600448f187a313820de44874687933a0f2c43983d512620a3c4a5860d15090a3e2fc830d1e6608e410385a70c96025490541978ace0a3c34389d30ace0a3c34385370a1e1e444f789eb0c12211c31590e7101e056c4c286d701da3bc40cb480f92ae271c4dc8f8b1c161f7c9c2879b051621944b747918a1e18544f789b9138e1a2c56884c708ee2a34420925f195d1a1e2878371117e273c4e890e71266253418692d68b8b27a42e289c286e3174c7a289ad0b8a26da147c9f313aa14e42b385370a1e0a3c4f889ed139226ec42390e7046e24fc1b889591fa618040f28791106a20cc0aa875d0f36420c521428f8bba10041ea88a1114a28ec4f889c9137634dc65786a5051e1b6c06785a50b4e208446f920a8bbb1a243478b228073142c2b385370072182413188470c5643045de8196807300e454089d31ee627cc16486c50bba1a1c31186150c36299c9ad8b468d0f261440789c68bbb0c642e5c3171f3d00e62b38a810a1e00e47b989cf195a17e416486c90d8a166434386dd106a1f644ea86151b2e28bc32340398a1e00e47b98a9913da270c35489b50b962604129896a8073143c2fc8f7305921b143438a870072244c0ad897880732a743608acb151e2c3c6ca8f530bba00e2543c5f908fa2a1c54e86c121261b72543c61515074aec5e7897695031a5c8b48ffe94fb370c456868f1505198e3318dc28823056c2084a75860a0c345044a6d932a260c4e88e191389069603881a5127927d604b8ff486e327d44f94073822a045c013807306e128f61868a3c94930d441a782bd062d290e2638a6f020a16da51dca3b13e128f61828928947726ec26389c8946b271c28f89d2945f08dc7284a2795ba0c04517443f865210fa511c25d054d28364e68235129927d6186893e923338ac4e649118c2a372c5e1490f8d4620c2473c951063625fa45fc9d110e2275245dcaf108722bf235cc6b91b71035e6de80d714d921e673d8ec5131120c63098b2c89472f0c2518dc28fef25b44db87a91f551f6e2f38f7c8f9722c46e144a3860a128a3b7cdd5246919ee5748af71bb6285a31ec941129621944a445ef956a10e455445d38d421aa44e2458f857a2d6a2bfc67d0d891506096818282930524818450385fe320a1c0c30107010f7e09793f081331a2404c435b87be0d6a27bc5d3148512f61db8d2a891f306c5a6437f87320dfa238c51d0f950a4e300829288b31574a00406589ba0192216c0651ce5050e030805b08e10396072800f000e1a7c21686d721de050c488442d81ca003c22c848b085a003c07280070d3e43bc0a18b5a891703e480c445982c243bc10a40e5a2f203921f2c01b00ba0442072c3e5001e0394216c6d30a0e1162076c0dd177a028a072c00f000e1a7c711850701ca10b400783e5169a001c2998fa90c12114c076445996b22d7a1f2c0e502c21dc436b906d000e097c34f8459234614c4299850509620f949814459801e3032216c00f08b103960039171001e039408f416586020c344c2414982920b2c9f740e581ca003c60a40e581ca0582007c00704da003c0b285e90bde1b541a283431c1e2d745b18b6514762d4c4918a110a66035407184b7085911965da8d2318710596007800706720d0c19a8164811337ec835808925990cd65f284b31b65059600783390a6238ec1a180071ec6364c3c6939082071fdc88240ed8d3e229c299810301da4454258838504c103b6299810311fa49da041d067209610c2040cfe907fd003e00383151c9e001c1768007010203b4041800f062a0be4877939102c909063448ee082cb14cc8cc8e3d20da143c2998f3b04824f544878ad3184103b6041800701020c542868fa91c79020e9c580068103020400383150a0e2ffc76092052236020a007c0070d3e003c7a3806b01da17c488f40ed801e3d1c035800701da29f4003939101db003c00380ed0bda17c42f3920d26a103b6007906d0bda17c463d8f470bce49dc0b2846522360fc490688bf000e) (ReplayFast.packedGroup 6 0x18744d64115802a24ea039c6e30023000400882f5022a14044c789330c06025c4bd81e9060226bc0b086071f222594084869304a609f40cd869b25163a44039847a822b140408a8f91002a0dd423b820312e625741f68c11132a056c7c586a11c51080e7c8801506ea11dc101815b24761f843f287ab0e920e0417e85db0d421fda1c0c381124d080e29c88591252256c101850f0a42159c22b897484071a4c0848307012e0f0423b8ec5107a15143f087df0fca0e8c3d5875d0ff61dac3a489f51fee0d94101437592ee2584497837517be26da08ac9bb0d82266490c87df0f3611dc7c8801515360f74084848d022a1f7c3b58a0b146219942ed43dd9f2248643f087ab13fe0e0604b860307020f7217ac001002214047cd83111c4619f417a8d87023d0fb628785210ace115c4c442038d364a2c53286730336221447582028703181c16a869b033e0be47488b93090e3f221bac50f0a42159c22b899a85e715ac30f8722833f37948da91f2822b025c740401180021404008819f02290b8e4c088ef12d504560b082e30dd20c5437393f908f60454013802523e50b8e8e1811e833f004497a819f062209ee66b88b4833f0c4486e9031022e0bcc64040118ace1404008816105c609ec0cf898f002a0e044f48ae7154a1a844778a7b06520dd21c0c50f002a26545688d8308c5067e13d82e30ace067c4e7850f07022b4442188410f561e6c3e089af0c161a6c6bc8933137a376c293899e870300544e8419f8a1e00540cf89e90f961a843ef8df10f9a21141c0815b136a23bc49c896b0602025c8f44381802a27a4350850f157a1a2c23b83810c42186c27b8aaf12fe0944293843f15890e0600a933713d1067e28780150c2a0e040cf841112750e0630a86a115a2360c3c8419f8a1e005455f84771412067c558852714962b1a13dc27b13310dd618a937884f727b42b383ed0bf609ec58a8acf0da248cc1ba8527144222ec57e81e916aa376430b83bf0f5909ee28783ed0d820f0427d87e10fbe1eac3cd876b07021a2c24a83c925ea27fc477827b0212134a24ac4770a1e16dc5658a0b0a4e17bc41e4381958219ec50b852707022c3a1f6c01513d22cf45918adf079228c2171c5670a1e0b8c24a83ed1326143c568883f1bd2263c231c50f0d72118c23e84770a4e2b8a1f6c6a107da188c3e18ae10e0220fc6f489cf0f970f045c78b1109f51f0e31186a115a220fc6f4879112f621ac97a89648f230f046f384fb0d5f056c4bb43ed8d420fb45708a53258a29721f6cad1107e37a41f6894c892b26644f684950d5e27521bac6d11652131c5ab837526291abe28786c1078213ec3f28e37130e07b47a992f512e116de43292f514e5125652f8a55148a0f244fb42e3802a27a44f889950c2a143c00a85fb12aa27444db89830782056c18d82e30cd63bda231c98b08ee21e21f6cb8f1291004618885011fb20c8c6f991e700210e362db8b49092e12545fd8c48800300e4000854d22f50b3e4f18a6d12aa260c2b587e103da317c3f44011a06e2ff2000c0110002274a008c03900221184285421d915e267a008c0390a9a0004008850b07da0b3c22e846308a2275445985cb0d5e20b46a9821c85a70b4c36442cf88c61174167812108a20b4c8c586c91956048c2da838d1bca11ea008c001007214e4285846308ba1b2c4ea801105a61b242cc89cf086a17e430a864510161c4c7b98a7c8eb326d44e189e910ca25aa0a4ca4706a5000601c854d0002142c228814902c201c44f98c9107d714844d441498072142c228800107d60f9c145832323ee27cc936819680e3056c4c24001807210d4285845108c6117423083ed000201c40b0847b02923e3c64e8a0517522aec40d8835134e26943ec86b10bf24bea038c0010072142c2308451150201c2000c0390a160fb422e846308a20f9c2a6875908ba118c228853902c21b040008791024211ea3c8d1891921000664891890926047c6358c8b173211ec63e82890276031c8778149073e31b46238ba9038e00023acc3ed0b96462465a8b95177605a40bb8c911a220c3c86e45cb84ca0c8c168835105460a940918acc851f1a8c5bc40398eb20a3c01c89d30ace14a429589af0d1e172c8bc90a513a2267c4de89cf1e1e27323acc0390dc70cc4371471b8d120de2020c7c10bf21a3c309921b123a4f34926859b037e0104268880f0c890a3e01c85670a5614a414789a91132271c852832b271e279437180a513090a3e01c85670a56143c8bc832b0dc6172c147868f0e3625d43ac89a4851f26dc4bb828f13691d661828d588b970cac7b985ca8dc747dc371471b9d2a2c4c6f885f9106e47844c046e384ca0cc49f18d931f5e38ec4128199191a06e2147c5f90d120dc201cc28f0072274a0cbc9ef0f2226a46f885210e3500e6371828f032e00e42b3850f0a4e27bc3c8875913511e464dc92bf13511b8e14789d30ace143c01c87c3051e065c4dc89a91d2a37c442282c9150238ac6fc857f13ca0c64710938489470494599428f9f1e065c14786e30ace143c4e8899f05bb100c1868932843b22cc4e889cf12f621dc43d89af133e1a8446285f90c2a128c182883b03de0c6441a8833129a27343ec87c11aa238c48f1838705b906ae204875303560872371ce7f00710a3e01c81971f1e0a3c2b3850f0a4e)) (q (ReplayFast.packedGroup 6 0x156c67383a30a9e33b429c807f01b641b45ec840911fe31c4175cd5707aa028a03fc00b189a01fc8778e630fdd01fe0058c4d008e130c0088ba70ab62154016854f19da339c29c804d17b2102403f87ef280644d460e813719da10241d184c30e561cbc3ea871d0f4e136426a9117089a3d5c1ea85a7212e0ed4677407f8ebe002e0058ceb00fe339c2a6855719da33a424b80110c3a21d203fc2eb00fe002c67583e500210bae03f8b63115501fe0058c99192a30740058c9900fe33a40b38c71001633ac2a58ced06fe126c67183ad092632645b1817519be058417591e707ea37947f3437f80163264067812d0a722bec402407f983a002c64c80cf19d6130c1d1906d00222f640258ce311862fe2005c5390e92339c0058c7101de33ac2a7855919da33a424b83a321be192439f872d06fe30747ab816d174e45141f8807f227e2a7a1bfcceb0ab233a42a78ced092e002c63880ef0c921cfc39685390e92339c0a383e527ee2e9c42a837f01aa2adc5ec437f874604c401f84970c921ce482f81bb0e7e1e843e8872907ae33841d48e1f19c633bc20285a306fd1ca60dd911d089e338c2d38d9d19dd1c9603a81bb07160d5450f400b99d63c7460e800b19c21d2467385390a9e15646768ce9092e0e8c3928bd918c623944028ce30e7e44fc3d083d5222d1c966768f1d183a339c8369173174e100442a872507aa058476b850a8e4b0e8c24b80eb025640f4224400b86ca3c740058f570ab233aa005cf1d183a04ac3a48ce70eca14e4394800b20da2e9c42a8ceb0a9e1564676872519d1002e3a48ce70e521d941ce853917b2318c22487b70f6a1e5c39383670016029a394c40122e62f6420487288ecb0f541eb8c25174d1d7e8778c4c8eb343bc8368c9485430a840e247498ab633aa394cced0a9e33aa392c4971c911c8e5dd8ba50a7a2ed2380cd43001e3422372c187030a01da368c45724c900e601c85688d730b240238049161118de31b87048cf7341c688853f194119ce35e89a48ccb00442b146579d4244c22bac39707ae15d448d40818102201231fc2871d4d18f63658a008003153c2a58000840b1804779875f0409180e34f89f90c0518760238cd28c070c3c6b4459380ca3dca0f0c633036e164c2cb8bed03c20ebc401814d1b3a035411541cfa7220cac84892e104ba0af409f81ce8bdf1a2435092b48bb74f8470984131c19158600885608b970c146ca81e9273e0b846f8938c8b93005448a800722f516ee1248e130652354490081b703ee22f411544e39cbe38e432e44e189c201942718eaa8b6f10f439242b5825e456c15a454594ea289a269c3ed13d90efe3548c610a3e11f471243818c2e1ff2163c6a30ec90b1606284071181026e048809b00220a0626d84df1c71026e008855718ea024426d82c505a61b64163850b2636189c04d931b0bd222ac313861109861b64524831905020ab415e88b1077e3c644e889b7134e25544c1852107010a061a984d3062e0a046ba8fa317c9026e13283230b9647dc6f081991bca3bec07c809b0055134e1a98b0d062d0b1e423850a858b4fa412482c5058e397c70980b50cbe412400843c18d123c12117cc75045d0246048917b05cf152c00840b58492384c19481b7180d024616980110db22d042ab854b0a16024436b8fa11ffa02d46f28ec107822ff45ca82eb09a6087205acfa1064609945b382e68123142c1ea8b410aae152c29c81610122052c87e836109de007c1c98545043a02d469f8bf71922205c6ab4545a7a246f4772409182c2142c5a0854b08f6024405683f520da087462093d10bda0eb48038fe689ef3b045b344d3a7a246c41d68fe687831ca47848ee9046a0f0224ac5f708e31a242cc8f0487db0fb44e142d385a6004427284e70a9645ec26e84c309a611c44f689bb130e4c4c34786e5060a20d4419875d0f36123408281090592118c4ac8971160a396c49f447188e2004427284e70592118c26e854b02c212549c18b77115602b224ac68f1b8620b46a984f7092a25e227bd2bb0d5225346e8831b12f5125641d894a88e30b4c00884e509ce0b24231854b22f61374238849509a71b5c8ba8697226112565f489c30a3e1c845be8e0b0b9217546bb8a3e88e30b4c4e74463848a4f9221fc68f25a64e521f6c51f139d0f763478f4c87834d0459543bf8d8224fc4dd87f5130d0b4e00884e7078216bc16984e50cc10b4e2ab846908ce0b4a1bbc37708e108768c483bf04390f06008855709ca139c71c86610d7e0d441a982631d923a0c19190770782097458282a79aea0a9a1e0c6d9062d0efe8c488af0a3e26721c0c4771e9e0c6c4b688831cd246aa1bac6051926195a17ace0126ee00aa179c6051cfa16a474685bb1da509f62cd83790d0642c2101c6311e8642a41c48feb090a3802039c6191a4d0046000801100e645e4101850104fa2a8457286d1002a2bbc48a90a5281e29dc576863f15d509f610189cf002a274475b917b214a503c4cf850f139a09f44de42cf83d205f213ec3bf1499080e280891504fa080c4b9895d1316056c0f48f530f0637c49d88f8a84fb080c280892a840724546c98eb707821b3c280917b002a4294a07850f04062e3c3ef87e51be21e6c71b87590bf60b3c31e827d03da3d4c179896884fb256c4328978840725844db899b12ee) (ReplayFast.packedGroup 6 0x21d4893941b097909ae13585b105ca012402280470bfe153c19e833f18ad17fe2d8804b008a17d674985f48b73162c43a426b84d616e22fac81710d116c6172848b80ba016c0c4436d86860db220fc8ab083d0b9671682e488f3012c022881688e30c3442642e588e2378423c847104ca0b9459344799faa11c623891790916017402d805f00c216c417c9127110e21742dc86a708f2215c690869104a60c645a145b18b6216e623891790916017402d805f00c2449c443885d112e186c18285b910a621fc951884c8b7320ec43645b180ba016c00d805f00c211e408993eb042916861f2847a8b3b18a42fa448b8916227c1888e230cfa0c8c593448b8916005444f448b913e122c7c8917910ba214c42b889700ba016c02f8061051a449a245c3290915165e30a8ea2897b012c0238d47275a34c225bc05b00c23e34307846c8937158c02d859709361bac7c684bc86670ccc25b449b80ba01842a8849a8b2f016c03088d7265646347c6846c8b17012c0238c688aef149c2dc452f8a5a21a2281c04b008e14a48d744b7a83a3984954449d8a5616e224dcd3909dd08be316822e892f012c02289250a5d122e024804525b112162d0859d13d1101e02580451a5e2fd42038d3c8817012c0228d2508162faa23cc049008e0b0c511447180960124313859688b70c9c135c265164d057630b930081ff03fc135815c88ab18342bb442394c22fc21fac6a1214623121f8d34513d50ed671a8dfb03aa18c492d8fed1e6a05dc24284df15b5080e71a8dfb03aa187409184550405098634f82610d090dfe022804b0b724f240a142ed861a01ca15ac54f05cd0aae0f6909485130f5c414427581c2116a102c6391d6507760e481cd0c8d071688a85b0836b2eac97641b3936206cc36a81b508f225f44e581570a1e00541648d930656277499f894f066a0c146ca81ed1ea6259a0d9c1b508f2272c0ab850f0366277c00a891313b906d613286d702ae220419188b90c06001c8ba84b31471055e0da894f144a27740ab897d060a06cc2fc83fb13be0cac0ab897d144a277418281b30bf206d44a783fb0e0e277a0daca2513ba055c4be81b30bf224d40f481b512ce11e428141b5836628944ee832d13be24d40ab897d0c2a0a4c18c81b51bd6275a0dac1b3144a277419689df0c2a24d40ab897d060a0af41498319136206d44df8bcf139506d6800849d00ca242a0abc1572156277a0abca2513ba24d418681b302ae276c0da894f03ba259c45681c5106a1c5c4c841dd9ae243bc8ba41c5836608e40f2830d0d2222b4102883503361f6434b860d1ec23cca0daca2513ba24d418681b5038a268440d89ca838b07d436b86391b4d06d60d98a2513ba3dc44b388ad106a1eac49a8991012e376c4d08639172e14345dc41b39362473c4ec4179960a3dcc13188aa82ef38140da41339c6206dc6a88633036607dc1c38aa31dea04947df4103898611c2080c5ff180502f602782aa80c7446c0328d888017018c64c8133189a04046748131007e002c0bb8c1d028e18bc97f8ecb174e02f406a8ce7005a2f641d1817919be0d0c66e81031b4a044c638802701d2339408d8c050802230c39f8cef21b2071486d410384da0a24081417980c632640058177183a4bfc3178ba702e244ac638417782ee337c0ee8179174d07760bb8cdf00c63264005810119d204cc62684ab19ba09d4075811b056a1cec9be81dc82ef018c64c8343026631340758cdd02361d043bc87511976018c64c800b068604cc19c8f6317360a92080c063193204cc626800b16c6053c0bb8cdd1d9606247038ce701aa036c5ec8ba70d323074075811b0e7e1cb489a8409020233b20bbc00b00c632640bac14f1c0e0b2427941499eea1642080c00b0802466c4614063829231c40318ce9224a040464a414980c633a40c0800b16c605546a08ba121fa007c7208698827704fc6c5806b89522f92031c063098606040058ceb00d62e9c6a082ed02ee337c0078ea50ddd01ae6758063001604046388ba102d643bc66f8c4d001e4fe4673876d092612646718b63098601ac9f686c880d704ec620806b223104ee2c58423209d0406675800b1fca1dc40808c1d02ea1bbc66f4063830233b40318493092e313409f8d9b192a4ea40a4848a80c7002c676853d137e130c5b1813b189a018c31f89b080c733ac0c0800b183a366c64a91a300c6339a09dcceb0302002c3ac90ef17b2366c64a91a319ce14f409d83a321fe1f5486842ed974e326464a8d4102ee368466f42eb883a2322099c00b028204cc7658ce6854301941124133941e30740a0800b27fa2e9c0998cdd068605e466f41338282002c9fe8ba7124603545ec80791c0e04cc06582a10e56029a150ca0f183a0ab40058f630eea1d4465d82a119be0ce467582ed169d0a8609a82f9055a09d41a582a1056504ce5ec84010812230c6769163096e4eea03fc3b903f1002e675800b189a14e403f8ce90ab2155c8778c9919ce3074067813306fe1d645ec82eb095e338c1cb82c51cd50dfe03f8ce90ab2002c62690ef0926443c6cd42eb9932002c626814502ce3eec638407f8016313402384c30022156c2a7807f092643bc0058c4d280631c467383a319da14e460e837f174e036c8368bd908120baa1bfc00b189a500c428407f8016313402384c30022))) (q (q (ReplayFast.packedGroup 6 0x78600681e087a7003430143cd801a1582000c00d0001026e006809a871b003427042f5801a0bd21bac00d06e90bce00682f286ff00342314281801a0a02169c00d05a50db600684e2812300340484011801a00421a7c00d0f490cce00685b483e300340f84313801a324a172c00d08bd0b4600682d0853b00345a24297801a2a5a143c00d0b8509ae0069408848b00346c6420f801a3e120cac00d1ebd063e0068f5a831300343304143801a3bd204fc00d1b3101de0068e5e80c30034732405f801a091202ec00d1c8d016e0068e42809700344014049801a38e2023c00d1c01011600683cc80570034015401d801a01da00dc6890bf2370441987c1106a1f643fd856b0c26166c48e93cd0d46486c926801b03ba191409e83bd238a1fa43a9820f031e06a200dc6130b3620c4857864480334b846ba8dbe801b01140258143001a10ac434800d028611e2006c01d001a14c400e81b32786221c00c805f10d10066006801d0366017402d8189028609ac44786bd008e2844025801b003201144718635092e057c5e6809f10c2003c2218f97050e2c5a023c01d0366227c02493c3110e017c4348635008d017e006887504d6223c0a1804b11350126006801d036621d4135888f00ba016c02f8061224e11c47fc4047808e00740068143092e1422023c00d003a09ac44788750286229c35e858a803b143c006826b00ba016c00d801900be018400e854b0aa6223c43a86bd224e18543548047113e057c43e8e1705f22cea023c01d0a963c4a00ece2d001a050c135805d00b6017c030801d111e212443a912727861274172401d803a21a4436887d04d6223c30a800d10ea011c9bd8860808f003443a826b111e050c43e92bb113e012c022918d0cda225c443859b17010076006887504d6223c287804b0092007444b8ad1108621043fd87c1242e221c4368d5f0b32165200ec00d10ea09ac447850f10da00748c6889f07ba4ce200ec3e5001a21d4135888f0286016c00c809f10c210e425e854f162d0036135805d00b6012c023805f00c20034447801d224e06544348297097e143c199887d10da4afc6f8884515a2005444b42979c5a00341f2819510d2050c025804518de205a0cac00d028615da00ec26b111e00340a1805d00b6012c00d8019008a017c03093c30a52140c528849d110e18740af889710d2166c1f28bc5080e102c2118511081210142ac816717910036006819508b6050c00e400d832a050c006801d852e229a006d3c304d6223c0d9888710fa2174436861302b611dc00e850f0a5e39ec1e1800d109900760a1801b003200740228b830c3a21a426185b6832b050c135804b0036006400e8045032a003c5c1861d0086205c47b419580ba006c088848b00ba016c02f806127d62ff20a1c05d00b60c4c0c4819504d60c4c0a1860f00b6018423786d30036006414e841b02be0f942d0938910210a760ca826b0626050c307829d0f32006c00c861d111e010c1a786f286270a740ca85b90626126c2ab861c86270a740ca826b00b6012c02380610aa2149c4708eeb08d90a760ca85cb04d60c4c1bf829d0aaa12dc1b686f0853b017400d811100ba017c02d8061053a449c43a887d0a3e006400d815f06fe0c4c4088c3b21d6114429b437f862621d4025801b0032011c2ad90ed0aae15340af83e507190c4e02e805b003600640c48313069f057c2d0431384d6016c0308195069e21d4447805d00be0a7489381b3267621043cd85cb0626215c46e886c869f21d4135888f00ba017c02d8061053a449c0d9933b107e37a442e905310f90a7643e85cb0e0e21d42e592db0a1e4f0c443826b111e065421a805b00c214ac2368869231a0f0c3d88896832b06541a7884906fe0ccc43a829d278614ac172c88710d221f4052845b10b90a760ca834f06fe0ccc17288530b960124022829d0b2d0cce44f85f900ba016c02f80610a52149c893887d1bda21a2172c37f113e0d3c0ca805d00b6017c030887d05ca14a4293912727b621a2172c0190036172c0228049045608dc0af887d032a0dfc2a8854d10ea165c172833302b621721bfc89f069e017402f805b00c20dfc8938615032a0064022804710fa4f6c4348451013e21849bd83e50a160f4a2cbc05d00be016c030912710ea1aa41a78615113e17e40ca84350c96165c405941b0e2611444308f1710d90dfe2e58706869f09ac447419584d6223c135805b00c211bc1a7837f0b9610d402e8049008a017c44f912710ba17e430a830507f606549d1885286ff09ac1bf852d111e06cc44f885d10fa21d42fc90531b7641fa1a7c26b086a0d3c199888f113e214c176884c869f016c030826b08de10d41a782f904d6017402d804500be0184447889f224e213430a82ed032a214c11b8204869f09ac02d806108de122c13d85cb04d6017402d804b0036011402f81131e7a3dc412791a527f60d3a13dc27b1819172e00d85cb0032374a2e5c5cb00ba016c0c485cb0b73012c02385550aba156c25f85b883df185c0f745a1803243b42d045cb80b6006404e85a08b63056c2e544bd8096011c6298d3485cb012c0238c8718fe1264622426b8b6209ac75882e5097a15742ad85b8897b16c4172804b008a12f42a985f4897b1ae4135c5b105ca45e402e805b0096011c02f806104d6157422b8555097e) (ReplayFast.packedGroup 6 0x334650800918a200fc067921d19e603b429c82e70ad2305460483e91a0600cc1cf91a911d6002a076c0cf21ba1a7c68780d39436141a067c0f1023e343c9fc8d0f00223ae40d940cd99422da468880cd0a7214fc29e8d071a160edc34c40cd81e20f940ab400980120332053c0cf014e341a004c0d30012443c14f40d3838634440048ca101da342c29e80d2818f031c2818bac81db2da40048ca103863444069853f1a0e04ec13d40d38366075c61481c3001203b42b384a9095e034c5b48bfd20da2f9421581d883af03b40e180090ace03c65b488aa81db00240e183e50aae343a053c0c70182029c5d6940d17b9033600480cd03860f92069d0ef001209ec06980cd0012070c6888d070ace10142578d0481a703342008009038634441f2920301a6009c683912f080a3412069d0ef001209ea066d0ef001232840e18d11036614fc13d8d06814f2da406680c70182337c5d68bdd1fc2034c1f083ef044d002650780a71a0e070c68880f11a1614ec0ab80a71a0e070c68880ed17ba1024078855f030e0022076cc2920da075c03dccf718f100260788d0b185204dc01780a71a0e0e8c0e18d110a7601ec249814116d201345ee80c505362eb414c8009068e03b467985e104d64ab453c8e49039a07041ea8d1319a20a548a1426b87b60df47b48c78801334046858c29026e00bc1d1853b00160d2c10b80ab00121cac68987d504d64ab426a429981e2342c6148137005e029c68383a30386344429d807b09260a6419f8cf30016072438f916124164ab496383d5116e451214dc0a71a0e2f74062804d01e2342c61483a30386344429d807b0282163c09b802f092644d439587d50e3a13540dd8109003a4ccc4af41d7a1963574773418b8832341207ad3f919ed029e0eb836a80f70e6c0eb839b0a7203c4685813f185204dc01790b901fa007ca018c79038634445b48d07074613840268bdd00f6031420480a71aae1cac1ea871d228603d45d68299206a0a6c680818b19a1138609f8c29280631e48368cf6873703c468581c31a220dac683853b02ad0dae0a08eca86b74ab41ad83b107ce1fac235913f142903c607882698ab2343a078d0ef18522da407884a917ca12bc0a081c312463b2c06a842b102e07664af8109133503c685c940318f203c46148be719ed03d667981c1039207340e38cd119be344c07a8cc08387070c07c8c5d02c1070e1b590ef185231e45c88cf701b624820c5c2190d3e09a43958755037a33040ec85710316344c0e1907086fb33cc0e384e119810dae87788b511fe2ff214fd0ef116902de16a850c80b304c424c8d031a260e6c016803f0a12337c1b5829f0f261e3c3ce837d123616042c185a30802334402c80b7017e2f72284c39b005a03240e587190f2a0daa281c0c120da2f72271c53f1a1e468c6834045808a49ba270ccf3039a12f62b98d12853b154c11240f581ea0a741a38cf281eb15c45b480f4853b0ab400f8027053a433a0ebc55b1a1d016e0eb805a897715649ff44b783a2016a111c223234d129e0a38db11ee63be224ed0ef115612ea24dc2c30669086e2cc821a892f216c4098f32891720d442186631c2911e615a917a88e317ec3b78f1688df156c008446d9ffa438c01c44679dae261a1c0c6cf07860e02231c501191d117e7048d85247e0ed222dc3c5078e1c2a211c4770f7d0ed623b9274871f4b24151438d802a26521c4c00703710a261ce8288870f3ff4871801086db0d742108b3486bb14540d9433381620bd2178c55901210a862cd856b0d9a079479985fd101a202c4048f950ffe354c27a86f8851b0d7463b420384a6131c101424f8212302a101c4750ad61aac3e441f18a1e05dc16d41b985b613a40d7c8d11a8d06560b088da80db25744ca8973051a251200bc0170c4e07c4036836c802f189c23380168293503c0e741278a32395c8048e2a80ff0e24293807f040612fa06ec05f1aa20ca42b79201094e0e1c33e868103ee065203fc52700fb0e241da407591624e82031c5ed0bce03640454051a2ea2004164832304ca1b5c028806300ea0d440e8845b0bb101d6071814100fe23541db855d0541018e028880105920c8c6ae834b233e0744211405185920c8c06e8051030e03841a58063150101468ba80dd0592099436b80511c4e500c74e8a3880a32004164917521de014406e814106460994964834b024e01d40d781d511aa0194a0184eb1f5e0bdc5b385590aa617b40fd80b3071e087403e4127a2ea03740a0880105920c8c132812705ee4e6c2f681b90666052446a41278282248c02e86c906663ee2028c2c9064645d406e8265024e500c1c6917d10020a1c4918f63049a03540288fb8824f0bdc178834518e903768ba880105920c8c1a6835103a2117c09388d500ca03749f4824d1eea217c07d40dd824e0c8c164834d11aa019422f91751f42362c400835103a2093c02e80dd1f7611ea127c32305920d3409388d500ca20041a881d122ea3624127910f1c4d049e22f82c906460d348ba86d71502019483a812688bf45d434b8ea088b70514122442391aa0b241db805b0699106e311936e85f70bec033440ba1ce473c862809b030a0bca203c41f1ee503fe3448584801b003407f4261801a098215ac00d056904ce006813285cf003417343e5801a19921eec00d0dc9)) (q (ReplayFast.packedGroup 6 0xe3c1a28d690bce0cfc1328185068e092c00b8a7f0545020e1a28083084a0022042cc550011020e1a28347067e242a040c3450012061402f8087068a0204054833f046e36d4042808306020c3455380970921021622e860d06de0fdc1fc80852281020e51e893c8103021c1a38345030a02a419f8db50492017c11b82b50ab23b7c04180810156151451980bf0b32166c0638a3d208628a2063c301270d02fe30a8f77016f059449e40ab8b7e1b22054c34505a9021e1a282d5010d029e7f8859e810f0d140418d5d18a9020e1a2800881030204182830114590206503830d15b101ee350831b09424ae203cd06d0067323c71e803316fe035419493f5016501c639089ce80b724a40ad893280672dfc71e8bb902e200cc02d826d050a43bc1a28d0c80b705c4019802d028e03546c5811325fe316c00f80e9068a0d0c01f80b3001633f40e480c9025e046c39f8e1d07261da41ee405980ca1b1202bc3bb03f100ee03889d28013002400680c719410036004800d17ba02fc5d680c51a0e4fe46874009814e012c02b8eb900b633cc29c83470016342c01d84c500b22f740048c51006630a407584ab067a2eb46808079042e4c74324405b8066012c01d92ad014e342c26280571a0e0e8c0048c51185203ac01782ad06fa2d8201dc04b1a16029c02b8d070a7634441d18539001231440198c2901d604ac01f803b0996016c085826d000e0204679807b0ef50206053804b00ae3ae429c8d0b1a0e14ec688803b09260cf445c407b809600cc15681c11d2e15fc4118cd080b70024628803318522874398403b801231440198c29082e00246288033185204ac075804b1a16029c29c80571a0e0e8c29d8d11021609b400386ad0076135a02bc05917ba029c29c804b1a1600246288033185203ac095807b0106341402d8d111c6614f43248ca11a1e1cfc3a180e306b61df43dd8081175a015c26b90db055e1ee4679405b806609ec053853900f602ac0418d050756012c685800918a200cc61480eb025600fc5b480e3015211ac1ea805b0926132433c838b238207f468183550c4e1c9450f8367003a1e3c0a6873719e6042c0e6826d1d2e3c2c689405b814e14e40418d050152038c055804b1a1600246288033185203ac095803f00ae016c3dc8cf30392073466f86551a25020e03d805917ba029c29c804b1a1600246288033185203ac095803f073212644728d110156016c05b80e3010e340c36183d50862020c3ca826d0fa6001c35684d6816f00cc13d40ab809600cc9568d0f07ce02da03dc05917ba012c685800918a200cc614840100f602ac5fc8d0480b700bc7e286ad00b502ae200805917ba012c685800918a200cc61480eb082a38cc3248d0f0e7e1cb489a93f9175901ee053804b1a16132402b4059814e14e40258d0b16d20164688853b1a0e01ec1c983990316232203dc04b1a16029c02c8d110a76341c06c853d194200247198c51006630a4075812b005e00fc03d840108323414055891b1a06021c07a40ab8096002402c8e331a1631440198c2901d61e8c3a1864880f700cc6149173205201ea043c3b101e10166053804b0156341402c8eb9001b03b404390cb02c237940068efc81db31e483680ed175903c60dd837d029a007202cc04b1a160024628853900662da420e902905d62eb41d883b9255a0162055c0ab014d03b6019816d185102ae02580ab1d7200cc614915114b601ea055d1b301e1029e0198009014e012c71980ab03660ad45c8916b0b3d02ae0198c0d05ce06ca053c04b1a1600246288033185203ac02b90df01ee03b402b80ab0f6e012c685800918a200cc61480eb255a343c3e8937d00220ad42ad8d111a0e04740538bdc823b012c68580331852002462888e5222e468468240a78ca2029a07bc0570096342c0048c51006630a4075812b005e00fc07ac7110e721922076c057001231440198c2901d600bc6798b610096342c0048c51006630a4095837d255a00ec26a40578096342c0048c51006630a4075812b00ae0e8c1cf83a71a0e340c689827b069e33cc08e87410e761de439985731d2e0ffc26882b6815700246288033203630a2053cd1303960d1c66f404b81ea015c02580ed1942029c29c800918a200cc614812b04f615e460688b51a0e0ad468881830e961d3c39387390f42201424980f71fc24dac5ee800b081202ac11d844c81ef14e41ea8449089e100435e821c81eb012c0768ca1014e14e40048c51006630a4095802f007e09ec68380f50e3a1d342a040f5872e0e746828d0306b203b40198579213a3032076c2690095016e0178e1d000e1cd48a6404b81da002462880331852012c1d983ad1a0a343c87c8d031a0e0024628873f0f3e44b407b8d10809703b4683800918a200cc61480eb025603d40a7822509e6124c356811d0e821cfc3bc804b19e6016c1ef8cd1096e002c0e482ba809700246288033185204ac017803f00961afc0058d1301a20e945d7405b801231440198c29025600bc01f8cf31d2e016c00580d1039238748aa83a5097a340a09dc397058903d607a8c79194200cc2bc8c0d01ee344427181b281ef034c283869f0d2a001a07acca10066059c61440f198f200cc61480f5172103b6019940104f5033e07b8be4819b156c765403380662da483180f717ca438a019c0f11a16) (ReplayFast.packedGroup 6 0x3bb450b41b9944a025c29c81b587aa14140494115812e04540494097812e05f6789811588f2172204bc99908ce275476b809702b60584231409788ce275404b80811aaa2a244dd897108ee4df4129810901ea393204bc9bb1f220c5400a808126fa11dc34589b12466163c082848d0f7a1f14704882709f219346fb89ec8103005404b90851dae02046ee89db000e04e40b0811502fa172459e417d92da260c4f882fd1c5e31dc28989a6822b058409c896d0dea4eac1464081812e3b5c00a90850db204e4789850113b6045404081e913a20be44b6825305c21e0c3a38df10efe1e6c4db8693021211dc83e40979dae025c36c8080812f04541c68015012e4bd44db896d060207a416b813902f906c616480c68307345410b8bf282f317a4792416f801a002a06cc3071f55022e36b841301b23834045416b99962f441098bd682a707ec015411f857e0b0400e411786862e42066d3d70aca06ca047c3910e060872046c08d12da023c0b0813912da323c1c3824f136d023e37a8ed713de1a44185881b1ede3cdc49d89a7106a20cc41689c50a4e38246a9808f12aa188c03f89e313fa15ac71581e51ede20d43ec875d0c0220b441989a706161a4429c8891112a1b3c80f87fd132a13d4205881913d2095412b82ed1e66116c1d2937f0f6a1122047c6010d220b5c44888950d9e0834713891702aa278c4fe8de30ad6186c6fe831d0f161e24047881909fa095412b83c7078a1c32047c6cf090211fc27a87e903d6079c387408d92da0d74003808d13de1a44185881b1e6e103c71589a7138a05dc4f1408d9dae058409c8c90810f058404386af1921021e350847726fa042475f406d800e02b409081b8807b0ce41a1800d062a3b5c87181611fe22dfc28285590ab62fa40b0803d12b227544cc89870eb624fa01ecbe9010e01b40058c23278e119422084390676072409e810917164f7c01e8bc08113003407280cd022e14142ac854f1fe21ba4709818306721b9c0448ed702c21b4c0478157021a03b4046811f004647ca08fd2cd00c240cc115408d8c72023417a40ed84ce4b2a047c08f043a47ec31c8429276e17cc94091ea811f03b404740898da6039400681b703c202242c690b882230e8c53c81092209043680582a481e7251c290894c81db129426940e58686002416a81a4813b32fc65e827919e1023e6c88bbf13d1020e2ac82d2809305e44cc40218072023c010814b15ae04447fe869f16ea4522010c021007200349504021849a3d1c909809d079e18240418039011e3c548d4800d004236ac61d8f83118d0086126809d00920cdc006824b011e007c01083410492473c0728551220e3bc48fa40838daa1672024c08f0072092c006848f0296012412283b3077634740768083242503b6047800d007203cc247408f8072092c8e7800d023e03942b4865308c2470c3278077011e05ac086816f049600348e7811f01ca00e42b480770ca611848e1864f011e05ac086830f01da38f2047c00d091e20441a08e0f02a603e404781b482df2ce4707890482d700348e7811f01ca00e42b484612386437471e411f8072473c0068563179626c2079d125167100e601c80f3001a473c0e08e11023e0cdc1a0816b02de32e46d588c7015905be08f831101e600340d8416b823e03cc00691cf038232dc4868e9e823f03cc006811f1dae37749098b86823f03cc006811f23522ff208fc1b301e600348e781c11c2208549fc8dab0cf61cf4463816f02d6305a079c1c3001a3ff400881b3239e070454a800d239e070470881c31ffa00440d980f304924fe48cf8723140a047c73b8c67118e05a465a411f801a473c0e08723140a047c3d48c67068232920e1cf910073141c00680110502155c048803881e700348928011142600348928011036600348e781c1224a2a54329864f01e624120e0c2b501c9062e51a89f28307352c76b83870a0205847f88b8c82f3263428f898e82db003432f4165802215a20abc01f004a128a0a6c0110e4606ca0a3c0910ac904be3548a6882570f8c94c411d8d12210441f87c10e263b6c22540eb847608f470e4039a39e27bc00680390502271c35284c31de227944e98377135203ac0a5812b056a047419b848e825715941e8850a823b003401c828122f227cc51a824912ae3bc44f2861f13a6473c4f789c70d4a26e423a84c3127a093429b82b501d639f40a8814b0b32031c3e782f906e635f447d88fd130a3cf44cb9213186625ba08dc185030e0034189865e822727c49b289d081270f5434e80930302044c04981812542024c0c08e3d0d3a4372089d1e7084d024e0898cb30236024c34e8eb4823732cc08980970d3a369449792b3124d044e1ea8745196502e661b8d1f072a34a2042c3170109022e05c862b0115042e13182cd02161a7c7298593041a16bc166869f04c609740bc8657054d042e12e840681ef1b5425340f582b6117a078c1f1118d032e065857481db383c976408d811a0712075cfc305e5018e2f8806281d30cac97040e18aae11ba063c34b001a0d3205fc3cb22ed0226044822a81570c1473840a985fa10da041c60907ed005e51c85e31add00361a282d5002e03841a38083067e0d1497f8b5b1fb63154006408792b60c6c4a040838282005c7c94081930600544c24017810602041a3833f04ca)))) (q (q (q (ReplayFast.packedGroup 6 0x17e4344917b0a5626bc454899a826303bc098917b026f005429c850f0a52460c4de89c311b2271a098d17b01de0ad426384930d1604c408886bd1a8904c62638493064e38ec91490ab056a351433984931a8a1af458c93d313c1044600a89eb0d9626d44c08eb7281e42948bd81cf134a270c4f0850f040625aa077c11101de3842088c62926364c140888131135a262c708850f1daa26ba098c1111c2218a498d93050a1e0ad4098898d1eaa26f2098c4c70d4a35142a8865f092a1972088c62926364c144e289b7132a1a3c708850f1d8e2742077c015260a271c4dc89ef098e18a415a8d450aa214d2075c0150a16000408d8564811b02349f18015000202349d283190e06477c9828161192200ec03885f901d6056c589897681d7005401d887b10ee25ec4a689cd060a23c40f7800912ca164c09c408d802a00040468161192200ec360862101d625ec182840302723ac403885f912222f0c1fd8319106a20b44a687d91aa604cc48c40eb802a00ec40d8767060a3e044c1881d12ed023600a8401000202340758d4b0222065c9ed812d13d203bc4da412d81c2046c04d4111937600544f98b130c0224fa075c01509ba1ab404686d70002124c29c83e51a96351c070850b1a7e033c1ea83a3187e04dc26c87d702de0344725864101d64f6c58989ba81d7005409b802f113a26e4075810912ae3dc44b7408d8002023426e83e50d0e0b0c072408d93a202344ea40ef903a0232062ced11fde15a2060d17300f1014e56a88ca800300040b085290a4e143c02989d5133e023402889d0811b005416e89d280a7005400081611c1e055429485270a1e014c4f989a902be47644f740538a52149c28787f300a6378c4898e2b1be220dc7b79003018225ac4af8eb1278a0232060c69f04be12c449b8ac31271014e4d583c309f637c441b9003127d000600a81110a52149c00084930a72323c03c8bf318b60134077813d0182154c0628d4500a621dc4508863280e20743e840c1802a124c000811118b6323c077807917e614e465980c121ae04b457d40c5991e03bc5ba84930a7215542a980db1a76351406283a30c9204c486f873f1dde04ec0dd8d2d019e4b040c283a8819f005423680cf20c504f600a8001191e03bc03c804d1c7a2dfc5dc85550aa600b40b88ab91a7635140068009074604c40058eef03924fb467e4111802a00045ce8555001a002c25684b3092614e40b98d8b01ca34ec0688d4519fa01e461e81c9027a0134017811082e72dd45f2415f9d62005426e89eb13a6149c4d4852913e6000428789b9257e37c4422935f063200544dc8b751ee625bc0848c3d248e362c818916e80b7370c41a87d90f6617e4289843d216a08443388624802b005402d41538a7a05ca07cc5311969039e8da815f01f22cca05dc145226102ce9cd815305ed02864f6896b0daa0cac8bd849b039d024e21e8900811337ec10d8e34810315ac30d901e802b05f400a403d8d3e09747424039976232a200ac2d5062a00e431d8f13070e140434d82d50c16005476b819f264e028423d81850112061c19c8195016600f201cc0931dae00e404086a1136a0b8c4e740398d363c4c3058501033e0e1c07082b50236384c01c83cd1d1a197c1dd85bd264e028405d8b4901ce007426f821c838b427c24b826f0541070e4e983eb13e506d60a481b5001e001c04089ef00120c149b041b5838645ec0a489db010227bc4f8848b0fb218542fc81c512aa0ca449d830d1ff213b44e286a70369071649d89f1029202044ed89ef061a0bb411c8ff9001210d400589c50086003454a41c3838645ec4f841c38292276c37a93aa837303b42c688cd03ee00aa0dac13313c505260da896d051605244f88615036a25b497a89ef0bf24bd44c189ef060a27c41fd895512760a4c0a089e30ad60af418c81e913a2058409c8bcf1036177c2d88b5d191e27144d389950a1e2f940708db3079618e425a8428836b09b40a489f1011a27420a4c9d1010227bc2fc814912da22b4185882d1c1236140dc90ab0a5206d20dcc9ef12da0c2c34889d1130604e405592430a1e0cb44aa41b5938a14ac7c489a683133bec03c4115857a04520a0c2bd04ba0ca491e4127a8060662086c18903aa08ba05ec6df0dc2199c33485cf03be0b82043c2530d1a2062036c50700b73b5c02d863b160200540038081012628940438a4f017a10f40368e071a9e34fa036c093160228940438a4f02c2005437a806c817b25d44cf81b91259021e0438b0101261bd400a8388810f0b54580816100b618ec00a8007144a010c0bb8121010e00340728f631c0e0ce42e3810d0282395474584a4810f2d4423d405b8126289402d85150842293c0108847036a263a02dca250102024c16a8b01002a001c043816103861a843698c9100b601c44b28a6305f6181c010868d063225346a587f91c2616ec373859927f227345c68cc9024e3ff46c58bd5219e26f405e84be8387056c6484087960225ec4ad80810d1a2c0400a80070126289428a8086838303c44e641b9860214545f08c64822b0ca406340978646031a049c093012e045476b898713aa24fc1e489ba8127024c08a8466812704544f681b9012e024c08a80e107aa3b5c0408f910c0e008432e8d550c22189c36081c1144226bc5488c0f059d070620889ff1456) (ReplayFast.packedGroup 6 0x26aa04fc1eb22f226ac4cd809f131211848738021009d027e8e789a7133607ac78b88330f361f043028d7914de1a7c0ec40998bf220d441687d91aa638ac37f93390836268c18c899d0266251a046c02121ce11844cd804f928e20ec4ba828b064609940ec823b011a4f7a00dc04f0c2a031434486a107a605846e1882d057a354c6e783191b6643bc00d813d04a9006e0278615018a1a843448dc3105a354c6e7831925c20af46d990ef161a064c05f825d15e6048c41987c106f22c741e981610df2006c28785f9013e026406e8141019e03cc1e685ad07b903764e68ded1345026603f88e70c720ccc934404f818a1a841e9825d0d3e26044e789b51e8a3cb4287836d134a0af404c883b00e2254c9ab83290c72264c6d9804f1dc902660b0807116b9006e1ae801a80eb1a84359881f1aa603746fe406b89ba0314261819f03be1a2c0358131013205f412e80750406072c1fa80dd9e1a0c649a6409980d604c426e80c503be1a2c0e686a109be136c261825301ba080c0e586b30ad620848f781e080eb130c821856f0b320c641fa406b8dea083412684dd018a00e4350806b03e201d409881cd0dda05f203ac61501321a8426e84c3256a17e403a911110661f0435985990b36239c03f80f383ea0c6c07941f592ee25ec7968f4a80d7137406286a1098607d4344820f256a17e430a93a1063242f441a883322e2143c3fd87c100d612bc25487c70d6617a479c88e6841f254c03d898083eb137406286a109860784098819f03be08940e6862325721a2c813884307ea030c03f815f260e07aa0f8c95313024bc44b541a3885a3d9a0cac57f07763a620c4c06d1a95060e4a58235138104064a689490202251205ec15b26e236ec05e407780ee384a0b3cf8101a504be28f812e82cb0b2419480c7032a3dcc47c84e509ce17041ee837e81a71a7c7b982c304ba019420f80d316e904de07b81b2824f29bc8569208822f0cdc0054019a0b20af412e801922e1043e0f6831b0c461bea07cc6290a6d03de195801081bf37a4389883881571a246e1882d1c12037c05589cd0482267a06fc97f048225d2062c1b513d100466c98010814b017c1a840119cea00444e78707056a004471d93a52452254c4f089a51386062468a8bf30432371c99040538592235472e857f054a232c0ea878c80234e9435e80df014a0f9400880531c7902967d7800d001648a49d286bd018a38ec0528183056a1c1a052c943129625444a6884f014a251a06fc0f7024d014e9d286bd01be059402980f781f20582029d3a50d7a037c0b280db056a003407b810f04aa045c60093a50daa06143828d6b2422014c15c410f9c764e9409f8257021d03de5c880f701dd037e9d286bd0aaa049c9d28e3b2382037c9148dc50172155415a8539173a35146478c5b18d204dca034127a74a1af409380110ad248149504127a74a1af40088e3b027e1dc40b091f7182a0ba40cc40f99c764e948fb8265024e3eba062c0c51fde0042071cdb70e2233d43c3831e811b07d477d82f68107020c72e407d85b603e201ec1610d82323a01cc03d0072275201ec0e309ba137c261852700fa279c01e89f103ae4f344f6862b0a4e159413a8374807b13744f8852700fa279c0eb84c30ab24f3404d89ec8073038c26e89ab02ce15642a5808d137611dc0eb85dd098600e4246879b10663f4c49f4039935626ec082810912e21a7c0d18409080a00f48148bfd08f600e40b082e91c1e3a1201ec817169600f20d1c69f16da2f1c5d981612052097c742881682cf26ac07180c1811a00042b280c10275038e2a889d501c626ac2ae855709ba075c2ee89bb09be130c23b816713da3e0c234820f13321814189843f12e21a7c0d1416788ee370c6598833105a1e6c704848d02ce48aa071c4dd13e2075c261807d08ae279c9e689ec819f010c26f84db00ca0be40da80cf0d420734071817d0dda037409840e38dea01fc6d9825d002a441c035856f044a2daa067c065036a1a8426182f90bf21a2436e88330f821adc35982ad0b3202fc0ca8db320d23c6c03540bf804e007c0928cfe8037006c28781e1036624cc1868009008601be0368bca8037143c8bd88c7001a002c4998239129a18e4713893303c20c34004887b10ee231c0f8850f010a164c0e0801b0369012606780d501b6038c0378d89053a156456b90e31116352c10e835f017e233c02440cfa7fe12ec22c8b75019d095e14280e484ab2dfc7f88bfe849f09b413b80e519f907d60fa8f48849b28f405b417780fe05da0dec1bd04971d5c18e41518776054400e41c38002157a00ac0150385062e00a818a847b005457c4085802a02120d2c015034900ee00a803a816f005405b423b802a11b2117c01507e108b600a8e86832f00540cb422b802a08b2113c01518a9089600a93848133005404c421b802a4d12061c0150185085e00a89fa842b00549c74211802a4db2101c015261107f600a8eae83e3005459f41ef802a271a0f5c0151351079e00a89ee83c300544e941df802a26e20ebc01513e5073600a8984839700544f2419f802a27aa0cac015062d05f600a896e82e700544cb415f802a24f20a4cb07139904f600a850a8277327c5f94139829e015a098c01512ad027604e827281df03bc098814913d104c6a078015026226b407789b51372)) (q (ReplayFast.packedGroup 6 0x99427b805f0672012c024800d0dc6061c2a985590aba053c5bf94030552015c6a5865f1802134a02fc097009705d42ac8187067a0d0c07282cb023e054426d83b30092012c79e82ef0fb6212a025c161172100fe04681d6804f1a2400f91cf004a1a84013850f0a42033422b804e804f3cdc6a58f45000226b200fc01f001a473c01280270bca17ac746931b1b5e013c6a585210a3a2664982898c804f2dd4025801f07fa009c8e7801f132a1a2401f802500120ce400889991e6e206c4c686d1009d012e01f800d009611846048fa904a9012e06d855f03863fc42d9884701f100fe00f800d120615742a9865f17460f740ed8d4b009641b4621803e8097331c00583fd17720804495403f8276013a00fd1cf004a012c01f800d0aba197c481814f05f20f5400581870672007c1ee81f91a2a076c66c8cc7042606f40ad810080970f5405383d500963ea45dc404b801205c478e8c8e807f473c0128d45001a002c0c0863b05f23ef441a88370f561d1c722931f009604148778c5b04ae3fdc0bf803f0fc633f406482428097473c0128fbd106a1eac6a28c3d0096143c2af843508ae0f6402784871bde03bc4dd404b9f7a20b470483d51cb2055412a403393e200cc4e28025257626da019c12d1d622dd40008d4b022618ac22b86d1025615946588995030e028c4674025935e009401981e113a226f478b88330f821e6c30286cb0d4a131c23a8d790d3e012c138896480972dcc1788b6e804b26bc0f080331e2e20d43d583d501d60094499403383c2263c07b80330096149c205404b806627444ea86a108c21a24027804b01363e0c2b4850f09860a048468da32789012e230811a80672754230860913a200cc025804f043a14dc33c8b77028e205c06b88f51fdd012e4de89d10d4211843448e770b32012c02f8f830ad2143c26186b3103e354c7158ef11399017e006884680970ad40488559135e012c5564033937a00cc94a8a37012215641f189af0097131c5b84033937a2754230804f0a6e377c0a388410f8200cc2cc816c8067357c4d74027861a24aa012c43508ae3604027401f8492240c32f90e71c2606140c38ff107ba12ec09c810d180e00cc1928160802f3e3c00b804b003e0bf402881cc802f007c01280171f1e01940f791cf02be06cc18c808d03ae067c99d8117107e08bc6b183250169007e00b817d003e04c40858027045e045a013c17d00be009c6d6405f82fa007c098810b001a08bc0054027846e0094046801f0262042c0cf81b3002e0c647c781d702be04a479385fd09d623e42cc876101261a9c0278089039500967c78017063202340eb84dd03de01440e6822d02c6078200fc329002f014400b401d848e02bc1024017839a3e3c04681d70592031c17c806503de1aa400b867d0d0209440ca8e990176166415481d5003a4094098401d834e3e3c16480c700ca07bc8e7819f011a075c0db81cb100e3724420933b0366139c1ee80a4802f3e3c16480c700ca0a8c1528145240603f40138025003e005c0be869f11f209841dd80570bc617a42f885d71bea017c3378230802f02340eb8f8f0592031c03282a5240603f40c58145054607bc35482f900ce04c40d680171472029402f801d01aa05e205ad0870399024e28d809280a70cac164805306a1023605b87d91b2604c4046819f01ba02340cf80f7036602d4027843d01960cac05b87d90f66364c09886190b32030c947905906e6143c20685cd045e057205ac0cb03ce0cac07b808d0c6a44f438481ef03c2143c07980c303be3ca43ef8f8b016a00ea079c08d033e02dc3ec8d9302620376799815e81970cac07b808d033e0b2406382b11f1d02de09b80dd011a067c065843d009e18d43c080b701e60c6438240f39b2604c40e681ed00760b7a065c0cb0a1e07842898e2f009d032e06581cd01bb1f840ef81e125062a4c02740cb8fc20784065905303dd032e0f087e1019614b4483804e81970b5c3f885430a8e060401d816118cd026692e81ca811b18ec10a404f8132023400c804f036607ac4cd80cb135629c44ce828b12be231c299812100da234a065c04f003202d6193828b00a2027e0038706813302648e789a48133266c0278099134a143c4638e03003102664d389a50032026485d89aa8133013c9be81b303d6269443388630d423cfc2668435023a38ac37c89a30c4602d44a3408d83d61a3c4cd4019933600646c9804f03d625d44d5808d134e473c4d28f7b26b2231c04c408d809e06cc0f586a1266a267a00cc1eb12ea251c00c89ab0f0a24b200cc0191336013c0d981eb22f226949ac88330f361a3c4ce8ff3039e076200cc1eb133645e44d29359105a36144ba894703da00644af8f53133d006619586d5057a0cd400c404f933607ac347808d134a17e44cf804f0a1e00041b885370dc625d2027c1eb009e267495d917b1355013e23b81eb011a26942fc907910661e6c347940f1356033c4af81d90846123426181eb011a503c4d580cf0242257c18581d900123dec24989a50bf241e441b8747106a1f643fd8539013e30fc0708c3507ca0604006816f067205fc0278643185604cc06586f70342268a067cf810035027e0ec8121187902360f5899b013e267404689891e2e20b47048001133e04f49ab923b02aa25d412a828b024102360f59179011a) (ReplayFast.packedGroup 6 0x25404740458176073404c883f1ac6011412982fd0171011604c88410f8207bc00b81e702fa030c0f7809910821e6c3e080bb018e1a7c0e6883f1ac6210c3ae8017007e166404a80490122024c0af822d033607a47a88d61044a05cc0508071008a0f9c27488d1047a1c02063c25d039a00fc00b81e70d42077c6af8599208604c458d82f9024d0316129821705c1030e6af81de81830a2c0be40bb811a062c1918099002e079c0f7884103be1f043e69209093e0ab408c8fda813300fc00b81e70d4202640e680c11c561be40e58623046a04c204cc0750132030416b80bb044d030601f81ef0a3e078203ac25302fa01d405dc03f002e079c3508aff026238ac0a081ca80eb00fc0f7851f0a3206cc01f801703ce077c263825302fa19a43508aff026205040e58025012a01d204cc0990efe02e617080b783d2057a04cc1ef007e005c0f386a1204a04c40ef87c1002e079c01f86cd0d1611d46af8f95013102d60cb81e0816705cc0fe8e58805300840268080804f009c014401f803e00a200dc63b003502b631d80ce804b0094014407780ee00a2045c08b005102a68e78028814f046c01440a58bb600a2051cdd700510086010802881434d2c014409f9b5600a204dd3e10051025e1728028812b18ec061406980d200a2049d15d005102469678028811f39dc0144081a63600a203ed2c3005101e694d802880e3439c014406fa2f200a2035c1590051019e93e802880bf2ab4014405da53200a202cce8d0051015e2d4802880a718b4014404d8c5600a2025c627005101263028028808b114c014404388ae00a201cc65b005100ce32f802880631a3c41984770d4e1b342b58819105a354c6fe88350fb21fec2fc88f3100e06fc0c8824b035100be0178331001d00be01786e3064e027a017c3271f9e3cf2016c5210fb9006600c80c4805326d4014819f0d1e00b49ce8938805b00c44f68029033e20b46c2802d0d521a9c35089c313c227a4164816712d6220c4a983291aa2410c0db863301da02fc1d78ed903ee063a016c03113da00b40cf9335139d00a64c0803113da00b429c802f033e0a2c49c896b0c02359c184882d1aa638ac4f0823512a64b544f48801219e00a2018c9cf033e00b434788a3009e4a0c6f888371ef224e2011d1bf1aa206dc8f28633004500460088352805b06cc0cf868f111a22240188981060a00b44f4811113da01ec7ce8953106a20cc416875d0f361f046a9803312d61a7c15e825d003605044e189e11abe482448f8a6f24e237f42cc85a3090a0d94082810705b244149298291127220541bd4033833e2604016868f13d204444f686a111de273a016c19f13020c14019896b04a6042401c89c3005a27b46c7816515c100e60cf84dd00020f940c08071015100ce7c089c304da067c4c089391fa620b46a980a102ca1aa44a983ed0ced00c602881b30dc627b416b819f0d1e27a4350828b12d60c2c0848f6d106620dc3e087471f62099419189390c0200c410691e31c4e27840aa8dff01b205ec18e809503a500c60cf860106163db441982650f3621944e18001106a04244a981e5139e47dc23b881d08463b8c0278365098601fc1b1815713c20664059808111fe264c2288044805b0cac00740298d2e16ac8db857d0bc21642011c679004600a433e91eb0bce47e2008c011018d006601981e680230c8c19b824d0011003e018802d0022006416480c7001e0d42018c031005a18dc71d80528063004400781b0805b00b48b381b1059219f402c402d8e0e12b47c7400f804200c4016850f05f2003c06280170072010c2fc804910161c4c3704049806213c400b85f9046e191c2cc91cc808727844f68e2b107e1c4c5454039801e03141a085d6801f003c0164031805a00c4007c6ad001d00c619b863722f2031419b8341001a1a1c0328b891c76051473980fa805b45ec010803103663af4018802d027e06cc0068cb5007246a48878042807304fc00680ac805b0034018807d001a0cdc1a081b3005a00e45ff800d066e0d040d9802d00720aa40e8803108f63a7c0568fdf20da4fe4934851680730aa40e88049029601b401c404997962a549fc814d140a05a4633402d8682313c19b82a922de00340d980312352088c0268b7b009223b48928bcb152a3974391822b005a06bc28b853d19f610045f78cc518b2347c11981c70e220e8405c820b1a91012600681b3235200c475e8b9480871c8c0a98b9480732f2c12293d6806306cc0108031008600bc0c44031801a01ba017c36d13d900667fd800b830e015c02e81bb0d5a00e42ac801916ea01242ae800d0096002c67e8c3d026a00bc60081390d76076c66c82b9198e063462d824f0eee08e4018402f8096156467e8049187a04d4017855d1a76154c6a584e50a722cdc696808f1d6e134a02bc0190092154c2ac855d0a720034025814f09de0d841dd83b31802002c6a58d3b19fa30f46968c2f0392019a01cc019001a053c143890309dd006600c80570ab21574006816109ba130c07780c50072002c69d8c8f00d61a8403885f90c860f0200cc55900ae058403c85530aba003462180c10031015e02f84db07ba06ec00681870aa615642ae85390096053c261832304ca0a2c15182a500ae12bc6a5800b18022cc469d8cfd1a5a00bc033c135166d017e02f8339030e))) (q (q (ReplayFast.packedGroup 6 0x3600681b30516004c4bd835d049a0004145812f1036037c4bc880b107e38ac4bf8f4b028216644a1862314ae260c0548f331251004e0d98001002608b405e894d00f60fec01c89d080270004182801301520ca400682bd03661bd400e802d105a354c7158ebd017e4b84076801a805b00040168fd713a100b61ae8908803b00340a081b3000202f44e6401b905a354c41a87fb034e1bd430d86a70b1238ac1b9850f118e0a5c02382290162018401d4013801a06cc0008013060a3fe405e81671379004e00680010dea06d400d81150d121a8416d82f911d1003600086f5003a00b401b80130b0225ec59781c1129a410c00685ab006900e62fc80a8805725e4376894a802706cc01c8001003a1a4401682270dbe20b46a98e2b0a36013c6fe83190a1e20d43fd88330d4e186c2b580370dea1b2c4bd89331d7a094c812860103d220644a687e908e618e41de803b03e607dc0158013085100ae1b983850b12050c01581a723a1004e21a861b0d4e00ec31c8001003a1a440d984b9234a13042618145277e0884057854900260b440c081a3069100ee31c803b097210cc2608429028a4efc00981ad031d00ee31c8373070616240d3818e8073273401bc02d0002007434881b306ba42fc01b82270dbe037c416883f1c121bf47158de30076052482180010072015a01dc001009e239c0228b2f1eba00ec4a54045809e25e401d8f4a806b00d4000403f8616000201dc00100fa00e62d5803590e206d2016c01d0366000437a8035009e231c016862100021a4449986010612307c88886a713a22834054843d00e500d6000801d03663dbc4168d5310661f0437a803b12660994191803500722734715850f007e4eac38d809f135e04840368c3300ba263a01fc001003a3dbc4168d531c56143c41a87fb10020b24090806d034e433c04e88070d2e01947954035800200740d98f6f105a354c37a82db137a38ac01a8623141900ee000801d03663dbc4168d531c120c2c348835d217e378c71581551c4e00ec01c81831262188c27680510ba500ee715895113fa4dca01cc17700a2001a01bc001005b0c2c40d401d834a00b44b681b3006e46144b486a70002028c30a801d124d00de0008941015200dc4ae844300e6249a01bc001128202a42fc83fb12b618344008927219e08e48db85990b8900b604281b300021a84493802d1282188c00e402d800206cc350823512d2186c00ec82b12c9005e0d9800111261a8c0248208802b1964000400d80ce2532000c03f002e079c350807500021be40468015001a04c401b828b008a069401f8075002e079c35080010df2143c0bb81cb02fa1a340af82651b9e0c640f091f703320494023801d005a01342fe809504360712016c02d007e01d400b81e70d42000437c850f07e610bc0b984351566010a00ec125003a398c6f0401d8bda07ec03182f4801b00dc1458045007e01d400b81e70d42000437c850f005a04846e783191c4e00748fb8de5001a02c4731806101ce130467f84df1431003600e8e271d8218e475983f3001a04f49504037807e005c0f386a100ea000437c808d002a011401f801703ce1a8403a80011b9e08940e6803b02c22d740f086390632057c04284110d3e2f9415e8173090618340dc402d807e01d400b81e70d4200040fe86f8800300b40e680c1006e21043e08045007e005c0f386a10d1a008401c8053006600042cc86b30986029c1e64053807200dc01081b300a61664019405390821f0401f801703ce1a8473381de807300dc022808d0072000402180e1002a352a01cc053006e005c01c813102be008401681cd064609b413286d7108a1c54022800700d201dc33f849c80ef06cc21a86d700ee0bdc2f68c7b163e151a03bc26d1c7e4814737816a80d307f401f405384da005c01f8053000e00b40e6832303fa345a029c02d039a0c8c01b8045011a000402180151a2d00e601681cd046a072c01b88430ff600fc04d802100d2069c40380490b32022c0504037805a073413288410f82210c3fd801703ce00dc19782350396161c0d382a3055a0a2c926868d02f900de42187d9008a005c01f813102be3ccc2cc80951c6a02d2016c83f1ac6210c3ec803f002e079c35082d7011e078401b8039026208946188675005a013c0af8045002e3ccc04480948073023c41f803900ee06cc01b88410f82210c3ec801703ce0c6402981cb1bee077a03bc037011e21043e088430fb21fec41f8075008a00fc00b81e70d421b3401c831900a6072c04a856b0b0e069c970817d0d1a021c23980012161014e03a8045026617f40af40399ac607847f1817d1bd2290417c8114806f078404782d7107e358c6f4803f002e079c3508039026208946188675005a013c0ef803f243200dc0b98029036500e605b802103c2023c16b883f1ac637a442187fb008a00fc0298329018a05f40a082bd1b664b840e58123034e06b44038599009200e403b80970165023e16b803a80eb011401f86230c42186c098804f1c0a072a022c1df007e023c30d81cb0c4604c48218599008a055471381cd0ba207bc00b81e70d9a357c80b881f1aa601d2047c03f011e08f402781ef1bbe20fc6f481e108fa39ea047c08f02e600fc0f7937b03c1023e0f7801703ce077c263803f03c231841df884106e61f046af859924e6) (ReplayFast.packedGroup 6 0xcc0088210800b001c0068003004a0084004801900021b2c4dd897108ee0124035805913ce013c2b586a30786001441a8833010e261c052893f0c7a2562002c00912e200bc0004003800626ec00085f9000e003400c89d514d620d44168e09000a013c30b83c324560554007866b0702078c6f08987256e24fa007c003000e26ec4ea80010bf20014027800d003229ac4168e092456055423b800912e22284452800f0702087c0f18de1130d003e0008a6b10661f047d885f90c2e1e6c41a87d90d1215b400784712492191435a80d108760abc38c879506d2108a007c00114d620cc3b5879b002d0016003800d0032000400189bb14d620cc3e0879b106a1fec23b800912e21a240028a3b1af5001600085f90d12001c03f852709e2279c2b586a3249a161c3e3821f055a069c3418e79130d000e00085f9000e003400c86890a721a8430a8005001e1004009803f15ea23a441a88330ff61f643e687c1135e3ec400d897b105e094c4a680150a4a26f43f3807f139a166c926921b121e191427f82af01a20e6400140158f82124c6af925d0029006e4d780010bde0c643508265003626f416384c708ea357c90489cd0b320ab470d401b84ca001c000807f0e362732009c009000a2592007c00500122594003800d0032000430a85f9001e0c2c888400f80020c2c0278523000e003400c8009000a000430a86a10bf22bd42f7883506321fec3ec828f001e0b5c4178013129a04cc4e640139382008c015400f800e003400c86a1000a00044d78af510661f047d8861512f6000457a88350ff617e402787d9051e1d8c3ae887b12662834799823910b6079410385a70b4a192c0ce81ab20bd001630a8007001a006435080010bf20024002804f1e5a14844b09111061224ba002c6150d420004344800714d63cdc4168d531ba2385418c850f001e004c002896300fe25a2002c61500021a2479b86a114d620b46a98dd106323854287800f10661dac3cd8401000a005e2cc80010d120c2c6bd842302121ac41b2827f033615ec306813d2549001600086a114d620cc3e08fb11d3620b46a98e150a1e20dc3a3879b106a1f6430a85f90d12001c29c8f770782191435a84c3086a034415783cd03020c2c211810902fe0a241eb80050641004e0008e9b08ee1a84535882d1aa6374441a87d9106617e42b5859b123a486c020821f042600c2007c00114d620cc3e088350ff61a2400389ad00fe09f44d94009800e003400c8009001d00462fb81028017001c00880008013001c000800905f2002c012881b009e00a4008c13d004d002e0008689274220cc3e087cd0f361a8447485ef000e02b4145826d00160b1c291801113660504141401194de357c2638475123e482408385a70b4a0d5a005c0010d124e8441988350fb220b44bc886f135a043c020802c80130a2c350826d00021a24003858f020a0024056801314d620d4419882d0ff61e6c6a98a6f1ba225e418c831b25c24a4c01640098b1e0a2c15e80070002009400880091e6e002c00f9063060a0ad40ab897880270a2c4bb8007000202b44d6892f0f0a0c0c4a482c70025003e000828b130e0c141458987057a26ec00089d508ee2284452826d000e14e47ce8835105a0584919803d127e1d743ec8e09076a49848f880f516ba31cc15a80e1027a18040f485d5078e0f14027825b04b2017c642870b03ba4dfc3b987b505660154224400d800e000434b8051001e001c00b8f8100a21a5c0008161001a25ec4d7883b02ca253200bc0510109003e041803c801b000405486151506001c000897902b6020c6474007801e00344dd800f001a001c1458987127e0004300801b13ce1a7c0d99079106620b43cd87c11c12275423b801713e2414c06989c88037003c00689d5000e0a2c007800d127e16044c381b3000219342d84007801a003c00089710d22006c4f389d501e226ec23b801d006a17e485a804f1c6a05dc2d58006806b003c00689bb0002006c4f380f113aa06cc36d87ed004202a403c8ecd13e10076007800d139225c40d98001127e359c419879b0039006e2b5800f001a275400d80a913e21a8c4dd8001001e00344b886cb26fa11dc1388833005f359c49f401d91ba26ea00dc00d001e06cc00089d5003627c41648971115a20cc3cd88350fb21eac41686130d2200742cc86970d8e130c4dd847709120d9422a8999127e4bf422181fe803b003c00689710036003c00680010d22184c2fc89d5115a20d43ec8645204220cc3cd801d1af626ea00ec1b3088e1114006800f13e20b2400085f913aa2284452853b06e2261c191893f137601b4799823f099e038a00dc001001e003444989ba801f06cc000832b00de003c0da801b003a166c017803512c603fc4b2403580de0074195800f036a06cc000913d0482013a017c01d000201bc195800f036a03a40d3891c803b0074451804e805b258c4a5814113810076000806f0656003c0da8689005e370c41a87d9003606cc2fc840102ba3c042cc801d005a144c3d78373251e02aa016c965139a05044a6401d800208e402d893280370004037832b001e06d434481b30bf200bc00d804f003a00b46e188350fb23c042cd897f139a254417f82aa805b09b4195800f000e0cb200ec26d0656003c0039058803709b4195800f000e1c22009c1411365)) (q (ReplayFast.packedGroup 1 0xa40408949009e18440259347078626cc41f856b185a24ba005c007001a0064001800b000900263508007004200047a28f2d0a1e013c014804300b2) (ReplayFast.packedGroup 0 0x407b80068003001c000800d0032000c0108025000a1a84004800b00e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28061 : (runProg 6 (evenMask 217) (s28061,get4 s28061 0) p28061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h86 h91 h96 h106 h109 h114 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28061 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R (R Z5105 u86 86) u106 106),Z1088,Z1088⟩,⟨Z1977,Z7058,Z1977,Z1977⟩,(R u53 Z2762 53)⟩,⟨⟨(R u65 Z206 65),(R (R Z4096 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1319,Z5369,Z1319,Z1319⟩,⟨(R u57 Z2102 57),Z7381,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z431 65),(R Z4574 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u14 Z1508 14),Z5737,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2388,(R (R Z7740 u64 64) u128 128),Z2388,Z2388⟩,Z3237⟩,⟨⟨Z758,(R (R Z4975 u15 15) u79 79),Z758,Z758⟩,⟨Z1791,Z6738,Z1791,Z1791⟩,Z2613,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,(R (R Z5171 u86 86) u109 109),Z1158,Z1158⟩,⟨Z2018,(R Z7124 u46 46),Z2018,Z2018⟩,(R u53 Z2820 53)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4117 u15 15) u79 79),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u91 Z1384 91),(R Z5524 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2213,(R (R Z7452 u64 64) u128 128),Z2213,Z2213⟩,(R u57 Z3000 57)⟩,⟨⟨Z523,Z4718,Z523,Z523⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5785 u106 106),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2415,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2415,Z2415⟩,Z3357⟩,⟨⟨Z885,(R (R Z5005 u15 15) u79 79),Z885,Z885⟩,⟨(R u4 Z1834 4),(R Z6789 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2674,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1207 u32 32),Z5232,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2042,(R (R Z7172 u64 64) u128 128),Z2042,Z2042⟩,Z2875⟩,⟨⟨(R u4 Z339 4),Z4266,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1423 91),(R Z5550 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2241 u123 123),(R (R Z7530 u64 64) u128 128),(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R Z4921 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1643 96),Z5846,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2472,(R (R Z7842 u64 64) u128 128),Z2472,Z2472⟩,Z3428⟩,⟨⟨(R u4 Z978 4),(R (R Z5024 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R (R Z6900 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u114 Z2707 114),Z3710⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4076 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1270 121),Z5294,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,Z7297,Z2070,Z2070⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z377 68),(R Z4482 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1472,Z5586,Z1472,Z1472⟩,⟨Z2276,(R (R Z7666 u64 64) u128 128),Z2276,Z2276⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4942 u15 15) u79 79) u106 106),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),(R (R Z6348 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2502,Z3536⟩,⟨⟨(R u68 Z1016 68),(R (R Z5047 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,(R (R Z7015 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2737 117),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1101,(R Z5112 u86 86),Z1101,Z1101⟩,⟨Z1986,Z7065,Z1986,Z1986⟩,(R u117 Z2782 117)⟩,⟨⟨(R u65 Z213 65),(R (R Z4105 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1331,(R Z5381 u106 106),Z1331,Z1331⟩,⟨(R Z2157 u46 46),Z7389,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u14 Z459 14),(R Z4586 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1518,(R (R Z5753 u106 106) u109 109),Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z7759 u46 46),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,(R Z3263 u123 123)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4991 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1808,Z6745,Z1808,Z1808⟩,Z2639,Z3608⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1167,(R Z5185 u86 86),Z1167,Z1167⟩,⟨Z2024,(R (R Z7136 u64 64) u128 128),Z2024,Z2024⟩,(R u117 Z2834 117)⟩,⟨⟨Z304,(R Z4126 u86 86),Z304,Z304⟩,⟨(R (R u91 Z1392 91) u123 123),Z5531,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2219,(R (R Z7473 u64 64) u128 128),Z2219,Z2219⟩,(R u57 Z3011 57)⟩,⟨⟨Z546,(R (R (R Z4907 u15 15) u79 79) u86 86),Z546,Z546⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5795 u109 109),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2433,(R (R Z7826 u64 64) u128 128),Z2433,Z2433⟩,Z3384⟩,⟨⟨(R Z938 u27 27),(R (R Z5010 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),(R (R Z6838 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u114 Z2693 114),Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3898 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1217 96),Z5264,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2052,Z7195,Z2052,Z2052⟩,Z2882⟩,⟨⟨(R u4 Z346 4),Z4302,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5557,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2247,(R (R Z7565 u64 64) u128 128),Z2247,Z2247⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1653 96),Z5866,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7848 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3458⟩,⟨⟨(R u4 Z987 4),(R (R Z5028 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1893,Z6939,Z1893,Z1893⟩,(R u53 Z2721 53),Z3716⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4080 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5310,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2076,Z7304,Z2076,Z2076⟩,(R u57 Z2918 57)⟩,⟨⟨Z387,Z4502,Z387,Z387⟩,⟨Z1479,(R Z5671 u106 106),Z1479,Z1479⟩,⟨(R Z2289 u106 106),(R (R Z7681 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3204⟩,⟨⟨(R u14 Z654 14),(R (R Z4947 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1735 u50 50),(R (R Z6568 u64 64) u128 128),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R Z2506 u128 128),Z3563⟩,⟨⟨(R u53 Z1032 53),(R (R Z5051 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,Z7024,Z1963,Z1963⟩,(R u117 Z2743 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1132,(R (R Z5148 u86 86) u106 106),Z1132,Z1132⟩,⟨Z2003,Z7076,Z2003,Z2003⟩,Z2806⟩,⟨⟨Z225,(R (R Z4109 u15 15) u79 79),Z225,Z225⟩,⟨Z1338,(R Z5396 u109 109),Z1338,Z1338⟩,⟨(R Z2162 u46 46),(R (R Z7396 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4622 u109 109),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1530 96),(R (R Z5764 u106 106) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2402,(R (R Z7767 u64 64) u128 128),Z2402,Z2402⟩,Z3327⟩,⟨⟨(R u1 Z825 1),(R (R Z4995 u15 15) u79 79),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1816,Z6773,Z1816,Z1816⟩,(R (R Z2660 u113 113) u123 123),Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1179,(R Z5191 u86 86),Z1179,Z1179⟩,⟨Z2028,(R (R Z7157 u64 64) u128 128),Z2028,Z2028⟩,(R u117 Z2844 117)⟩,⟨⟨Z323,(R (R Z4150 u86 86) u106 106),Z323,Z323⟩,⟨Z1410,Z5539,Z1410,Z1410⟩,⟨Z2226,(R Z7483 u46 46),Z2226,Z2226⟩,Z3072⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1592 91),Z5812,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z7831 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3412⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1857 68),(R (R Z6868 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2698,Z3683⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4054 u15 15) u79 79),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1235,(R Z5270 u106 106),Z1235,Z1235⟩,⟨Z2058,(R (R Z7256 u64 64) u128 128),Z2058,Z2058⟩,Z2897⟩,⟨⟨(R u4 Z353 4),Z4393,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1436,Z5567,Z1436,Z1436⟩,⟨Z2256,(R (R Z7596 u64 64) u128 128),Z2256,Z2256⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z4932 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6168 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2485,Z3493⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5033 u15 15) u79 79) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z6968,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2726 53),Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4086 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1291,Z5336,Z1291,Z1291⟩,⟨Z2082,(R (R Z7342 u64 64) u128 128),Z2082,Z2082⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),Z4526,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1496,(R Z5686 u109 109),Z1496,Z1496⟩,⟨Z2293,(R Z7693 u46 46),Z2293,Z2293⟩,(R Z3208 u128 128)⟩,⟨⟨(R u14 Z660 14),(R (R Z4951 u15 15) u79 79),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1760 u106 106),(R (R Z6688 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u114 Z2601 114),Z3570⟩,⟨⟨(R u53 Z1043 53),(R (R Z5055 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1968,(R Z7031 u46 46),Z1968,Z1968⟩,(R u117 Z2750 117),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,(R (R Z5157 u86 86) u109 109),Z1146,Z1146⟩,⟨Z2010,(R (R Z7081 u64 64) u128 128),Z2010,Z2010⟩,(R u53 Z2810 53)⟩,⟨⟨Z251,(R (R Z4113 u15 15) u79 79),Z251,Z251⟩,⟨(R u91 Z1373 91),Z5413,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2198,(R (R Z7433 u64 64) u128 128),Z2198,Z2198⟩,(R u121 Z2976 121)⟩,⟨⟨Z493,Z4670,Z493,Z493⟩,⟨Z1553,(R Z5773 u106 106),Z1553,Z1553⟩,⟨Z2407,(R (R Z7802 u64 64) u128 128),Z2407,Z2407⟩,Z3351⟩,⟨⟨(R u65 Z849 65),(R (R Z5001 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R (R Z6778 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2666,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3879,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1186,Z5224,Z1186,Z1186⟩,⟨Z2033,(R (R Z7166 u64 64) u128 128),Z2033,Z2033⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z332 u79 79),(R Z4186 u86 86),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5543 u106 106) u109 109),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2236 u123 123),(R Z7508 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3076⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1635 96),(R Z5822 u109 109),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2454,(R Z7837 u46 46),Z2454,Z2454⟩,Z3422⟩,⟨⟨Z966,(R (R (R Z5019 u15 15) u79 79) u106 106),Z966,Z966⟩,⟨(R u68 Z1863 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u114 Z2703 114),Z3692⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4065 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1253 57),Z5282,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2065,(R (R Z7286 u64 64) u128 128),Z2065,Z2065⟩,(R Z2907 u128 128)⟩,⟨⟨(R u68 Z367 68),Z4418,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1458,Z5582,Z1458,Z1458⟩,⟨Z2267,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2267,Z2267⟩,Z3158⟩,⟨⟨(R u14 Z608 14),(R (R Z4936 u15 15) u79 79),(R u14 Z608 14),(R u14 Z608 14)⟩,⟨(R u65 Z1689 65),(R Z6280 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2493,Z3505⟩,⟨⟨(R u68 Z1010 68),(R (R Z5038 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),(R (R Z6981 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2731 53),Z3732⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4090 u15 15) u79 79) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1305,Z5356,Z1305,Z1305⟩,⟨(R u57 Z2091 57),(R (R Z7361 u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z424 65),Z4542,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1500,Z5723,Z1500,Z1500⟩,⟨(R Z2318 u46 46),(R Z7723 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u14 Z669 14),(R (R Z4970 u15 15) u79 79),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1787,Z6713,Z1787,Z1787⟩,(R u114 (R Z2608 u113 113) 114),Z3586⟩,⟨⟨(R u117 Z1067 117),(R Z5079 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,(R (R Z7036 u64 64) u128 128),Z1972,Z1972⟩,(R u53 Z2755 53),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1097,(R (R Z5107 u86 86) u109 109),Z1097,Z1097⟩,⟨Z1978,Z7062,Z1978,Z1978⟩,(R u53 Z2763 53)⟩,⟨⟨(R u65 Z207 65),(R (R Z4102 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1325,(R (R Z5374 u106 106) u109 109),Z1325,Z1325⟩,⟨(R u121 Z2123 121),Z7386,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2944 121)⟩,⟨⟨Z436,(R Z4576 u106 106),Z436,Z436⟩,⟨Z1509,Z5745,Z1509,Z1509⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z7747 u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4976 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1796,Z6742,Z1796,Z1796⟩,Z2623,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,(R Z5174 u86 86),Z1161,Z1161⟩,⟨Z2020,(R (R Z7127 u64 64) u128 128),Z2020,Z2020⟩,(R u53 Z2821 53)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4118 u15 15) u79 79),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5525,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2215,Z7462,Z2215,Z2215⟩,(R u57 Z3001 57)⟩,⟨⟨(R u91 Z529 91),Z4730,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5787 u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2418,(R Z7819 u46 46),Z2418,Z2418⟩,Z3359⟩,⟨⟨(R u114 Z905 114),(R (R Z5007 u15 15) u79 79),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u4 Z1836 4),Z6790,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2675,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1208 u32 32),Z5233,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2044,Z7181,Z2044,Z2044⟩,Z2878⟩,⟨⟨(R u4 Z340 4),(R Z4274 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1424 91),Z5552,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2242,(R Z7557 u46 46),Z2242,Z2242⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u68 Z580 68),(R (R Z4923 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1644 96),Z5849,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7843 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3430⟩,⟨⟨(R u4 Z980 4),(R (R Z5025 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R (R Z6916 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2709,Z3712⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4077 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1271 121),Z5303,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,Z7301,Z2071,Z2071⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z378 68),Z4486,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1473,(R Z5663 u106 106),Z1473,Z1473⟩,⟨Z2278,(R (R Z7672 u64 64) u128 128),Z2278,Z2278⟩,(R Z3183 u46 46)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4943 u15 15) u79 79),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1706 u113 113),(R (R Z6492 u64 64) u128 128),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R Z2503 u128 128),Z3540⟩,⟨⟨Z1023,(R (R Z5048 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1957,(R Z7018 u46 46),Z1957,Z1957⟩,(R u117 Z2739 117),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1102,(R Z5114 u86 86),Z1102,Z1102⟩,⟨Z1995,(R (R Z7067 u64 64) u128 128),Z1995,Z1995⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4106 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1335,(R Z5382 u109 109),Z1335,Z1335⟩,⟨(R Z2158 u46 46),(R (R Z7391 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u57 Z2949 57)⟩,⟨⟨Z464,(R Z4590 u109 109),Z464,Z464⟩,⟨(R u14 Z1519 14),(R Z5754 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z7762 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3317⟩,⟨⟨Z811,(R (R (R Z4992 u15 15) u79 79) u106 106),Z811,Z811⟩,⟨Z1813,(R (R Z6747 u64 64) u128 128),Z1813,Z1813⟩,Z2645,Z3609⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1176,(R Z5186 u86 86),Z1176,Z1176⟩,⟨Z2025,(R (R Z7144 u64 64) u128 128),Z2025,Z2025⟩,(R u117 Z2835 117)⟩,⟨⟨(R Z306 u15 15),(R Z4134 u86 86),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5532 u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2220,Z7474,Z2220,Z2220⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5800,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2435,(R Z7827 u46 46),Z2435,Z2435⟩,Z3385⟩,⟨⟨(R Z941 u27 27),(R (R Z5011 u15 15) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),(R Z6844 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u114 Z2694 114),Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1226 96),Z5265,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2053,(R (R Z7201 u64 64) u128 128),Z2053,Z2053⟩,(R Z2883 u64 64)⟩,⟨⟨(R u4 Z347 4),Z4303,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1431 96),Z5558,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2248,Z7575,Z2248,Z2248⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z4928 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z6100 u64 64) u128 128),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2481,(R (R (R Z7850 u46 46) u64 64) u128 128),Z2481,Z2481⟩,Z3469⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5029 u15 15) u79 79) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),Z6940,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2722 53),Z3718⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),Z5331,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R (R Z7306 u64 64) u128 128),Z2078,Z2078⟩,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z389 1),Z4506,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1481,(R Z5672 u109 109),Z1481,Z1481⟩,⟨(R Z2290 u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u14 Z655 14),(R (R Z4948 u15 15) u79 79),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1736 u50 50),Z6592,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u57 (R u53 Z2518 53) 57),Z3566⟩,⟨⟨(R u53 Z1033 53),(R (R Z5052 u15 15) u79 79),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1964,Z7025,Z1964,Z1964⟩,(R u117 Z2744 117),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,(R (R (R Z5149 u86 86) u106 106) u109 109),Z1134,Z1134⟩,⟨Z2007,Z7077,Z2007,Z2007⟩,(R u53 Z2807 53)⟩,⟨⟨Z228,(R (R Z4110 u15 15) u79 79),Z228,Z228⟩,⟨Z1339,Z5399,Z1339,Z1339⟩,⟨Z2189,(R (R Z7397 u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z490 u106 106),(R Z4630 u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1533,(R (R Z5765 u106 106) u109 109),Z1533,Z1533⟩,⟨Z2403,(R (R Z7768 u64 64) u128 128),Z2403,Z2403⟩,Z3331⟩,⟨⟨(R u65 Z840 65),(R (R Z4998 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6774,Z1818,Z1818⟩,(R (R Z2661 u113 113) u123 123),Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1180,(R Z5192 u86 86),Z1180,Z1180⟩,⟨Z2029,(R Z7159 u46 46),Z2029,Z2029⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z328 u79 79),(R (R Z4158 u86 86) u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5540,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2228,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2228,Z2228⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R (R (R Z4913 u15 15) u79 79) u86 86) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1594,Z5814,Z1594,Z1594⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z7832 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3413⟩,⟨⟨Z956,(R (R (R Z5016 u15 15) u79 79) u106 106),Z956,Z956⟩,⟨(R u68 Z1859 68),(R (R Z6873 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2699,Z3684⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4056 u15 15) u79 79),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u57 Z1242 57),(R Z5273 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2059,(R Z7279 u46 46),Z2059,Z2059⟩,Z2901⟩,⟨⟨(R u68 Z361 68),Z4395,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1438 96),Z5568,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2258,(R (R Z7604 u64 64) u128 128),Z2258,Z2258⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z595,(R (R Z4933 u15 15) u79 79),Z595,Z595⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6232 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2487,Z3498⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5034 u15 15) u79 79) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),(R (R Z6970 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2727 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4087 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1299,Z5339,Z1299,Z1299⟩,⟨Z2083,(R (R Z7352 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z418 65),Z4534,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1497,Z5692,Z1497,Z1497⟩,⟨(R Z2294 u106 106),(R (R Z7696 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3209⟩,⟨⟨(R u14 Z663 14),(R (R Z4967 u15 15) u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1765,(R (R (R Z6697 u46 46) u64 64) u128 128),Z1765,Z1765⟩,(R u114 Z2602 114),Z3581⟩,⟨⟨(R u117 Z1062 117),(R (R Z5056 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1969,Z1969⟩,(R u117 Z2751 117),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1151,(R Z5158 u86 86),Z1151,Z1151⟩,⟨Z2011,(R Z7091 u46 46),Z2011,Z2011⟩,(R u53 Z2817 53)⟩,⟨⟨Z258,(R (R Z4114 u15 15) u79 79),Z258,Z258⟩,⟨(R u91 Z1375 91),Z5416,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2207,Z7439,Z2207,Z2207⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4672,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1568,(R Z5781 u106 106),Z1568,Z1568⟩,⟨Z2409,(R Z7804 u46 46),Z2409,Z2409⟩,Z3352⟩,⟨⟨Z864,(R (R (R Z5002 u15 15) u79 79) u106 106),Z864,Z864⟩,⟨(R u4 Z1828 4),Z6783,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2671,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1189,(R Z5225 u106 106),Z1189,Z1189⟩,⟨Z2036,(R Z7167 u46 46),Z2036,Z2036⟩,Z2859⟩,⟨⟨(R Z333 u79 79),Z4237,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1420 u32 32),(R Z5544 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2238 u123 123),(R (R Z7511 u64 64) u128 128),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3092⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4918 u15 15) u79 79) u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1637 96),(R Z5831 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2459,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2459,Z2459⟩,Z3424⟩,⟨⟨Z970,(R (R (R Z5020 u15 15) u79 79) u106 106),Z970,Z970⟩,⟨(R u68 Z1864 68),(R (R Z6882 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u114 Z2704 114),Z3696⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4066 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1254 57),Z5283,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2066,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2066,Z2066⟩,Z2908⟩,⟨⟨(R u68 Z371 68),Z4470,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1469,Z5583,Z1469,Z1469⟩,⟨Z2273,(R Z7639 u46 46),Z2273,Z2273⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u14 Z609 14),(R (R Z4938 u15 15) u79 79),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1692 65),(R (R Z6289 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2495,Z3527⟩,⟨⟨(R u68 Z1012 68),(R (R Z5039 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u46 46),(R (R Z6991 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2732 53),Z3733⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4091 u15 15) u79 79) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1311,Z5359,Z1311,Z1311⟩,⟨(R u57 Z2093 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z427 65),Z4550,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1505,(R Z5730 u109 109),Z1505,Z1505⟩,⟨(R Z2319 u46 46),(R (R Z7726 u64 64) u128 128),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R (R (R Z4971 u15 15) u79 79) u109 109),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1788,(R (R Z6730 u64 64) u128 128),Z1788,Z1788⟩,(R u114 (R Z2609 u113 113) 114),Z3589⟩,⟨⟨(R u117 Z1069 117),(R Z5081 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,Z7046,Z1973,Z1973⟩,(R u53 Z2756 53),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3809,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1098,(R Z5108 u86 86),Z1098,Z1098⟩,⟨Z1982,Z7063,Z1982,Z1982⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u65 Z208 65),(R (R Z4103 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1326,(R Z5379 u106 106),Z1326,Z1326⟩,⟨(R u121 Z2125 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u121 (R Z2945 u113 113) 121) u123 123)⟩,⟨⟨Z440,(R Z4578 u106 106),Z440,Z440⟩,⟨(R u14 Z1510 14),Z5748,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z7753 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u96 Z803 96),(R (R Z4977 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1802,Z6743,Z1802,Z1802⟩,Z2634,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1162,(R Z5176 u86 86),Z1162,Z1162⟩,⟨Z2021,Z7132,Z2021,Z2021⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z302 u15 15),(R (R Z4119 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5528,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2216,Z7463,Z2216,Z2216⟩,(R u57 Z3002 57)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1581 96),(R Z5792 u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2423 u15 15),Z7821,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3373⟩,⟨⟨(R Z911 u86 86),(R (R Z5008 u15 15) u79 79),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1837 4),(R (R Z6792 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2683,Z3665⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1213 96),Z5234,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2047,(R Z7184 u46 46),Z2047,Z2047⟩,(R Z2880 u64 64)⟩,⟨⟨(R u4 Z341 4),(R Z4275 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5555,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2243,(R (R Z7560 u64 64) u128 128),Z2243,Z2243⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u68 Z581 68),(R (R Z4925 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1646 96),Z5852,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3451⟩,⟨⟨(R u4 Z982 4),(R (R Z5026 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),Z6930,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z2710,Z3713⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4078 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5304,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2072,Z7302,Z2072,Z2072⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z379 68),Z4494,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1475,(R (R Z5664 u106 106) u109 109),Z1475,Z1475⟩,⟨Z2285,(R Z7674 u46 46),Z2285,Z2285⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4944 u15 15) u79 79) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1712,(R (R Z6532 u64 64) u128 128),Z1712,Z1712⟩,(R Z2504 u128 128),Z3545⟩,⟨⟨(R u53 Z1027 53),(R (R Z5049 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,(R (R Z7021 u64 64) u128 128),Z1959,Z1959⟩,(R u117 Z2740 117),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R Z5134 u86 86),Z1129,Z1129⟩,⟨Z1998,Z7071,Z1998,Z1998⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z4107 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1336,Z5383,Z1336,Z1336⟩,⟨(R Z2159 u46 46),(R Z7392 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z2950 57)⟩,⟨⟨Z469,Z4606,Z469,Z469⟩,⟨(R u14 Z1520 14),(R Z5756 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7763 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3319⟩,⟨⟨(R u1 Z814 1),(R (R Z4993 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z6764,Z1814,Z1814⟩,Z2646,Z3610⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3873,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1177,(R Z5188 u86 86),Z1177,Z1177⟩,⟨Z2026,(R Z7148 u46 46),Z2026,Z2026⟩,(R u117 Z2836 117)⟩,⟨⟨Z310,(R Z4142 u86 86),Z310,Z310⟩,⟨Z1394,Z5535,Z1394,Z1394⟩,⟨Z2222,(R (R Z7478 u64 64) u128 128),Z2222,Z2222⟩,Z3052⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1588 96),Z5801,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2444,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2444,Z2444⟩,Z3386⟩,⟨⟨(R u91 Z948 91),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1853 68),(R (R Z6847 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u114 Z2695 114),Z3677⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u96 Z1228 96),Z5266,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2055,(R (R Z7237 u64 64) u128 128),Z2055,Z2055⟩,Z2891⟩,⟨⟨(R u4 Z351 4),Z4306,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1433 96),(R Z5564 u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2254,(R (R Z7577 u64 64) u128 128),Z2254,Z2254⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4929 u15 15) u79 79) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z6153 u46 46),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2482,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2482,Z2482⟩,Z3471⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5031 u15 15) u79 79) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R (R Z6945 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2724 53),Z3719⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1288,(R Z5332 u109 109),Z1288,Z1288⟩,⟨Z2079,(R (R Z7319 u64 64) u128 128),Z2079,Z2079⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z392 1),Z4510,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R Z5682 u109 109),Z1487,Z1487⟩,⟨(R Z2291 u106 106),(R (R Z7686 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u14 Z657 14),(R (R Z4949 u15 15) u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u114 Z1744 114),(R (R Z6672 u64 64) u128 128),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u57 (R u53 Z2524 53) 57),Z3568⟩,⟨⟨(R u53 Z1038 53),(R (R Z5053 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,(R (R Z7026 u64 64) u128 128),Z1965,Z1965⟩,(R u117 Z2745 117),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,(R (R Z5153 u86 86) u106 106),Z1135,Z1135⟩,⟨Z2008,(R Z7078 u46 46),Z2008,Z2008⟩,(R u53 Z2808 53)⟩,⟨⟨(R u14 Z242 14),(R (R Z4111 u15 15) u79 79),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1340,Z5401,Z1340,Z1340⟩,⟨Z2194,(R (R Z7422 u64 64) u128 128),Z2194,Z2194⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4634 u109 109),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1539 96),(R (R Z5767 u106 106) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2404,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2404,Z2404⟩,Z3337⟩,⟨⟨(R u65 Z843 65),(R (R Z4999 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z6775 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R Z2663 u113 113) u123 123),Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1181,Z5204,Z1181,Z1181⟩,⟨Z2030,(R (R Z7162 u64 64) u128 128),Z2030,Z2030⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z329 u79 79),(R Z4178 u86 86),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5541,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2230,(R (R Z7487 u64 64) u128 128),Z2230,Z2230⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1633 96),(R Z5819 u109 109),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2452 u79 79),(R Z7833 u46 46),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3417⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),(R (R Z6877 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2700,Z3689⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4058 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1244 57),(R Z5276 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2061,(R (R Z7282 u64 64) u128 128),Z2061,Z2061⟩,Z2904⟩,⟨⟨(R u68 Z365 68),Z4406,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1439 96),Z5570,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2264,(R (R Z7622 u64 64) u128 128),Z2264,Z2264⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z599,(R (R Z4934 u15 15) u79 79),Z599,Z599⟩,⟨Z1659,Z6269,Z1659,Z1659⟩,Z2489,Z3501⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z6976,Z1924,Z1924⟩,(R u53 Z2728 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4088 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1300,Z5352,Z1300,Z1300⟩,⟨(R u57 Z2086 57),(R Z7358 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z421 65),Z4538,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1498,Z5701,Z1498,Z1498⟩,⟨Z2306,(R Z7701 u46 46),Z2306,Z2306⟩,Z3211⟩,⟨⟨(R u14 Z664 14),(R (R Z4968 u15 15) u79 79),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1771,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1771,Z1771⟩,(R u114 Z2606 114),Z3583⟩,⟨⟨(R u117 Z1064 117),(R (R Z5063 u86 86) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,Z7034,Z1970,Z1970⟩,(R u117 (R Z2752 u113 113) 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1152,(R Z5164 u86 86),Z1152,Z1152⟩,⟨Z2012,(R (R Z7117 u64 64) u128 128),Z2012,Z2012⟩,(R u53 Z2818 53)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4115 u15 15) u79 79),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u91 Z1379 91),Z5417,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2210,(R (R Z7443 u64 64) u128 128),Z2210,Z2210⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z515 u15 15),Z4694,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5782 u106 106),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2412,(R (R Z7807 u64 64) u128 128),Z2412,Z2412⟩,Z3353⟩,⟨⟨Z869,(R (R Z5003 u15 15) u79 79),Z869,Z869⟩,⟨(R u4 Z1831 4),Z6787,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2672,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1192,Z5226,Z1192,Z1192⟩,⟨Z2038,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2038,Z2038⟩,Z2869⟩,⟨⟨Z334,Z4250,Z334,Z334⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5547 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2239 u123 123),(R Z7518 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3094⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1638 96),(R Z5836 u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2461,Z7840,Z2461,Z2461⟩,Z3425⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5021 u15 15) u79 79) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R (R Z6883 u64 64) u128 128),Z1871,Z1871⟩,(R u114 Z2705 114),Z3707⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4068 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5288 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2067,(R (R Z7291 u64 64) u128 128),Z2067,Z2067⟩,(R Z2909 u128 128)⟩,⟨⟨(R u68 Z372 68),(R Z4474 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1470,Z5584,Z1470,Z1470⟩,⟨Z2274,(R (R Z7642 u64 64) u128 128),Z2274,Z2274⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4940 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R (R Z6292 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2498,Z3531⟩,⟨⟨(R u68 Z1013 68),(R (R Z5040 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),(R (R Z7000 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2735 53),Z3735⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R (R Z4092 u15 15) u79 79) u109 109),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1313,Z5362,Z1313,Z1313⟩,⟨(R u57 Z2095 57),(R (R Z7376 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z428 65),Z4552,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u14 Z1506 14),(R Z5731 u109 109),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2320 u46 46),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z4972 u15 15) u79 79),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1789,Z6732,Z1789,Z1789⟩,(R u114 (R Z2610 u113 113) 114),Z3591⟩,⟨⟨(R Z1070 u86 86),(R Z5084 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1974,(R (R Z7052 u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2757 53),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1100,(R Z5111 u86 86),Z1100,Z1100⟩,⟨Z1984,(R Z7064 u46 46),Z1984,Z1984⟩,(R u117 Z2781 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4104 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1330,(R Z5380 u106 106),Z1330,Z1330⟩,⟨Z2151,(R Z7388 u46 46),Z2151,Z2151⟩,Z2946⟩,⟨⟨(R u14 Z453 14),(R Z4579 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u14 Z1517 14),Z5750,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z7758 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u96 Z804 96),(R (R Z4978 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1805,(R Z6744 u46 46),Z1805,Z1805⟩,Z2635,Z3606⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,(R Z5177 u86 86),Z1165,Z1165⟩,⟨Z2023,(R Z7133 u46 46),Z2023,Z2023⟩,(R u117 Z2833 117)⟩,⟨⟨(R Z303 u15 15),(R (R Z4120 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5530,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2217,(R (R Z7467 u64 64) u128 128),Z2217,Z2217⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4905 u15 15) u79 79) u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1583 96),(R Z5794 u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2432,(R (R Z7822 u64 64) u128 128),Z2432,Z2432⟩,Z3382⟩,⟨⟨Z917,(R (R Z5009 u15 15) u79 79),Z917,Z917⟩,⟨(R u4 Z1838 4),(R (R Z6828 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2684,Z3668⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1216 96),Z5263,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2050,(R (R Z7187 u64 64) u128 128),Z2050,Z2050⟩,(R Z2881 u64 64)⟩,⟨⟨(R u4 Z345 4),Z4298,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5556,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2245,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2245,Z2245⟩,(R Z3102 u123 123)⟩,⟨⟨(R u68 Z583 68),(R (R Z4926 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),Z5864,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7847 u64 64) u128 128),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3456⟩,⟨⟨(R u4 Z984 4),(R (R Z5027 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),Z6934,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2717,Z3715⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4079 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5308,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2073,(R Z7303 u46 46),Z2073,Z2073⟩,(R u57 Z2917 57)⟩,⟨⟨Z384,Z4498,Z384,Z384⟩,⟨Z1476,(R Z5668 u106 106),Z1476,Z1476⟩,⟨Z2287,(R (R Z7677 u64 64) u128 128),Z2287,Z2287⟩,Z3203⟩,⟨⟨(R u14 Z653 14),(R (R Z4945 u15 15) u79 79),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1734,(R Z6556 u46 46),Z1734,Z1734⟩,(R Z2505 u128 128),Z3550⟩,⟨⟨(R u53 Z1030 53),(R (R Z5050 u15 15) u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1961,(R Z7023 u46 46),Z1961,Z1961⟩,(R u117 Z2741 117),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1130,(R Z5137 u86 86),Z1130,Z1130⟩,⟨Z2001,Z7072,Z2001,Z2001⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z219 65),(R (R Z4108 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1337,Z5389,Z1337,Z1337⟩,⟨(R Z2161 u46 46),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z487 u78 78),Z4610,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1527 96),(R Z5760 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2401,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2401,Z2401⟩,Z3321⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,Z6769,Z1815,Z1815⟩,Z2649,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1178,(R Z5190 u86 86),Z1178,Z1178⟩,⟨Z2027,(R (R Z7151 u64 64) u128 128),Z2027,Z2027⟩,(R u117 Z2843 117)⟩,⟨⟨Z317,(R Z4146 u86 86),Z317,Z317⟩,⟨Z1409,Z5538,Z1409,Z1409⟩,⟨Z2224,(R (R Z7482 u64 64) u128 128),Z2224,Z2224⟩,Z3062⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1590 91),Z5809,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7830,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3390⟩,⟨⟨(R u91 Z952 91),(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1854 68),(R (R Z6855 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2697,Z3680⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4053 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1231 u86 86),Z5267,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2056,(R (R Z7247 u64 64) u128 128),Z2056,Z2056⟩,Z2895⟩,⟨⟨(R u4 Z352 4),Z4310,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1435,(R Z5565 u109 109),Z1435,Z1435⟩,⟨Z2255,(R (R Z7587 u64 64) u128 128),Z2255,Z2255⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z4930 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z6165 u64 64) u128 128),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2484,(R (R Z7852 u64 64) u128 128),Z2484,Z2484⟩,Z3472⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5032 u15 15) u79 79) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),(R (R Z6958 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2725 53),Z3721⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4085 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1290,Z5333,Z1290,Z1290⟩,⟨Z2081,Z7340,Z2081,Z2081⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z398 1),(R Z4522 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,(R Z5684 u109 109),Z1495,Z1495⟩,⟨(R Z2292 u106 106),(R (R Z7687 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u14 Z658 14),(R (R Z4950 u15 15) u79 79),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u114 Z1750 114),(R (R Z6685 u64 64) u128 128),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u114 Z2600 114),Z3569⟩,⟨⟨(R u53 Z1041 53),(R (R Z5054 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1966,(R (R Z7030 u64 64) u128 128),Z1966,Z1966⟩,(R u117 Z2749 117),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,(R (R Z5156 u86 86) u106 106),Z1137,Z1137⟩,⟨Z2009,Z7079,Z2009,Z2009⟩,(R u53 Z2809 53)⟩,⟨⟨(R u14 Z248 14),(R (R Z4112 u15 15) u79 79),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u91 Z1370 91),Z5402,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2196,Z7428,Z2196,Z2196⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4648 u109 109),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5770 u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2406,(R (R Z7795 u64 64) u128 128),Z2406,Z2406⟩,Z3341⟩,⟨⟨(R u65 Z845 65),(R (R Z5000 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),Z6776,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R Z2665 u113 113) u123 123),Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,Z5207,Z1182,Z1182⟩,⟨Z2032,(R Z7163 u46 46),Z2032,Z2032⟩,(R u117 Z2847 117)⟩,⟨⟨Z330,(R Z4182 u86 86),Z330,Z330⟩,⟨(R Z1418 u27 27),(R Z5542 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2233,(R (R Z7488 u64 64) u128 128),Z2233,Z2233⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1634 96),(R Z5821 u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z7836 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3420⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),(R Z6878 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2701,Z3691⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4060 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1245 57),Z5281,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2064,(R Z7283 u46 46),Z2064,Z2064⟩,(R Z2906 u128 128)⟩,⟨⟨(R u68 Z366 68),Z4414,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,Z5571,Z1447,Z1447⟩,⟨Z2266,(R (R Z7626 u64 64) u128 128),Z2266,Z2266⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u14 Z606 14),(R (R Z4935 u15 15) u79 79),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u1 Z1663 1),Z6273,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2491,Z3503⟩,⟨⟨(R u68 Z1008 68),(R (R Z5037 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z6979,Z1937,Z1937⟩,(R u53 Z2729 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4089 u15 15) u79 79) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1302,(R Z5355 u109 109),Z1302,Z1302⟩,⟨(R u57 Z2089 57),Z7359,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z422 65),Z4540,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1499,(R Z5716 u106 106),Z1499,Z1499⟩,⟨(R Z2316 u46 46),(R (R Z7722 u64 64) u128 128),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3230⟩,⟨⟨(R u14 Z666 14),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1782,(R (R Z6708 u64 64) u128 128),Z1782,Z1782⟩,(R u114 (R Z2607 u113 113) 114),Z3585⟩,⟨⟨(R u117 Z1065 117),(R Z5072 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,(R (R Z7035 u64 64) u128 128),Z1971,Z1971⟩,Z2753,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1156,(R (R Z5165 u86 86) u109 109),Z1156,Z1156⟩,⟨Z2014,Z7123,Z2014,Z2014⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z277 u86 86),(R (R Z4116 u15 15) u79 79),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u91 Z1381 91),(R Z5522 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2212,(R Z7449 u46 46),Z2212,Z2212⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4698,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R Z1575 u27 27) u32 32),(R Z5784 u106 106),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2413,(R (R Z7811 u64 64) u128 128),Z2413,Z2413⟩,Z3355⟩,⟨⟨Z875,(R (R (R Z5004 u15 15) u79 79) u109 109),Z875,Z875⟩,⟨(R u4 Z1833 4),Z6788,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2673,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1195,Z5231,Z1195,Z1195⟩,⟨Z2040,(R (R Z7171 u64 64) u128 128),Z2040,Z2040⟩,Z2871⟩,⟨⟨(R u4 Z335 4),Z4258,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1422 91),(R Z5548 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2240 u123 123),(R Z7527 u46 46),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3098⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1640 96),(R Z5837 u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2463,(R (R Z7841 u64 64) u128 128),Z2463,Z2463⟩,Z3427⟩,⟨⟨(R u4 Z976 4),(R (R Z5022 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6894,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u114 Z2706 114),Z3708⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4074 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1268 121),(R Z5291 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,(R (R Z7292 u64 64) u128 128),Z2068,Z2068⟩,(R Z2910 u128 128)⟩,⟨⟨(R u68 Z373 68),Z4478,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1471,Z5585,Z1471,Z1471⟩,⟨Z2275,(R (R Z7651 u64 64) u128 128),Z2275,Z2275⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4941 u15 15) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1698 65),(R Z6336 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2501 u128 128),Z3534⟩,⟨⟨(R u68 Z1015 68),(R (R Z5041 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1951,(R (R Z7008 u64 64) u128 128),Z1951,Z1951⟩,(R u53 Z2736 53),Z3737⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4094 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1314,Z5366,Z1314,Z1314⟩,⟨(R u57 Z2100 57),(R Z7379 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z430 65),(R Z4570 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1507,Z5734,Z1507,Z1507⟩,⟨Z2321,(R (R Z7731 u64 64) u128 128),Z2321,Z2321⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R (R Z4974 u15 15) u79 79),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1790,Z6733,Z1790,Z1790⟩,(R u114 (R Z2611 u113 113) 114),Z3593⟩,⟨⟨Z1079,(R Z5087 u86 86),Z1079,Z1079⟩,⟨Z1976,Z7053,Z1976,Z1976⟩,(R u53 Z2761 53),Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28061 ok28061)
