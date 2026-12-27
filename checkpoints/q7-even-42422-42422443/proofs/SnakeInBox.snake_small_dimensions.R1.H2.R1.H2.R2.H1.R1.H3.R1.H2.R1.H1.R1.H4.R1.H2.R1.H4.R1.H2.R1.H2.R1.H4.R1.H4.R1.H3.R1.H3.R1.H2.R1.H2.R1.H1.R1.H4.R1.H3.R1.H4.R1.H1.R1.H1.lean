import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s37942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 8560081973902582349860) (lf 90117)) (node (lf 11208532131) (lf 139647037456468) (lf 11208532131) (lf 11208532131)) (node (lf 1777865) (lf 1035930175722389562) (lf 1777865) (lf 1777865)) (node (lf 15638241481) (lf 1022425978204897318) (lf 15638241481) (lf 15638241481))) (node (node (lf 1384601) (lf 3539291) (lf 882809993186279486) (lf 1384601)) (node (lf 26941055082509) (lf 1144052852743716988) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1035945568885194836) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 1044959921408114758) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 98965106622508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1035951066443415596) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272265) (lf 9298194966416557129828) (lf 15101272265) (lf 15101272265)) (node (lf 17114783959) (lf 6789194530728616263694) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 119858982330458) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 102266795884602) (lf 1564859) (lf 1564859)) (node (lf 17248821469) (lf 1022407285433204758) (lf 17248821469) (lf 17248821469)) (node (lf 9408965512754617893054) (lf 846773497035620374) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204359) (lf 3359035) (lf 846773498109362214) (lf 1204359)) (node (lf 1026913085091496068) (lf 1035947770123173978) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504387) (lf 9371927876426256826426) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 124809469362224) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 3457383) (lf 17181687996) (lf 7453250302387237781643)) (node (lf 12819161231) (lf 117659958689836) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726246480931749908) (lf 1080989262411497556) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958563) (lf 6493893502061884063756) (lf 958563) (lf 958563))) (node (node (lf 1252047976952643590) (lf 119855827861548) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 101717107859607) (lf 1008906384169500724) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1022408384273760268) (lf 1810525) (lf 1810525)) (node (lf 16443449529) (lf 999920073085517838) (lf 16443449529) (lf 16443449529))) (node (node (lf 12684894349) (lf 963872583899070522) (lf 12684894349) (lf 12684894349)) (node (lf 4765294659) (lf 1144027567264612430) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1022413882771505178) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 1153049058022850582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3293509) (lf 855787295105073200) (lf 1613957)) (node (lf 8486322021408760414342) (lf 1080987063388209159) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1504262753983479878) (lf 963883575726997582) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1941613) (lf 124807321976894) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3457393) (lf 1153040265150922822) (lf 1187857)) (node (lf 11216124826914660876304) (lf 1144016568389681196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881943) (lf 9371954913417183887446) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023651) (lf 6789194529629104635916) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 139646432804871) (lf 2214797333) (lf 2214797333)) (node (lf 101717107974313) (lf 8265069185507607035956) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 1022408384407977998) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 1153011674492731412) (lf 2072827) (lf 2072827))) (node (node (lf 14966595739) (lf 113258758045774) (lf 14966595739) (lf 14966595739)) (node (lf 15369543875) (lf 1035947773277290586) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 124807187529760) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293455) (lf 7969786161343779700768) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335897) (lf 3490133) (lf 999917876343930928) (lf 335897)) (node (lf 11879653541) (lf 1080990363332509798) (lf 11879653541) (lf 11879653541)) (node (lf 1843407) (lf 8412724217184495861838) (lf 1843407) (lf 1843407)) (node (lf 7584211023) (lf 17181728956) (lf 7584211023) (lf 7584211023))) (node (node (lf 1450129) (lf 3441021) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 138546787287084) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 9371972930014716657754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 8117459182130410602508) (lf 7852433461) (lf 7852433461))) (node (node (lf 7969822190145161576596) (lf 1035926877187244037) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559963) (lf 9298140896832749518900) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556802136) (lf 1022408384810631188) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445872513900345000124) (lf 7969849205141493235732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14966841487) (lf 119852807913479) (lf 14966841487) (lf 14966841487)) (node (lf 8486466154191170060422) (lf 1135039059707527280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 103365099675684) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178785) (lf 140750106132512) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3506477) (lf 972880884611612708) (lf 548871)) (node (lf 12013887651) (lf 1026938371845161046) (lf 12013887651) (lf 12013887651)) (node (lf 5302214723) (lf 8043744288718243676218) (lf 5302214723) (lf 5302214723)) (node (lf 8855486620552901755048) (lf 140752723427366) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 3440993) (lf 122058542907454) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 927840484519739436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134467) (lf 1008926169741606996) (lf 14430134467) (lf 14430134467)) (node (lf 17248952559) (lf 124809469689944) (lf 17248952559) (lf 17248952559))) (node (node (lf 10182836929063844724740) (lf 102263507337260) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 1035953265466703916) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133398212635) (lf 9372081021903331885156) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577650871) (lf 1153018271159943182) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797005) (lf 126456051843077) (lf 10805797005) (lf 10805797005)) (node (lf 17114325175) (lf 1026922981836488762) (lf 17114325175) (lf 17114325175)) (node (lf 141302345441441) (lf 103364160151574) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249050865) (lf 1153018271696814102) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3506491) (lf 855787294433984550) (lf 1597579)) (node (lf 1368103) (lf 1135026961187028999) (lf 1368103) (lf 1368103)) (node (lf 1663117) (lf 9298167921729048674362) (lf 1663117) (lf 1663117)) (node (lf 1941707) (lf 140754334122032) (lf 1941707) (lf 1941707))) (node (node (lf 1206988890464952324) (lf 3260777) (lf 999906882167013438) (lf 1206988890464952324)) (node (lf 1071961176731369638) (lf 126456051843116) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48934106587159) (lf 1144040757645852756) (lf 48934106587159) (lf 48934106587159)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 125353251864620) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 1135007173736103988) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 124807187365900) (lf 68725987057749) (lf 68725987057749)) (node (lf 15638143161) (lf 5903633724897170210836) (lf 15638143161) (lf 15638143161))) (node (node (lf 14832279693) (lf 1026922978682372154) (lf 14832279693) (lf 14832279693)) (node (lf 14161584323) (lf 126456051843156) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 1022424877887946778) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 1153018271965249562) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3227975) (lf 990895283926433840) (lf 319495)) (node (lf 3825541159) (lf 1144037459580928096) (lf 3825541159) (lf 3825541159)) (node (lf 14966972619) (lf 1135020364117213262) (lf 14966972619) (lf 14966972619)) (node (lf 8389501029) (lf 108864268427334) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 3359091) (lf 1153049061244076102) (lf 2214731789)) (node (lf 1466419) (lf 1008919572671741996) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 9298194958719975735382) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 837768495663366196) (lf 5972959257) (lf 5972959257)) (node (lf 12416639129) (lf 963869282075836468) (lf 12416639129) (lf 12416639129)) (node (lf 122610245099727) (lf 1022424877082640398) (lf 122610245099727) (lf 122610245099727)) (node (lf 2072701) (lf 8117360107336654782484) (lf 2072701) (lf 2072701))) (node (node (lf 12819112079) (lf 1026933973664432206) (lf 12819112079) (lf 12819112079)) (node (lf 47834058006599) (lf 1026943872557416544) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288199) (lf 1022425977802244128) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277077) (lf 1153018272367902752) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1106053) (lf 3490135) (lf 1044957171152650288) (lf 1106053)) (node (lf 15637815465) (lf 1135033558861054054) (lf 15637815465) (lf 15637815465)) (node (lf 16175079631) (lf 9371954909019137376334) (lf 16175079631) (lf 16175079631)) (node (lf 16175194343) (lf 1044959920871243838) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 1026938369496236076) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 9298239996915272777818) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549861) (lf 140752387670028) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982567772170) (lf 1080962875541815348) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150619963546) (lf 8855446060660679245876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401323098144) (lf 124807187431444) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 69826975227967) (lf 1153029266679037972) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 999903581619568782) (lf 125351037140999) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 5973286983) (lf 7896134307331279798330) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 1022425978070679588) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359011) (lf 7305793446681575456800) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 1153029267752779812) (lf 286739)) (node (lf 55528894308389) (lf 1144031962022789206) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107521035) (lf 8855401027962940342330) (lf 6107521035) (lf 6107521035)) (node (lf 892971) (lf 124807187660848) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3375461) (lf 990899682778251332) (lf 1812062219)) (node (lf 11879669903) (lf 1008905279020367916) (lf 11879669903) (lf 11879669903)) (node (lf 981902380672499858) (lf 1135026961187029076) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303419347121) (lf 1044959922884509788) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876947) (lf 5637505029) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 1080990361923141676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584816600607743361050) (lf 9372081028500401651824) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577798361) (lf 990895281644732430) (lf 16577798361) (lf 16577798361))) (node (node (lf 12684845205) (lf 131953610252400) (lf 12684845205) (lf 12684845205)) (node (lf 4228325409) (lf 1144016572148334650) (lf 4228325409) (lf 4228325409)) (node (lf 843875) (lf 1022435872735952918) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 990895282181603350) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 1153042462026727462) (lf 7158066364012550996100)) (node (lf 1324114368157466630) (lf 1144034160575987719) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1941725) (lf 9298185936127558189114) (lf 1941725) (lf 1941725)) (node (lf 1958091) (lf 1022424879901212728) (lf 1958091) (lf 1958091))) (node (node (lf 1215980696489771014) (lf 3391851) (lf 999917877283455038) (lf 1215980696489771014)) (node (lf 1071961176328683662) (lf 927843783054671916) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12617969311018801217558) (lf 8265123247394833252438) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 679987) (lf 1153006176397639692) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 126452763508780) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 7896044232040197341236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 124809469067276) (lf 1810651) (lf 1810651)) (node (lf 1108019664322756792) (lf 6493974571253223391252) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 990879889287708812) (lf 1080966174210916410) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8338874188302428700867) (lf 981902378725490774) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 1044959918455324698) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195149) (lf 1153030366593335322) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3359055) (lf 7969849220534656024624) (lf 1368199)) (node (lf 7046766629) (lf 1035953267547095140) (lf 7046766629) (lf 7046766629)) (node (lf 13893165199) (lf 8855401038958056620110) (lf 13893165199) (lf 13893165199)) (node (lf 16980517101) (lf 120958896332892) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715087) (lf 3539315) (lf 1044957174105440348) (lf 10805715087)) (node (lf 3959840787) (lf 1135020364117164076) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 9372081014206750490710) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 7305739392490930634764) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 98964972666932) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1080962874132299828) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 124809469083662) (lf 17114587355) (lf 17114587355)) (node (lf 1711436586065756252) (lf 999900282278576148) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12819062935) (lf 1144027563506122757) (lf 12819062935) (lf 12819062935)) (node (lf 98531217821732469624815622) (lf 1144037462869262432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 124809469231136) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 999900283083882528) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646727) (lf 3277145) (lf 122058408656952) (lf 1646727)) (node (lf 3959791659) (lf 1144040757645852679) (lf 3959791659) (lf 3959791659)) (node (lf 1974473) (lf 9298194954321929224270) (lf 1974473) (lf 1974473)) (node (lf 17114718439) (lf 1022438074846249028) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1144031961552699436) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103971162662587912732344344) (lf 9298185957018279116896) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800679) (lf 1153006176531857422) (lf 8523800679) (lf 8523800679))) (node (node (lf 1532059) (lf 102266796286010) (lf 1532059) (lf 1532059)) (node (lf 139100906021045) (lf 9298185932829023305780) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321433) (lf 1022438071625023508) (lf 15101321433) (lf 15101321433)) (node (lf 1720444884832075838) (lf 1153006177068728342) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 6509830169) (lf 131950455947348) (lf 6509830169) (lf 6509830169)) (node (lf 7047159881) (lf 8486430117691059191866) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 1044959919126413348) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227941) (lf 999920074293477408) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 999920074561912868) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1026940570734198874) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663115) (lf 8412697184591615311930) (lf 1663115) (lf 1663115)) (node (lf 811083) (lf 1022425978875985968) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3539301) (lf 122060287737944) (lf 13624254603)) (node (lf 16040583345) (lf 1144013269854748716) (lf 16040583345) (lf 16040583345)) (node (lf 51132995510293) (lf 1080987063388209236) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175145137) (lf 17181925598) (lf 16175145137) (lf 16175145137))) (node (node (lf 1237015) (lf 117656670355500) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 1144046255204073516) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029675162) (lf 1022399588180606988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248985305) (lf 1153025967741452302) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832607387) (lf 139650191646846) (lf 14832607387) (lf 14832607387)) (node (lf 175926021652512) (lf 1026933976952766542) (lf 175926021652512) (lf 175926021652512)) (node (lf 1892579) (lf 140752723296278) (lf 1892579) (lf 1892579)) (node (lf 3293443) (lf 1153040261929697302) (lf 3293443) (lf 3293443)))) (node (node (node (lf 565253) (lf 3178821) (lf 8117396151526836600880) (lf 565253)) (node (lf 127005875314855) (lf 1026943869403299936) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832672909) (lf 9371981919621785370682) (lf 14832672909) (lf 14832672909)) (node (lf 2056395) (lf 1044959920468590648) (lf 2056395) (lf 2056395))) (node (node (lf 13892722831) (lf 3285391) (lf 1153049060707205182) (lf 13892722831)) (node (lf 3288702993) (lf 1008908577555300396) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748167) (lf 9371927891819419615318) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 8560009903114404757516) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 138547391594540) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8855274923874838855732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 1022398488803180558) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 1153009475469443092) (lf 1024123) (lf 1024123))) (node (node (lf 990895282853150860) (lf 1135009369739460666) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 11953868501719538221060) (lf 1135024766056366166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1022408385615937568) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 6789194540624220913696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204805) (lf 3490127) (lf 1153029268558086192) (lf 204805)) (node (lf 11342766245) (lf 1135032459483644004) (lf 11342766245) (lf 11342766245)) (node (lf 122609439695047) (lf 8486484171881704013902) (lf 122609439695047) (lf 122609439695047)) (node (lf 2072813) (lf 16846143676) (lf 2072813) (lf 2072813))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 123151745450028) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 9298167939321234718810) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566549) (lf 122058408296460) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877013) (lf 1008905281503756340) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957909018) (lf 9371909858729212428340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587343) (lf 1022399588717477908) (lf 17114587343) (lf 17114587343)) (node (lf 141304224522429) (lf 972880883537870868) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14966841499) (lf 117656670355540) (lf 14966841499) (lf 14966841499)) (node (lf 127008023044291) (lf 1144039661892517988) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 140754333990944) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326231) (lf 972880884343177248) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646725) (lf 3391835) (lf 1153025970560024632) (lf 1646725)) (node (lf 1400971) (lf 1144046255204073477) (lf 1400971) (lf 1400971)) (node (lf 16175079625) (lf 9372081009808703979598) (lf 16175079625) (lf 16175079625)) (node (lf 2089199) (lf 140754334285892) (lf 2089199) (lf 2089199))) (node (node (lf 12013723795) (lf 126452897726469) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1080983764853276716) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210304249880) (lf 9371981940512506298464) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023655) (lf 8560009904213916385294) (lf 2023655) (lf 2023655))) (node (node (lf 14698111115) (lf 12214902868) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 9298239976024551850036) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 140754333892628) (lf 15101321377) (lf 15101321377)) (node (lf 9445881521099734106334) (lf 999887088273063958) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319057) (lf 138547525812308) (lf 1319057) (lf 1319057)) (node (lf 15638012103) (lf 963872580610719802) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 1022418281623388198) (lf 15638257865) (lf 15638257865)) (node (lf 3227943) (lf 846773497975144484) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 1153018272636338212) (lf 90119)) (node (lf 11476967587) (lf 981902375571374166) (lf 11476967587) (lf 11476967587)) (node (lf 1908937) (lf 1080966172667183162) (lf 1908937) (lf 1908937)) (node (lf 15638241449) (lf 1022435873809694758) (lf 15638241449) (lf 15638241449))) (node (node (lf 1646745) (lf 3318163) (lf 891817192441036862) (lf 1646745)) (node (lf 11068262641749675245580) (lf 1144052852877934716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 1080981565829988436) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662171696) (lf 140752723689542) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1220629) (lf 12214902828) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1080987063388209196) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272217) (lf 9371981942711529554020) (lf 15101272217) (lf 15101272217)) (node (lf 17114783927) (lf 846773496498749454) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111115) (lf 119858982346842) (lf 14698111115) (lf 14698111115)) (node (lf 17114325179) (lf 963872587053187130) (lf 17114325179) (lf 17114325179)) (node (lf 15101304993) (lf 1022408384944848918) (lf 15101304993) (lf 15101304993)) (node (lf 17249067261) (lf 7010555464011580047382) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335431) (lf 3391803) (lf 8560081975002093977638) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1080983766396960858) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504331) (lf 8412724206189379584058) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 138003608895536) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 3178857) (lf 140753059151976) (lf 1155085)) (node (lf 16040386703) (lf 119858981978156) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400518164) (lf 1144039658134208596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958547) (lf 8117206980551277395980) (lf 958547) (lf 958547))) (node (node (lf 10268893331) (lf 123154228576300) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669479) (lf 1026920782679015476) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 1022413881831981068) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248887001) (lf 1153042460416114702) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832377997) (lf 981886982408585274) (lf 14832377997) (lf 14832377997)) (node (lf 5033746499) (lf 119858981978196) (lf 5033746499) (lf 5033746499)) (node (lf 64328208785445) (lf 1022418280818081818) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178761) (lf 6493974574551758274586) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3342661) (lf 882808892869345328) (lf 1105927)) (node (lf 1384489) (lf 1080987064931844192) (lf 1384489) (lf 1384489)) (node (lf 1504262753983479822) (lf 981897974504915022) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7584194661) (lf 138001461510206) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 3482023) (lf 999920076843614278) (lf 1140973581)) (node (lf 16174686377) (lf 113255335444524) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 9298185951520720978006) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 846773496364531724) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 139647037456428) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 8855364995867386429492) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202833862863) (lf 1022413881966198798) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089211) (lf 6789194534027151147028) (lf 2089211) (lf 2089211))) (node (node (lf 10805764239) (lf 963883579015348302) (lf 10805764239) (lf 10805764239)) (node (lf 15369576645) (lf 1080983769551077466) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118798918) (lf 138001327063072) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 8117360113933724549152) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598041) (lf 3408215) (lf 1153040263674527792) (lf 598041)) (node (lf 12416524453) (lf 1080990361923141639) (lf 12416524453) (lf 12416524453)) (node (lf 1974479) (lf 8486511193479468286030) (lf 1974479) (lf 1974479)) (node (lf 8523735143) (lf 17181925564) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 139646433132588) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 8855473103149164445786) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 1153030365653811212) (lf 2072821) (lf 2072821))) (node (node (lf 1269787) (lf 1035926879268028468) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 9371927873127721943092) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401323098144) (lf 1022413882368851988) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 9445872513899808129212) (lf 8117423157731438084116) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 855771900466610318) (lf 119855827861588) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8486466157489772093574) (lf 1144046258962284656) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243913) (lf 124807187562532) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211553) (lf 8117423164328507850784) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 140750106165284) (lf 155659)) (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 8265105217603160948794) (lf 6107553867) (lf 6107553867)) (node (lf 909421) (lf 140754334040102) (lf 909421) (lf 909421))) (node (node (lf 1812045835) (lf 3473761) (lf 1044939579771912254) (lf 1812045835)) (node (lf 11068532859376786243596) (lf 98961684070444) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14430134419) (lf 1026940568519524436) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 1044959922616074328) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182981044251920580612) (lf 102263641554988) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134702322458773) (lf 1080989262411497516) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388745191374922) (lf 9298240003512342544486) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17249001705) (lf 8117396132835138928654) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684894363) (lf 126456052097126) (lf 12684894363) (lf 12684894363)) (node (lf 17114325175) (lf 1035930181091246138) (lf 17114325175) (lf 17114325175)) (node (lf 17248821409) (lf 124807187447830) (lf 17248821409) (lf 17248821409)) (node (lf 17249050849) (lf 7010591492808599076886) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3522875) (lf 140750106181670) (lf 1335443)) (node (lf 1324080283297005574) (lf 1135026961925505114) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1810629) (lf 9371954898024021098554) (lf 1810629) (lf 1810629)) (node (lf 1941675) (lf 103366441852984) (lf 1941675) (lf 1941675))) (node (node (lf 1155211) (lf 3309929) (lf 1153029269497610302) (lf 1155211)) (node (lf 1071953479747289230) (lf 131953610063916) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 48934106488855) (lf 1135039055815114836) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 1153002877862707212) (lf 974899) (lf 974899))) (node (node (lf 118209782161559) (lf 125351036813319) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 1144014372990861364) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 1022424876948422668) (lf 15101305051) (lf 15101305051)) (node (lf 1153056760913527000) (lf 6789077440436839301140) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14832607381) (lf 1035930177802911802) (lf 14832607381) (lf 14832607381)) (node (lf 13624729795) (lf 131953610063956) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 1022435873004388378) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293449) (lf 855787293628678170) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3260743) (lf 122058408591408) (lf 581639)) (node (lf 7046766631) (lf 1144037459110920199) (lf 7046766631) (lf 7046766631)) (node (lf 13893197967) (lf 1144027563506171982) (lf 13893197967) (lf 13893197967)) (node (lf 7315693613) (lf 124807858847814) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 3391859) (lf 999920078051573848) (lf 3288473613)) (node (lf 3959857203) (lf 1026933971449659436) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 9371981935014948159574) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 8117360102938608271372) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 837768495797583924) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 981883680853753908) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 1022425976594284558) (lf 140202699612375) (lf 140202699612375)) (node (lf 68727329366109) (lf 999895884231999508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966595727) (lf 1026933973798649934) (lf 14966595727) (lf 14966595727)) (node (lf 56630687948871) (lf 1035951071812173920) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 1130512368859136032) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293461) (lf 846777895753285664) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187975) (lf 3178841) (lf 140752387964976) (lf 1187975)) (node (lf 15637881001) (lf 1135033558995271782) (lf 15637881001) (lf 15637881001)) (node (lf 15101190289) (lf 9298185947122674466894) (lf 15101190289) (lf 15101190289)) (node (lf 17114734831) (lf 140754334236734) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 11363446580124630417428) (lf 1035945568885194796) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332287332425) (lf 9372026973210245202010) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549813) (lf 1153049057351761932) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270064574753816586) (lf 1135006071070359604) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224218816401005428890) (lf 9298167918430513791028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025212121) (lf 1022424877485293588) (lf 123710025212121) (lf 123710025212121)) (node (lf 1720444884832141422) (lf 1153030366190682132) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 999903581619536014) (lf 126450682986501) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 7047028807) (lf 8043708259921224646714) (lf 7047028807) (lf 7047028807)) (node (lf 13282128667113555558440) (lf 1022435873675477028) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424547) (lf 8560172043696106668064) (lf 3424547) (lf 3424547))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 1153030367264423972) (lf 548899)) (node (lf 55528894341157) (lf 1144031961552699399) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695947) (lf 9298122885732774887482) (lf 1695947) (lf 1695947)) (node (lf 909411) (lf 138001327194160) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3391845) (lf 140750643232836) (lf 9597722763)) (node (lf 12819243175) (lf 1026919677798285356) (lf 12819243175) (lf 12819243175)) (node (lf 51133264076869) (lf 1144034160575987796) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175177905) (lf 140752723869788) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147925139) (lf 8926167084) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 1135033558256893996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388194831515674) (lf 16845865059) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577798329) (lf 122058408312846) (lf 16577798329) (lf 16577798329))) (node (node (lf 14832328853) (lf 138550680002684) (lf 14832328853) (lf 14832328853)) (node (lf 4228259873) (lf 113261912162382) (lf 4228259873) (lf 4228259873)) (node (lf 811075) (lf 1022438071759241238) (lf 811075) (lf 811075)) (node (lf 3195139) (lf 140750106050582) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3473729) (lf 140752387883046) (lf 106501)) (node (lf 11342766243) (lf 1144034161180262490) (lf 11342766243) (lf 11342766243)) (node (lf 1810573) (lf 9371972912422530613306) (lf 1810573) (lf 1810573)) (node (lf 1958059) (lf 1022425979412856888) (lf 1958059) (lf 1958059))) (node (node (lf 9961593089371192508422) (lf 3441003) (lf 999920076306743358) (lf 9961593089371192508422)) (node (lf 1450033) (lf 102260219002924) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788950) (lf 8486484176279750525014) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 111830139851395718072385586) (lf 6493974566855176880140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429905047) (lf 126452897726508) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 8043618184630142189620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 1044959917515800588) (lf 16980353243) (lf 16980353243)) (node (lf 1153056760108089528) (lf 6789122476433113088020) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 990895282853200020) (lf 1135009369000722437) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1613893) (lf 1008923976489762902) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 140752723329050) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244301) (lf 1153049058291286042) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3408207) (lf 8117423173124600873008) (lf 1630343)) (node (lf 3825606697) (lf 1035953267681312868) (lf 3825606697) (lf 3825606697)) (node (lf 16040845519) (lf 9298122896727891165262) (lf 16040845519) (lf 16040845519)) (node (lf 1974509) (lf 124809335242844) (lf 1974509) (lf 1974509))) (node (node (lf 11879456911) (lf 3252619) (lf 140752388325468) (lf 11879456911)) (node (lf 12282405043) (lf 1144027563506122796) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 8412724223781565628506) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 8560117989505461846028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 98961684070407) (lf 14563877015) (lf 14563877015)) (node (lf 34638576050203) (lf 1135006070466052148) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699579599) (lf 1044959917650018318) (lf 140202699579599) (lf 140202699579599)) (node (lf 1711436586065690716) (lf 1153022669609173012) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14966546583) (lf 1144027563976278094) (lf 14966546583) (lf 14966546583)) (node (lf 118211393167559) (lf 1035953270835429476) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394310) (lf 1044959918857977888) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 8560118000500578123808) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187973) (lf 3293529) (lf 140750106329144) (lf 1187973)) (node (lf 3959775267) (lf 1144040758250029158) (lf 3959775267) (lf 3959775267)) (node (lf 1974497) (lf 9371981930616901648462) (lf 1974497) (lf 1974497)) (node (lf 16040911055) (lf 124809469526084) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 1008926169741606956) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12691792317210438565912) (lf 9371972933313251541088) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8523800663) (lf 6493974567954688507918) (lf 8523800663) (lf 8523800663))) (node (node (lf 1794203) (lf 102266796302394) (lf 1794203) (lf 1794203)) (node (lf 16980091067) (lf 9371972909123995729972) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490649) (lf 124809469132820) (lf 141302345490649) (lf 141302345490649)) (node (lf 14093884496544902529086) (lf 6493974572352735019030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830161) (lf 138546787287045) (lf 6509830161) (lf 6509830161)) (node (lf 13490512069) (lf 8855364999165921312826) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 140752723410980) (lf 15638257893) (lf 15638257893)) (node (lf 3309861) (lf 1153042461624074272) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1153042461892509732) (lf 1335429)) (node (lf 125906229436579) (lf 1026940570868416602) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 8486484160886587736122) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 1022435874480783408) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3359079) (lf 140751985410136) (lf 10403045515)) (node (lf 16040468623) (lf 102266795671596) (lf 16040468623) (lf 16040468623)) (node (lf 102762974726248130400632900) (lf 1135030259721961556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952497) (lf 140753059471464) (lf 17248952497) (lf 17248952497))) (node (node (lf 1252013892092182534) (lf 117656804573228) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101717107957927) (lf 1144052852273938476) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1022401787203895308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248985273) (lf 1153029266276384782) (lf 17248985273) (lf 17248985273))) (node (node (lf 10805747853) (lf 927843786880041018) (lf 10805747853) (lf 10805747853)) (node (lf 175926021586976) (lf 1035941176207523918) (lf 175926021586976) (lf 175926021586976)) (node (lf 1859779) (lf 140754333909014) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 999920073622388758) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3195205) (lf 999900284157624368) (lf 1155205)) (node (lf 12282290339) (lf 1035951066443415557) (lf 12282290339) (lf 12282290339)) (node (lf 1062970471896088716) (lf 9298239979323086733370) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2056363) (lf 140752723574840) (lf 2056363) (lf 2056363))) (node (node (lf 1171595) (lf 3375473) (lf 1153030369411907652) (lf 1171595)) (node (lf 7583703085) (lf 1026922976333217836) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748119) (lf 8486511197877514797142) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 1153009474932572172) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 138546786959367) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 9297996781644673400884) (lf 1515577) (lf 1515577)) (node (lf 2072797) (lf 1022399588314824718) (lf 2072797) (lf 2072797)) (node (lf 1040507) (lf 6493992585651732906004) (lf 1040507) (lf 1040507))) (node (node (lf 10805797015) (lf 1144016568860000314) (lf 10805797015) (lf 10805797015)) (node (lf 11953940559313576148996) (lf 1144031965311123542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 65427989127239) (lf 1022413883174158368) (lf 65427989127239) (lf 65427989127239)) (node (lf 3211535) (lf 846773497706709024) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204817) (lf 3375445) (lf 999907980739133488) (lf 204817)) (node (lf 11879653543) (lf 1144039658604183652) (lf 11879653543) (lf 11879653543)) (node (lf 122609439662223) (lf 8855419053356566134862) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 127555966140515) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 3375485) (lf 1187981) (lf 1187981)) (node (lf 12550856883) (lf 125351037141036) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 9371954915616207143002) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 140750105968652) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1008905281637974068) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957843482) (lf 8265123228703135580212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9371954918371161194702) (lf 1022405086275698708) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104127525053) (lf 990895282047385620) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12819030159) (lf 117653516222471) (lf 12819030159) (lf 12819030159)) (node (lf 127008023109831) (lf 1080990366620844134) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 1022408385884373028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 990895282852692000) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253521) (lf 3440987) (lf 999920075904090168) (lf 1253521)) (node (lf 12550758563) (lf 1144046255673950320) (lf 12550758563) (lf 12550758563)) (node (lf 16175079569) (lf 981902372551442516) (lf 16175079569) (lf 16175079569)) (node (lf 1958095) (lf 1022435875957178438) (lf 1958095) (lf 1958095))) (node (node (lf 14161207443) (lf 139647037456389) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 1135026961187029036) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 9298240000213807661152) (lf 15101272279) (lf 15101272279)) (node (lf 2023639) (lf 1153009475066789902) (lf 2023639) (lf 2023639))) (node (node (lf 14698373275) (lf 12214919252) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 9372026952319524274228) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 1022401787874983958) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099734106302) (lf 1153009475603660822) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1843361) (lf 139646433132549) (lf 1843361) (lf 1843361)) (node (lf 1646789) (lf 981886979388637242) (lf 1646789) (lf 1646789)) (node (lf 15638257833) (lf 103365233893414) (lf 15638257833) (lf 15638257833)) (node (lf 3260711) (lf 7231916400593078714404) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155655) (lf 3440941) (lf 846777896021721124) (lf 155655)) (node (lf 12013838499) (lf 1008923973335646294) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 1135009369000935482) (lf 15638143177) (lf 15638143177)) (node (lf 16175145161) (lf 1022438072832983078) (lf 16175145161) (lf 16175145161))) (node (node (lf 1646761) (lf 3375457) (lf 972881985733853246) (lf 1646761)) (node (lf 11068532859376786292772) (lf 100067638149164) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 1135024762163740756) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662138928) (lf 140754334302278) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46732801122323) (lf 12214919212) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025317) (lf 1135030259721961516) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 9298240002412830916708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 7010555459613533536270) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 123157517230176) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 981886985562701882) (lf 17114325179) (lf 17114325179)) (node (lf 17248821465) (lf 1022413882503069718) (lf 17248821465) (lf 17248821465)) (node (lf 17249067249) (lf 8117360108436166410262) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597575) (lf 3440955) (lf 1153018272770555942) (lf 1597575)) (node (lf 1026919682161262724) (lf 1135026961187028997) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663173) (lf 8486511182484352008250) (lf 1663173) (lf 1663173)) (node (lf 1941731) (lf 1044959919931719728) (lf 1941731) (lf 1941731))) (node (node (lf 9887652990688889487364) (lf 3211625) (lf 7969876249829001691198) (lf 9887652990688889487364)) (node (lf 16040583311) (lf 123157516910636) (lf 16040583311) (lf 16040583311)) (node (lf 1761367) (lf 1080990361923141716) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 1152999579327774732) (lf 958515) (lf 958515))) (node (node (lf 118207768879251) (lf 123154362794028) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 1035927981933772852) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057755) (lf 1022418279878557708) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248886969) (lf 140752387686414) (lf 17248886969) (lf 17248886969))) (node (node (lf 14832607393) (lf 1008908580172857402) (lf 14832607393) (lf 14832607393)) (node (lf 13356277955) (lf 123157516910676) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 103364428587034) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 1153009475872096282) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3162439) (lf 891816092124102704) (lf 122887)) (node (lf 2751782949) (lf 1135030260326170720) (lf 2751782949) (lf 2751782949)) (node (lf 12322920480632667160590) (lf 1008919572671791182) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389533805) (lf 107764756799556) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 3506545) (lf 1153042464174211142) (lf 2214731791)) (node (lf 16174686353) (lf 963883575726948396) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 9371972927815693402198) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 7010555458514021908492) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 100067638812724) (lf 5972893717) (lf 5972893717)) (node (lf 12416639157) (lf 9298086853637220974644) (lf 12416639157) (lf 12416639157)) (node (lf 15101321423) (lf 103363623280654) (lf 15101321423) (lf 15101321423)) (node (lf 2056411) (lf 846773496901402644) (lf 2056411) (lf 2056411))) (node (node (lf 12819112087) (lf 981897977524863054) (lf 12819112087) (lf 12819112087)) (node (lf 1026930679425286276) (lf 1135026965079621722) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 1022421579755667488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 999895885037305888) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598057) (lf 3424599) (lf 999920075367219248) (lf 598057)) (node (lf 15637749925) (lf 1080990363466727526) (lf 15637749925) (lf 15637749925)) (node (lf 1695889) (lf 8855446074954330406990) (lf 1695889) (lf 1695889)) (node (lf 7449927759) (lf 1022424880303865918) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 981902372551442476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348821) (lf 9298194960918998990938) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007269) (lf 8560280119092047478796) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707987) (lf 1035926879402246196) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029098) (lf 8412724202890844700724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520556802080) (lf 1022418280415428628) (lf 193520556802080) (lf 193520556802080)) (node (lf 9335178535360133824700) (lf 999903580813508628) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999887088542466190) (lf 123154362794068) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1646665) (lf 1144052856032051324) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 1022421580024102948) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244321) (lf 999903581618815008) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 1153025969217847332) (lf 286731)) (node (lf 1351717) (lf 1135024762902249558) (lf 1351717) (lf 1351717)) (node (lf 5302214667) (lf 8412679170193105797178) (lf 5302214667) (lf 5302214667)) (node (lf 893027) (lf 1022418282294476848) (lf 893027) (lf 893027))) (node (node (lf 2885787659) (lf 3490145) (lf 140750240579646) (lf 2885787659)) (node (lf 11879669927) (lf 963869282075574316) (lf 11879669927) (lf 11879669927)) (node (lf 14698569923) (lf 1035947767908483156) (lf 14698569923) (lf 14698569923)) (node (lf 16175194289) (lf 140752723837016) (lf 16175194289) (lf 16175194289))) (node (node (lf 83418980840614172431630340) (lf 113258623778860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 1135032458745249836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388745191374874) (lf 9372026979807314968678) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17249001689) (lf 1153022669206519822) (lf 17249001689) (lf 17249001689))) (node (node (lf 14832378011) (lf 126456052113510) (lf 14832378011) (lf 14832378011)) (node (lf 2089151) (lf 1080966177365033018) (lf 2089151) (lf 2089151)) (node (lf 9445746397716005191840) (lf 1022424877619511318) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248952545) (lf 999900282412793878) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1153030367398641702) (lf 1597587)) (node (lf 10847144904496058220550) (lf 1144034160575987717) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1941701) (lf 8486529196882861523002) (lf 1941701) (lf 1941701)) (node (lf 1958115) (lf 124807187726392) (lf 1958115) (lf 1958115))) (node (node (lf 1187981) (lf 3342697) (lf 999907981678657598) (lf 1187981)) (node (lf 1071961176731369614) (lf 138550679928876) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 47834326425623) (lf 1144046255204073556) (lf 47834326425623) (lf 47834326425623)) (node (lf 811091) (lf 1153003977374351372) (lf 811091) (lf 811091))) (node (node (lf 12282159251) (lf 125353386082348) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 7600896326860307644468) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 1022425976460066828) (lf 15101305051) (lf 15101305051)) (node (lf 1153056760913526968) (lf 1153003977911222292) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14832607373) (lf 1035930177937129530) (lf 14832607373) (lf 14832607373)) (node (lf 14161600707) (lf 138550679928916) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 1022438072027676698) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 140750106083354) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3293511) (lf 1044938479454978096) (lf 1171591)) (node (lf 3288670245) (lf 1144037459715145824) (lf 3288670245) (lf 3288670245)) (node (lf 14966972615) (lf 8043744299713359953998) (lf 14966972615) (lf 14966972615)) (node (lf 8389500973) (lf 118759873077336) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 3424627) (lf 1153042465382170712) (lf 3288604689)) (node (lf 3557187619) (lf 1035941170838618156) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 9298239994716249522262) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 1153018271025725452) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 927840488210939956) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 1008905279020630068) (lf 12416622745) (lf 12416622745)) (node (lf 14967070935) (lf 1022435872199081998) (lf 14967070935) (lf 14967070935)) (node (lf 14020088513050675347548) (lf 1153018271562596372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14966841505) (lf 1135020364721520718) (lf 14966841505) (lf 14966841505)) (node (lf 98530627489893313900199942) (lf 1080987068085960800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 1022435873407041568) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326229) (lf 7969822190140798730272) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253511) (lf 3211609) (lf 1153049059767681072) (lf 1253511)) (node (lf 8560118009301034123428) (lf 1144040757645852677) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174932113) (lf 9371972923417646891086) (lf 16174932113) (lf 16174932113)) (node (lf 16175194319) (lf 1022425980218163268) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422773267) (lf 3408255) (lf 3422773267) (lf 3422773267)) (node (lf 11363716797751741530148) (lf 1080981565829988396) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287332377) (lf 9372081016405773746266) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547829) (lf 1153002877996924942) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269907) (lf 1144013270325116980) (lf 1269907) (lf 1269907)) (node (lf 9224227823600260169882) (lf 9371954894725486215220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321437) (lf 1022425976996937748) (lf 15101321437) (lf 15101321437)) (node (lf 14093884496544902529086) (lf 140752387735572) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999903581216882830) (lf 126452763508820) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5973286981) (lf 8265069188806141919290) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960348811304) (lf 1022438072698765348) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178789) (lf 8560181050895361425440) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 8117540260117842952228) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1144031962157006934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 9371909862027747311674) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 1022421580829409328) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3424613) (lf 140750777450566) (lf 10403029131)) (node (lf 11879637135) (lf 1035926877187244076) (lf 11879637135) (lf 11879637135)) (node (lf 51133264076821) (lf 1026943867054456916) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248952553) (lf 140754334482524) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147957909) (lf 5637505031) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 1144040757645852716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066955) (lf 1022395190134030348) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577667257) (lf 140750105985038) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684845197) (lf 138550680019068) (lf 12684845197) (lf 12684845197)) (node (lf 3825606689) (lf 981897980678979662) (lf 3825606689) (lf 3825606689)) (node (lf 811043) (lf 124809469149206) (lf 811043) (lf 811043)) (node (lf 3227907) (lf 999903580947726358) (lf 3227907) (lf 3227907)))) (node (node (node (lf 172037) (lf 3522881) (lf 846777896827027504) (lf 172037)) (node (lf 12282306727) (lf 1026943869269082208) (lf 12282306727) (lf 12282306727)) (node (lf 1941645) (lf 8855473085556978401338) (lf 1941645) (lf 1941645)) (node (lf 1859787) (lf 1022438074040942648) (lf 1859787) (lf 1859787))) (node (node (lf 1216014781417381894) (lf 3457387) (lf 1153042463637340222) (lf 1216014781417381894)) (node (lf 3288703017) (lf 963872580610506796) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419007622332438) (lf 8855419057754612645974) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023669) (lf 846764700271378444) (lf 2023669) (lf 2023669))) (node (node (lf 7896026202252887867526) (lf 131950321729580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 8264979113515059462196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 140752723214348) (lf 16980386013) (lf 16980386013)) (node (lf 1153055660596461752) (lf 846764700808249364) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 990895282853200012) (lf 1135009369605242938) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 55531042021443) (lf 1026938374999277654) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003056068993060733092) (lf 140754333941786) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260685) (lf 6493992592248802672672) (lf 3260685) (lf 3260685)))) (node (node (node (lf 139271) (lf 3440975) (lf 999903582692556848) (lf 139271)) (node (lf 7046832169) (lf 1080989263820882020) (lf 7046832169) (lf 7046832169)) (node (lf 14966972559) (lf 9371909873022863589454) (lf 14966972559) (lf 14966972559)) (node (lf 16980484325) (lf 14899708003) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187983) (lf 3449251) (lf 1153049062720471132) (lf 1187983)) (node (lf 12550840499) (lf 117653516222508) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 8486511200076538052698) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 1153022669072302092) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 98965106884660) (lf 10805780629) (lf 10805780629)) (node (lf 32439015923739) (lf 1144013269855010868) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038159) (lf 140752723230734) (lf 14967038159) (lf 14967038159)) (node (lf 14020088513050675347548) (lf 855787293226024980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12819062927) (lf 1144027563506122759) (lf 12819062927) (lf 12819062927)) (node (lf 118211393151171) (lf 1080989267109216356) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394278) (lf 1130531060557086752) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 1153022670414479392) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253509) (lf 3342681) (lf 8117423177522647384120) (lf 1253509)) (node (lf 1400995) (lf 1135039056419192944) (lf 1400995) (lf 1400995)) (node (lf 1843345) (lf 9298239990318203011150) (lf 1843345) (lf 1843345)) (node (lf 1958119) (lf 1044959921273897028) (lf 1958119) (lf 1958119))) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447603) (lf 1026940568519524396) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691760790363645214744) (lf 8855473106447699329120) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986798679) (lf 846764700405596174) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 113261912563790) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 8855473082258443518004) (lf 16980091061) (lf 16980091061)) (node (lf 123710025179297) (lf 1044959918052671508) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358887615) (lf 6789122477532624715798) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1297089471455625232) (lf 138547391594580) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1646791) (lf 9298086856935755857978) (lf 1646791) (lf 1646791)) (node (lf 16175145191) (lf 140754334023716) (lf 16175145191) (lf 16175145191)) (node (lf 3162407) (lf 140752387833888) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 140752387866660) (lf 1597573)) (node (lf 125906229469349) (lf 1035947767908483077) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698537163) (lf 8855419042361449857082) (lf 14698537163) (lf 14698537163)) (node (lf 1007659) (lf 990888681689284656) (lf 1007659) (lf 1007659))) (node (node (lf 11476885643) (lf 3408231) (lf 122060556173404) (lf 11476885643)) (node (lf 11476983951) (lf 113261912113196) (lf 11476983951) (lf 11476983951)) (node (lf 102762089264516544363790356) (lf 1144037459110920276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 140754334580840) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256777027746147745798) (lf 119852807585797) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015777091751) (lf 837769598329110580) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 1022405085738827788) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16443580633) (lf 1153030365788028942) (lf 16443580633) (lf 16443580633))) (node (node (lf 12684894357) (lf 102263507550266) (lf 12684894357) (lf 12684894357)) (node (lf 175925618933792) (lf 1080977172481310798) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859747) (lf 1022405086678351898) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 1153042460952985622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3227973) (lf 8560118009296671146032) (lf 1220741)) (node (lf 15503515811) (lf 1035951066443415559) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 9372026955618059157562) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 140754334187576) (lf 1663147) (lf 1663147))) (node (node (lf 13892706443) (lf 3408241) (lf 1153049061109858372) (lf 13892706443)) (node (lf 7583703081) (lf 1035930175722176556) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881991) (lf 8855446079352376918102) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 8117315066942334484492) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 138547525812268) (lf 3825410071) (lf 3825410071)) (node (lf 3825639449) (lf 9371783757939645825076) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195735) (lf 1022405085873045518) (lf 123710025195735) (lf 123710025195735)) (node (lf 1007707) (lf 7969732111551181389844) (lf 1007707) (lf 1007707))) (node (node (lf 10805797007) (lf 1144016568994218042) (lf 10805797007) (lf 10805797007)) (node (lf 97926681115941660810297348) (lf 1008926175513018458) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65427989127207) (lf 1022418281220735008) (lf 65427989127207) (lf 65427989127207)) (node (lf 3244303) (lf 7231916398394055458848) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335889) (lf 3424597) (lf 1153030368069730352) (lf 335889)) (node (lf 12416524455) (lf 1144039658738401380) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 9298140911126400680014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 127558584074344) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 126450682986540) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 8486529214475047567450) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564565) (lf 8117423153333391573004) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563942553) (lf 1026919680013271092) (lf 14563942553) (lf 14563942553)) (node (lf 11585104749883086422042) (lf 8486484157588052852788) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 1130491477332590612) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 140750106034196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14966513807) (lf 117656804573268) (lf 14966513807) (lf 14966513807)) (node (lf 7896134315035445444742) (lf 1135033562149388390) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 1022413883442593828) (lf 1908841) (lf 1908841)) (node (lf 3244315) (lf 122058408460320) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384593) (lf 3473755) (lf 1153042463234687032) (lf 1384593)) (node (lf 12550758539) (lf 1144046255204073479) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069697294480) (lf 1008923970718318676) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974385) (lf 1022438074980466758) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 98959536521221) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1144034160575987756) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384969) (lf 9372026976508780085344) (lf 14564384969) (lf 14564384969)) (node (lf 2023607) (lf 1153011674090078222) (lf 2023607) (lf 2023607))) (node (node (lf 12550627475) (lf 117659959074902) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 9372080995515052818484) (lf 12819325111) (lf 12819325111)) (node (lf 15101305049) (lf 1022405086409916438) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099733975230) (lf 1153011674626949142) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2617548835) (lf 139646903238740) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1008908577555513402) (lf 14564270277) (lf 14564270277)) (node (lf 16175145189) (lf 124807187578918) (lf 16175145189) (lf 16175145189)) (node (lf 3309863) (lf 7969786163542802956324) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286727) (lf 3457325) (lf 855787294299766820) (lf 286727)) (node (lf 12013854883) (lf 1026938371710943318) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1144016568389894202) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 1044959919260631078) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793767374980) (lf 3408225) (lf 990896384243367998) (lf 7379454317793767374980)) (node (lf 11068532859376786292748) (lf 837768490630152236) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698602707) (lf 1144031961552699476) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792527921200) (lf 1022438076188426328) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 46732801155093) (lf 102258474057733) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 1144037459110920236) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 9372026978707803340900) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 8117360104038119899150) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797013) (lf 125356540469348) (lf 10805797013) (lf 10805797013)) (node (lf 1564855) (lf 1008908583326974010) (lf 1564855) (lf 1564855)) (node (lf 15101272225) (lf 1022418280549646358) (lf 15101272225) (lf 15101272225)) (node (lf 17249067233) (lf 999895884366217238) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1204363) (lf 3473723) (lf 8560118003799113007142) (lf 1204363)) (node (lf 1026919682362613892) (lf 1135026961791287386) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1810635) (lf 8855446063959214129210) (lf 1810635) (lf 1810635)) (node (lf 2056429) (lf 140752723509296) (lf 2056429) (lf 2056429))) (node (node (lf 1206973497100812292) (lf 3228009) (lf 8117450202418946539582) (lf 1206973497100812292)) (node (lf 855780697633505422) (lf 125356540198956) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 48934106587207) (lf 1135033558256894036) (lf 48934106587207) (lf 48934106587207)) (node (lf 974947) (lf 5903624713299868942348) (lf 974947) (lf 974947))) (node (node (lf 12282175639) (lf 125351036813317) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 1080963978207559732) (lf 105015642841255) (lf 105015642841255)) (node (lf 68725718605909) (lf 103363489062924) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248755897) (lf 1153049057485979662) (lf 17248755897) (lf 17248755897))) (node (node (lf 12684796045) (lf 1026922978548154426) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 125356540198996) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 124807187480602) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 846773497304055834) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3211591) (lf 972880885416919088) (lf 188423)) (node (lf 3288670247) (lf 1135030260460388448) (lf 3288670247) (lf 3288670247)) (node (lf 13893198023) (lf 1080977167783460942) (lf 13893198023) (lf 13893198023)) (node (lf 7584194605) (lf 124807724630084) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473615) (lf 3539313) (lf 140752388145222) (lf 3288473615)) (node (lf 131953274978448) (lf 981897974504865836) (lf 131953274978448) (lf 131953274978448)) (node (lf 135804250415255) (lf 8855473100950141190230) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056419) (lf 7231916387398939181068) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 100067638829108) (lf 3825475609) (lf 3825475609)) (node (lf 12416639145) (lf 9371873829932193398836) (lf 12416639145) (lf 12416639145)) (node (lf 17114603743) (lf 124807187382286) (lf 17114603743) (lf 17114603743)) (node (lf 2056379) (lf 7010555462912068419604) (lf 2056379) (lf 2056379))) (node (node (lf 14966595735) (lf 1008919575289135182) (lf 14966595735) (lf 14966595735)) (node (lf 1630279) (lf 1144034164334379098) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 1022424878290599968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227925) (lf 8560081971703559094304) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869320014184452) (lf 3473751) (lf 1153042462697816112) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 1135033558256893957) (lf 12416589993) (lf 12416589993)) (node (lf 15101190345) (lf 9298167932724164952142) (lf 15101190345) (lf 15101190345)) (node (lf 8523735119) (lf 138003609010238) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1008923970718318636) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 9371981937213971415130) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007221) (lf 1153042460281896972) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707979) (lf 1080962874132037637) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 8486511179185817124916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556769312) (lf 103364025933844) (lf 193520556769312) (lf 193520556769312)) (node (lf 2089087) (lf 999906879348441108) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619568790) (lf 125353251864660) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4899528773) (lf 927843783457488954) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 1022424878559035428) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277089) (lf 1153025968949411872) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 7969876235535350530084) (lf 548875)) (node (lf 55528357437477) (lf 1144031961552699397) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107521091) (lf 8486466146488078221370) (lf 6107521091) (lf 6107521091)) (node (lf 893003) (lf 103365904982064) (lf 893003) (lf 893003))) (node (node (lf 5033271307) (lf 3514795) (lf 972885284268736580) (lf 5033271307)) (node (lf 12819243179) (lf 981883680853491756) (lf 12819243179) (lf 12819243179)) (node (lf 14698569875) (lf 1080983764853276756) (lf 14698569875) (lf 14698569875)) (node (lf 17248952557) (lf 140754334449752) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182981059645284720644) (lf 113258757996588) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424759972) (lf 1144039658134208556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388745191309338) (lf 9372081023002843512934) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17249001657) (lf 855787292823371790) (lf 17249001657) (lf 17249001657))) (node (node (lf 10403094669) (lf 131953610236016) (lf 10403094669) (lf 10403094669)) (node (lf 4228325425) (lf 1135009372893577274) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 1022425977131155478) (lf 827491) (lf 827491)) (node (lf 1157564759124345056) (lf 855787293360242710) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1597603) (lf 3375425) (lf 999920074696130598) (lf 1597603)) (node (lf 1324114368224616454) (lf 1144034161046044762) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1613965) (lf 8855464078357723643962) (lf 1613965) (lf 1613965)) (node (lf 2056431) (lf 1022421581366280248) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 3359083) (lf 8117540274411494113342) (lf 1171471)) (node (lf 1071961176731336846) (lf 139650191573036) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12618104419557713788998) (lf 1144052852273938516) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 811059) (lf 6493947545257412608012) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 126450682658821) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 837768492375031860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 1022435872064864268) (lf 16980353243) (lf 16980353243)) (node (lf 1153056760913395896) (lf 1153006176934510612) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 846764701211852940) (lf 1080966174076698682) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161633475) (lf 139650191573076) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 124809469181978) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 999903581216161818) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3342663) (lf 140750106263600) (lf 1237127)) (node (lf 3825541157) (lf 1035953265466703877) (lf 3825541157) (lf 3825541157)) (node (lf 16040714439) (lf 8265105228598277226574) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 124809066807384) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 3473779) (lf 140752388292696) (lf 9731956877)) (node (lf 3959840803) (lf 1080977167783411756) (lf 3959840803) (lf 3959840803)) (node (lf 135804653068487) (lf 9372026971011221946454) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 7010591487311040937996) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 927840488345157684) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 1026919677798547508) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14967070927) (lf 1022438071222370318) (lf 14967070927) (lf 14967070927)) (node (lf 1711436586065756268) (lf 7010591491709087449108) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403111055) (lf 1135020364855738446) (lf 10403111055) (lf 10403111055)) (node (lf 98531217785703672605851654) (lf 1135030263614505056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1022438072430329888) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162391) (lf 8117396142730743578656) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384583) (lf 3227993) (lf 855787295641944120) (lf 1384583)) (node (lf 1400875) (lf 1144040758115811430) (lf 1400875) (lf 1400875)) (node (lf 1843401) (lf 8855473096552094679118) (lf 1843401) (lf 1843401)) (node (lf 1974511) (lf 1022435875822960708) (lf 1974511) (lf 1974511))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 1135024762163740716) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691792317210438565960) (lf 8855464099248444571744) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023543) (lf 1153003977508569102) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1144013270459334708) (lf 1269899) (lf 1269899)) (node (lf 12685107381) (lf 8855464075059188760628) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490653) (lf 1022435872601735188) (lf 141302345490653) (lf 141302345490653)) (node (lf 1720444884832141374) (lf 1153049057888632852) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1318945) (lf 131950321729620) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 8412643141396086767674) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960214593576) (lf 124809469263908) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3195173) (lf 1153040262600785952) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 1153040262869221412) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1008926172358901850) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794251) (lf 8265123232001670463546) (lf 1794251) (lf 1794251)) (node (lf 909355) (lf 1022424879364341808) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3457381) (lf 990910677894529112) (lf 11476770955)) (node (lf 12819243151) (lf 1080962874132037676) (lf 12819243151) (lf 12819243151)) (node (lf 48933972254741) (lf 1035951066443415636) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419314353) (lf 17181728990) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 810731505810817156) (lf 9060384812) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 1135039055815114796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675210) (lf 1022398488668962828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248985321) (lf 8117423154432903200782) (lf 17248985321) (lf 17248985321))) (node (node (lf 14832328845) (lf 139650191630462) (lf 14832328845) (lf 14832328845)) (node (lf 175926021652528) (lf 1008919578443251790) (lf 175926021652528) (lf 175926021652528)) (node (lf 1876195) (lf 1044959918186889238) (lf 1876195) (lf 1876195)) (node (lf 3260675) (lf 1153030366324899862) (lf 3260675) (lf 3260675)))) (node (node (node (lf 303109) (lf 3547567) (lf 7969822198936891752496) (lf 303109)) (node (lf 15503532199) (lf 1026943867054456839) (lf 15503532199) (lf 15503532199)) (node (lf 15906611397) (lf 9298194943326812946490) (lf 15906611397) (lf 15906611397)) (node (lf 1859755) (lf 124809469427768) (lf 1859755) (lf 1859755))) (node (node (lf 1187983) (lf 3506539) (lf 140752388079678) (lf 1187983)) (node (lf 62125695672361) (lf 981886979388424236) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 9298140915524447191126) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056437) (lf 999887087601975308) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 138546786959365) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8412553066105004310580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843421) (lf 140754333827084) (lf 1843421) (lf 1843421)) (node (lf 2056315) (lf 999887088138846228) (lf 2056315) (lf 2056315))) (node (node (lf 990895282450497676) (lf 1135009369000722439) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 55531042054213) (lf 1080981570527821910) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1022407286104293408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 846766900636844064) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204807) (lf 3457359) (lf 1153025970023153712) (lf 204807)) (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 16040714383) (lf 8265123242996786741326) (lf 16040714383) (lf 16040714383)) (node (lf 1941733) (lf 15235530940) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 3187075) (lf 140753059430504) (lf 10805715085)) (node (lf 12148170915) (lf 119852807913516) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 8855446081551400173658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 855787292689154060) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 981883683739484212) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909034) (lf 8855401024664405458996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587351) (lf 140754333843470) (lf 17114587351) (lf 17114587351)) (node (lf 141304224653501) (lf 882808890990297108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966546575) (lf 1144027564110495822) (lf 14966546575) (lf 14966546575)) (node (lf 127007486173379) (lf 1135032462637760612) (lf 127007486173379) (lf 127007486173379)) (node (lf 8781695141208057757862) (lf 140752723378208) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293463) (lf 855787294031331360) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384581) (lf 3359067) (lf 999903583229427768) (lf 1384581)) (node (lf 1532075) (lf 1135039056553410672) (lf 1532075) (lf 1532075)) (node (lf 1974417) (lf 9372026966613175435342) (lf 1974417) (lf 1974417)) (node (lf 17114718415) (lf 140752723673156) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 117656804573189) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 1035947767908483116) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 9298194964217533874272) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089207) (lf 999887087736193038) (lf 2089207) (lf 2089207))) (node (node (lf 12550627467) (lf 113261912580174) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198964) (lf 9371981916323250487348) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248821471) (lf 140752723279892) (lf 17248821471) (lf 17248821471)) (node (lf 141304358756543) (lf 846764700942467094) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1319065) (lf 138546787287047) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 9371873833230728282170) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404841) (lf 1022413883576811558) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 1153012775078117412) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3326265) (lf 6789194543922755797030) (lf 1138823)) (node (lf 810740302977712260) (lf 1035947769988956250) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893197963) (lf 9298140900131284402234) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 1022438073504071728) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 3424615) (lf 140752253845596) (lf 13624369291)) (node (lf 12819193999) (lf 12214501420) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400632852) (lf 1035953265466703956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974965) (lf 5903597691702104670220) (lf 974965) (lf 974965))) (node (node (lf 1252047977019793414) (lf 119855693643820) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 105015777091735) (lf 100067638411316) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956382669815962) (lf 1022407284762116108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16443580601) (lf 1153040261392826382) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832378005) (lf 102263641767994) (lf 14832378005) (lf 14832378005)) (node (lf 1597507) (lf 1135020368009855054) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1022407285701640218) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 140752387751958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3260741) (lf 1153022671488221232) (lf 1351813)) (node (lf 15503646887) (lf 1035951068658057312) (lf 15503646887) (lf 15503646887)) (node (lf 43435743043599) (lf 9372080998813587701818) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023323630321834) (lf 104466221916222) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1695887) (lf 3441009) (lf 8117540278809540624454) (lf 1695887)) (node (lf 7583703057) (lf 1135009369000722476) (lf 7583703057) (lf 7583703057)) (node (lf 135804653084887) (lf 9298167937122211463254) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056439) (lf 1153012773467504652) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 139646903238700) (lf 5972893719) (lf 5972893719)) (node (lf 1405154423310975000) (lf 8043708256622689763380) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101321435) (lf 1022407284896333838) (lf 15101321435) (lf 15101321435)) (node (lf 1007675) (lf 8117306064141126238228) (lf 1007675) (lf 1007675))) (node (node (lf 12819112091) (lf 113258623828046) (lf 12819112091) (lf 12819112091)) (node (lf 11953940565910847266820) (lf 1026940574022533210) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 57731273252903) (lf 103364831240224) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260687) (lf 7305703374689027883040) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3473749) (lf 8117540266714912718896) (lf 598033)) (node (lf 15637749927) (lf 1080990361923141637) (lf 15637749927) (lf 15637749927)) (node (lf 1695945) (lf 9371927887421373104206) (lf 1695945) (lf 1695945)) (node (lf 8523751535) (lf 17181409379) (lf 8523751535) (lf 8523751535))) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 12282388627) (lf 131948912214060) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 9298185953719744233562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 1153025967607234572) (lf 7852564533) (lf 7852564533))) (node (node (lf 14564139161) (lf 1026919677798285319) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 8855419039062914973748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555800609) (lf 1022407285298987028) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513900345131196) (lf 7231979442191768993812) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966841495) (lf 119855693643860) (lf 14966841495) (lf 14966841495)) (node (lf 8486430125394151096454) (lf 1144040761404145766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 1022418281489170468) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277083) (lf 1044938478381236256) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646737) (lf 3490139) (lf 140752388030520) (lf 1646737)) (node (lf 26941055131685) (lf 1144046255808168048) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1026938369496236116) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 124809469542470) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161240211) (lf 98964972404780) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 1026943867054456876) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 9372081019704308629600) (lf 14564384921) (lf 14564384921)) (node (lf 17114783975) (lf 1153012773601722382) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 117659959091286) (lf 14698111123) (lf 14698111123)) (node (lf 12819325111) (lf 927843790034157626) (lf 12819325111) (lf 12819325111)) (node (lf 141302345474265) (lf 1130491477466808342) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099197104318) (lf 6789194535126662774806) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 87650737709102135901454371) (lf 139646433132551) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638012101) (lf 1026922976333430842) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 1022424878693253158) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326247) (lf 8117360116132747804708) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p37942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e3cd88dca3b71e8446d874ea3b309dc31f51d5a34218fa8ccc73d111a47548cc51d782e2471a8eac8770ed61e8434f88db0e99474e4758876a3331cf4287850d0c2a46628e8c73b0ee1473e1ed8fd2a39b199c3b851cb91ba237c418488d8e7223a447687a10f36236c43c91ca8f3b1e7444651cb8a1e143430786a30e99472627284b2a38f1d1c16d837f06cd47163a383850f01470e3a3838106d947063a38185232946fe3848133067146f645d868289bf08cc15844d989be1b0c26c441b883e106c01851bba2f246e639d86f10cc61db22e3c5910b8d46de2cc867307b61c142ed51b587061dea8d9c3890ef51ab628586ad0c4122be3d088af0c4146c631088db11d622ba8d7c79d10fd462e3a3918aa35b1cec8d4874d2357236c3d0887711d244928d4c40b0cce1cec34f86a30ed6440c28551a791be21e28d2c4232347108401851a1883210540185103a20621e28cfc2bb0d0146762ef85c4a33745d447751998d521daa8cbc59b0b3a00c28cac4870a9a147a8c9c6f30ed54646340918f91ba237c45e518da1d622ea8c5c3730ec9462632f91878e761db28c2c2bb0d05460e3a3838104ee459a8c0c5970dd219542d9517f817e09dc1c082aca2fb09dc156517b8e1204cc1995179a2c623a28bbc6d109c145d646a889ea1e743cc31051738796171a8b8c8a11186219a8b7c62110fa230c45a516d890212ba8b5c4870e12153409984e08ed71cec3b5516985b6459e0b8836ca2cb21dc8b1c8eb11b5458633a8240a2bf03bc08b515d8cea44ba8adc8b90f51456616f86d301f60cca8abc3a507bd455601f82590402088a18bc31f069d0c3618686bd062d454e3e2915191b21f8a8a7c4870a31453607a80f30da5452e16a8364a1bb0b4c1994fd38e0e437225fc4b7097e1b4a7dccfd31f72095c7e34fd384a609547e95149807a055c04344cf8b9a0fe426751478402088410f86ed0621451610082209fdb1b9c1884feb80a60eac20983dc9fd33fa47f683e71fd53fa61f583ef1fd1116622c83ab07b9450e3399141882618fa267c051099d3ed612a82511f6944fe028825d010d44f620b863e899f090401783e08993133c26486d2a2770fd4226847ca273014c1fc8086a26f17cc1115135869e44ce3738314a26323643f7512d80a244b2897c25900a20804120512d8482006c0434001801e000c0008067079a1e8c422c8d7108944ae2378086a253100c043512780f61412891c48109ca12ba0c1c67b08b905fe0bf8183006143d6243874521ea147c21083dea23f23ac410511da22a1582889c8eb1109440e3cd88eca1ff04cc0f650dfa1be147a87cc3d50061208e47488ed0f421e6c46d88230ea21a9488850f78b1e1b7c32590fe994b04cc26d4b1185aa0c5241ac7410a761d923b4cb1121f2342c3b487a1110a43dc41a8ce30a6605cc3a091130a9a331c65290e589ca158241acb1121f2342c29d883494c7165c2d848359a1a2c4487c8d0b21ee20d43a08a63186a05c4872837906ce0da435e862b0ec9439668690f91a1643dc41a8381210d298e6868b1121f2342c87b90e511da1e6c43c8823106a1cec531827122060de484e835706b607340f081df0d620b440b38fdb1e223e4428580c50276046c20580b322331f4c46987bca2073434588837b1a1a43e468590f7106a421a880c7090da5439658888350e824274880887f0f3a20a48818c3521ca05c41c08366a20709c41bd9102a2031cec88c48358e760dcc1ba8c3516ea09c41bd82cb06ae208c414879b0f3a23b443f876f0ee21aa441a50f7a1f2342c686910121ee338a880c5210e821cec0b99123223e23b43cd882322024472891c5212227105c28d50f98c9a34343b487a111b61cec889874ea1cf1d1420b851c8ed31574686882110ee23a48918d0b224e1da43c790a08ed3343468591270aba1cec3b48c6f0cce1dc43b583790d5244a43c7837b1d3230d487290f88ed3449c39d90e70d521bcc6638bdb02661da43b88379225202fc0f6512982c605cc67185250a191da65ed86f3198e04cc355873b0c2e1da41ab8387017e30d40b881eca1cf449c39d876f06f202fc8738ce30e8a05cc20e81e9034a146a873c73b0ed6185429290e6a24f1cec88f8ce30a4a44668928c6f0aaa331c37984852231449639d866708161dac354850aa23f1cec2a6854f198e31bc379911ea2071cec8818356a2472084686873b224244061b98375186a2dd4138837b2201448629d911aa23f199c3b5511d8e82196420b87650d76147288dc7410cb21b8c3b251198ed620d630a850a8f3f1e7c41a511787fa1caa88ad0eb1109444e36c8ca4a2231d4c3088356a21f0f0401845498e8a121c2a4841d0a3d443636d864d0e9d442e39d910aa20b1cec88287a111b643f4411879b11da442e3b787710d3e182c3a750fd86b21a9487e510991da441e46f8822a20b1cec41088e906b2440e355876ea2030b2c1ab50ff842616a287ec35b0c221d3a87dc73b10ee21e43d0879b11b623b43a6860b0ed543e613b836ca1ef148c65250f5883a121c28f50f391be22c2878c73d0906149c28550ef874a0fcc37283c4a1db20bc875c8eb11d143a63268752a1cf142c2418ca4a1cb0b6c5ed50e38a3a1b441b550e18a3a437e246848f006143762cc8675047e176a86dc7030f01436603d8081058d) (ReplayFast.packedGroup 6 0x23ac3b9c8850ac11cde2cb87728d6f227c46a88548d5b118c4e6866700821ab4203863d0c6218d435b8a6923ea23c44618857116a110c057873714ae1dce37285fd0b611cde236858f0e761cdc1c089b51272192c9044737807e010415686990e6e42e485585a120191cde1bc837b136a45a44c946b78bea1be42ea823f13251ab6333873b00760104236843b0d5a47d43b58a690dde16642fa86690baa1a74146863e8d5b148447688df10f214c44fa8a270906102c285446d8e8e18bc31c863b0e6e1d0c3a2846d0ee617742fa86b7008200ec429869908c610ec29086ac90a711b432486b7007600fc02087730e8a18e434c84630876148492d8df510a5496e01d803f0e8637d449f4853921a46b448f46ad8b1e289c54089b514d224e44e682710de2198c325840b0d5a237c429889d0886171405782290555496646188969beb38a46fa82811a6d02d602280b48f4f234c3d380669047019c4118214a4af1b5c324858f062608342d3874f24ab225446a88e0a48f05440435241897a13140f5522b8692021a74cc86b0f9f235c3e745038a06021a747d20b10f93a160ad8e849197237c46586b29cf314948d646b788da1dcc91584770d7e1adc923872f0d3217d4303859f1c523a3c9208087229204dc1a6815b02a20d246bc8dd91b3600d407280cd008e3a641209155005e37d41e2824d1cf20fb424b87a98f52019a74cc63b0c5e0aac15481e11d3148e60fa92390fa5494e926810b24a321b43e2c8d90f89493e2938cdaa49b0fb427c524b80ce0294924d2330f49491e34c87292492037c71ece3d248e38a2924c7290d32181c71e8e292482021c0ae9247872a3762920c62f009a18ec920515181ca04723d8d1510f61491623d8086a4870134920c051055548fe06a82aca47b1b7c466c8d5119a1aca437c8d310dd48ee3f087b991ae1ee291cc8d30fc948de1bd8b8ea46b1bd425791710b8548ce46c87b0a46304cc19a4e9d82ba3a1606e80868ee711b491586c70d7e18bc35b869d0e5a1dcc13380e124623a74043913f00a617547428a6aa46348c474ec03f00823a746fa85a11cf148c607086b70d7e1cb413382b30ee6021c89f862f0d8e1afc2ea80530dae192435b872d06761d0c39b87471d0a26b4539837b072e472c3a74e859d3a382c2df8e84a4571afc35b86052447100439547ef81be021a236c46d1cc51dce35f86b70e56057c396446d8d7e1adc3f7872f245611b40ae8dd888db48ac35b86bf0fde1cb430286070ee611b46ec9223034a3a52915c6b70d7e1fbc396922b1c7948be1e589caa45b1ec446c87d0a4571a641ca8e28a4471d1491187450a4e11dc50d5223a4461494645522788c6156a680c3b30935286e50d8a19010d327e0338217104744c43d247ef8fde1ca474785f50ee611b468088231bb2327c0d28e95244e149491152278e8a322a64fcc9f1d2a12540ce8d7890473a3c3a28823193e3a542af852708e6334a64fc1ab1af2125c2158e78904738a43a187370e8e489c2908bff1946327c1c9882323711ea63d4810b11721f228adc4f900ce456c43852279d1e3a542af922388e63252680c6990fdf1dcc23686bf0c5e1adc34e872b01c210040af8e9d0e86099c450874706ee0b9c18082ff1af237d412887ef1cd634041bd89a69a0318ec317913f010e296602682b08fdf00d43a282970526355c70581fd14b2086469b87ef007606b40d088d9010e3a546ec87e314361494062814103e9296602280330112030c05882190f7a1fc646987f09143296c52e80868ee71d1c91183768d930354043446d8e6e1d0c684874718620dec35f86b708da1cbc39685dd0c0e18142fa8d01245a1bc4331859114b2295c3b988f1118622848f88cc309fe11dc043446da44e1d0c684874718620dec52c8a570c5e48ac34e85dd04d618142fa87291a0248bc043846d18d61b240ef8e98a45f18bc915869d0bea340439485dd0e8634243a38c3106f60544364922d88c631aa364c7431a121bc433185910e8a337c39b86c90d7e102c3b988f11186215c450844123e20f1c26e8cc2a457296452b86bf0d6e099c34c80e10e5610049125229a1da0e5a913c7431a121d1c618837b1cd548960af808690ff1bcc242850d10fe223c41488f306b6185c3b952238d8e1afc37385fd0e5a0bfc2d9522184e20d6a90fc66f0559487609e814b09651d3687886d90c1e1d3290dc487075a0f7290cc18b03323f8a90bc2e305c246828dac7430cf246d290ac82b106e2202889d11310ed1dc639e877090cb2354432521389ca433242cc88f10b148460af8267241f0384043520d906e20aa905c8c311411dc61bd8770a41309c4310520787b6174a902c8e910421db639d876d0d560d5a901c8870ac5480688f88daa3ff1a0415982a8a3fb121428551fb8d9e18fa8fcc8df110d47de46d885191d621428b9c59122e547d637886630ed547ce31a86cd0a3947c61e585c291630ffc04346ad90f222c435651a58e8e43841b590e305c20b8c8d247db91ae1f6a8f7d15b00cd43863a3863d04f609f4870481d910620728f6c48509651e863d08800a333197c8cc51eb8cbe1daa8f4c8b50c41479e3358778a3cb19bc15451e38e021de28f0c7390de61dba8d1c7470da20b8417191a30a3d477e24a90b0a3bb1d1c296817b0a36146431e86d106d9)) (q (ReplayFast.packedGroup 6 0x42a1e7c04b079d0f4602583d0879b012c1e6476f8e761dba2e2c5910b89200e46f88029127237c44947e991d61fa23d5c8eb0f55226e475889a802b22e400a483f917220fa3fdc8b90ff51ed645c87b4911f22e445447bf91721efa425c8b910951e5646987949093234c453483d91a620f23fcc8d30ff11f4e46987d28f8f234c3e3483791a62122405c837101521a6447886890c3223c43048ad918647a244ac8c3118107fe46a81fe90232354408485d91aa2172421c8d5112920b64168842915720b44564875905a21d2427c82d109d220e44188aa901b220c40647fd91061ff23f9c8830fe51e4e46c87929077236441d479191ae1e423fac8d70fe91ace46886b28fd7233c35947e991921aca310c8b70c411eb6459862083ff1fac0ff47ab8fd207fa033c7ad00cd1e963d580668f471e9403347978f46019a00ac79700291e663cc80148f2b1e5400a47938f2600528cec65d0b22467243cc8ed11be21e428951cd8e7647321abc73f06ad0d7e39f835e86b31cfc1ac435d8e7e0d723aac7390ea91d4e39c87528a1f1cf428745138e7a144a285c73d0a15143639e850c8a231cf428845a78b1e169a2d4c58f0b510eae02983aa888f014c22348778e8621da8b4c74322d122d62cc88b488db1d04236521b80a6486a8f3c74323cd478e3a191e2a2c301448b0515f807a457a8abc05322ad45fe33d917ea54b199c8c951958e8a46528a7c745229d452e3a3914a88b3014c22c514584b24512267c25f099d0906028824087c3014c1f043df80a60f7a1eec05307b90f8e02983e28efb1d0c3be477b8e861dea3bfc7430efd1de63a187788f031d0c3c050db8e86436a110c03f0441146e3a2851a8a331d1428c436d8e8e0db228fc7450a3d145e3a285168a3b1d1428e47618e821d82105c59d04150ec62cd83b08bb716642ed4135809e04d208bc03d022d16ce2cb85b28b6b165c2da45d98b3217622ebc5990bad17562cc85d48ba716642e9421f807e087a113c03f044d088e01f8222844b00fc11243c580820f121b2c74706c90d9e3a3836686d31d1c1b4436b8e8e0daa886c739221916de2cb85b68ecb1d043b247638e821d8a3afc7410ebd1d763a0875ca5271ce4949528d8e724a328edc03f23b51cde3278736a3e71d148f950ef808243ba3c8c79100294a8e1f0859b075a1b4a950c6d302024a7294fc489091600c294ec6372539494e0a2803924a54a7631a80a1232d4a6e19881df06694a667f09073072a413a223c44707570eac1ef52978d721b0439552959ff20e4c7db527f8b3208fc93f52938e7a1cfc60f52918dca17f4395528f8c96084c142528d8e7a1cec67652078df619b42cc85f5240d1cd639a928b80a61362944d07f072a3fd2902c6f10de63322652c5411949445e1a492048b631b9488b85b08e6b1bec26c84db075a0f7a399c7330d6a1cd2940c41f24f702f405045038a02140a937c72b0e5a057c1a7526b89fe1362902c347010d47e637e8607068e1cb28edc06f0046088a8b3c04f00a20ce2855c6fd0692049c199482b905620dc937500d8e72476a46ed1f911b9208639c92048f431e844104b118b1e224440785a705da177419d872c92931b5c324858f0e72224440788db0b520bc424c875491d31b5c324874f8e721d3a44bc59924fd21de37b91688d5b225c02087370d5a257493089868d5b1ab443b8b110e72010439b86490dae1d3c46d88eb11d249844a4900d06f625c2806c03f0082403494085f521552526020873706f24a042cc86f9251523a647488771622225c4a4837706f642344a286fd24f521de44b846d22ce498443b8996a2cf19bc4b686f723662512588cb11112e459c37e8944a2cf1ab4236889724ca49ac13b873900821cdc4ae86d70c921d3c46d88eb11d249ec8b382db128949ee1bc91b912c6166494552658dee46d244bc2e724ca225c1bb8e60a4cb1ab4173807500ee11b444b837724ca0d3c94452658cde010439b86fd236649ec9328a5b134e0dec8465265807e4994805908d04260dec484527d9026201e4618806a4f71b6c020873706f24a2c93e86db007e192493291bb2016084c4985265807e49ec49f489788da09dc9328381112e1b148b3489780821cdc4c3807505ce01dc1a782770d5a11b444b872d0d7a459a44bc6490e721b6c3a788e31186225c2c785dd0b4e084c481527d94b649f4494528b8cde17d42ea829324f14a2601e803f250f402c7ae82e920e5499613b846d24c94a1620590f0a50735a46f182e91c592c461b7803d007e1b9c5885281930e1b5c940526b807a00fc4b686e724d543b687683988fb71f6c0b45281930e262c32491ba8ea31ce43a8527f8bea1be445a527d8c9a46ec528527b8426402a93cc5f50cd21a7293bc4850a1948163a79163a2c6481285cd277211542ae85c85a12155215e4618856a4ef168484051dba3b6208293ac8e70f3e0e5a8ddc73923761d3a929c49724a549ce17286d2a4c31b9c9305271834a10ea937c8f5237149b64008284a4d70b541b78314a4d30bb4933c8971186204a932c2db06fa459a931c89511aa2012930c03d007e0b4c1a28312a4bf084c6f1525d848a381a924d24900cd496e148829706d948260339249015145a6335877a916b19a42ea489f8aae479a356c46d0d5a2a0443bc6f70cd60e343bd485390ee) (q (ReplayFast.packedGroup 6 0x1c4436941258056009c0929374a80f0ba410a5405826a500e07d80f90da5500633a82a8a7ff125c072810ca7fb4c7c30453ed87ce0e8408593ed07714fee2df822ca7f303240198141021e1f243da91ef0006029a8a0c3c50cae45029fbc7cf02354fd61818116842308441de53f3909e1f62406c6710f010b063d2880d05814b862018401010a020c97053f181b611f29f7c08501021412008c11b002208aa9f6c82d0f99327e01b85e30bbe327a9f5c08500fa11f29f4c5df077546463229190a7cf0fac3d353e58c8a4f8e36d874ea7c30b4c9c751778e1204cc8bb91bea7bf1c1c33a823f0ba94f763758764866f10a421a863e865f0cdc362832ea7b7051407293d9895604729ebc50508c20f729eac0fd0da54f4e072810aa7a3081411153cf8afa1412185c2650056453418593cd8b5a088a9e5c45107c54f26084800b01494f1e32b93c58dca16ca9e1c4a50a094f063d980a4a77f16bc1e253bd81ce042a9ddd3a501494ee63e893b78f8a042a9dac00b014d4ece07293b182161f0c3e788c0a75f08649d6c22d0fea1fb29d5c7f30f954ea60fe822ca74f0e9487a85f307891f7604487dca74b48cc3dd536782124d9c08e47dd81664e843dd416b81d605ac08e87d30fb94e8e3e893a1a466029a3b6d0eb223e1db29cfc831105e441c875876ca73b1b3c3608334a7371cfc35388ad104e23c43b646a78d4e1abc9ccd187272f44241ab5395883a153c28f50f9a53e4dd426b812f21f14e4e1308222a32346443aa539184c608829c7c6fd06614e3636c85290ea14e2e09d937d01d61ef43e9811c916301044585389a712325c2928c8ca71314a42938cd4a70f12443695385890a12046485383a4aa16929c0c6ab06ad4dfe075811aa6fb02440594e039cf6380c2df8e8aa6f7125408553798f4a220c2f753778c9a1b643a75375a53e136a9b9c101006143d61f990f4a3f71d1c13b867b23f60daa9b8d1790ea54d7616d935ca6df0904155536d85660aaa9b5c481093d4da608493678f8a1f429b2c27726554d8e12891eea6c31b6495d535f8f6a1f229aec37d26b709dc1b65359a3de4d6274cce9909e94d6643884f4a6af1b8c39553378dfa4cda1b2c2db06fa0d929aac6f30edd4d4e11f8338a6a31aa430a850aa69f0d145bc436584ee0d929a6c345267d4d2e47988e5269347443b7860b268f1a7c3aa53378dce4cda9a2c6730e0a0f6c2e9534384261b7c2d353418df61caa1afc76f0c2e1aac1af533f85a63fb299ed1cd17e54cee36c8750a67317742d348c98e0619e44645337868a1cba99ac6110ea94cce1698345061d4cc606480a8a65f084c176532d89061432986c36f05aa4c32995c36f22950d9e1b78366a6531c1436953278cae4c963768a628c33186428553238db64aea1b2c36d03320d92990c09300614c7e37c85daa63b193456f436785aa0d9a98dc7c702114c663d387bca62f058c28751c98902472298ac5dd0b654c4e16a8310a6231f143d151a582f64692987c4170a621472986c27706d54c2e8d788f30edd4c2632486d70ea94bee24192faa60f056c0435257882e495a97cc6f925f14c1636d90faa60719343a750fba1f6142c30786150eaa45e43b553018dc2233297dc6d90a4e1d3487d850b11da4bea97fc887110a1e6c87587550c161daa97ed0eb0a164bee30a876aa5f317cc97952f7a35e143297ad1790e9d4bce33a85d2a5e3081410f52ef90c22392976c3a507b94bae95388e48a6b14d495852e98a721d72973c84710760eea972c157069d4b8e8d3850aa5c31cac373834ea5bf0ee44168066a5bb1954374875c8b6318042d852db8cae0f0c53152d9919623b296bc27705614ade32a92b6a5ab1b8c93b52d384d61822968c52509ca480e3a69202a59f0dbc1b552cda1b24b2e133834ea5931e94963c7fd04554b1615682af04ea0902257c4af10ca21ea961c24b0f4d4b061658358a57f4a2483552bda2ca1d5295dc64d0ea91d368d3879b0e994ae608e87cf0f2d4ade3748a62a56b0dcc959c5390ec14ac632c875c8ef319e437b8778a227444c2b152af8cb24ab6297875ca55719643af51e38cee478a954c6590ec54a9e3ce8560a1cb14a487252778cb2496e29d875c8a8719dc2a18778a4af14b428b523584c2089a910c6e30e5948261348608a3fb120c8f8c40b0a1547a624d91b390ba21ea8a8c8db228f474c8785137890e145a888c6f70cee1de242ac85521fb219425750f5874a0f82874d1af0a152c4636f8b10a1c700cc90450df8e72495a742c263226d329639c911091d7164491a487f8e7e21fa3a6c7390e99237e3a290de91b300fc8a348d78e7243f22d8c5970b61235637a91f091a7014c87a48d18e8e438a467c709194923263a191b291871d1c92d48c1808e454244fc743113d22e61338e84916f1cec93b48b38e7e4882454c73d23f9229e39c90e8862f054418b44df84ea137a06cc0d9058d0d6e39f835a8b4b163c2d24109806a04222e1c5910b85085e01b8216843300dc10c4215806e08521ddc03907750ee601c83b8877b00e41de40a580660292053c033014d02a601980a8823b011c08e4121808e048208fc047023d046e023811a821b00d408640b1808a02c2059c045016508b6024822c845701241154231809208c2087c035021d0efe01c83be845f0124117410b806a) (ReplayFast.packedGroup 6 0xc1417b86d2863301ec03e831905ea0d3aa85c401089a12f41ee550985ee088a9dec11705f20c1c369409982824ef204bc097013218faa83c40102a6130428253bf87fe4efaa82c25928ed1ea601a87a888af0e842df83ce81af00ec06b80868897112c22b863ea3c719dc3c0476d86f609c43b6429b8aa6478a148c291053618faa81c0e709324fb2145c0e705d20422141c2830c220a2a2d6c5ad22a9540602483eb0b7e1e94a7fc7fd045953f601b813f008e0fc49b15251827603ac91c811a89e3042c92884f0a9f7116c1ee512780fe449aa7cc24503fa0862a7bc26b04c616ca9d9c139276553d623e94f38ca610ea8a9c1f522a6042aa78c3f308b64bb2894c0e12251390601c83ed23dd35b604880b09ac30e44720489d9ac216fc6b6489391262272a77c3931c2153b62d08c94a9d738441ca8e2ca9d30d14a4654e7809e01449ce545589065152a72c04f01ee538e0b79196a9c3030c05854df9ab605146e654dd8272536e072811aa9b31b04367833922ce04b494e54d78d821b3c0e481c30671535614b8d48a9a7225443e54c78b42378a92ed4c724ba37c2a68c149028235baa67c3210481533606494cb811602929c9c5970b3a4e4aa64c1cb0561531e128824b1bb5531601c80371bcd208e0fe8822a987530c3d153c98f4e1e8c3d987c52791530e3e2810ea9830c0ca4654bfa97e38941238e06a97f09541258df6946f012451b8e06a9470fdca5154bd8d324b4a6accd6d09563562a5dc0e724a51ec63d881f4a91b165c2ce948ca973447c40754b78b42371aa5ac13b023952ce02580471b1d52c60a894af8d821b342cc859b09ba136c22683dea95b12645a754ab9cee125c74654a99b8e125c6e654a7890a1432a52c5970b360f12a50c5970b324b4c90494889b7352846dc54a38b32166c25e83e0a94316fc6e4549f8d821b3ca4ec3870665526e6f88d7505d238e2a4cc3fb0789525e033882d077d52562cb8599194632b42ef8ca8a92723b48838358a923070c199548f9c720e547124a419bbe16847184a3d9b9e38d41ca8e1e946f165c2cc8a37147a177c52052238d821ae42019222a91b098c111548b8dbe168417654899bae38ec1ca8e269b2b39fc74484ab1b29521e2cb859901060204304548588061a64a41c0e108f952063748764a8fb19dc2ac90da92bf3a6408e44cf808e133c77749538c4618ac15644d582a6131409a44cf89aa1b9c0248eff099e0c8478684d500963c748af8eed12a63c7c87786e50e3a3c6c8aa895f1e4d254e8af8eed00923bfc26783211e1a13544a9849728fa3c6a4a9c0491dfe254c1748efd0dca4552a3ec4d5009643bc78e44cf80963c7426784d11e4951d6373915e8b9f0e941e244cf89aa012477f804b1e3a133c793947d1e3e51d40418085026a00ac07785cf048151d6a3e8f1f00963c740248eff099e3c9ca3a9481026951d626a804b1e3a00b401580ef07c2173e776804b1e3a012477f85cf0d6a1b9c87786e528ea3c6c77e84970b4227a2a3ec04b1e3a012477f84cf1e4e13540a9813501de1b9c87787210dca3bb478d8f0d22aa257e77e82e90b42257a26ac0491dfe012c78e8d571aaa13540a984c507ee51f409a802d280617441f0547d809e0cb419483210e5a173495144d589aa3bec0248eff00963c74a3e947900923bfc0258f1d1aae3554a41802d005603e412084cd010a0f82a41c14f00923bfc0258f1d1aae355409a84cd038a081c78c824104b60974784838f1e1951f60248eff00963c740278d571aaa0cb419484cd28fa0fd4951547d809208fc77f44d580963c746ab8d5529061334a3e804b1e3a0124a3c8efe899b133426a86d2a907012477f948300963c74194820728f20902a41c25b04ba51fe78483951e1951f60248eff00963c74a3f84cf28fa52060a88732a8ff0cb4190872ea8fb04d4267802b0e6651ee12e8240a8f317342e8872aa2bf05348af54778402087aa3ac22322aa09942ea54738b6e099453154718e1e1c6c369546f8d261a3431f51a3809e01340f6427d91be09f23e5c5ed11061f2a295c4170a56146a13ec18504fa0db246fc6d1234509f631e827b04fa237aa36c4850a2551ae20b8516a8d3084c80e546784c6089aa32c02b0445518e37e8332a1f71bcc24290faa8c3144c8d788f32549517e97a876aa8bb1214a2e50fb8a4a43ea46ac59111a95176292945b8eaa51668b291f0a8af19dc2ac91c4a8ab214c8f85453a606463c8cf54518dc61e0c957544f9136236a8d1c51f0846468aa26d1c1030a18f41b651438b32450aa25c5272359512687591f4a4af177c32e919e8a7b14f492b54478aaa04cc26c5445a30e185c1ab544385760a128cfc647233d510630d8355119550fe45687eaa87b0994113543b8cbe0dec9cd543986f609c49cc54378be61cc2a1ac3cb254a23c442b8440a86714948f891af11ca1d4aa18c3cb11d550be3a18703285b0b4c369542b85760e5aa14c27106ad509e44988bca84b0b640898310a847195c21d8a6301b6180c3008086a843177c2d2541f8bba2254340541d8d861cc2a0dc6fd068a4372a0cd18d0ed543562df90d4a82f0564282541582f6504e243930ea82314a4a07c6d90ea950363b48cf4a8135024a068ad70a4a2b82a06c5230a522beaa05c6070d5a021aa04cad915e6149c58247118e3a)))) (q (q (ReplayFast.packedGroup 6 0x13d4060855d1c22384c827904b0e161a54a01913b1f0212ac8224125824a0c8e38b904e824b3d1438f8ec310d63d140718021003200b408593b7018203240618fbb1e06100c1928087208e053c191904508a21724092432386463e02092c021003200b422883dd039604929dbcec310d63d1438980e302161f243da8e111c26029c04580891f4e3c0c07b80ff01fa3e0436993b70e22411a9dbc0e304221ea41f2810b005a0c8c82284510b9317241ef486b9e8a21ac823931b892e125489ad0431d0b10ac8244713808e1c4c7c0486b880a1ca439183252531035e20280d68e3f05140a190470e5240d2389c02b005a012c0248713208a408409883f90b9a0f82389c04b00924114a9e902088b70f742358504864b057406f950c8647038c3e187cf27b10c2e08e8307a7e60f42108c211206a095c826824f1ff2092481082430056384470983070616172c37e8240819f008400c80cf0222021a183c211206a095c826824f1ff209248108243005600b47088e131e8a4efc821830704464f342cf832304820b7c22d8711042240d41249021064a3e04030805d01c6384470986c301fe45647d382a11e0635b488c811a88b7090c108903504924084015824105be095c82683251f0201940138021003200b47088e13208e116c822952f253e1c2426484da88b7125c1d0886a8647084481a824f1ff2095c826802b04860c1c2f9822281af057406b430784220b647f6430589ea4edc4364211864a3e040168305208a084417382d908b60c1c7a2871f062a4efc82187130e52411a183c45b04220b6419182430056384470980f5060e543c36990210b960902389c4ab00ca01849ff84970f9a21d427a445b860a0c8c121802b209a116c12590210df20902108c3050646090c0158211209a09441258ff92042088c97c824084231c7c182904506460c947c08065048600ac0168e111c261ca482382110b3e4be41209021048a3fe49df904307421c4c7a2849710d70ef441c87cf27b51c4e389914c84230c947c08243005600b47088e1304463fe41229021048216e42e5914d1e8a54d41d0806509560f4442387c51076084238fc305064600ac35a871f08b7090c826824b204209048b085d2860b090c015845b209a09447fc83050dca1b9c111430584860c8c015845b209a092c81082410df209447fc8e111c26453410f8f4504860c8c015845b209a092c81082410df209447fc953b1c22384c1738305091603fc7d383f500c2017412180e3005a54341ee843d01723c0c98d937c88b70c8c1928f8100ca01841218019005600b47088e130e260fe438f87292a7a453482390211e8a09147fc93bf2086125c22d85f31d0a542417393ff0f861f343dc8875299e13d222dd047064a0194030805d004e008400c802b005a384470983df07c210f4252929f09b613d4369845b10d603f478187b9226954eea9d8725209d54f62e68240aa770d34121802b209a0944a9cc21f1ff1533e02e802d1c22384c252952f07ba412c2e4843d29f61b4c78180ff226b4df47d3495f87ea16ae22683dc8647009c0108019005600b47088e1305be533c7fc824504a2408482683230b561734a97929f0e3e1b4a2d5d4cf1ff20914810832304a2413416f83251f02019403080e31c22384c822871f0e5245348238f450956257c9ed84970fa2410c91985aa8423019403093ff092e08422d5c05d005a384470983ff078a16ac8a686d31e8a03fc7d39135092a412421c9537aa423b0aa9ad0432a630ffc1e254cf8dfa533aa97c3f907c1533e7098e1105be533c369802b04860c143728222a99f03d4a678f44aa4f411c393904ea99f01841928f8101c6046c3e887c5299e0b9c08454cf848600ac10f5135864a3e0407194da864b090c7088e13226a533c81a8321064a40841258245209a549c7fc54cfa26a533c7088e130492093c12b90211ff24134196952ea26b090ca98903502a244d41a75533804200641fd87eeaa63093c7fc8257209a384470982430056092481082410b96500c2d6c6e70b5954be2d69402aa5b1c84a0154cf81de44d407c8feca26b54bc82694cf04863844709913506421c1c8109527048a3fe289ad4cf01f63844709913520420914a968ff8a26b0544a97904d299e03bc07c82431c22384c2e5952722694c6e98d87bcaa5f533c07d8e111c26094412b8ff9206a54b637c8304a99f090c015952d209a092c12b9021299e40d2a96ce111c2654b43739402aa5b03bc07c86b50e260c42a93c0fb0056500c18293ccaa47022405854e1a9c2071c7c054e1a0860574a708f452a46126409c80e50a0a0fdc9f69044a9c3066c76181871f4e022ca709528aa47549c3d980e50272040c25288c10fa21f1408584992086548ca94c1cb1e05548ea9195291f4e0624761952b8186029aa94c52102c610bc0db552781ca04e43e387d30216047424a8499094a411c821815d0aea54961fe8504aa4702240488ec303123e9aa90c08b014d547e09d9239023954761358086a9b704e49dc94daaa370c8412e834eaa3317f4327869caa2f03140f08f0290ef1e1443b55158e521c8c94c551384ca44e2a88d233107654423bec7030ef91dfe33b877eaa230ee400780a6aa1f0924122903506063fe29f3c04b27cd543600c8021010d007e10282e4802f005c00f8086860b) (q (ReplayFast.packedGroup 6 0x33c7c08121018a3eec0e3904a8243033c7c080f71f4e0244025812101de3d1401a82110f4e1ef40584121819e3e040778f451c22384c0a28143208e049481a40cf9c22384c0678139027a04fc7a290350646411a06bc7bd1ad9033e0909047019e1c3482740cf89ea40d40678121208e08440718e111c26035c132871d1ff245347a282e9067e4fdc40b40d789ea035c25280cf010a02040909047209616ac06b904b09ea129406780850102048482387190a0a15d494c45ab8e5a15cc28244f58242549a07fc0ff27a90c96044952a8243035c82584ab208a00b40678085094a16aa06bc121208e04fc06b8fbb01c60c947a280f103363e9c761808b023a1f44919904b2a5654a2192c121208e04fc071931b02161f0c3e78121208e04fc152c0e3023904860909035027a035c7dd811901c605b408e87d10faa48cc3df82a5064a072c82543259f4e161c78181ed012254ac76181a3085e538482442a5839a412a090c0cf04ba40841318ff903fa084409082a1a58e1f5a090c0e30241044632b85b281af035c7d380f11e8a03f407f813b008e038ca5a87d10faa48cc3e2810b02220a84821842f20963b0c06480a70112075c78142a1806a033c10884970932411c824857d27d610cc3038ec3209a03241f791ee822304ec3ea8035008e08447088e13087a044478180c509ea47bc82183ed07de048e82387112099044622a904a81af038c0b194b50fae1ff406b8f030222032476181ef0232033c1088e111c26048ca8b9041072240d412e826320423fe40b5c1fd0455048e0f382a5053e0cda088c0470276038ca5a87d501ae3c0c3e89233019e0214108802d2a3e15740889043007247bc1f383ef208a413422883df0bee4faa088c42f2a6d035e062938b087a024407194b50faa1f4441d92330276011c0678085042200b40b5951f2096035c82283dd097a411c720855f2269035e04880a71d8610bc219904320920e841f385230771033e07180d701e203bc7d38f8105423eec0678f03018a024408890472a2a036c7618713094a412c2b891268223048c1508fbb019e3c0c06280d701de3e0409d80f11f4e011c10880e3005a0444822871f209210ac821803907da39043cb87d50f720c9238fc0c50276038c016855f03ea547c3f084a50f720f7421e937c82230a847dd80cf1e06031406b80ef1f0204ec023821101c64f641f487d523de390401990431d86036c088412385423eec0678f03018a035c0778f810276011c10880e307ea10041fd9045208e410c9ec8e410fa9033e06b80d50222410ca8a904707da1c7c76194fb0fa220eca9690450742033c20181a9209a41242498122aa5b0fd406754fb81ae0354a8a904701de3e041508fbb0276038c016811d27b21294822904b07ea53ea38fc0d72a2a411c088904301de3e041508fbb0276011c10880e3005a032472087d5023a4f64252871eaa2b008400c815927b71004043411181ae0fec088950ca7430fdc0434717a7421e8a192d37d023a10f425283dc86471c54390914c8543035c0aa80ef1f02008400c832501be54cc8238087208604fc1f2840307ea413482284ab07420a8441c81230926067c82442a181ae03bc7c080e30f9e0472091c0d700560ef42cf85a11ff2044c11140d78e2e048c0a782a1208e3d14a8a84972086035c0258045208a3c0c1f980d12a19035e7a2871701ee3e9c09182a1208e545424a90490646035c82683f104224f6c01a87a32466068ca9b55158e2e048c0a793db01ae4134150904707e20c8c7a2821101c6008400c87a90216012c02280090f924114781883f01a2021c1f983b92085543e3d880a6a99f1f8c0fa41238e2e03dc0d78f450e2e4f6c06b904d0542411c1f883230422038c010801901b610bc82184970f52012c82283f50246021a9ffc1dd20954f6e38b904b03ba3c0c06281c71f754ede1fa845107b94e8e268895e8e2f0a8482383231e8a038c0168f810e2e410c24b93b1094a12ac38fd04b12be411238bcf810542411c1918f4501c61c7c38b93b09d0b47bc435c87109ed1c7e01684a50956412c82283f30b551c5e24a8e848987213c033445b8112029a21cd1ef0fce07d2150c439208a0fdc19280d700420064016950b08b60354228808707ba0f7c0a984c30cea1754150816d03cd116e7a283251f7610e4822802d07ee0c8c06b904d006a0844071802100323c0c02280c508b6021c0a98f8109fe0f7421e84f520860fbc9fb879689eb10bc3ee8ec288b711d422d8f8101b63b0c04480c5005a0fdc07184f5087a0f742528713a74652d227ac0b30f7a1f4c89384a51181116e03d83f7005a131422d44398646035c8268f45006a084420084f51f02054ca8680c127ce1f9421c9507209513d67a284010646038c0108019005613d406080870236057c3e890350f8a042417382e92a7113d67a280d7209a0fac0258323006a084427a45c98e321c34a0144f58f2e1f3c071811a887315741928fbb03ea0c8e7a28139028a050c7c09047064640d2192c40106490c8e7088e13024b1c54a9640d79e8a00840928323028205147dd80d7208d0c8e0928f45064613d48238497092a410c21c904889eb008427a4323824a0084191904709eb035ca8a43238646410c217812486473d14071810b0f9a21d419187c90e2608441f68e41249a) (ReplayFast.packedGroup 6 0x7ecae3480b8f1a1e1c3c595df1016576439f95e316fa1b84165931b19da14f466884812bc22c6c32382712bce209c41288072b6255741428d0f2b4e3422af3c27105960d740b195b4a637202c3c395d90f16578c5be86e12bbe14dc24195eb16360ddc32382712636209c40388952aba0a14684820d2bcd4c6e138864705961cfca8f835d17ca0de40b181fb2afe571c0da8c7919a2028c330840b2b16201440095b1115e163c98d55eb8f0e1e2caf095deabd3164437a87e8abc71e1c3c595e2abcf195c9e284610bba31e4af2c6610d01578e5418a8117ca0d141698387271e42acac0c2352255188637a859108160f2cac08620abc30aec58d55b18b2256c2aefc78b1a2155ae3fe8798a4e70b74ab54861805a00bc939481590c22052aeec27904ea00c2999c6e72665576e38793bcabb31e2c61f55d7870e3f32aeac103093d574e1c3917a9f870e447e14161824e0582ae8c0150fa9573e1c395c6ab9b14fc0f2451982e614fc28c55cb890e1b4aae4c665115d571e2a0813303cd0f0601783c12af1571616f8030ab87144430f835aab83187c1ae53f78cb24fdaadfd3df162956f69ef8c38ab770e1cabf55b98a7e56de0b9852aab6b14fcaa455b388c22fdaad8c6f5119956be0788116ab5b041c17755a38816144286dc6790712436a9adc46f0789202e3c6880aa3bf0e049b2513d8ca644f2405c7871015443e1c191de8ddb1bb48874f6189323d828e3c36d0c6618f43c086c30a3d452e1c1935a91331bec26d480ba38e1e2c68895a31a122c6c8a58643284e343c40593430bba4f7c5f2480ba84e343c15d86431132210c40588bf251e09bc30b8be506fa47faac9c3fd0789471ead19593238d56ae2f995a98df21752887c65714c6443c2d951c782e2471c5f2514b96fa0e048a555a7841a569637285f30221568e1b99582ab431984341559f82b2045aacec05307b200c2acdc6310a3d56668a282a905620984ac354278c86177c92b94272685226e44d88baa80308fca00535384d20b1a7e6c70726a53f067e6838f07223f0281bc675047a082ca1e85d49f9b40dc1c98fccab2f120c2885595809e01340f543af875e1242ac9c539226d56460288a58ab1f05c41b4558d8bba467aac5c647050d562639e84831195561e06982c6ab0b05c4aba427d830a14fc13e5583aaee2f92ac0c869096955fe2a280bf03d1443e10d910eaafb096cabdc0e1058d55e62db9473043d55de0b8935c8b8f482c2e3557585b60dfc1b6557384ee470a971d193090a4b8c4765571a33e22bc45d556f97020dec5d7514b84ee452aab6c1fb036955ae13a823b041555a69ef8fd307f2486c22c851c8b4f192436b85a6aacf105c28d55658a7e14b4ab1817f0a32146c24784230061558e24684210a2d44ae23a912aaac3190caae87a12a3d557e3c386f70ef555761098271288547fe33a93df047e17748ff554d91b6185caa6555b9fa64f7caacc3f907b914f6243853ca5eb202c4735245a5ea461a23cc4792489547e1659428993f179464f540b8c0a502aa11c6e5284543e62aa90f8a2a705048a94305828a0c12a80c24b2a014ef60ab93bca407148c90153d787ea4f5a951c05325454f5632293d4aa2303aca8f544181925442a1ac6672869187630e94408d4f184c35348d984b223623f7c04f0fdd0a2e0a1828a88af0fbc22b53d9827e4f62aabc14102151f7606187dca7f7092c9fd5407849e501a9d3c3ff274d1d36293874c83ff16540ff47ab8b2a1eaa263c153098d549e1329526a7ef0dd49fb53cd84ca4f32a84c2632a11541e2b89506aa7b097ca9e555582ae4fd29f0c34527c1235633288d4aaa7098411048c18272230244fc701113d554613380d88a6b1e2c29a44cf808a133a2e7c3f30b9d51f61c5947ca5db0ff4a52480d8dfe2032313c3f325d9111e1fa844688db189c236515787e6455a8a2c03f2289536e33d80bf05610b6616c94daaa8b551464c864715b113c60a284f0a3cf1bdc8f3554f83f207dc043554da23e0d5aaa5c5ff25b5552620b85310a35551e5d2927f192d551656c864d19361e2456c864b192a193464d95438a764b7290ad21506b955068819186a733182c3089398aa7f1c1c2ed522584ce4892a9dc261058d131e263813489e704441e244ef89de018c279553987ea11341f155378e0a1762a9ac047027e1e9a992c21f264a0882a97c1fd042d54b62aa84d8aa571be42e9400f879a003c059552989f61362a93c5af04454dee073814526f5545e01c883d0f4e00241dc55158c6618f422e51538932454aa7dc15d01be22c2a70c6fb09c144a61349128813f027c04e863ea9b70b5c0185481805e0882336c66d0826194c31f47ef829e1fba8f3c78523cd508633c93ff871a1dea9fbc53b27b905de0bb817582ea465a9eac2bb2606463e8c786828a6b1b8c29a53d38d761b0c39742af87ea0f7a153c2af0c660a9a9c5c5910cba22ba98dcd0f17ca3424963c5f327bd477e13b8368a26f1954a40513591ea4742822d19721de0e9436982e1006131fe92c85a88e3f190ca1047138d7a0cca2d5d1df1ec913d633485d28423153489b412581ca536a07cc13927a5033e0678f81005a03e482293a32095048e91995208243168463f40f9819e3e0407c80fb1c22384c09083e907d6048a090c1211e06033c9ff8f808243))) (q (ReplayFast.packedGroup 6 0x5e4211851eab931644ae4564fa2ca4caab26d5f9010d592e38484870266153426d5649818e35b2ae2c2dd2b89591e0b9914eac8b03140fa564386f64412b20c76d100158fe20e854f0a35453e2a6914eac7b480445946afa20e1abc87945178a2e066428f43ab89c20fdc1d550eda1da46e2b1dd11f2a3d58e60c581eaa1ff0e1c87f4619919a469c30c46b38e761acab1bc18526b946163239184ac3b1cfc883961ca6174c2c45b48b58e0e22d2b1ac38721b958ce1648356a88b440c8f846a7904a1a9a359c61b0d66233490686a791de511230dc61b0d4d50fe325943eac635624476562f8cde4762b16d09b2126125c7ae562b82da0402b14c3f909b1589e35d84e0ac4b136c26c848907bd49460629250ac47164420595c8ac43124c84947638cb21d8ab0fc47107891d8e29d83730ec543860bd90e0a2d31c0c1c59168a38f15441c28185238d587635788caac371c042ab91c4ac331544aa4c1732a91585e20b85312bbb4c3c8f9848d091e577431f561580f2010401d807329e9584e0f1877703c9444e29191132c014da6072813926d15846aef8aa0ac1f0e348f1c55923c558361c5917aac170464259560983de06c2b03d5df15c9581643e9600ac070dcc8eb56018a4647f2affc2d3022a0d0c18855d1aba20472445c895111557f637486550b6d57ee2ab8780abf3010401f85b6abe70e149b255e78bba4d12aefc7010aae56f633c838d0f0102ce3c680b2ab6b01ac018558191c2217424d557582ae045aa0ec5dd271756f45c8535b82f64c328a3c5910cca102c45641318262122c08041818e1248c20bac6c105b60dfcaba818122ce05d2059d5b9016520769ad843a84fb0dfc13e480b830a56d2059c0b30f0e202c67585270db21d4446d91d3250a118463b4353870e47fa059d5b903f6202c36c864501661d3c46d911f11c6201c4708787228e20741bc83530c3e4e2ca0e8b6305960d740b195c71972579c67392c719c2557457e541da7160d4c30f80b3103a0de40fd880b0db219143a788db223e238c40383510f0e1d24205958102c655fc29b837715a606d415d941cab030d741658461168d4e2e8a3881d06f20b4c85586fd22ce4f84930958086a702cc40e880b0db219143a788db23a61e1c9c5827106a6414c57e538b816620741bc914703f6202c36c86450e9e236c88f91d311c61e1c39c938b2bbe57cc0b1957f21e2339c62f92c70cc233842c788acabe70d7435882cb2bf1577e9f090f1047e339a40ec55d1016191405986d90e9e238caf988db223e187c1ad95df02c61e1c8a381fb15fa102c1c3957f103957ce8a3880b0db202cc3c395fb2be557e6afc8b62abf709c430b826f03f61b64322874f11b6474c471889511c22bf429384830a22058c1aa83872b8e47fc57895e7162957e62938510abe719143a788db223e1abc0fd88e30e720d5c1ad938b115a0b2c0b186612be656ec5a355f383f657caaefc6450e9e239c3cf88e3100e0aecaef91caabe70e1cabf93e1047e31ca8a3c80b0db219143a788db0f0e2f1c8a3840b2be5451e8a38bc6abe711845d055ed85b21b4aaf3c6d90e7256daaefc2870736051ca8755b7890256c2ab4d55b2ad2558a357c61b0d5e0d5aad9c5dd259d1ede19f87b7014d565e3c887ae816756e40594367823208a419c40b386ce1e1c0598c20a83b028c14340b390161b6432285270eaa236c8e9836701660de43c381fb283a058cabf8bf7158219849ea541d8a4e568cad9436786ce02ca967c6fd0dce0d1439850399f8640e28eec5a107750d9e1bc83670a7e47721b3c80b0f0e0d9cabb92cea657149c99652cf8c8a1b642a2874f11b6474c5e3928517410d9e0b8935d10161b643c3837902e20d9c3a38aaf04ee55cc367853703f6079c8af81b1066e196c9ea50538a4e565a05cc6e52af102ce3c380b30172202c56090530a7e3082829c6d92606250646d91d311c619144a040b3817214fc0594f178d765072059c80b0c8a1e1c36c8f170a4e1d5405988db23a643c430a93d5155d0b5616a92ce903b191440e8ad29e2f4cac5e3452b8d76147205cc787017214acadb8c208a5702e440586d90f0e14acaf6932a8a5702e43c3852b178d34062718d008173202caf3878701722b0476ec6d90c8a1d5446d91d311c62506878881d912a577a05cd5f32bce02ce405878720a60b6c37e86d90c8a1d5424188db23a6238c44a85112b461854208836526ba475c1be818b0322065490c91671ec63b740a080c9014e1ebc3dc80b31e2e1a0c15d82bd1fc624fc4a08ad321c641d405c83e5222d1ede40e87b6abef0fb4742436987020da2af9d5f30906202c36c86452bce1d54473879f11b6474c4718895100e1e1c2ae83970736051c55786830c2e1854143950f0a2157d658785df162957ce3c382bb155d57c61c0957eabdf1af43628730abcf202c3c386d90a4e579cadb932aabdb0df48ee532b8c8a308413b82db06fa4cac3a78afd11c6472c44a833b271e08fca828ce70cba495c8cf8ce12bd717749e355e7ab6e2f1a295c17b0a55578e2ee93deabc3014402985da8ff71fec3ea55a38906568aaefc2bb0c2a1a0a829c16326b93f0e7e19052a85719e43c051cba606472ca15523ba47607d2a87c08b0192543a7f1c38f072a3f8a9b4d369023557660738108ab4f00d401c84a0a637) (q (ReplayFast.packedGroup 6 0x7c43db50b9a172401ab17d20d11ea4732aa0c4e50935547608c82290b8f171c25a55198de64beaa15c65f23a14f6e241852728b523562ef88d4a5ff504446e90e4a5d3593ca0852af8bbe5b22956c4830a46516a89ec66f227948463229410a22323743a84c39ac7a4dda3edc7db0f8530de329962e986b0dec8c39179271930b6333876a916f550445b4abd88162af23bec5470ef93096372866b0dee16c260dc6e325d1303e83392352035300637d87308b63193c2fe9519252216c4908872c97e30374163464188065472166c641059a14d46124abd8cce4b8a4d6c41d2d9d1de62a891e68ee719443c486e325590f4e2ac9110859b1dcc8e989ad186a0f4c60790eb2ce230e432086590dc61e0ca28875d0ef2306c2908c010ab20b324d6c77321d6474c320865907a6303c60086e30f121d749578521183647f44548bf10c2a464c61c855923cd0b368fe8bf0802b03b4166840f082200523b9c8bb0c82196460087730a42148c60d81732c324c3cb1f8c390d762fc455e875d0cce1e248c28c348ee70f4c6078c0109ca1dca320c3d3181e30dc3208c25135a30e43798c2d18021b6495dc4e525fe1582616c641184a14a460049ad986e30b461a91e7135a193455e4c2d8c8a26b45c5c38d0dee50aa4d6c641184a0f4c60785590aa22fc460d8525090a5be4a2d46418c825bcc32096c118711df61c5877c8c830f4c60786f3180256e497d8c1a87a726b461683d3184a1bec27d864127b61e3494849ad980219041e98c25186e5bd432496f68c831b8c4d683d3184a4ba432086512dfd26b61e9878b184926ae2ee934287a74aec61b83d30422306a1e9c9ab09c630041e98853ac02148c42949ab98020f4c37d95df187226ac4d696eb0da21224243848b1836580429191af23a623cc44291cd06f22e2c0998339047600c405d816f03c607bc2b256eb98020f4c37d96eb2dda306c205960110fa215c5c581332d3e1372b76d2bb042230da95dc3d32bbe30e4b7692bb11b6474c87591251836595e243854d2cad4aee95d8c00addb5bbc29296eca57714a436c92bb15790f4e1e98b8aadf705cc2a443d387a62fc2a23d1d10e9a23b29edcc352df630da1e9c9ad1356027609987090aaa19ec05f838721fe07ac06f9703047608d49ed9375288e136c04e83d30da20ab445c8332a7b705749ed5703870e15548bb91bf29b60f5413c95c4ae0308348c056fb8c8a5beab7fd6fb0a721bec3c586e309f64b74395872f2dfb100c96956fb986e5bdcb7a8c00adef13ecb7b56f98db23002b7bd5df18722e2cb258c1b235a11845f856f58a4e14f460d56f381663002b78c6a30ea95bbe2908525229e306ab75d6eb186a197caef8c38addb05cc60d56ebabbe30e4333846317e144b6119912cadd32dfc9a28b82adcf1bdc3c04823848a208a008c7d30ff20042b72c6e30eb94c4639084bb0da541e61c99078a1c3051407393108fbf18a429990e082d3045c0d74015802a1f7c0b4436984ee05c41b456e38ca655cc36792172c5d5a3e99182132d1e2382b70c48523e15b7e2d3925526115b7607287a8adb74604a8285d4ac471cf4b11562f8e8e58ba8eec3ef23b90f0632b83c0a27b1d1489e45198a5a1462b0ac6f32d5154262399614a6531d1499441758c6e05d29a1c64b2685234610295088c5314cc1b9817b06d61af431488d0a08b014c82252698c964d0c1099268adb3194c34e56d782821ea2b6ac49b07664ada306c60d27c55b4e1ba85390dd55b4632a95f88f431e841ab56cf817e060a314c6290ec95b364438560ad97198433f56c98cba19fa3ccc8830f315b1e8e99600ad8b447c1ae536782724d9ab61c17303c94d9e0729366ad83151c3bc4b57a7ee2d5ab56c7052d5953260e694c8ad7f197c33f48a5a26222923b0c63108751bae3758760aba304fcae856bd8e7e09c432388acad77192c5b75445a88a5aa2b5cc04f009a0792b58c67b2d615ade88c8d6ca6db19ec05f822926d95ad61f887a6ad67483447a8829235e12148c386150a254c46988810cad6302fc15556af82da00c2b56c3db09c15aae3338b42ad53199c8c345ab8b5642cab53c6290c621a72b52c0f12b3d175e33485d6ad47457c0f256a18c52146ab4fc3c708815a760b780bb03d15a6e0b6812f03cd5a66089816d025e0402b4bc63b05595a560a68134ad274e6492253298b324ca2b43c0212d0d5a461ab92010ea9088e08b808104455a3e40882ecad1b2ae48868b34ac2b118cb0a56898c465a22b45c6450ea95a2621d83fb08f95a1e0368116ad0b099c8a448358cb220d2b41c3d507615a0632f866718c959fe027804d03c54ca62439328acfb120c2408cb0acf701f405b92c48b8f171c4335335a20e1e6c99a8356acf305ccb1f567784e24ddc9008356aceb09dcac7c3732b1d084620b852f042151360c2854d11be5132b39d103232559c632f91928c331cf43b588ef0c3223b2b37d1450669498e931928eacdb084c9a1966ba4ce0bc2a5cc2cb04e2084c1ae94b905e14f761ba93dcacd3233443d850aa367127c8d9850aaccf18f41565665815e0ac2b31d11f1121598637583750ebd597e883951eacbb19bc3a286532c2d596eb1e9360acb302fc0f550fda1fa23bab2bc53128d559563278a62aca708ec198451f8da25714210851eaca3238442e849e82f3) (ReplayFast.packedGroup 6 0x1fd440b833f05ce457ca4d5765ae9e5d94a48c6c10d9e0724a485765a91e374abaec373059937b636086b91bda1cb26f7c5970b3a37bc11257558e5a1cc427d878e9bdf165c2ce95531bdd5d3e36086cf052e0a541984def8b2e167411086cf1bde1b0412c8331066a0714b36d4eb1b8137be1b885970b3237bca508e9b1c4e0aecafa54a18b2e1674aa9549f8c5a18dc989c387293e070c1564621890a18826f7c3750d821ae46f6c7310b0a1e3a1b8cded187a37bc5bd94a12cda5d3c31b86cf0c4a1ae4bb2837106d64c4c0c98764ae9f1b042cb85990d725da4132974eacdb52846f78b7b1bda30f436786b906de0c3aa50d75d1bdf0b9c6f7948d294259b2ba8c213163159b62cb8d071632084c6f954a185ce37bca4685971a0e37b461e8b190426378c1b997649bdf37b461e8def2eca0b9c2cb8d070b3a2c64112821306e6378a6f7cded187a1b0436797692ea20df41984ded8d821b3c35c97551bda5da4ba8872f06620cd420281c5294137b6b3697552eca0b9c2cb8d070c6a1b342ce8b19044a084c6ef8de30eb237b43c587a119fa36dc0ce818b1abe147467585231bde04940e38d808f4309c4165839507221e84947566daeaa2decb3697672ed20dd4bb2576ba28a4e72bb4c6c10d721cb2bb3cb7b2cda5d5436786b92ec20c4cbb384050e460674a50576796f659b41ba86c12eaa1ae439797658f1e5d8e0598cacaec3165c2ce9712acdb5d54b3686b92eaa1b043968cad01665d7e41a878eaeab5d54baec34516f55d562cb8d0706765d541598b192eb70b2c36f827104264a3c93e82ecaeb337b42d08e70aeaf002caab5755aeaa0cec2cb8d0714fe29ec31686cd0c6e1b3c2ce859b068a53a45bd86df05962c6413882131bba0bb4407911f2a3e0d741bc839302c60aa41568db7064202ec0ce9372aeab0d142cb8d07291a2dec92f8b18aea71cbc2029208aea31b042cb85990d72097cba7c72f080a1822b36c5dd0b2e341c2ce8b192e26192c9998b7b0dbe4a0c16581032cd938be05994949b8b38bc70a83951b895d363168637046a0aaaba5c0b30f1d5d26200847ca6af13ec9ab46c988021b22ba3c64523595d168b2938cae871bc4b7a573dae7a419aba0c5231ffd5cfe5aa8ca915c632b4a138ca2ae7b42d41c98ff2a8d70c041a75101ab8a4402303c6050c0e021a2a5c54b28d614d44d2454ba8d626942be85850a9626e486995b91346149c4cf573b8cee11f2a35c55d00da01c4282854b2e7626e4a3586fb289e1b4429d854b00a2013c8698727066a25caa35c52128d6268c291899ea8d7121ca3554e180a6013ca70573b8a96014c027973b13465cf4a70c48729c15cf62ae86fe8cef19dc209845cae7714942a58053009a138cb9d899b082611742b086770ce622144d489bcae7714942a584e30ac2102c029804f110e22148d390eb23e222a4892847f134226f438084e0ae7347d416649a9a8920b3237fc07100da14122a5c54b13361bfc03680710aaa14122a5c54b137226a436c899e8a97152c37f89a500da01c42718505133e5ce42b08887234e58042a689a2ae731954372802300de14843ae87650e460dd410f918093531bfc4d4925b934a14a44cf49a989c61bfc4d292eb0ea1152e21e86ff00d601c423e854b13721e242a589b9087a01c403586ff08fa194c371925a8a97152c21e806b0dfe01c423e89a900a2225cb9c82cc8a9726a432486d70dfe26942a589a128ba15444d1454b8a96267c9ed89a2ae73192437f89a5137a47d4476879b2822267a37fc6ff0a7e268a37fd7390ae615acb9d46718ce21bfcaf0573b933e149c4dc92b18dc64ac2b9cd7390a8a266ab9cc5470a8214fc4de89a1157a268ab9bd72b2d9d5cd62fa952aaa2700fca8957338a5a58faa27c04f00a613828e3d44f22e51e060c291c70d8a1b443c0573189563e7ab32c39321194e8602993a0a42714a4909509184525992747ce8f22e53f3633a823f1f9a073c1584f5ba1223d6c24b9096ae5f23b4883972d86f6547ab59c6f32d6559d60b195cea6530e04b3a451f91a64ca48ca84230a3d5cae1fa83e0ae531a943a751738dea45caaf6c6e70e8a18d421195ec862b067c18a572789021bcc35946eb86ea1baab92d51f2e474424b0a530189064c02b90c41f017a1172b8fc1332bad55c63239570ae3b02ac21d571b890a1cfcad883552c4546c62c78649236223a2806d00d06b95c6692c9342a72f09c41bd882190425c643529396ae33461c34f8820ae2f19143a756618ca25982b8ad1af11e6220490696eeae270994110427b85c209ec1b657118a1e143430a86a9230d5c3e1408d1ca2e719948b953158eae4c54340427f84fe22b2b86c6f328bd5c2e205850e812b025401855cb8e8a572ab84c6b10d521a8cb49c37b2a9b4e64b49954d0e9d5c1e373803f007a0c4a16ac17105a9423e7ac8499211d566e3e3879500ae0422411c04910451e06acd8780ae0b1ac428957038c924f6a8b5d0590b42400a469d64b22d60fdc46956ff8a4e4c22b7cc37b23755bde14480cb05090a1e2b280cd01920a1a97ed1d325f95bd6b008c2da20630b2b79d3df17715bbe1bd9380a2f345e48e8536b89ca4daa9a5c52721e246bc9a55381a3a21dbc30b9380addb07ecabf436786ce12d2b75c5512b7955062409540ac7b05cc98747b78192))))) (q (q (q (ReplayFast.packedGroup 6 0xc4436786b9055a0bcca73949f02265c3c189966d06ee05d46ef96af1b760e441bf8dc482eb24fc0ba570facda00f40d581a70a025c3c58d84732ef55c3ea448ddf2d5e1a5471256af872a5c3c6db4d9f9b3e36841408d1a82270bcc15696af0622539c36786b92eee0ddcb8383130322044c0d3974eaeef539ca6cc2ad0c6a4d741b2950902ed527e18894d9293d5dc636786b906ee0674189549f855a527c17996af9cba1a5c73054d98c6e1b3c35c94d9033a062c189836d06ed536636786b9033a0c4c1be8376a91f037ca054ddf9c1a377c1408d249b73165cb578597221a236c6f1911f0426547c6194311855a17b4bb883108bdb1b0435c87310d2a1cba188c2ad05e617b436086b906221cb434d948e8bdb374c188c6990d2a5222179c2ad0d82166435c85dd06220bcc398872d09c61e34a6c97770bda36e467c88e911ca5e0e3ce8566aee300fc20094e70d821b3c06f815d010e0964bb883309b731ae42ee86c10e6217b420086c10d9e165c8a28331066a5db40e28db88bdb083436085dd0d721cc420082ad0e5a1a6c36b86490f1a23a447192590b5200e41f782ad0cfa1b0436785970b321674110914504860cd4bb68df714e217b467c88ab03e607c40334df7af020e5470c85bf1bed5e066fc85bf1c655dde15686c10d721774179872d0d36527cbbb577f846a09b2bbdcb0715fa149451e5777855a1b0435c85dd05e61cb434d94d90e624bb452094b7072a5dce6ee85a11c2d5db62cc859b098a0f82bb5cddb0b4237faa6cc31105e6165c15686c10d721774396878d19e61cc4a7394d909c65dac2b054d98b2e296ca6c576b8b2e221c3cd938d194552461bb817706d90bce2ee8625055a18b4a48869d0e4e0d14a7483112eda1b5c324833b11d2238c470925910225dac4b6893f13fa084c6f585a9092e0bcabb5d773055a5244bb597758c5a18dc921577388e20ab2bb6c2ad0b2e296c52e976d08e2445abb6c47705595dae23b9116ae9b0feca5254b18b2e297452d80e104ce1b0436786c70b321ae41fa88a1244a52c4951549185660cec18882ad0c4a5d34a48869b0d595d3636086cf0b2e29748b3837924eb49d44745491855a1a6c915436b82ee0daa915d22301c2445a188c5dd055a1b0431686250d722a0c54083110d3a47e4396922301c248aa188c2ad0d72165c5408a830d8218d431b86cf0f1a5d345be834506225dccbba83132ed6465ca48976d02de45140d68331066a076c05054918c6a18dca4881a103160282bb5cb7d068a1b3c35c83130b2e04b4bb55775833a06acbb6577395062a0435c974d16fa0c441a286cf29420c4c9ce80ef034e5dca9cec6c10d9e0ccc149939caee71ae4ba68b7d15062a0418883450d9e528418981912e9f5d3c94e54b7a96e36da188c3450d721b3c2cb859d061e554c36786b9062259b4a4894252ecb066c0c3929cae9b165c2ee82e72eca5d34a4696aeae9b1ae436087312e9a0b9c9c985972d5f5abc6f1574d95022a0c200966d02ba524406f974d010d5dc60e28334aedb33fc5408a830a0228f46768523195d5d961738377150205d2b8ecdf1050234cab57cd0904262c6aa6cc5210a4a140467053fd8dea1712734c6350c4a5c72281c2652a2610149fe45018b3a166cbb243718cba198463942ad8b2e166415683710a024b4c3948725068a0ffc7468e770b2e1664b9f84930a6e3a4a280c2ad068a0dc436086b90a02140c39580b30b2e1664b9f45038e4e5db474d4501868e1b0436786c70b2e166435c8a5b14ba340c65180b3252e140427d85032546331474183cb08d631b2665c2cb05d90dc6156834506e2165c2cc9773055a5dc439287270f1e18b431b859d0b36332c039806b01be39a4069838705620c840f1816f2d5d39a61b8977b2ee9332e1b882ad2ee21e3c3928347058e0d241a2833b0b2e16642ce859b2c06332c450950d002e5ddca6c80311cd2177c5394ccb86e25dc43c782ad0e4e1c94bba8ccb2ef739a4bbd95f4aefb358c24b8e169cd338946e98393070e39a2bbdc2bb1b76157c70887591c3d332e1b897710f1e0ab439387252eea5de466557759d165dd470d57798c4a1ae40d081a30ec95dde2cb859911425364aa7896f1286509c53954d9937624fc4b682bb2eb5332e15697710e4e0d141a3837100f2332c19083170376070ca6c4ccb8d821b342cb859907ea1374b9f84e515e2332c662942716b15dd615d95f4aee30ab42cb85992dfa5dc2bb9ccf319f22db4a138b06aee30ab41b88e9b068e57d415d957b1c4d5db6a748df30b424bb473b57679be6389c1408d34aafb1b0436686cf0d8e1ae40e281bf25410ab615685990b2e1b04367957d0c12097c1c38330aafb100c15653138b2e166403fc07f00fa18226f7c65d28a50ab636086b9055a1cb26f6c2bb15c50ab61b88def1bda539c36085970b3a166c35c87310f160ab4a4a92ed2bea0aec98981ef2afa377470b94eb0b421d6452d8cf3147a148c670976582fe47caabec6c10d9e0e1c8bd8331224e096c16353138d821b3c98983872afa0cc2989c371055a57d415d9312abeb165c2cc95f4a62718b431b93131b750ab6bb297671ba65db43168637070e0ab2bb7c28121c55db636086cf01ba0b1c1c3823506615d9e71c8def1be2093c36086cf028e523c1c88e6905260cd470381fd0456) (ReplayFast.packedGroup 6 0xaa22f0c0170b4e0de408986c10c5a18dc35c82a92ea21cb22d3c0170c4a1ae42d385e12912398451e81a50eb928f6089859717b22f942f085a72ec6177436b8017291216645ef89990d821ae4397815d291e2f8c6f78aae8bc3169c00b86c10d721cb42d386992ea5169e089859717b237dc5f285e10bba28f447488e324b2169c10686d70b322f7c4cc80170d9e1ae45578db91bde4d0c5f18b2b06260674b874df7947a044c2f0859717b2167455797131b7237dcbbe8ddc9bef044c55782bb0f122f8a6dcc69726a528f62f081130b2e2f6400b86cf0b3a1ae45579713114b0c3c92f45e1822616645ef859717b24dcc2ef8be30f1a1e245e88be5147a1404089899713320dac0898be50b2e2f6432486d70eaa23943ce86c1002e1ae42cc8bdf0e62138c2ef85e10ad24bb4a7590e129422abc6dc88a4947b044c2cc8bdf0b2e2f649b985df17c61e245f2878d17a21b0400b86b90e62138c4cb89990d9a1b3c363859b11d223943ce85010ad25abc0f7912f294237dc51e83f707be5db40d581ad0332114495045018226265c4cc8500ad5f044c2cc8bdf0b2e2f649b985df17c61b0400b86b90e62138c3c68bd10f122f9447488e50f3a15a40f7869b147a4bb40d68aaf14825abcbb953738226265c2cb8bd92ede2f945578e5d26e637c4bbec2132ef70dd459553738b2e1674a50937304495dbe089859717b2192436b8e5d11d2238c92c85a70b4a0834bb781130b2e2f6400b86cf0d72526c86f8b2aaedf0eccbb745018a4214942808bc6a91f1894a47525fa4be2caaba9c0170d82165c2cc86b92ea61cb2870c5990b3a096c1204a59a1c2014431686370702296487057778d361e3a98cd3191ad9438636790e0aedf18d431281ab2ed3069c21d5517aa2e1eca9b9c6370c5a490c36686cf0b3216742cd912f06120aac15480bb03b607549b95763802e5da204dc03d0b3a166c04d80f1006138be3c68e2ead2309c4b48575f8f121a729a9d31326a55d462cc859d04be0902b31c5970b3a1ae4aa9830eabeb1974340550d8a6e1e3aa63cd831b2e16fc6c754b1810602141a7489d913a35d218ac6cf0c4a1ae41ba831527b9005eba68016a49f493c64e4ddf9bbe3a6a2d1c59d0b2e088200bc0170b460bfca4645a38226165c2d18bd89b630fbc1f88e6e8b4736c408994952ed6168ca3585bf0b322f7aa4ac5990b3a51ea2d1c5a30b32166c1fa846307bd51ae73685a11bd1005e00b94c128d522967238de31bfa0fbc2d094f9114a17baa35cdb10226165c7238de30b422f6200bc0171b6251acb3185971946531c723546b8b2e16749c848a19a5634bc24b8d16802f1c9c0af8db10b46228408986c10c5a18942cc859d0b361ae434e875f25c2099c07082412a1a005c3568031274229cc6efce090b7e3a0a6d8c8a11d361c9c4508e7502263a2c6d88ddf01065254a358d75092e2eba870c1772ae536c64508e5d11420974703804904ce38941318df1048639d474583ed0072165ca588d75092e328c571821305720a048708d33032a36c2a58c25d1c0e01241338e2504c637c412183ed0602457c0ce81a71b2e374c699813f019a5dba6efc8a10226377c0ab946b1cb9377e450859d0b2e08846f88e8b1cea168c6ba8497194628044fe8ae304262d541a68087058a377aa55c6c10d7249ba2d1c59d0b2e4e4435c94b10b4652ac717975ea957168ca4ac8a11cb9168ea5888a10b461d640cc81ab0f1e1c9c2ae8e2f1cea3a2c6d894bb1ae9168ea589495114252ac3c787271c5e165c2cc8df11cea3a2c7488493194632a465785a30cba514c57154aba96222842cb859906ea5cfc39394ab1cea3a2c2498e90a95752c41ba87270b2e1664b9f94950c6a1894afa82bb295610eaba7c2672af552aeaa881a72b6952a6a548d5aa92b52c445085972e9e1e3ca4a8df1295648aaa4ad74f19fa165c6838a7f14f65254ba897590a4614046755751a9625d3c3c786b90eb220d2ba7d76329615bf674d8e770b4237caa58d6fd0b32044c2ce8267048222842cb8e9b1cee37cc70485a11a0616fca588e82ae3b52dc6e956fd9142165c74d8e771be6389c2d08d0705762c3a450c5970b322284b7e56639c9e391c24b8d68ab6b5df470d54d99aee52ec6d954bda9763682915cd072ea22dea1b5c6370d9e0daa450c473114147e62cb8599245522862cc81130b3a09ac12088a123f148ae20194bca3f318b431b82a929b65212450c7250b32044c2ce826b048218b431b88a10d320aac0f08e9691431c942cc81130d82165c97092d2855b4d0cb31951e8227044c15686b90f121b04a6c88a10d321cb2450d4d902260ab435c87890c4a1d7c1b98349055a044c3c492230b2e1ae48fc80e1114256d41a2833b05665c7491589bb2eb625b2b8ec96f2eb626f2adac2ad02261e2449f8943245553662ce859702260ab435c878923f20884312875d0ebe18b434e8605294a527c0d581a529121ca4bb382f315c552ae1ba8e5ca93f189435c875f035a1d726efce250b2e167403e80db04425c72179d4ab1aed044e17981131bbe0d141bb8e5d0e4a39826efc6c10d9e0df48b394d89b6f0d24392940a9b4734746dd82811b6d0c462ce859b00e656d20bacda11b460e546ce411385e60c44a4f81132cda1b3c35c82ad29ce5c3c18981751b8b06549ae837682eb)) (q (ReplayFast.packedGroup 6 0x379c73e4e77a47635b273ac2e722bd39ce1bd82cc9ce309ac8a44e6f8b3a166c0268093006239b636686cf038606f40804e6582da538a3dac7b50649391e36086b90e6138c609c96dc9c2f1ff43e04dff8b2e166434c92089bef0c84a4a4de79d0e12ac6c94dc78c921b5c8dd4dc5a232230204ac04f01ee02521fbc3f72ed936e631a862508751ec63d883249b531b0436684dd1b1b0fd4a574d6b8d821b34027805309b935869c48cf7194e148c6724d49833610ea51ec04d26411a5e2008504822703bc8cb40b58c6a1894089843b016a35ac0d38e468137013404d43e18b32166cb954113816a35ac0d58e46812b16742cd803b012902d60898e310286040c36786b907c236a407380b505ce0c4c08494a10f86385c3dc86972c92352234bc11302061b3c35c80b50626528470b8e31072a0e3c6e381c91cc902d60898e31016a371c51e80b51b8e044c7188d610d2e35226b0c391052e399234bc0b51b8e0f846d480e7022638c40a1869702121f0c3dc8d2b818a35b205ac1131c6234ac05a8dff21c24e740e38e729a5722946f383e11b52039c0898e3102861a5c08487c90f6a385c6b08d2b05020292452c5970b3a0892052c08b0196029234bc1131c62165c2ce82e9044a379a1f0c3e11b8e18d431288a507c206246e343e1822638c41c883951cca385c14980b51bfd044e73b8db91c2e37146e380cd02820f8408980350e4a39d412a86971b1a37dc8f788710e4e39bc7368e71092a157c27c4e6d8332391a34bc3e10d2e1f1407c8e47033239c424a93729c1b09549f34dc587c218d43128189114b063421d43e18d2e48cc6d483e11a56371470b8e0d23f2229473a4e0d8d2e48cc6d483e11a56039c3e28e0d0211229634b92331b520f846958dc51c2e2294706c05b2a4137160658e0d299522966e28dc705ce52346f388a502b636a41f08d2b02261a5c919803504ce0d3c73680c31a920a54a6b4e6d84a2532c109974f0cfa4de2452cdc51b8e037c6d483e11a561a5c919805f2996383470b8267114937166d483e11a561a5c91994cd1c1a36e470b48a5858e1a6c73b43e19b52039c08986970f8a35846e3814102120b9ca468de707c2371412682511c2e47e473a43e18b32166c1f2805f114a1ca473a8df707d60f8473687d507be1efc21e845126fa3522452c0db007639bc6d888a507d239d40a88e6d04d644e2089c049022652546ff4dc59b52039c34b87c51b8e050408482e71c8e4d4c70b826723f2554434d94ab293e37129a9cdc7028236a401a80cd0f4e1ef49a9803b02061b34367859d0b36013404980310202077473953738e4e39ba9a9cd6d1a9138362cb859d05024e446f34a4181ce290234bc7d11c1a1a5ca4a4e0d9c1a363407293530fa210041fa93731cdd004e9fd85bf00260f429a9ce0d1b1a1f4407286c10d9e1b1c2cc86b926a639bca5792a326e74f6473653539c1a36343e8815f118212947398e2f8ae214121f0cd8d0b32166c1f288a50e5239d41f58e6d07c2389625288c0914b0f9436086cf0d8e166435c8e6f07d252bc4524e0d9c1a39947178e171c4a34ac96494d49c4b1eec7068e651c5e385c712807901c205440278dff0fee165c2ce95531bce07f41229551045a181c73a85bf07ea39b2964c7bb24bf030ca914e2581c2099c0a8804f010e07140ed803b1b8e35246958e252a4538be7068e650c5a18dc15981db055538361bc862d0c6e0aa46dcce77102f1a6cba74697864253746c641138092011c6ff83211b1902d640b80b5028e04f46e38d8d009e03bc0e18112816b36e405a8249294201246f394c503fa4b2205ac2490b2e16641f28e770d2e38346c6806300be0f9473a8db107d6038434d85851cda11f421e84511a9202d400887bc9c4b0314a6a4817a942205a706c5970b320f946fb86971ce937de1f28db107d65db473648179ad6050c1248de703fa0ba411587f5102e0cfa6dcc2491bee379c0fe8db91c2e38343fa822a9c1b38346e388171bee379c02d8249067e391c174819d1ad538361c880c529aa39926fbd4a11c2e36e606680cb1b8e34ac6b0c1a11c8d1a5e13486970c1129060a08108947b0e5470b48a5a54639b22f0c2490455169e06280cd1a8514066b08e2c822700f4bb24017947a044c2f085a706f218b431b850121c20ac42cc8bdf132e26642cb8bd9002e1b0435c8aaf29421cc46dc88a51bee0e44bc08a4129b6455a452c1130b2e2f6400b86cf0d7222926fbd4a10c6e1b3c35c8df7062652426fbd4a10d9e026c97688c32ee252da6dcd373147b044c2f08501147a1a5c3c780b3175d28f608985e10b4e0de431686370a02438415889990b2e2f6400b86cf0d722abca508e3b1be639841c882131bae2cacbb8831301360db22f0c501002e17846dc8e3b0c4a1ae43ae875f0b4e0e440d28dd68bc3178428094a102262abc2cb8bd91be2084cbbd8e5c8bc3044c2cc8bdf0b2e2f6400b86c10d7217742ef8be30f121cb2280c1130b322f7c2cb8bd90b4e005c2f08a3d1bee177c5f185010f122f92280ca3d0226165c5ec80170b4e37dc2f086c10d7223a4472879d0e6238bc2718bd11c4a38341c885009c4b044c00b85a7147a37dc2f08e2f17a21b0435c873109c6165c5ec88e911ca1e741c985018a0215a26fbce39071e389251ec5a706f2044c31686372ea2) (q (ReplayFast.packedGroup 6 0x348693193429a371b9432b85b69a33195c37295f89a2b1c2437382d32b95337637496d0905720aca8f4a3d81863714a91489d80a2013c36886c306711a5e028804d0c7a18c415845ff8dce0b1c32785ff2c990f361d08067109e4f0c1e644f1872a3e320bec17d05c655ca18ad40702434eac145411380aa044c0908d7d0342362a179c0b507660bca0eac44d055d0486089812100aa066c0d38dc08243044c0908189032a01546e041218226015409081d5035a37020eac0551ab602d46e784990249048636686cf02020484089803b00b6030431a815d03460684bbc851d03aa031c2c384010a0a129418a8dff19ba394c05a83b30b323584734919700a6227402980b501ca12649f68e4a862b02d46d08e1f1ac603ac24c93b083ab068c05a815d09e234e46a784990b0e100428284a52765048608981d50d2e06840d18e4f0b3a165caa980b51b520f846ff83151ae2357c6ac8d750926048218ace4b01ca0c5234bc05500b602d46e68d5b092e039408587c31b520f843e793d91b91075602a81d51b7637346ad80c701ca34f40498dc9062b12ac18a41d5822618d436686cf03460624bbc851d020213c40ea86971a9a12ac51e4697894a031c70d83e1095638620eac05f0d2e28f40638da903a928f668a8d4a8d2f1b3402f86c1078e13740ea80c71a72039418a8d4c89e300ec2ce859b14790c5602f80b5092e0c120eac0b50766386c6b195b51c3e03942788c850a4a31ea089c05500b602d41d986970196044c6d483e1062a38646dd8d8503aa067c6b195b501ca4fb2356c49702490c5618a81131bfe205c94b43159bfe391c089cd190d2e032c06184011a36044c6a1809302ba1b0436681cb1aa9044e34b80c30182346468d81130126528c6a84113880202d4356811304ce0c540288295229234ec69c81250932351c0d28d4e862b37fc2008d2f0d360c5469041138d5a37fc9ce90e1022635ec690cd531a9616fc6a04113a1c2165c01f8d210226261a690c6cf2e0e00f401f949b12891ab66ff84010b321ab4690939d1a7e262c6bdc04d1bfe100436086b91d3a1cb40ae84010d821b3434d93eb08aa355627085049a7f4e7405a85970b32354c4c68bd31316168474e82611a7d1ab605a85970b320a5466e8d53007e1ab2690c4011a5e1a6c6904d2f8c5a18d431b847d29925b3a690c3151aa91ab652885a11a7d0c560ae82670c4a0134a6b922529420d3c18a86ac9a37100468c86970196030c02a80c11a7a36ec68d845508fa1a6c6eb4d1b80aa374268cc055016a0ecc31a86250876160c2c08dd69a2b36341f04697816a0ecc31a86250876015468e81a51a510c1e0ae869683ab02d41d98db880ab017c05a80c9018a075402a8d151bfe0a546998d21012634b41d085bf1af634646c78d1b01d60c1c69783d127e652d2697c0931a5a12942558d311a5e15c4592c401282d0c1e02a80c91af6346402f80c51a2a075414a8d211bfe34cc0498d2d0b7e360405a83a1009a030436785990d72345c18384ab1a5e100491294a11a4a0c4c9ce8d1f05d22c926c7c1d71a610c1e18388c09b0302d42cb8599007e29442d08d1e9af7015406480c51a2a0774698405580aa07546ff86c10d72230e72388170e55015606280551186352c05a81d51bfe354c2ce85972aa634fc2d0803b018216642008d7b19ba35042df8a53244a4e745e94d7b880202d406280551186352c1d081d51bfe354c2ce85972aa634fc2d0803b0182013c0a9808704b635042df8d2310824772691c05f00ba220c2f54cdd80a24384912939c8b4f016c02f85a69187031402a82af089a3542049c451055d015602a804d0076024c0b69196822702d41d9946b0b7e5daa02ac04d0076024c8cb81d5052a37fc2ce85972aa6015436086cf0b32348c05f82971186365c1578cdd03ba044cade8ddb1bd2379400b85bf1ce5337607180b50c6a1b3436785991af604046c08d831b1e531c0d481fd07424fec166851d19ba1fda157c5990b360aba089cd9701260754026803b232e044c0ee812f07c235cc72b80b50b42013401d8093232e038c14a805b00be06b4a4f8841105a1ff43e6810b0932381473e81fd27f5527e05a83bf077612641d08e7c9b2f07540498d23009a00ec8cb80e3052a37fc2ce85972aa6016c02e8d971c0e37c40898d751d361a6ca4f81090f861fd40b5549f8b3a165caa995512935337605a80390b2e16640fe85a10f26059c66e4dff880637fa2d3c5a7023938561d083cc9a47024c026803b232e1b3436781190202348c071805b0235348e0ea81a7052a16742cb955300ba1f5c3fe8dfd02d6378a150c2a10235169e3ea884b0799075606685a71a46527c08c804d0076024c8cb86cd0d9e52ac70a81d50202069c70854aba9de52ac0d38d62a957046436686cf020658aaa4fcd8503ba38826eec24304aa09446ee5491a4661f14bab80a6a6bf1a5423e4099819202649af9520a91f0fac8f74ddd8b2e16741108ddca2334464a6e53918486165c2ce822124b94e2674582511bd5048e09187a29c0338046fb94b2a6e7039c3d453538cfa0b1a91fc5970b3248fa990c477262522c613588b0a47f17b430451f98c5a18dc2cc859d04ba090489f831d01c248fa089c04f022502d6ba680b49a4703340648d22a273052409d8d909c03012c0248e009bcf) (ReplayFast.packedGroup 6 0x163c0db804124fe23b449886f100ea0d94484407591fe0b2cac48533123d01a600d801d007a148498488db21d601a40db807300ee0b1c49a890323ea50ac498837b08922422034c903008301d40db403d803a006400d86dd007a1924034804080eb49fc8fa89308083006c00e803d00ea010449a85df12624f7c48140758c92006436e81b70e9e238c44a80692d7e24d2034c01908c611cca84890d1246105c956891e808319243a480190dba06dc03a807300d217743a788e3112a5afc49a86950ca6502a01fc65f0d0100f600e88ff003a24e402085dd007e007401e801900361b740398077058e24d43218079003a240a03cc019036e1124484837b059650acb9388f1123222548e796cb12190106371803f0df2007401e807500e601dc03c93df069e49bc398878b0a0a4d1423e403f803a24c400e803d036e198c00e801b23ea23c444a89350c86177c33f403d927200ee3288d3c803b006c00c81b70c960074109803b080e1bf493f803d007e29a48fa88ed2e5e469c4da935d02f6118c2398a27139a5804522403fa4fe00640db910d11b6474c875911f23ea5cb4166935d1aaa058c9958a1e807b00640db8075007a00fc02080790e821b8c3c486511a7a40447a08df3203a0edc1da8497020e041480b856b0a0a129425e84c1097e404c7be82c9061651245884407803600ec00c86dd0ca6118c4ba8d5513025c0c4a489928077007400d8213007601cc03b82c7131e0064203937714ea06dc2bf8a6123ea5cbcb0189ae8aff06dc9ef85dd2686224488f972d135e112613b837d2801101e0db88e311b6496487593430bba354a01dc019036e1d9c039803d007e010403b867d05760b1c8018ffb1ff23cec24c84971ffe3ff43ac857f0f1d007600c807300ee00744b58407058e25a415d8d2f0a6a19644ab89590a4614ec039803b008201e421d844920c9101e00e896b128a101c47691a7003234bc29a846312ae2564b00894c803b006c00c86dd2606236c875801d12d22514203c1b724fe47d44b1401d80321b7498188e3112a06dc32f925728a6258c2ee93df1289006e00c81b7007e010400d895d19ba1cdc37285b512d625a42ee88ff0db2197ca29401b80363464494401b836e00fc0208979133a22ec875801b19ba1b942da85f314d21bc400e8992803706dc4ce88bd220e5cb44bc8a570dc6269c00d8a350f164ad200dc97914ae06dc4ce88bd220e5cb44d3801b0ba6286200dc97914ae267445e91a71356269c00d8659080d26764bc807500e601dc03c899d14ae34bc29a8a1b146a26ac4d39577130d101e03a807900ee01cc6978a1b003214d451a852309061d0401d803f00825804996850b1392058c203867b08c647ec21d863f058e1d64bb349ab836e006424186e106f60b2cb8a97270d66261cb008a070de227248e78a50933b06dc01f804119ba1b942da8d5f0bba25424bcc03f0082346c4bc910d11b643ac4718895036e29544a889870bba28ba4bcd10d11b643ac0db80410e6e261c93f8a1092a3197c8cf4449889211f2489d32324aa43da00ec1b723ea1dac534865f24fe29d200cc01912f249840db895113ea244c88688e311b6496487591f513da4b1c9ef89ab13cd00660db801913b2244c00e865f0cce198c4f789bf240e27b200ec9791a5e580c4ce89df24c225440db972f0ee100664bc8d7b1a5e277c93089510dbe163c37187410dfa06dc39d8019003a12943798485092236044f7967111e223bc44a88cd05921b4c2cc89ed24ae244a6c0c5351a5e25e49308d7b12a206dc3b3803f0f12118c489855b28d135ee66e89e69abf010452b873714e935660238e308037006c020862b04ee02e44d34d558076010420b853129e5354e4c793df23ea2982697c6590076010420b852f08752a0635a86bd06660a4c19a4a7b808e4ae2537c2132dbd296e13b823f29b52926a4590f6945f4f7c508d1f514a127f66a9843a93a7163c91e49bb890a50ca4b6c6450ea506de0db86f700e601e41c6960f2b7a151c43b847c927f1b6432293da8c53191497f41b7836e337452d8d5512da27f43148a2f127e084c4dd893f00e600fc03b878b0f120b1c5248a7b0a760aecba049bb99ba296c4b68073007e01dc109899714f60b1c15d9002932f19444a4c53b1a7918a60db8d5512da00f401d85330c5205cc0d8462999ba296c299893f042627f403a803d007e010403c81fb14920844508850509ca3cf480784992029174e13b8628836f27f46aa896d007a00ec540893f14de296c2e98a2f13a614b44a481b706ee4d744cb49498426058c0bd89bb059609c4b62894893a7084c32689fd0dc201d4039803d007600fc0208079149214a43aa88e324b243dc29884171e7e53d424b96fb0a0a40522e9c93f0426193437085270eaa238c46d925923a643dc9a185d3149258044e984631ab2265a2e9c5dd007a007401f80790a6e11cc79f8d2f08c2125c33a86f90ba6405427d83dc94df25b449f86e1007e010439b86e50b6a29ec2ee85f31bde29ba6acc5dd27be34ba6aad261132d354e209847c9aa34da42594d4f817e5454a6d4d4d879643026a5c3cb22d9351e4c38cdd1325350e32696909a83022406193bb2a4534fe2c788af10024a3a69ec7892dc934ee9ef823f0e520cba69cc7090266136cb1286d12bad34be53d85df14dd)))) (q (q (ReplayFast.packedGroup 6 0xb2cb35910085ab23e440a8a1d05aa299c3ef82cd0a6600dc4c48a6d13d625849ee8651125e297c1388a1b0cbe59024f5c98914da23e440a8a1d05aa299c3ef82cd13d624ba4c4c2d514ce26243c188c893d709c41658033006e00d4b96837b104e2094403881105120bc434f9398902b0b54533881513d6148c29a8a3a902b293c16690f912c20b2c01b803513d6120c37095a7102a0bc2880c03700721b7c2d44a4f85aa299c1b98039125e43e44b089eb09061b84ad3885f24b243dc52786e9106943e616a93f714cd437e24195a6a0f30bc493e828885ab27ac83c8961125e1934019803726ee238c403828904de09c416a82cca0f31b64497864d006600dc01c8035221a238c470880710ba204414482f104e21ac416684a11312149c9ae817b1439414e06582472492029242ac6f507961994205848510aa110200cc01923f1399600c8e648d9300643644a59803229620bbc01902ed411600c957c86d700641b54e6f803239ba303c0190c0d40de00c95eca02f0064aa7501180324e82807c0192201147e00c851e9ffb00648d24c258032309204ec019013916c600c85b09fcf0064b7147df80321f7a7f1c0192b893f5600c944c9f870064aee4f8d803259727bec0192c2d09f600c827c9e7f0064ace46ed80321bb279ec01922553a9e00c956488f3006423c47ef80321fba16cc01905b13a8e00c92249d3b0064822417f803205fa73bc019225139ce00c94e49c970064a1148df8032237a718c01921f1385600c93749bd3006494f4de580324a826e8c0192539371600c91169b43006474e48b9803222e220dc0190835365e00c91a09b1f00648cb4d8d803244fa018c0190061021e00c8086879b0f9c1e64d859db60a048054d81a2e6466cb0a4d7b8c22185c8bc87549abf45e4b8b4d55803210049074d53827a046a6a3c0352b3534fe37d93108c4319943104d3d8e7a4c02697c0c92921348639c91b0904700dc4114d1b8dba5c0a45bc6f3116d346636d968e99bb1b649ed4b118db24ab253ac64b2ab9240e025890292d34bb44b449498aaa2522534c403247d296e36d8cca91a7153446949f5827227d24c5c6791315128e1f38e14883f107c251437d86fa296a0b5c24502d526b62a789ac8f030e143c0448989125a0a098c2df0261298637395fe94af1b9ca124a558dce50ba187c6e7061d294637393cc948b18c4b444a3584ea40da517d4a52281289e37390de943f1b7ca5c4a1b8c8e510a50ccfe31f8528461d293d6940f006420282691d3927d6072810893df0ea4a9845cd8b9a4a8a4f6cfe1072241ca4f3c79b220e0b2c9f1861106ad277e379969293170b741c582750476262c15849d98cb2450a4e6c6e323151d96371876493931c14af049bf86e644da4dac9b50a4a148c4fc49b593c614a451549af949a14a450049a780a6013c24389a6935719549ee49a78df613724cec5231401264e0fe831486271b9c189498f8e361c3ca01498ba1b61c0c0ee8338930f00648ac91d4930310ec1fd80d508f925f6333840b08810a36329801d112e1664236927908e20a347f5946e8c830064320490387d6240a091c033024525e60628e76801f1efc425800e92eb09340b5497184ba055c17c834e92d7098c18194652aa925a60ac83fd0a0a1c8438a872906464ef4aaa848909e5258e0ae85750a0a1c5419184b72779257637e87308d6f1c2409984dc8b87170c35b844092b30064361872b27a609ac9834957803244a434c90d8929b02fc33d838125ad252600c867b0e0a0f6c2ed96cf2e4208f420d929f025e13824a2c0c92a4124e601a80331d4d0bb665182cb126209c465182130c96177449c82ed1026201c142955d056632b4328866f2ebd0bb61658ca30dbe0b9c176833b175e1b8c37e93df0e5a1e24b9f49399946192c65789ff27c624d613882cb04261b7c32588e311c2236c92c88071022447c87b82852dee332c178835d07de094c0a1937292631b7c1388d2124d20e3c156492980321b2c90b91d89247006437e84fb26ae027409985412c5234e248fc9191fce0e3c7ea4919872a41e2486c3ed0771242606380cb1d45240e01b936291ff04fc08e44a384f249ea24ec4a30d461272448c829241a46bc47385110ebf183c3a9464f84ee0aa22bfc0190afd16d600c80e10aff44a4912872c8ad719d4ad595052b49150e32785fd2789112600c804f248d101e36c8527257a414a014c0290832526421d430b8dee1e1c2a141b78dbe4cba03cc64b1a7d01de205916f2c0101d6371878b256501ce32886e30f121d7a01ec4991ffd00763349734803723c444a96be8033006c9308019003a1b7436c8d46803b007401e93f7003501a63c49660807b00f400d9261132500f600d92612606236c01e806926b625c2034d11f21d65bbc0db4041817e079201ec03d003649844c0403d9a32006c93089870032149c98188db23a606dc8fe951911c6225400d926112fa25d401e898f24ae2544af3898a807b006c93080190a4e474c8fe846312e9007600d92611205006e00e8903003a23fc0db807300ee0104163893500f224241bd82cb285623b4883835704de006c49883872801006e00e8041126a06dc03c890906f650ac476801b00d224e401e80190dba163c378807480f3007403496031271010600e8069127200f400c801b0dba) (q (ReplayFast.packedGroup 6 0x46860f181e7017e156a8cdc0d3010d465e2d7943c9a7b197cb554b0f809e01441974b0da34607b40f380d1010d2c26442856295ff1bc469e49238ce6248a57ac05104be021a574d11d28552b6e242848315a92b2e2358467010d2aee36e86e116e52a9e0db926721ed2a4e2d082d694932d5457182ed180d24b637d96290e5524ae31586232b21248e37c85f32db50ab616582ad2a3e177441388250e664964408833b14911d2e30786a30e96142a16bc2d712462aea30bc23f27c10b5e5848b0f06f60b5c586861715b61b643a888db21d6447c9c0461785ae2c3430b8af50a4e2b6a493d3e1228a44aa30bd5b905ae2c3457f89230c2e2aea491d577154d185e5848b0f06f6249c574892b16122b2c58742d7a2420dcc1ba8abb15260b5c1658b09161e0dec553892d15b61b84b93878b12462ba216bd12106ea2a4c1b98abb05962c24587837b15fe185c57482d715ea2b2cb8a88ed220e2b6c1ab84830a46187c28542d796122c3c890837315760dec1ba8a9315fe185c1088ae884430b5c1104b0b9a7a21ea584c8fd16162bfc3b38b08961723f43c18785161a2c2caef8ae90c522b6a8c5c4850969452637383450e592c260598ada959747348dc942b15962c249038b0a924f249c495c8ed0f364e3456d4927925a47d49528b09154e001c56546178de61dbc47a879f11da441c47884a522920b2c96089e715ea4e641ab8b0d04de185c30f86e3132e2c2c8cb839b07320cf455386fd057e1d140b18895124e24ac8c58387159647fc9ca89ad0da20fd4951519782c62254493892b03e207cc299963f15961a0c8c5c89510ae5b2c15e844308820fac98c514986f61bcc3b788ed0f36441c8d391491152187c3078753161a4fdc549917985960d5a81bc421206d23762b288dd0ea545262918adaa2871b8c3c192aaa28300ac248513fa9624fac23e807b069d44ae1698345062524c61658930a253177c9a151178dc20b2cb9350f984ca09ac1894ee586760c4a770c663125d351e16589d287af17c4b2a4007847e0f5a002c2ff043d000e0048007000a000c6a393c09c2f00cc06591ee994b1e0c14d4a678cc2299a309c6150c2659a2536d2f706bd0a861af876f23a246bc9a8401185a60c3a005c24700221ef4058800b001a0a824bec1592a491ec606187b087af19cca9f83d7017e0e1c158827904ea3f8c018812d2bad1d6e291932c8d530d7c42c83cb12f90d7e479876f11e60d7c8e8437d8df217cc1b2c6e50e590d7e37986ab11e650ac3ad83650aba46e43b3940d0df220a430b865b0cce57841af8523188e32941be83571d790d7e33386f311e650ac3ad83650aba46e43b3940d06be1aa45ce8c5127be08fc0998387065e1c9485a46a98aba23cc8dc942b0ece1d6c1b2940d0df2196caf086f3194a1aa430a850b0aba23cc8dc942b0ece1d6c1b2940d0cce1bcc1be97151d791d6e47988e50a4a4d222fac4bd0ab50d9647991d10bea0d9447986670ede1bcc70b45f58bea0d9447991b917b917d647991cd0bea0d9447991b924fe31c22fac75b06ca23cc53685f526aa5bca536c75b06ca23cc902876e8eb70d9447991b9240e29ac04e436580760d7e1af836514da1d6c3ac88f3237220a43b791d127021bbc32d975d0cdb1b8c2fa92792bc24884395840102be16d21afc35f11e619b2536c36506be23cc039866d8aba46e4a158767281a47343b78c470de62eac8e78c8286b31ac41ac43658a4223cca1588e506ca29b48e6876f23a21a7c30587551c2e19b463a4a6d91e64d521b2c8f326aa23cc8e8852111e623943058365268e1dba1b2c8f32372332447991b917ba29ac3338ee086bf23cc8dc88e506ca29b48e6876f0de60d7c70b8a6b240a2f74770c09d18e1385e2fa96f3240e49fc5cf435f94da0d7c0394a6d91e60d7c472836514da50ac2ae91b90ece503437c84830a4247343b791d10de618542858e172e2a3b82536c55d237250ac3b3940d239a1dbc63a86f30cdb2f848e78ccc86cb511c305941086bf0d7c472938d11e620a49c0876f0de6118c21e942b237215743b3940d0cda3af21afc8e5271a23cca15882906be0d949c0933c86cb15748dc942b0ece19b4a06435f91ca4e341af816311e646e44149381239a1dbc37983650cda4d745cd43659dca0b321afc8f311ca0d7c536938d21f219b48dc837306ca2f72336d42b239a0dcc33650f991e646e4166942b239a1dbc3798ebd1dcb17d493f96e894db0d7c4798a6d285647343b791d10dde1bcc30592e91c2e3b846098bf5239e2e3a770c0731d7b2fcc5c691cf1821385e32d95e10cda475c0398b9d194b25245db466d8b321d1c1b28277173e19b45f04a6d91e646e41af82cd0e8e15743b391d10c16197c333940d00e64ba45358c7104ee0dac336435f91e620a41af88f323a122d6138865f05765904ac545f78a4e102c20395a30c22485211cc2390bee22d20b5c0492ad605aa2e5c5cb225d299e2b0888b0cfd1e8636f82130f425d6c66583932c76203a52fcd2b149f385c1154415882a0ec251dc64526e259c250ecee11d7a16fc77249eb806600dc15d82829313244436c852721be4bbcb45496184c60d3a497c37b230e23b4883879b0ea21a9465249078a7200ea47ec6f728411df63c3877c91f31e1cb604815a29a567a3efc037006a23f449389070dbe) (ReplayFast.packedGroup 6 0x1b4a51ed241088d0d8e1b181770da5111e2098182864f100433e84a527d65d249f8806b00f6030439183272a0e12f40ec8a3d15ee111c7508fb91f8e3dcc79893011f7d111e7a38f2b11821f4491984469abb148c6764447888e0e4476083251e012bde38c84bd1d4207642ab870d0e4619f42528e6528463b147dc8d5d097e4bc44a992f30b660aec16b8eb9279a177c57b852315b93b161ca8f2b07263b447c54a3d8cfa10049f88a3c9d6f1d1c1b18177097d28f62788ecf243113c67658f851e0e28f47a443278cfa10049f893eb094a0c9c27881d11d6e3bdc79b8a3d1ef1188e57e852315c513c638687230e3213c2193c67d0e1a1c8c38c840127e24fac19384f183d6490409982a725e64b148b0915d0c4600bc27944479d8a0c9478243278cfa1c8cba480c108024fc425281d11d42111c19384f09da33b4446044f189e20e547a844f19da223042784ed1806a1f443ea9233057a0aec1ca93311da10c9e33e974900d639940b8816d071a1c34391871908024fc49f5878f28461d0432c8326888f0744ba4806b1cca05c40b6838d1d421c3439187192e92030403d840127e24fac3c794230e8219641938f4b20d2416c81d8f8707d64004712432789721b4c19392f1278a173c21d86230baa111a3dac7b50fa93b3e8c68ecea863247c7e45219a4320e3c7e7542fa5aa0dda3eed47f072a1f7476a54259df61f7475d542386ea1e3a8c6c2bb072a3504785501d85d2407283bcf250fba3ba282ad6671f8513c62788f869fa3415481d907707263f426ead189231a00fa20dc67b2a2a106c10382aa9b97037c0d0932e844309841104d7fa65e18ac0504d5d9afe372c6ae93011ba95066a0c8682a80f190c32382d6844308841135403834e4a62a00c61929954fee2028504a7e705c41bb53dba76a04227fbc24f04923fda9ebcc71081633928c7c645231e5c5a1b2d593277e0d9274fc42b03711a1e74f86869e5b050409d8f2ca7a30fbc1f590ba9ea705040a38f52a79b0b5c2ef8b0085fb0bf413293d0a42f485c31f4241919209029e4c15f0a094f0e06280c91d494f067c481251e994eee37b86790ef54ec67d489791e114eae35c86cf0d9a379274fc0cd1d3d4e861bb81b28ec302b40fc81b48c47188c3b0416b83fa05aa9cac0c700154e1e396914d27794e0e79187dd1dcd082619382e504120aaa9bac06f0afd4dce33c955ea6e31b9c180872ca4df1b8c1ba8814a2d745ac83642f58da61cb417a926e8ae71bdc2b9942081a7034c2bf53638bf6021a2b9c5730cfa1e0c2c2838d25794d7e17d86d28ae715cc38695bc8ae719f42b991272e91106615d94088143106405051d9a25e47641894d2f9a5e533a9adc38f1f7508867f6822106194a8636786cd25414d5e0779694a0eb0ff41d484f2a073054c07b4f29a07228641c990749d9f0e4c1ca8ece9df3096c8ec4ea19d423ca275cceb91a823be29a8c2d906254d2616e8986a0ab41541c783951fc9415682a83911f894d1e2c785911a054c4613495869e9f0cbca828f4e86e3197c1b84f4f961e5dfc0434d2184e23482445c88b0d053cae7a78f2a9eeb1954abc4ea9806a00e40198ea89e67087c9e893109e533dd4794813d1e654cf69f5957a864f081c19382e4a65f10044fe4da3ae3a368c16b52a18202363a430c59b10c13d3e1ca83931e9d3a860a08ea0877f0fbc2d083bf2541407e15d8d40a003407c80053118b3a1b4a80fc24328ee407a800c24f04ae4002983c0370b420fbca4b530187d6389297fd13104314bde028825b010d0efe1df87b28c7718ec15843bf907a0efa96fc03529853dd60a1814102723dd296bce291c4e1b4a8cdc04d23353b4e02880869da33b4c94e8ed0a57b1e3c37b91e2a2933c243ee8ecc9de71b9c1a587308837106c0c146878d0e3bcc0618eb29e573cac7a1401387d6004a7c1c6fd22913dfe808973a9e8f3dfc1c88f829e570e447a347b182761ec2750c14702763caa481c26104ce0c4a087c10f12061f22343c0c9018a3a82342c6870c161a1282bd03f1f920e4482b52b58a4a2372959c8e90dae4e0a956c6752bc10fce02983f3010d4a8e0a8832102694a8614080a8a53f0a0416b4a9385022a4a74fc0c701963a7a94ec04b291d03de07b8134a1c70aec871527d9b2e392a531c6e514c5389602380350f2e1f3c7128504a4f719f43c7526980724b7a933c5bf131940f61618da0a04f1b9c17e86d2a04718dc155501fa046407c12a8247204d407e811901f049640f2811c24904ae094c811526382a640422d3c3a10b4d49862418a6ca4ab00bcabc4d858a761e0c95846199b0a413a309c6130c310f261e48440a3ef19842058525088247dcb4552498cca50c2923cd97076200c2257c485095e5b8291fc2710c9a5ca41ab45b18dca16c2612c785184948f637385990e0e50b2336c6f90cd948962c68e1582b6037c32043ab87563852494c6cf125148861388820a43b0e3c9474d218816198469046c9809a1b2290bc203043d485601a93c89ce3014c1fc8e7080271fd44228012a41f100c9af51fb8b5e45128fcc15d0a09277e16586db13bd45b690e83990276052425945b78b2e16dc05c802b040a4e1a4d6c4e5223a59c220ec41d135a4e541d6973691970f2c465886322d947661038240a3ab0a046a051b18c4a1d728d2c2cb1655))) (q (ReplayFast.packedGroup 6 0x664004401387424fa41e840099d52131400481411ea63cbc6bc8eab1ed23dac69f8945074223443d98f41107a4772004c255098a4f4406684ff09fa1294004804b27ce1e5c3d9839505760e4c00980a91d7e34dc76a8edf1a7e0c646c64009a7a23ec477190bb128a048c3d980490012133c41e902d0d92477412c90128947002c0cc800b0cda06ac25285a71ef619f421987b51d663e8c79888c10fa21f54919884b2a4203043439749085610f42288fbd09463efa3dacfa51d76032c75d87751e71169e336867d001610cc25287b50182032406686872e923ab4757843d08a210ac0758ec90b4e3b1a3dac00b035610cc3da47dd8fc21f8c3e79233276a04723dac4ff09fa12943ee8ead1d9a3ac409d867d01d652d43ea87bf057a3aac7758e251a560fac75287b51dc51f7627f84fd094a1f74417821d1f5120be252882f027619f415e82bb1f663cbc7128d4107d63bc43da8fb0905f03aca5a87d124660aeca6647dd9ee23cb44a287af0f721ecc019867d1f423e2412a93e71f2e497c77787b588a2112a10ec13b01d6087408e4781a4662512336d5df0cd91dd6460922d2a411c3607594b48e030eccac0466d80161d6493d465188aa112a31cc44b27e20282317c65f1abd00a605580288c470724822451f8a9a147a310c73d0c4117fe29192608b871cf48a345b58c924aca001c0c90005159e328866c89e31914b6544bf848a4ea2244c2452a5d00161318004889f15443c0441b961e261a20cc6e926290c7620085b4861319942e141238192048a17ac2690bfd09b63a28fc2840f1d147be41838e8e3a7207ac7dd2291009e20f92a0803f18d4316841b2755002e0c1801f0602567c07a915f0e2a19f4005844b0aaa1144270400b8306007c180959f01ea03cc013802d2d0e457c39087150e4e069c0ce819102be19f476581e50d0e15549f592d7069e081c807831d1bb2366c7058d570276002a0c1c183041319f422341838306007c39384fd0342057c33e8ed101be4ac4b2b843d27063c04043917f06961c9c958837683a312649834183803e19f420087150e42060c21493f1032a155476581e509761314097826d0611060e00f8727030606c400f820902e60744393841920d5082633e8555036205b40b7840108fa0c449f581d9003e074c39384a505ea35e469b8dd91b36355c072820885eb12dc39087290e2a1c9c25f82f506360a9a0e8c7272561007e00f81a109fa007c33e93f1017e19f427e801f27e215540e881e5098a10a4b67441b898a1172184c04f03b6106c22e862d0da50bee35c91b084db18bc31c845c84131ed4a5a401f803e07448a782090df6081c136867d05f6111c22742fba2be12ec373830905f61b4c74a8df52811113e0e8801f04121bec103819d1d9609b40f284b7089e1c7471e871105f62052227d37107020dda136c01f0cfa074410486fb0e320674223826c87ab1d4c36c965084db1e3c3a19613009e03bc8af84bb1ba24d7a104c7410df649bc103d2ed1b71080e38095fa83073c8c833901f1dcd02f637286030e59007e00f81d10cfa100410185550412468c0d8815d01be021c37d8183038602f4228820709c24cbc35d86d11bd218ac3968af504ca082a0c1c1d104060824209855503da13140c1420983a208240e481b0843b48b44a24209803e07441018555087a10048a7867d0362057406f81c52562104c9c18f01010e081c9978d7f091218ac87f917f12925ac4a17912f26a1081e37d8eb70e5a180c4f78208840719f476881b0803f3bdc2aa8ecf0e4619f438c81d101be1c3400f804d0392070c05e8451257a4a8427087410eae080c75c401f9d9e0574200870d01be19f477b85550e461c640e8801f0e86478c3ba91c51b0a3dfc33b81c500de12e41ea8de5040e35fc16c8376840f173c2798111843a0dda00fcecf08021c3406f8ef70aaa1c8c33e871903a21e3c3a087571d72529408891a303da04cc25d812f003e1b4a088c4010cfa1e3c4e680df1d721d0438684130e464d142aa81ef229e138c2528379038a2bdc037818309720f542e7844f02223794517820d04de081c27890ff05762a942b48887220e58cc54d420786f2081c136839b106220bc88390eb2c660b348dc8ac084db191c142880710660e6a103c379070e0aec55286230ace4454a15401f8f1e508c3ab89cd09fa007c1729017040e09b2780c9b513ca291c2938a169def3b3c33e8ed18802037c23e4ecf83a206c2765c1e3098207a2762c6b52c4d07460e880bf03a219f42254ec19eda407483f4eb9880219644fe42098b9e13820e8c18b032a08240e88555087a41ac3eec7dd28493ade37d86bb21de138248cd47f072a350476a41d18cfa0824ba480df1232074451ec91f20ad246651e871d041219f4958974901be01ac0c884a512320d8475b81ea92330ddc173891925123e249b38f4c92330b9c0ec943112323cac9b38f46947b1bec104872d0dce4ac49f9444b81aa5d22101d0751bd2080c22542098cfa0824223c0d5017e5d22104c18b032205cc10443278c5e5a5a104ca3d064e155433e87190e461c3475c806f088e0f5425c844f04121d0c037816d02de399401886d3040e08141364eb9864e155457bc4ff08ca104c8088182947b0c9c2aa8a3c86c71d1c1b142098f1e1d041b0816d02de3994a11900f0412) (q (ReplayFast.packedGroup 6 0x336c36c84830a4e4cec47188e110ba126c1d9873719e6192423b8087160e09c42e18bd1047233e269bcd5d0d0e13fc27e84e31a6e150c088847728aa28cc0434d378d0e357c39384ff0df613f469d84771a6e021a6aec5291ab934de1bb8d3705a608d49184d7988c631a26afcd5f0d0e13fc23189d708ee181c6bd4d5f8d0e13fc6af8d791af719bcb6c4d79949a34fa6afcd5f0d0d34de5f28bc71a6e2f626afc4ff0df613f41bb86e71abe150c2fe82ff0e59357e3738d3b1abe1cb423b8d758696021a6afcd3b1a7f11dc3034d3b950629745198d378c922c4269ac48323d25802692d7452c013296303869c961f46a48d587508e23572c38887192d4d2bde2a694e11fa92ba697e888494cf04cc3ba4a4386f65cb488482a0932702fc83b49878ad65032343c6870e461e3ca1187270eb20dcc1088861800221843b4ccad1932300c56f8b5106f65cb490688f5237247343b49345188d2186000884b10c2309c66b8b0316d20dec24182cb0dc25cb4359920d0de223d4a069345239a3192430c00110c2307457c8b5f06f65cb490688f523721da49a28935a39a316a430c4e30a4624642aa906520f60e541c788609233148c468971506f658041508acf2e5e2d0a468cbf32c025bd48d786f1171a0d7c3b4813306f234ea425c4e319fa30f46758b1916f6148c24186e1107a31dcb00911310f61e8442e96d51a0d1a1e00092d50d0e505442548618ac61e741af484baaee2f845d59577179a55dc9c688db23a645fc5e1960117391a1eb2b92d50002138c31c882f08261a1c6568c99079a323a343c0010d0e0004417884b109f288c04e8bc2909700044178555107a1f741bc96cf017e131400f47dd8fba290c04e8bcc907b29fc04e8be2905f19b46568c99188e300c647840b2e121494b8a850a8cdb19b4343c5270a52335a336c687105e19b41bd8c1c8cdb0dec2418c270cda2fca417c6870db220bc60e8cd718b64e343338d7b22c520be41787dd184d1a1e3438cea905f120c34387dd18ca5c548f847dd8e9a1ed647682a08eeb0e1ca0d4687890633f463b866da8b24e3231ccd1119f632ac61d8ce906f6148c241971505420d7c8f8850b11da1e7463a861f220e158c2aa835703de2f84165934f257d154e975938c8947192416b43f791c624d4b8c43cd8a4a0f341fb88850d461a7c97e444b8a52120c24d885b10ba474c4709601261231b21fbc52522220f362928560863314a4b2d40138a4633a2004c525191d000633e80010802520c0098ca50011004e000801329420c6433e840101c202d41d986250f1e14ecabd89fd1cd201bc0ca81a71b1e04bc95043199bfe02d41d996fd062337fc2cb85990d72128c07a80531bbe294a15bc325274a497a069c04d01a50a6686c80dd26ea2fc20bac4870a2d03f63229198802719f4000840129060384209800921b24bdc009865902ea1b8c3a0853b06e60dd493b974f2af60a44a9d86fb0e4619ec158832f00de137c8c082791bd21b4c43082e5078a03f46e581e282eb1d04098c28f053218fa07ac6fb09fe0c72004c67d00021004a4180090026155405f801fac7207b2004c67d0002007c86c8008803f19f4aef878e8013004c33e80010802520c21e8009039206940d093832df603841498f010df615fc373894d285d002633e80010802520c2aa96fb087a038420086fb001207940ca836103324e0c780857f0dce50ba004c6fb01c210040268008802719f400084012906002e20984c1098a5b3a004c4511d8a15fa000c00b0332002c07a867d0eb21e3c00486c10d9a1b3c0d5800102020c442a9944f0411000600580f50cfa00240d581a509fa10cc27f872725da1c8c05a8039094a0fdc00f844b0d9210f412180011b7634746e98d5b1fd237246de80cb0286004a000c0b502620fbc0ba8001072a359471983191a49000602a83cd00023862098c055016a00e46ba8e8102820ada00fc0090cfa002c219862d0d82130402781ab0b3218dc363859d003e37449f5813126dd140e027812f03b63742251c4010d821ae427f80190e590c46200863708fa18e418840f58016002421981a501ea06642528db31a6a375c10e8d9881eb002407a800b034a02d401c92ed094a0fdc0d58e271d36375c6bb8e83019a37749e88141002503d6005819901e9082636086cd0d8e13840d581ad01264eaa07ac67d00160024a43840526262bd42cb862d0a061ca40d581ad1c7638246f98db31aee5d9c4c940098016069400581ad01ea130400487231fea082407a84c100121ca439184a28b4f0e841f383d08947169c83540f58016066407a44478f72497a07ac0090e52002c0d58ea1035a1c8c2ee85210cfa138c25294130a76111c2ab855508961a1c0f180f509460de433681f514ce2ba43228caf28aa33b2336c7e10fc61f3c919866d064a1f74777466d9d56230475645a785762462223c67d088e0792251cf391d763e943ba8f7a8633012c18c400980160694004400f9182003c3ea40098cda128c26080091fe90f360a081471e85004e02587a300ce20ec42780128003012c75480010f460adc91980a71d8d0ade02583cc8013002c219866d0946130483581ab0856131427f80091dd63dbc86490bd0282012c1f385a704860adc3648d411e4d169e06690e28633050415e8122801310c42158a630356) (ReplayFast.packedGroup 6 0x3a4161801f001655dc25c8527161e118c5cb44b9803e002cabb8bce858703a400f82c32aee002c5e842c5a6961d3430a88ed23a103a60058001003e0376abb8bcc803f03744cb801f0aae12f406e801d001603a45238a4d0a963c0434340e981ba03a434d80dd058a03a2069d20d2269007e06e84b90076066407481a509fe1bec27e86e30f12034c00f81e4897303a406e869b01d2037400591e70cd6187490384b9148e29342a58687947e19b63788ee08cd73c0425c461d801603748f3861d148e293450b8b0f138d187607484b986ee1b9c07a42c589fe1bec27e83770dce0b1206ec0010016326461380e9056603746c2837519fa2da4581837b04e25cb4413920d100e23d494791b9130e33ba06eccd7184e33ec29395df19fa19b41bd87dc801703741b9800a81bb002ca0a80dc8533120c8d940dd8532002c06e82c38cd6586a06ec29908c60a64074869b0532002c074868709fa13fc16180dd25ee225c0d2957703de138c38884bd097218743b4978311e51da68fa8ba88973225c5f284b90a52480c3298a3319ce502c3afd0c521aa40c2388c17109fa468c81e42c3801605c427e84ff01d20a641c08ecb0586466a343c381001518760b889d10c3a1dc43af457f809e12ec262812f248d12e66578c930972312a14cc00b06e6577c074878f00160e0427f86fb09fa05c4ab986bd0532034c765400babbe002a00fc04f0589002e0058997003d0b16162857e803f002c07484ff09fa1c4400f86870aa61d5e16182c5010d154e2a58f0113c6154c4fc468789fa13fc074800b0e22007c1bb82c3058a4044043801d009e152c78081090aa61dd44c141099456042423189ce803f03a4005869b09fa13fc074800b06ee1bec37382c50afe013c3ba899880171a1c00089930e46002c1ba876880171a1c10888d110961a1c4c987570e8203a41ba89190aaa02fc20981310016007a48cc37b000224645af8af918b62e6eb17972c91a3212c0008c1d0a96234404e8b8c90971a1c4c98723042200041ba884a93274b54343c78f0df600043438cad1956300c4f888df191e15340c248df8a4a154a343c6870e231534a7086fb030b121c0c283768d0f00043438a2319d22f0c04e882e8d0f0004343855500021a1c21e852321a606b44c946878a4620bc6888c3b18ea5c548fe43638f0a227a11cc3892835061681b817481d3577c34386fb01d21d1c11c84870a9a06148e094e111be1c4211cc0e90d0e0d8c11c8373173655dc2318b928e971d4c3a58750973755dc5cd8ba497bb1b6c5a64b9baaee2e8cabb8bad13931494587423981d20dcc1b180e90d0e2724abb846304722e5c4e8cb9f271a236c87591f51735272634380e906c655dc4e48bbd02e22744520c527161d27465238fe6939308e4abb84ff09fa18743b88a2b0cde30dc13b838102fa0aa4b3d912d1b2d1dc69c688db21d647d45e0475f94563f9a30ec523161e5bd43788bdc86c703a43438363193a324c30e8373195d187625c917f189512e62928ae30816280445388db23a64c5c7f3436386c603a4343817108c6275c7f3436381d20dcc30e42398ca61bec00e8669139249e411c84b90e320d8a30ec0e902e21a1c30e8a4d1fcd18760b8836f2aee138c30e8d3b1fcd18766ae87370766187436c8d35178d18766ae8ced16fa1b8469a42398cd227247f341118e761bc496c91f481d31a1c4cb868701d2595c088823917fa326caa28c890c3a118c6228667272e502230ed54513ca46b45d283cd813a311211cc23908c60f34621852518910f361e6852517f60dec8e688ed220e1e6c225d23f15ad0f363338c0519220dec3b888ed220e0ddca04827106ae2eb416483452ba508e611c83cd0896154c4f18c43013a2e8a2a9d70906f60a84b8a88ed0a161e6c3af444b88c62f9a1e6c463189108e63338239161e2fec1bd892f239a1a7c355933511d908e62718c0508963242088cc9d192604442318c4a822332bc6038ae30a4a09c432688a711c6170c654927f175d03a6b2b868709fe03a408883cd08c6319c62b8bed0a4e4cec1bd88db172e43ac8dc823918c50f3627f84e308c60f3462e8beb271a0dec46d8b9521d646e462c8239803a08e423b9010879b154c1e68bf48aa7148c225c37b254e0d7a088c0e90d0e112c33384ff09fa154c66c8a17182e2ef430e89d10222334a4e8c37b19b2371c93f8d608c3b2ef449786f124fe33522a9c4ff09fa120c2058a411e02149c614837b2e2a144c30e81118a8604442a9461d82c630a424184ff09fa33c436e861d19ee00744e884bd098a405c36481e48c3b473447688f10de218742e1864b160929068fe8b0f2e2a30a22a9c477010d112e34380e909c6112c39388530aa614a460f837b239a23b488380e90a52307c1bd86fb15f609c41ab8bc5059204cca4e49d1846e225a2a9c4e310a6154c2b08c1f110a1c061bd90eb2399112e3299279021235ec27f84e308ee112c7808606889711dc2a98a2b0c0d0426b0096f52e2a1bc416640e98d0e34dc6bc8d370d0e13fc27e84e31aba118c62f8c79090603a436c938d0e021cda074c48308c611dc63c89d113aa275c63680870db24e343248243089623941ea83b70f3a15a40f981f10f461f1463c8bf706ee2b4c173827114820424074900c9a6f1a1c27f84fd09c634dc67f8a4d1856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86e1c3821b0841224620588909c7748dc5f245fb8dce38ea1d7c2d3062503ee07d83ae846f08dc2fd95a89c771da439748d782a25012003c707255a001a448d7152e0a38121acd70906f6224446b916506b138de19d8ca09c6717747c14e2587ea0f8a10dc21b24e5388636c86d717fd386637a93e12a3a506a1acc3592b850d9e1b39172986f19ccad44a598d8a1cba34bca59070230dc34b8fe6884720440db44218846108434b8030933312044cc430987960c22705c6db2e192f7636c8bdc9c131be4372943690f3102c43c49998dc22662702c37b292647426fad20d11ce25b26f9c1e9062e07924f6c9ed2119379629795669bbf105ca79445d8c5a0f8422e4dd98d8a1cb26e5c6bb0d861cb26bacd752081372683883952095371e9e180c31df536ce3498130802743641bb935d2595002600485290025366e07c84470f853666131832e9b27098c10f4d7faaf65d3c6bcc2690e6100260048caa8b6f49542db4d75a172401c94f8ed6814309e40504d5f8c4e3faca794ca5994a41926aec6fd17510ffe1ff8af49a8f0cbc37e946315ea1af43984d3b9fae4d6c7e54d37acca413a079d5db01e651c267acf5b211e124c24a8f568d973d8485246bfa19a3e7425590c486671afc365833299df17743424cb1890a102ca304ca5a0c2157c7e2401b803650aa650c23f065d0236047808d11592ea6373942c969f1b6436b86db169d128e32684a294c33a4c746855f1bad286632f96730a2527461a29333228a4a6a4ccc2cb2c39264e39f8d46930f5cb416b4185a2360612468cfe52162157c859477585023eda30ec2d3068a4ccc37e966e830b06147fe88d10c3a1dd40c2482f8db25c5a3bac78f02e658fc0da81b30146261c84f963d0ec21aec361877519fa2c1c6348c9d0cc21b6439585dd28a51dd6b40877518162ae46138bfd0de6191c41747758d861aec84d837b27a61cac3ba8157116258824c3cc2919fe33ec45a8b049233191432f939691a318743c78363030a153c0b9933d0366439c3b0929902ae1aec36186410e550d8e1b190d290ff0fd490d48618cc6212e3269396905f1b64a2f461d8c3a06123eec27522791dd656c9545188a199c9104771a20e1e6c91f4769869a35d2388c34d069619aa343c6bb0d861caa335c47708e2021a30ec1731f1915fe0b9851a89731bf419a418586d206121b1cff50abe433a0c2c18506c50f7e8d7835e86c742742ad909f08c61e3a0c2c18506c61e3c9138fdd0abe42621b1d09b0abe3f820c2c18506c6425c7ed814907be32fc6148cd919fe1bcc242837b288a4274843887f03c23c44062923b26f90f7e1ef8c0b097230aa1efc18506c63f6c84f878f0c3a2f449678a611a7d0d8e1b183df022a15fc3c78d3f259e2f3a2bfd337179d0d8e92783630972302a1b1c363177a4b3c99b8a611a7e1e3a1b1c52718fa0dec8f088ed220e1e6c91f9408830b15fc0c28c0b185630a459a8c170de6121498241859fb64a3484f878f06c632fc0c28cfe86c70d8c30e8cc116da121416586db0ea22f4447095b10c7349fc67c461d86f6421c84e910503be07847c892511e2115fe2bf8c290c27305c2938bfc8aff15fc65f8b6b19b233fc379848505960dec35986e1193515fe1b185270aa631f40c2c37b0de606121b1c36316b5154e2938c9c8973305ca8c8bfc87bf4d345e743639962277c66d431194323ca47e742c38cae55e2159c5230906184a11acc2706f633f2104d0c721ae16fc81941858ede23b4883879b030a08244f3923f152108265b5951f16090616b468c2881eb02d41f783e71d0103a60998235065d005e3849634801713f400594a5002e03d429980e881eb0614035806f002e002c1b9837501ea0bec01d87230e4e1e0c163886081eb14ec00b401f8e52522200bc017003e13f400594a50b2e061452389e51472192423189c719ba03d450b41858016061427e94a50411042605a80390226364c0238108841339942ce8e690afe08220c2c4fd001652940d68199034a06ac36686cf0d8e1ae437d8185254202ec6f241858b3a1304281969d0afd005e27e800b294a005c07ac53101d347cc0ca8db8802f002c52c801f06c613f400594a50b3203a426084bd01ea1c8c3938017030a014478094e71c0a39f49338e90830b39941044109827a03ac95c40178016005c2cc84e30a4215844438885220e43ac8fa96ef059903d6005810901ea3c0474941098016005c00f81a5033203d4b3f83792eea1bec35c86990e5a0cec15985990aa6042493a831081d3002c00f84fd0df60b0c07484630d9a513ca5285990b360f7c0c284e081d31c9c00586fb0d9a513c00f81a501d21a6c7e842c38df6002c366944f01eb007c005862d0c4a1ae427f847701ea329200fc01f14b2002a0bace21072a38da00fc00b003e18d42a68174803f002c2cb85990002007c64c8cfb19ea33bc61386d90c92577cb7c8016803f13f400594a50b2e1664000801f2412577ca5085970b32005c3c7940d2dfa1bc43318c2f194230d4682401f89fa002ca52862d0d9a1bec00084e3003e155ca2796e71cca03a40c282099b7239a40d392a0830b04bc7348d8e81d339940d685030411007e3c78639105e155474b400b803e0844005401f80161534a7086fb282a0612005c01f06e6007c0059577174a007c0059577177a) (ReplayFast.packedGroup 6 0x12640738db10b420752120c1010132298439291f3012602d41d9859d055209046e68d5b1b3a374c6e78dbb07da4dec6f887c92812001444782bb2e3a17ba154c6c10d721a6c6bc81b08483040404c8a610e4a47cc77380b5076616742cd800503b626d42af8e691ade36ac744950325424e8c73d41db80aa02d41d985971d0e35c46d68e1f1d220fb424b80e71be25d640eac9e92dad026629d8099021f10cc0d740998d821ae404c8dff118502a634d8d7e813306b47738093016a1b340ed872504824c3c04c8dcd1b3a3b8c6e98d1d07da54846ee9516813302a405a8d731d1236bc04c8d3081531c9431b86cf0b3216741a7836d06ee0b9c1a282ff28f649740ea80b50072380476387a32466043c05481231b3d043e05a83b31a3e228468b8d2d021e34ca120c0551b76032c68e41db9dce024c36086cd0b2e166435c872b244635dc713826b2ec24b4c987932108c611240898da9055e3b1c70086c10d721cac135862d0b32167474b855b0ef609041c28ddb06ee0b9c17992de8133125c04c41019dce024c1b081011d5606c415482fb0f121ae405a83b30d8218b431b8d79248639a49508df703b60aaa154c0db23e6015405a83b30b3235847808e692542363c0a88df70c824e44154812f07c10aa605a80391c023b1c701849322b5040621981af02021d6470d410185520402187c69b058d04060808dae8553024c219830f0e4a0d8402a8ee7016a00e415480e129423bac34d913b24ba28dc763843886c33c1c05a42a98d9a024c21981af061e4c3c31686370d9e16642ce82a9069f1ddc3c784630ab6140c6d4430f8d821b342cb85990d721cac911826b25a64c3c9908463089236a474b80930d8218b49ff855a85530db41bb834528f60aa20bbc0b5076618942ce82632649024e3678093069e391c534808104ca05dcad78191061d05de1a78e4714d201bc35c86c10e5e16043c580930d9e43e40bb8361012a0ddc0dc4361869e391c53486b90d821cbc2c0825f048615740898da91b060f847638360869f1b0435c834f1bfe4a5c3c68d7e869f0d3c0498637013618b42cc859d02ae56bc1a2947b05550d3e794878d2e9e0d3a1b0cee710e10d3e29b8f290e4a1e2c77380b50766024c2ae85970b3216741b081b9069e0ddc1a282ff28f6368c92e8e73016a00e40898da907c2380407a843886c33ca439285770a6e3b9c049855d016a00e436086cd0d8e165c2cc859d0d7202540898da907c2380407a8d9506c2098c79994e905ce51ec9c887a31d0a1f146b789f51b210d8604980951b520f8407a819519e90d3e1b0834e812702d41d986c10c6a189435c809308f61cbc2bb85812ed2395a23dc0b5076618d43128f290b0210ec79485770126069c72b447986025a1a049c6c10c6e1b3c35c80930e5e391c534878b0b0243e48e193a0820302d474494bb1ae5024e360862d0c6e165c2cc86b902020d341a580930362160439592231bfe4b4c921847882033b9c05a855d00721b042cb86250b32167435c948d012606c42b685390b021cac9118dff04d64b4c234847b055e112470081131b2a37cc0268db728f6358cafb8e8c81271b0431686370d723ca43c68d7902020f840498da91afb37dc15541019e521e3436086b90b0235e439286cd0d9e35f40808df71e56076e316863703b60aa2795cf290e4a1b34367878d0b0235f40808df70d821ae46bc862d204535f607a8e010aba02d41d9859d0b3639a4018804f00a24e446be4f298d82165c2cc86b90e56488c23992d29d8f3b1c05a4d7d822635f44384f119b8205247274d599bc6208c6fe4cf5822602d41d98e5d1ad2378c6c58cf504a23562783cdcd1ab652ec6ce4f05816a393c9298d689c3702d4a6c8e8c9ac702d46ed8e1b297a358a6bed1391af921c605a8039087247bc6e68dcf10e23bde249924c869f0dbc0bb806f00da0d3a1b0c6c10d9e05dc1b091669dd71b043638051052a37dc9d54ee7a9a2537a771c0b5076652a2770c58b0e5648943974d7d9b9a04fc6be4d838092011c6c14df1a97e0954126949529d237c26edc24d048e376a76ac3f12a6936f6b7e976705ad361e6c38dbd027a35f26c3c13b028e361a768c7091752132c86e4ecf8e064372765c653084e18fa764c4d326ad1d7606f913a8a5714ac3ae4ec787ce0fb473d4ddfac3e377a75cc2652caa08924acc0010ae524b637d84d91d72136c029892d12b13b16125929c9d7f077c51e45cf84ae094480243f38b9e43bc1f9915729ee382275cc6b50d76136a755c0b51ae236b4a5d8e869af355446bc80d888a3035422842178502085a228c4511d553abe75795a89d6f13fc27e80869d6717cc5314eaf8bf24d8a756cead1e6a05147ec4ead829205047ac47759d6a1dd47dd4eab87ea11f2754d43d04ca195c90b477f8ab24af43bf4ea18426192c1444e9d8ab64272445c2bb0c8e222a6a5c6f51a95222e445856486cf1b4423f83cb0dea21948ba836696134bf45844e9b84e21cfcae445678f1219a42b34b0b961647f2300c6e50c024b6a50cc48514313a569ae8bb690f3121443c4e838dea2f7a44dc89b233d16de37285b69d0319941e588572416111484891729cfb02cc6254e3da66e506c271960a8c631bcc1bd9615133223b2088c591022110861bd9116843718c431e8387043656641c392730841)) (q (ReplayFast.packedGroup 6 0x13360028ea88993001446b447b800a36ca22ec005204d11560028d5c883700143ee43e1800a2ea21dfc00528e103ce00280f28263001409843ab800a4e1a1c2c00526910db6002881486d700144c74361800a106a1a7c00512c50cde0028d1486470014ae5409f800a027a04bc005012d0a46002829081ff001407f431b800a172218cc00527790c4e002832285f7001426642f3800a2952157c005066d0aae002914c855300148ac4241800a132211bc0050c7d076e00286d283ab1bec2fd41d1a3fa440c8e641c5985a47f20d6c3a107a105de447886a82eb0b4c19a416ba7be0b32089c6bd14b1042675c821e8203118c6af40f58a4634d2074c0a31b8d02d61c380e8802f04cc00b40a98de63a0a04dc31b12e1026633a8236812b254c82a4093a89e0eaa02ac6f50b8d009e3269220803f00dc0b5401981c210047514005816a0ecc31a8625003210ec00c862501321d94013805100aa026c39387230202014c07a80050b12013c038818923e647e478084a51b5a042471a401980aa009c00286cf0b2e067c00c872729ce06947f691db003d006600c8e6080ab001405a83b3012636e40d0819b00a9024e00281a5033e0156013804f016a393c6b486ad1b15009e01380050c4a02d41d986351a92015404d8723004e026404986cf1fda02d42cb88a51ca64a0c04a94ad1ad1024e02a80990125015604c8625004e1d9400280df016a0ecc02a80a90226391c2f68403241e27f4734819b03124a840e292bc822702a440b8005004e399405a83b30c5a18dc6dc8e69033639bc6be92a08153001436086b90e5638543974055804e001436086b90af23b82013c00501be1b0431b86b90b06009c0ae8401033e068c02a831d25ee1a6cba4862329b5015602a8005033e02642ce86cf1fda165c0d18225004e026c39181da8137026473040558132024c013c005016a06340cf81a300aa009c1578e891ae639fc6d78145092e039c9f640278d821b1c0134099800a02d41d986350c4a068493840558d8218d431b859d2502363c9508e311cda071c22e40278396071c9d54019834a00163678019004e0264b318019004e0264002968700a9025605a8de30b42397202ad4e70d9e5284189801fa506251a002c0190c4a01543b280050152007c01380e10d365d24360960f2eed015602a80990032064c0d4809514ae026c6e841018202095c1258df8820338e41248e068137009c00c8099052e040204ac055000a457c0138099273a43846c19393003e1c8c92e8d87003206a46e08193016a39746948da707de048a02ac005003e1c8c04c8027003202d41d994a100aa36e40d980950226361c9ce90e124ba360c05a8d691bc639740e88e5280ab14ec04c8027000a007c39180190866370434d80a906d606bc0b1809b00aa528494186cf062602d42cb957b1ad238b46f18e5d0b9e34a412d839107de16849fc8d5916e22d9418c8b36820314046e040a9800a161400f4099800a0064049c7271cc1009e002801f00321c9cb36401f9cc2006600f8019000a002c05a83b30d821ae46dc80e11bfe009c396869b0b0a4fbc163402788024f242399550803f009c002800b003e2c92013c0050032100400f800b0dfe14140a980b5076636e40ca8e692541007e00286c10d72009c2c2801f0e5a069ca608092803f00142c2801e804f00142c280190b3602d41d986350b2e1894749881d1cd206542ae859b0b3a009c027803101c6375c05a805522a635da013c62d0c6e490c950401983560062005c4fb0015006600286c10d7200642be8401001602646ff872d0d3610cca4181990dfe14140a98026813300142be800b01324fbc2d140998202001404c81ad0e46006405a83b30b2e05d46d14099835a066408080050afa002c20080a90f0a194404c40a9835a0664200857d01520262080c019291102a62be84550a62156a04dc141028e359204cc6c10d8e141437f81532755024e05a83b30b2e36f200cc0050afa100400593c8800b024c0028e4714d217b49f5825f1bfe18dcb58400581260014a60801903220264054800502ae0064ad783450b321674a3d809b0c5a18dc6ff82aa813300140c98019803202d41d986350c4a10ec00c8005034e0264049800529821c94054c0b50b2e37047278e531bc63974249855f29d9026600c8625000a069c3b280db23e6055c04986c10d721cac9118a6104d6190473884491ad628147808de6803300140d581a92982006439280a8803300140d494c10356055c36086b90e56488c6ff8019013102a640b81da813302d401c8e4f1b4e3c446948de31c2237f41f682810092414a002c099000a02a40dc81010e4a05dc0028099020202a404a8da907c23b1c3928cf48203026400280a90132298400281b9012a0752054c625016a0ecc31a81950875026608080990d821ae4054410181321c940808005032e02d41d9859702ee368a0edce11016a165c6948de315263972080c0990d821ae4054810083ab35a478280e51b150406002809903321c940bb81971c22015405a8e4f1ad234a46f18e5d092e0efa04cc00503323982002c0990366040404c8a610e4a3b9c05a83b30b2e16741208789000a5d3c0ea8dcd1ab636747718dd31b765c741f680e71f6a27a416b82b90f51075605a83b30b2e01540ed855f271235bc6d58e8b1bd6) (q (ReplayFast.packedGroup 6 0x2046c6902503fa0124135906d0486116c71488711f1204ec11587f50ffa1e5c3eb83f107de5374831905912d23d32438cecd048601f404280811b1a098c801902503fa06247e4888d1e12073c7d488710f662512446c0c9204a022452780b090e31fe411545b382925ad20c4c2630b6606f40c4818b1e123b3430c8d408b673ea4827819d03423d34766808b20d616347c481cb1e12030c2d9481d801647e22c6c1c720d5116e22d858d20c605240fd8fc8902f12ec18c481583a641aa22dc45b20c616362b8906a88b707ec7e4855d0a6e116c7c484e30b1a074c0ee93b08fbb100c57a47a9885e416222dc1fb0a6e116a3c5c08504860f741cf926888b73f2483585710f16418c22d90588f1741ac7e4813b20ce15742b8906309261e2c78480c503ea1f94437924c8f1741ac2b890631f9204640eb8fa90f163b340f093c1034e34da22dc45b085e3b3222dd0670abe05243c5845b1f511e2e83381490abe03240fa87e30f1641643f087cf01161ea47c480eb2a224f64252905d0f5b113431347a9829207d43f087b903ba02c4784478b87da124ca2047618ec241ac76690630292419c2af845b819207d43f1923303ae116c7844761832a413a383c1d9080215c4282800b1a6d1b4e0058c008d9b017c0fa45b7a25e08048b0952a8b67446405845138a6e1632256c2ab2aaa16ca254c0e50932042a253c64d26064bd41424455809e4a2a1e6c4ad094e3e6207dd0c109523e5a034c06917fa09dcac28ba480d32e940348c99079a2d3416980fb0bba11541c58345259e45ec2b9445581f617740348c9908aa32542ef85b688ab01a407d85dd079a2d347c1878f1932327432f95452302083456c827105761db493640fb879a2d34169806919321b9c4f286fd068a144c3a182f307163b3cb0682a92156188c3c18c9b2c32322407d849108aa0ea44b688e90a42392c64a4513993a01a464c851305762b62289c0691932197caa2803f11761db456c406980d232743c285128c0b3e0c9a693370c0a505a289c51300d301a456c884b0cce118c6224069879a2d340348c9a8b6f4f7c64b4513993a23245d243cd879a4b5464d954527c6236c5d2911f079a232464e972d15b10f3617395450a2632742db83cd06f6326c5ee91bb2a8d16de289878f079b1e242898c9d06f655144f28c990b6e45e4a1d920d174a23d48c486f318fa0844644840b0799144e6c2954519364f8c64d96191912115646d86a1193a0e34289887719322b6413884548a27144c2dbc27115b1144e2db8c4508161d241a895450e9e238c46d85c323a6325c5d287071fa64f7c3508c9d0e86577c4648c7d2ab61214b7083ad0a2614841f0816306ee1d8490746a1a23e43acb7745b7aa8a2e94a3e8c9d06f646ec0038c9688ab1a9436b8c9508aa31142db8807112a195c56c82bb1436083467793c48b6f141caa2882711c60d5c3a98ba506f651f492744558dae32545ee86a10e7e5514330840b0f5a50ec64e838d2bbe1d0c37b8c7d174a4b1c22a8367192d154e5fe8483182d08d62aa854100f215342ab82350aa61b346328c9908160dec9a58cfb0b6e4fdc5b446cd86f65a04a1588ed220e1b3464a944719e24fdc4c38b648d9b5a041bd942b11e2163c369878b0dba1b34b5e8ad88f17190c2c7837b285623b488396810f164fdc5a0972d15911e2e1bd942b11da469c47888950e7e102c45696bd04de2b64241878b06ab0d54289478b89060444552835316011b4e1bd942b11da1e6cb4086d32e2e0deca1588ed0da6190c2c791a711e2225439f8c67081622b41378c9b0906144c1aa811119ee0d4c5e746d38dae1b7464d45538aae15042a6855500f208d466b8cd306f650ac476879b0aa6336436b97168aa715042a6807919ae0deca1588ed220e4fdc3694235846a335c1bd942b11da441c3cd85530da72d6cb968af28aa7335c644882f27ee336211ac55327ee5a0411a837b0da63114a238c668da70deca1588f1112a102c36986b916091b4e1bd934b004e2b6211ac35118ca08d467d840b269632622a9c3510aa6319411a8b690b6f2e6c5814553ad02154c5a08a9108160dec13886472735154e165837b0c3650ac47788ed220e5cb42b58ad915fe2c0203cc5410aaa15342ab8cdb17a21b4c2a9899718d233f43308b6d08164b542db8cf3160e1cfc13882bb00f116de6348cfd0cc21b8c2058835160e09c415d8647258e33e474d8801117616da3bdc647057618e640388950b6d154e2ab85410da62db42a6855519b633fc2a98cff17a231a466d863919fa191466e8c9c8c73336c6348b070c9a09c499188e30b8618e2369c5410aae1b3e5338bd08d9b102c62240d9a09e561c06c8f15056e3b6a2c0c4fb03f61602363c13328351b06243903723291ae632f91848ca317ec352835680eb0dcc03a464183a6506a31fc525111918de32f8635857618b6323876d237918960b997328c470b4c99b8f8321564fea2fdc485239213942919369093d17b61968ec88b9f1bcc8c9848521f9172633088ae8b8f578c16645b79436083420c45a3827e03944608495277116769b48f6c8b3745c46a545998d7a0cc2257c3cb095d165e0b895f08b1342c485484971ec9160e1bd8b848b03150446786d10e1204cc1c3969d1bd208ec19c45038e8219542db4005800a3b42280c0051d95) (ReplayFast.packedGroup 6 0x282c2df85c10ebe164447b8739009a03a4035804300e211f44e194850cfa4a4421f807d1412222c063824705821924b6f827f11c51156035807105370a6c44f847c88631d2425286ff086258644da443180a6013c35f4023949a008c5418431140211544578a1488ab28042188a4d114a28cc0118a830a4a01440378071115a115452e930911b6474cb0089d7236e118c3044455949a229451980231506149421888ad0bba280436c8053218a013c7ce8051206201340748455219a214c39488170bfa41f42e08a7f027a4e548c84455949a229451980231506149421888ad00d601c427184550bfa155423e48ad80a60144a9b875f14e510c646088c312de008c5418a4d14fe10ac3228a012822238c4568895264e10c42ee96c914e5230e52688a51466008c54185250db622b42188a73118229fc215968b0c8a197447188950cfe177425d48c1915a230421584ba918317f44564431885610c475948ad949a229451980231506149452e86492612238c46d889523a62804b0089d708c629fc9578816851704f41454023914a28cc526899d0a76008c03786eb25ba250c10f896f14ba084c80d48a5915a118c4528a7e915f139429486ff219922b6035807108fa194c20b8531149a595c0b98a150a56280437f921315052296035806f058e250c15d807c91435464511488f950628044eb8cdd146505d6028804f02e922360d5912a9117014c98490c5141248bc529487185b6459a31fd64323ea18fc4d1481d99ba01a2382c7870e09205e029805113ae29cc40ac673263d1fb63b688bb12a11f4e53f8a83146624fc50047c7803a29aa3d4c04d009e07ecb61477f80a6013ca9447618df24ab2383c00b10691c160598a0082eb0d140ba44b9868a12e2366c05300a219a4a9f46c98cce212a348d2eb0ea512ee32b8a62837306d4b5281b8880b1c1433995e1268a10148db825f09765ab40a9869089774d1420291b704be1c1433995e109761a462328086897712ec935458d8d2208da185c30b0b1919de37382d903b5185e02680530ced17b61388df506ad178627387968b1b0e343bf45758ab22e2a263d4570d8a460a23dc6e12b6d11e62a7954888b7198444544578cba588c8de441f904e23c49c04097812e107a1d0c67907065b9a1bec3890c2d0abe05580a0845716bc4f7845c824b03bc09a84c7102d03a60748f15009e3bbc0ce8eed034a3c8c7928071024a125478f8575103903a678a80e91e1a355c77d82af045611e477642afa78603340ca807d2aa210a423d967e8457013c77780e5006a04ec092936902360b9c3ea804f1dde04e40748f0d00a63c740288eff00463b14793822b0e52091478f8efd092e115a115c0511dfe014c78e804f1dde04e47628f2701d23c3426791ef07d208aa074c04f1dde0df41d080e926ce3bb2074c45b1d4a00cc1be80531e3a00942c680e90bc20fac1f38f271e364efca988efd0b3e0aba2f0c37d00a2013c77f8eef027a0a2c0758ef103223c522c6c19d1e29116e0d38f1488af549c78d43a185ce008c03796871dda0ba410f8efc86fb014c78e804f1dde12ac78f807100da12947178f24855f014477f81fd009e3bbc1578eed2d0e0b9ca7c87ed0fea1782157c2e926cd0a2e1248a7a84571ca478f41e18016449a0c4c0492585026e3ec87cf10ea1f8436684f680fb026c784822b03123f2403e8ecd0f02078203ec09b1e120abc252807d20c60a2c7c4906b09564174a78905903c220ec21993b720ce0e7c249890c855f0abc3ec887500fa418c0c48fc905163e2409d842f0866416483383ed0abe13da157c28b1f1206247e488c10e1a223c7a641e18fa2078214ec29d05460aba0f0c1891f920a2c7c4809b1e1209ac115407d8312026c784807d0d92057c51e809b1e120784835428b81363c240ee906a8137026c7d4845701363ea414588151f110a2e145809b1f5206247e480af023207ac51e815f0e0d0a2e04d8fa903123f243b0906b03b2066469b409b83123f2469587bd0fa6026c1358f88813721c414583a10312058c05781e9147a17b40778e2901364a8c265947503b50a2e1d081891f9234ac3de87c71e9a0504aec82e7051628f418bc1512a350a2e0c48fc91a563d340a087bd0f8e576417383a100fa0cac18b903f0516400c8aa837d225d0e8605782a703123f2469587bd0fa62234135c13b26fd062683581cb039a0a9c028807d202e06242c68f890802418c25583f520b906262c68f8920d607047d480eb0312418c47f87d50f7e1f443e281cb1e12497c1d08ecc831341ac0e681cb02ba01f406f84011da60a9a03ec18904d601f47d4845783b241aa0c4c07d1f52062c827407d80fa116c9f7800b209d01f603e833b08ae3e242c6818888af01f4831833b08ae3f243d492330f8a2514766843320ce4deca018f4c8f5301f407587a888af03ac22b87a98fa2354a22bd2330f8a0e8476683251e12072c83543a18346066c833937b1e9909ae03e833b1479062675f906a80fb40fc1358189010a116c03e8d7b27e101f681f826304d60624217916b20b21ea4836807d010a02046c69025087a228482e83a125ce115a450c07d08b6118c89d906a911f063c7d447a9a0da0fbc3d44189831240fa446cf8910e3077c835422b9f52075c835418983123f2476680c904c6400c01b807d010a)))) (q (q (ReplayFast.packedGroup 6 0x22543339185127a245ca8c892080db14d4012406b8046013402781e5004a161c2c58053009e433cb9890c6807b0094011803d008707ecb5c403d804a1184012856d0ae215e42bb803d00460084026804f13822714a8c81e3139e0de4b6992dd0ec6010a01ec0250046013402781fb2b99009601e853b004a00f4035932912e501ae010803b132218dc4824051a23a1daa012c387007a00940358071132e11f201ec02300420134027803d148e01440748a6b0cc61bc43b588f30f3a0e1c44e81e32c7a07bc4da856480a3265401ec03d004203ec036805100de1b6c16580fd1319014601e80fb128e008407d898500da008c36d8973131a198c378805112ee2724a2f89830c1e14c48a7943512fd0146028894c80db01ac0298071003a023403640fb807a1bf40ba80fb0316252a07dc6db0dfa03a40ba81fd00421d9c0298051009a013c0c5854b134a09fc1bc889d22ce137416482a713420444bbb83cd01f509fe8dc88ed0f364e344cf41fd859a062e1bf887082eb03a401e8023004201bc0ba8a3f13be237c50588d3144105d6010803d01d201bc16586db01f901be037866d12c903f6378969281d301ac029805100e254fc00e808d8ce611f2037c95b0a52255201ec175007901b60298051263d00f64ca803d00421d844b9890510c2263201ed30d0047023407480fd004200f403689a50a96008c290805300a201bc01d86e3136220d432f957b1216062c15d8647194a1a0c4b98453117654fc4d440fd811a008c2908659139903a6046803d00d601c414d408d804600f4046817b1e010236036803d0046496c4dc406d81fa00841bd803d02c601ac029805100e2023490688f500da11f48dc881514ca18dc499406d80da03a207ed3f701d300841bd803d02c603a407e8925187201a207ec02102c6008c074837b00a6014429280fd004e196c331931f02e6288207ec173124103a61bd8053127a22cc31b920d14ee23d48dc87c6807b14d401e802300a6013c07480fd2a52283207ec0fd0a4e1dfc4ee40fd80a6013ca9487a9140503a60b8803d0f5200840b1846101d100f60b180210a8a05cc0b8854101fa00f4074c1fd06f6590c51580e9139d07f64d18cb1133503f60ec85771256306a074c8792c29023696088b31201010e4cd894f121e0ab44e5403d9342590c50640238046010c29f80230086058c010803d0a8a05c42a089c51346280c1bd972301d100f601180430ada15dc2a281d902e21504010803d00420dec85a404382e205cc0118163004209fc160804303fa268a021c043137203f431f89b1059a1b344b9404386f60d641af8043235e28342aa808c8583285c4d28359148d09fe13f802300d601c42aa829b80da11f213fc023004207640b98767004a156a036c03b033201ca012c4630049008e011818d00da06fc859406d804205cc0b8837900a601441bd89731346353c8bb803d93362af44d0402382c60084029804f2b2a05cc0b883790046152c4d184d913421bcc24288b7288a29b432f899b134a11a44d84023ab2a05cc0b1803d0a760de40108053009e01b413f857d09b2010c011406d870e260a01ed59506f200f403641fdac8628aa046d70b011900f690688f5004207f48dc8a212856434c01e8a2283fb483447a8829235e5c42036d59506f200840358051009a013c03780e900da09fc0fe902f1f363c847f8813b272a0c3c83241fd8dd64b748ed805300a20134027806f205e3e6c79090c31fe2406409d80c5006e07f49ca950120ca434434c957a84ff0de41ac8a470bfe27e2074c8b3124101b603690d2811b0d644e7406d8042014c027858509b2010c459891a80871bcc985402386b22832010c0210e0a008c4a1808d0042008c03680430f122a0c23189d7149a193434884e3111e14c44d380e8811b008401180430f1226bc5414043804601b45268a7f0cba010c54193f70a7619644b789cd137a250c32382bb004a1a0c1bc965f1179010e0118a7f0cba191414d804314ba09fc95740438c8a1ce432e8591004623ec02980510086013425d8a01085e10ac2949211143a238c472808d112a1e74341867f0ac224242f185e509da1c5a14dc02314fe19142ee867f04ff22f43cd9211140101b6035805300e229cc40b801d087a11f201ec05300a21a542eb402380421e1c3c2806b00e211f430b87770049008601196c100410096028804d00de55ec1534021804601b4010802500e2280413f85392da64b744b78117078a29748ed89430426241c4a1806b00de29fc16382bb1ff600f479d41758dfa05d213fc02304fe11cc23089d70a7e1f4a13fca831402008c3d48a330a4e14dc86940e9940229340298a150dfe0f2c27290be804701ac038802301d209fc23e85310a7610ac39b889f0ce21bfc8b4897705360b0450b8a391a3601a2160c2c112f6346c42984e514110b0602989e31442280c4e284e51a9909fe2ac861681d30f4c074806b00e211f413f829ba2d2265213fc06b00e200ec23e40e980d601c414d867101d228fc0358071140a0f4c23e89c704fe138c8f38855058109fe02980e9140a19c451f83d3138e0f2c86286f5218e09fc2ee830908160b062a88a1684ff014c8608743004201a437b87330d0e125418c8f6a81d319c421884550dfe277429490cd09da1bdc1e98053218a43341f480512062) (q (ReplayFast.packedGroup 6 0x22ec11385dd0bbe56fa113c6432d962b4c957800716290366376870501b22df4113853516d9089e06c8a9904e21bb411786430b1e1cf415a86ed0e0a03645be822f1532089c8d286ab0b3e2aec04e8b59000e2ddc92b88bf10ba21942fd42278dda14d45b68b2b04e2190c241859f1576163c39e8227056b2d1c20596010cc245ba113c09d000e2d645bb95b1117e495a06cc6ed045e1c142cf8abb01b22c6c1658535160e2abc321858f03fe22ecad08ad3000e2c542ef95f483ff120c39e91d30fd25804569809d000e2bc437a8b1481b30b2c376822f0c860d44241859f1576084c53a87a112625d6c40288090bce17a419e884310ba20443ce910121ee0bc424c8497044e036406081ff0ac6292a113c5370166303a06cc59f044e0364890878e844f0ddc29d8227056a00049f742b5a0be48d480a4227844e0b1c7ff422f8e0a167c55d8b7b163248ac6888a7d14f20b2c32582710f4208bc14288051012210c408879d0a6a43dc1788cfd092e12642b1422f926209c416584830b1e1cf415a82b90e262a9c0db83b7076a204c40781ff100e447c3f481071d420d74360851102ca1ecc3fc822f0f291c4e15c82b51262192c1c7833d2a3e07fc41383b718fd1c162cf8abb0c92149c3aa88e3100e1c145bd8b1924560b2c1388d191a861c461c782848e0b149c1a8874906ee1c1429b80b3213d1c1629383510b3e2aec324875511c221743a4837709061e3c84f80d905762c1c5888ad3017e3c5415b84331db503662cf807d01b248d413482672016428c2d0849b09c61cca37fc5270dfe568c1658b468dff570420346ed8dda167c52446edaaee2eba375c1710d2d1b3620784110f211a6634c8cae8b7b095c16587a30f2e1e4c3fa822f845e1eaa0ffc2710596084c32584830dbe1e9c3cb87b30fea1b0408286cd0512201440088431326447c1ae8167045e16a40ff83b50f2108be2de822e8d9b144405346c184e20b2c109864b0dbe287c83c8167014d144604584110a211afe29188a88d334ca45244691946a340a288c48304e20b2c50f835d104e20a492c91af21ee12642884179890e05e401046778a4a1d2a339c527281d19c624085910dea232a336c6b50e2519aeb0094d32b4118fe9ef87251941185e874835e8c0b001c04e8cb28bcb02745f745e384b23662253c5332cf1112e4328d4a87ef05cc2c5438582e6234a199c65f0fd90cbe13884a685470e1c37e832f03c6518c19982a30709001630b8bfb0bca32440028c9315ae24642258c8e871317940028c931922185c5fd837b13ce2e8c47685e323a100162f283f70c2e0ddc5d1863f0dee0fdc3028c8f15ae2564373874305a60d144ae838921b60df419885dd000a32341148c7b0cba226c9fe463f8f0a18fa302c60511f2324a302c5e5192211cc647861717f6197c4258ad68bcb185c5fd8d8519260dec1fb837516962b5ca8f920d11ea46e46468567191e361464986170c6e2fea1fbcad707ee32442f2860519261e0c95446058c2e2fec3028637191d18161fb807319210fde1fb8473191e185c5fd8ad71232324c47c83f787ee2b5a225c44b11da185c5fd837b2372323493f8ba287ef1814647844b11da185c5fd866b11b6447c1fb96ef19250fde3c283f68cd7185c5fd88e919160a6c64986c908c6310a225c61717f6441c3cd88e919160a6c649837b0895181630b8bfb0c8a181445e879b10064f8c5a58ad704e2286c106933317451816335861717f619141bd8605192519ae33582bb15ad19ae322867d0e925684621830b0f1e19c22f2c5370cd6324c2f2866d0c2e2fec1bd8671a11a0e1c5d145e58cd6324c290861717f601cc64885e517461d4c46d85e30eda2b5a336c66b0a761e3a335c5212286324431f8785191e25b432288e3112a181656b82bb2b4215d462143f78536322c8f3861717f627841fb8b4b17460bcc30284b7266d18fe4648ba28c2f09dcac28ba28c131a9434f94388c0f19848c245e59922193456b45e38cc6199c64680071885047e09d9239023d10161ed84048baf054c1e645c1841a286a2dfc2bb2b410aae15595748b6305249ac4021804219da2c0c0210b01162e01086c08033008400c41d5804207522bec0211d5d15b60108eb68ab30084b42454b80421c4229cc0210ed1061601081848a3f008433544e980421d5a23ec0211a7d02560108094870b00841c24469804249f222ac0210b61114e0108aca887f00844584431804224a21e6c0211aa90f16010894886ff0084503431d80420c72187c02112ad0bd601082f48613008430342d9804240da160c021202d0ab6010851e813b008404e429b8042309213fc0211fc509b6010826c84fb00847c642078042081a0fec02104f9062e01086ec82ff008479e417580423a9a07ec02129f503ee01082d881d300840bf408d804239da043c0211c6101c60108de880df00846e2406d80423682035c0211171014e0108d9680630084018404f8042021a026c4e903e2158a021c65f283100f609d81491f31009632192ae80472ba42b04021804a008c0218023004a00f4029806d141a2774010804d009e15e429f81e30a8a280c1bc89c30cce511a029c0250a820134012802300a6013c26c858703c900f6035806d004a14fc0108473007a27c44508a76807b01ac03680250a7e008401e92a511e2) (ReplayFast.packedGroup 6 0x1660958e450456016413182311c1e0ba61fd80e1089108c6115805904c604ac722831f1c7e0fec3f783931b7d01662ca859100c637ec11687f7226204ac722822b02a20164726858f1bc2122411883f11cb60234707842f0502349a118c5950b22018c6fd822d0b1e08ac11887ff11561ff46b38035025639140a8804900ae1e94060843f048b17ac72d42318456018c6fd85950b22163c077915f2aaa0b9c6f08245275d04ae11580631bf604ac6b380ef06520914aaa8de08257016472683ed00c637ec2ca8591025621043fe82308457018c6fd80591c9a16542c88e2b049208b43fb883b0456359c1748e4507da04aa174ce2b00c637ec12485950b2208b43fb91310456359c10c8de1267e016472687ff11560a548cb8e5a843316542c782e9043108ae02c8e4d1c5616542c880631bf6092411687ff11560a5472d8d13065239148af801180221bf411543298b2a16440318dfb045a1fdc41d87f50092016472680570b26163c01c83ed0f2e0ef42498e51033e06a46df80c91a4d0a562c8858f04ae0fc42f54063864238ac19480591c9a015c2c8858f00c6396c12b83f10bd622ac40f833f05ce457c6b382e911b23782095c5930b1e125c1de4063865638fc1908e2b07b2018c095808c80c7018c1908e2b065a0ca402b8d130b2a163c14a81db07c216b48af8de11ace0ba410c913110320cfa14ac32d0652344c35d8295098639241fc85cc852b097c20187ef1b7e031414a8d448987016472683e90096018c1908e2b00ae16542c784c31c8a47ec0088de122be00dc6b387a305d24bfa261c0591c9a0fa402580570b26163c01c8e4100ce206c41683bd092e0cfc73a8d6680c70c84715824f1bc2094c707832911b20534046405980b2018c2618dfb064238ac99f824f2a0a3782261c0630492092c1dbce2b0e52396a031c0591ace00d40a980570b2a16440318dfb009208b43fa87e1076e36fc09984c31a8a03143cb83e50a0a157402b9644898704cc1db8059039e054c0d9849f88024f3a1dbc5950b22018c6fd822d0fee012402c8d67006a164c0dd8da501ce0edc3c9406386420cac7158e3f02a60e3c03143d9871e383a0a2c25b00d904962628e490096015c03083eb0985018e707825b079901862c98591094a131472483eb07a1016603080591b7d01868af805b002238ac0a983951c1e09841e6405b863e0c849f0915e80af16542c8806100ae36fc0a081470276359c7158d8900b60c848af8dfb275a0c1a02dc0571b7e04ec6c481411ace051c71581491c9a04dc689812480af015c0dd8d890272061c6b3405780ae38ac09e8d8900b3071c72a40579b4a016c6b381391b12051472680e700b2015c2ca859300c6228c3c883b78122070c6a240638e52396c0318061029716442c785ea80b7052c02d805900ae04dc2ca85930336349c04583b7093e362407583d8893f066c69381c31a8a4b2c4b08e0f23aa37821dbc05b00c20c1c3f887b3093d0c1e2ca858f076d052e02d80610b2a16441838e4d028a04fc0a58d671b1238ac0c383211b4a37ec11687f72466127a1dbc2e706060eda24fc19b2a42349a183c3071b1204e46b3805b00b2015c2ca8593030e066c6d28d2701d6022c1ecc7910f5e029a1dbc2191bc10c1e09982b983f60c1a15ac5950b2208b2158c903058d09fe32f866118f108be5f8825b2991089e19e81f1073107fe33a823f1fa65c7c15883d9017609fa0f0c61f0ef50596378804282871becbaa4107a47a4f7c7e9971f000e0eb4aac4105891e00c206cd5a103fe22ea059c0b308e6036423180b281b302cc4cb86ed016603640828107168e31e49918ad2820f1bb405980d9020a5bfc37680b301b2120c5be91f110fa496458d864b268617745f293df1a1e170c1389577187d041624188db23a604148f88c78820b041456988db23a6580458341058c92167c55d88e110ba437c46d91d31022238c4038483020a5804ad18b6d1496058c1098a6f12261a5c1db83b51856264c165827102ca296c0b382f12dee050c2de41058c92167c55d88e110ba437c46d911f23a62044471880709062d1c4ea8c69042629bc48983b7076a041c0f081050dd62fdc4c982710dfe296c75096f7011616f20f0c81105e20b2c5fb95771741041e08384ed093d036629085270a4600ec67f40778e7a01da059c1e1265207843a080b301b21bb461e8ac1045e09bc29a8c2b284e0b344ec8bf7044e5812117c213143620144219129283a4d0a113c643112a16fa0f0c0b301b21bb40f08c3f0a4e30f45608a6f0bba177c9c541e1ab06078405986ed045e058c15a8b19044e2b4a15ac1630a4e1924991840711c6187c2058807251e0aec63b422f83c24d745d086ed2b06167c55d9702844f149cad191af11ca4f920f0d57717ca1184abb8bd10dda02ccabb8aaf0a4e4c8c471925903c2236c8e9880714de17741098be317be4d1450d8bbb0c3e1afa0f0d12917c502ce06c8b3d265202cc5b680d9167a09dc5bd86ed16fa484446d91d32c022d1c4a6917f04b60da4ac28171058e1e3c86c92cb2ae6078408940b381b22cf4376859f157614d45be827716f611845a3958502e2198454c9573057602cca2986bd0d8a01f42ee92cd0e5907fe39e840b0b910366376859f15761c1411780d905762a6458d82cb0a6a2c1c557858f03fe))) (q (ReplayFast.packedGroup 6 0x42341c98019209d016e0788fe101aa074c7d681dd1e2a25e40a08f5d00b64d5a078c0d501e23d74260909b09a242541f48fe1094a074c0ef8fad211a039c1c9904f044258b418240f189a6132c73180ef06320352071c0c503ba3c5206ac1df13d903061f6842b212502c61c7807c80db10a421a8290806b3f848398147006a1e5c3e781531f2603947c98fe120e6051c08d4067827a011c1278037041a061c0cd8fad1db603ac031828b0f4640ac91981452801018e061806183963c5202cc66f05221a7202bc1bd1f5a4dfc3fd8974805f098403640118022015c01780631d3e391202bc0571a8a072c72a40578b26165402c8d890022359c07281bb008e00bc6938089035900460318e4502ee018c722801102b20fec02c8d8900ae163c06080611c1e038404683cd25ee09840588e5b1bf637843fb87fd07d644c43eb8e4929f2284417384a5054a045a030c0c100c6391400880611cb60fac72483a52a163952030c061002205640318e4507f616542c780d50f8203c4027806704ca1fdc6f09131042d035603080631c8a00440dd83fb00b2362402385950b261ff43f9806701be03546df8d45011203c43de879501c6567c183814e81e3035492f8d448183018400881bb00b23624023805701821fd40588e0f01961e9444180f101f2396a078c061029502c6008815900c639141fd859101c20f3497b8261016103060308011037601646c4804700ae16442c788a30f2e03240658dbf1c1e0dfc122406180c63914008815904860f34707825304aa09347158e5b1bc216bc4b5401180c63914726802f1a4e0044115402f80c610bc72240118a42018c72280a3018237840088263023d004629080a30182378409280631c8a01646c48d130b2a164471580f100c2396c9df85af005e0ea41d282fd0446294472481db00220fa40a685cb109a53fc6fd4061843206ec02b812b052a157c45180611b7d03c60dd80631c8a01646c480470b2a164c01680e301e24efc6d28e5b01161e6414a412580c63914121811f1c56095c12481251cb5047e0ab955501e254cc0da40c180c639141fd80c1049a093c7078e2b01c21562060c0c10abe36fc0c3822d1b49030610c8057023e396c1f8812b1c5621ac0dd80631c8a0fec02c8d89008e015c8f78e1701821564707411f8376018c72280591b12011c2ca85930b22047c6df80df02aa061c1ff8da51bf603ac045956b097d047e10c80591b12032408f422d843206ec02c8d89008e16542c980eb0116574210cc4a500c6391402c8d89095639543d68e488377018c1188e44829b164c2c884ab07a1018e2c9858f00c6053472683ed077506b63c992c8829b018c2c9858f01f2396c1f783ba82431bec28240f98e46397a031c84110721ff43dc806307ca01941f683ef1c9a396c0d68d6700ce035406d8d4524be349a033c5950b22056457a822d1bf5018e0318dbf10721f3c02c8d890376359c033812104d63692033c039105a03e472680591b12011c02b806704320534707421980b236240238057105a00e4033824301f239340dd8d6702b20f320ddc839035b1f3c02c94dd1b1105361298255076d03e60318dbf105a1f3402c8d8901f2359c07284972aad0486064818f1a4d03e641c81211b4a018c6df883b10da015c07c81931ca2157c92641218f9e01646c4805726fd03e641c803900b2362402385950b26124c72881931b4a03ac3c8808b0352349a031c8390072018c07c8e4d092e01846b340f982ba21043fe81211072211444185910b1e037c2008587009e47e412184a50bd6169c72d8e4915ea03e2090c59107da0fbc1f38e4d1cb639240ae80df0fba03e6a8980b19bf612fc6f04063905a1f3402c8d8900c603e46b34063907200e4030c0591b12011c2ca85930336061c6938da5011603ac3c840599caa071c0308e45007216542c98dbf00b2359c72a81dd03a635146d28045018a024407387930f7635b202ccdbf00c2391402c859126ae129472a84c103ba074c2688e4d1a8a369472483ed018a06b441b80d680c3018c707805907f60484726814d1b7e1fbc0dd82431b4a070c6a280c7012202c43de88370fe21fe415a8dfb04ba096412f8e2b1bc2396c10c806126ae359a090c1211b7e05360318e0f1caa077c0a64231806605da0a7c3951c5505361c98e3e82430fec3f780df03763694121814f00c6383c2ca8591038635140638d6d0f7a1fe4424822d1bf609741ff8e2b052a396a031c5950b220fec07082211c5604846df814f0fde023497b82431cb637ec0318e4d052a228c3fa822c80c7053c02c8d1300c604d418d8e5e824308847158059029a4d5c6b382311c9a175c81c824304c236940908de0846301640a693571ace015c118842b1ca212542178d27019234ba0a6c2211c56018c726814d0463157c115c42b1ca1018e0a985d7011a090c1308e5b00c63782110c26705d105361fd814d094a08ac11883f10442396a118c05709ed088619d8d6700ae344c032842d0442378410c91310fc6591421282911a8908862d78220845721cc4418295061e396a0bbc42f1a4d053625280e100ae05342ac808d009e38ac72d824304c237840318e4d02570fc40bb8294824b47ec6fd412182420862031c0370b22163c03081251a46213202cc0631bf608ac0a880590496091c72d808d1c1d) (q (ReplayFast.packedGroup 6 0x1442948ba6823f1b645d3405188f2595c5d38b99176a199c37984e500a1047627d80c4822716747cf410f8dce4cdc34a895c821b05640c24037806204d417d8036812b0254b8f8fd304ea09e416f8f3e818f1914205866109e25684b708443088215842b28255018e0fac2d8410b8d3654ea083c2dd2ca503f667580b31a0d03e618192e481e30ae495f40e58bbe3752053d6f7014e0a22071c6f3090a4bf446d87530c16183c97140d587b61014a9640c583f6150428940c386ee003a060c5db2ab2175205ec48d076102c635e8dd8813f1d140bc409b86a238ea04bc09d1a7102561c381fe81270b4c083408d813e025a036c1fb0b2d019e1348309058d019637d84ff010604a4b1240638dfa2742030c0710125017e361836680bb01bc6a3405b8e7a0aca02bc745012900e668480b319d900de03883b0806b044c35e86c506fe1cb2017c6b50b3100b637d800b0e5d00ae0d883010369003e00780f121420184016909b00b63e4c01b84ab212a4284252800f00be01740158f5d0272030c0638edb209e15e43d6844d0eba54e40d19093290a19f42dc909f09521f2c851400fa14200e478a8035005a426c02d8f9300563d740728057001e3f842af9557213e1f0c219802e801f00d42ae800f00ae018c84a83f5005a426c02d8f9300563d740728139008e398c06f875d006e1294273862707ba54e422c9093073e19a43c592690772013c416815b0f9a41cc086825705ce4a1c26690a280c700b484d805b1f2612ac01bc03700af00b484d802b01c5003e01c8f15005a426c02d8f9300563d7421e805700c64254255800e80c711348504057806a00b484d802b1eba016c02b8f92807300e4850405789ce13ac9d94039806a00e484a802d2136016c7c984ab039600b484d802b1eba016c02b8f92807300d4016909b00563d7402d8f930072072c02bcfe10abe427c215962d276500e6016909b00b63e4c0158f5d01ca04e425284e529e2424c08587c9107e4edc1cf890c806b00b484d802b1eba00d4062803780b63e4c01593b31eb900d6016909b00b63e4c0158f5d01ca04e402384a5214212ac84a803502161f2401c8e41006d00e602d8f9300563d740728139006a042c3e68875005a426c03284f8806b00b484d805b1f2612ac84a84a500560354b16402d805a15c4850402f888e3b6a016c02b005a00d401781ef021d00be01a805b1f2600ac7ae80e502723f840d18edb0572129408e87d1246600bc84681c9018100d6016802b036600bc84681cd214100be20080df02ba013c02d8f9300563d7409c802f003201bc6c6853912c201f4815900b272a015c78a402f80b63e4c0158f5d20e64da49438261016100b601684a500563d7402d8f93276600bc76d8197085e427c24c9092805f016c7c9802b1eba039409c811d0fa248cc1928f1503ae4282016d0a10382100428293c9005a428c1879298805b41cc7f0806d00563d7402d8f93008e095c016803521260fac033402da0e600ac7ae805b1f26011c1f78257006900ae015811f00b63e4c075802f005a00e4849402d805a00ac02d8f9300c6426c9ec90a100cf1eb484a40638b0e25f201cc02b005e016c7c980eb005a428401c802b03363b6c0cf909f01be00b40aa805b1f26011c09f93d907da124c84a83f5089a013c031878a80730ae484d402f805e3c5401581cb214100be01596b701860232016c02b030e428402d8f931f5a03ac01684a50056066c76d808b2136016c7c988ff0fa248cc03180a6805b13f401581871f5a00b48498039094a016c7c980471cc6066c76d90a1069e026c031907300ce548409e900b0f661e9c017825300f900b601580f90b0e398c01580f907fa067c84f818702aa25a409092a92142066c25b80bd005a0e9cacf851d0dce11741d5837f0c32502205ec3fd2b260d9437280bd01fa13ca07cd0a101f23b6c84d84a50056047c02d8f9301d623fc3ea87bf0056072c92f8f14823f061c7d640f9833600aa04dc3ed07ce426c25e9094806f1eb4849402ba142016c7c98fe1027600ac84d80371f5a026c2ae806d2a2207d425284ab0fca425429b886f213e1eb477b909281373f84850802b006e3eb404d909f03523b6c84d805b1f26398c07c84a509564254a9c844d07ea1be41ee802d075a0c648398733072a521482740f980b608747c9409b80b63e4c84d813b0abe01a4249909301f2026c38640f9a136016c7c984a50956035484a40378056426c8508fe10326427c2af805b1f26075c78a818f0f623b6a015d0a10ae205648508e630802141409084b700560c4c18c402b82b23f8407c84010242428428284b700da41cc015900b006e093c08f81b90dce0c7494c411fa14205642008505097a4254252805b1f263f8409d818f1f5a1c343ea8555253a4fc423e90a28057398c22e959f06da00ac3729553253103e60ac849f1fc2016c7c981931f5a129438681a90fa21e0476d40f180da3f82071c0c51eb9035631390f521de4e9ca3c8c36818b58b424a842b213d01b673180cd019203148278edb00da3c52060c3251e2902360cd8eda80b742840e38fe101c6016c078909b0abe427c06080d503a6077c7d6908d03ba05440a484cf1e2a0e4c82782670442038404684492126428c1fa80391ada1ef40c485b32056094419085b7201503c67f080d503be) (ReplayFast.packedGroup 6 0x5c9465e415b8a6a08442e980531572302c61386f300c7191c15d804280a736140df85d30a6a30ac29a81bf094e31a4299821102e62c1c6608271046e018c5b6803b19fa19840ad8cf325ba44dc3bd8833070e014a0adc93102b617749ef8cf880c714cc1ba818913560b4c03142378a6a2f420dfc17304fa08dc0b985330cb2105c29593f70422174ca2881bf15e230545098a0f16b2333c15d8647038256841bc88bd118e2eec401879f00a629d466241bf82e614cc32c84170a56514411b963d091a123c36186d127ee379410885d3094e06fc4ff89fb16aa301c5718a49195a181c0e088c706f255bc3cf8052837f4fdc272824315322dec30388bf10ca2cac6a581be848713949fb8659048a2b0461e8607117e21946a582430599091637084e50e7e0b2c3388245048e2c5416a8a710c0e070445e88c706f2200c3cf8bdf00a629d46814247a7ee19641214245a7ee1964686824392be090610b8029146a00c211bc1730a6619649fb82110ba651442538ad318962fdc01d8b4718ee2e84165873f18aa081cab4865b18e6461423d88be84632cd4548863716d108b637e80850102180c1a387310da614120e0c2710e7e198415d91850c8e22f4463910710061abc3cf88b306ae562c204840d07360b4416795971289063e2cd917282ef1b1438a8fec82d72c64576911715bd051e32e8cf8828746e4a15940c8243160c5e340e58de2039201fc373028602840478741057600fc050808f0576191c0b582e70dc6051c090833b17061b4c2ee801a82d7023c1ba8b1c811f0aec323865f04e222d4199939f2876558404785e9072e1edc1cd414386e6028415d837b02860e441ba81478e82191c01f8b1d02422e0c1e28b7f2b42010c45f86ab0845050e1bd874101420aec01f812117060f141088b7f170a116c2918b808243191c0dd403f8c8e4f7c04980950bba00fc45f88bb108643ac9a196711661028603a810701420aec3238147066600fc45e879b0242475c0a141478bba041c05091d70c6e04840a188db21d647d40b541439c424c0a090d1d71861041e3718835014301d432f86350142041a085c5dd06761b4a083c1072aee0dda083c375024205dc373810b020e0aec32f87670cfa55dc0a38c3106664e7c2ee8143072d05de085837b06de30c20a3c10b0cbe06f48c386f306ea330a085c74902160ddc0b8935d00e9042e3a48147021604820a1c33b0285051e1b789190c8e197c60686f31c42517a085c2d30dce24643239577028e30645ff944b0bc9041e08382710576197c0858c311c42463a085c10704de5614090410784e2028615d864706e6010c03a86f10de60b3404a8c0c811b02349948c32811b0aec32382e706a21cfc165808700ea1bf425382112c7a31b4662847f0da2123c2468a490052568401886e1117e56c43484087857608ac13886470eb2361403b8ce100ea021c63680071b0a191c15d827119c201d40438c6d05961cfc9a38d030cba119422f868300de22f44629107100643cc3ce917906ba562c2848565056e0e4405f8f0a810f198420584572b42340c45d8fd310a25a7a03bc2bb04e20b2c39f86470eb219643a080770b2219740c78827106645e41ae837902c6014c5d78bc70dc2120c22b87eb17421bbc37a84130cf62eec0468237001609d404340538c020b9c37183c10cb214d43a086fd021605dc0838f75055200c42178053130202820bbc6fd0c020cec392806f095a0704056960882171964371874102ed01de30082e70dc60f0415d82710c8e1d6432c87410ad632a45ef8ce70a460e1c0858e1d02ee31cc1b8807682ef1bf4232867b00de05da115c6e305ce50bc9554223867600b2110d2592bc64d0a10ec007012a156a10cc6fb0dc61d042f982172302090425e82051b26382210bc5f30bb254148c041ffa652301a0e0c2bb0739042e070830f25ba042c8c041bfaab62dda0dec65f11e222548c241bb8de6010a0dcc16f036b02ec15741ad870e4c6a0d4c37b1055065e31b8b36831f191c31c4189a7ba05ccb5041878f062d8a0bdd2290edd05e637a84ae818f58040634177820e0aa41b082790061056e46a88932251055e1e987830615053e84481bf1fb9053637d858a8297199c44841478e120c8a0a2c67922f904f669d906f072640d209cc3f5279504ae04e8ac2824b568470696ca823f0b5c0598afc80eb01440928bd680a3047c5ec807517aa11cc028411f823e577c5da405180a22f2208fc12517ae047c095805117b104ae5d3812517ae1b6408f8575173258645df84a328b9049603a899717a9047e5e4807508e62f5203ac07517b2047c6c28bd6823f047c03a8bd90aae2ed42a38bc90c522e9a08fc07517162f6203ac2d7023e01d431b8b888243047c0908b22823f2e9c9fb8bd70db2047c46d930305ad01d603a8bc900a24ca45eb4075964601d4090cbd705ae443446d811f8cbe43aca15837906f62e2408f8bbf15ee1dac3798bb4823f43aca15837b171209dc1bc91d3023e2e64892958f17ae149c5d3411fa1d659c45da942b06f62e241e2894d22fe3be48c1405182422e240288125177e05ec08f8549176a2e9c3798529257504960928379058a2e9a092c12117121494028936505ae2c8c88688db01c643ac5da91f5078a2f4a028cb9900a22efc2518e788243014446f8bbe80a3))))) (q (q (q (ReplayFast.packedGroup 6 0x20d4994878900a602cc335811b168e021c5fb411b8f061e249fb86e3106a02cc9948053013a2cac0438b9080c72d8c031811a82cb0594127810682cb191c49180e582ca0b32031c0e500c5051e029884e824b17048c040bb812a0b3205cc387237e08ec038816f017643fa053c1bd2371023637e8655017257f495b820504021c9419a4025932e1b8c0a38025024a36140b382e7014e121439e853b265220d40b580b30cb2023416b416b963230f468382cb04e224c42c786df0bba2f8c9ef8d0d0dea56c43f48805104a203c947951f071e06da0b3c2e7014e121439e84a50dd2550c99483c10c0220d40b58245030e0ecc6568c3d1a1a148c37095410596059a0c3c4a505ce014c12283b3030e07fc03b8ae2830f139429186e12a822174444856081b309c406c4167abd2216a092c53b02ce4b749fb86e9078200942528d850c0205ac5bb824516aa0ecc092416b92461be41ee8216824b14ec0b392dd028e139401280a7137e4fdc59e8523153209c40929137090a1bd432e877b10be219c6a8849c82cf4fdc01281671b0a2dca0b3c14727ee00940538d85016504969fb853b004a361401d8b7a814f014c05393f7023636145b1411b8a76014c99492d500761e0c6758afd19c23084a1395611262339caf18120814f018c05380e586a21ba42cf8053106a49dc3c18afd0f12021c67540a78dd2014c9fb818724ed018e37480530a7649dc4df8783184100960a380530de600949fb80a701ca14ec4df8ab7132e018c60e40e58dd21bcc25280e50a7649dc4df8997048a0ecc08d8c0300c62aca08dc4850de6148c37092fd10b65502072c9970dd24ca441a927716722a1c597865f2ce2148c47881e125c5029e9fb8025028e0dec053848501ca108413340e58dd249dc1e086f306f61dbc47691070ece12943a080e52e5a45e41378997048a18040b58247158619ec51740e59516265c31b8b50814f014c00293f700a61084132899716bd00969948025028e1d0405380e52ce247d416685671672024c5c640e5a7ee23c444a86e3150e2cdc29d883500762ce492b8220814f00940a382310a764fdc01d80a701c9035e2218441024a035a053c0a70cbe198c69e8b27000e2dd2072c2d7032e2dba053c37b0de61dbc4769107234e121430d873b11de23c4905889501ca2334134835b04ea1abc284840f0816059c16782d104ce219447a879f22da0844479879d100e496405386b90fbe1b343c98839108e1f4408d91ed096a139c486871f079d029e20784850422259c54b86cd0f260a1c3d787d1014e046c10785e123d909d6a0396bb152d09a630f835481cb0dec37986a50c120d5c9cc82d7152e2a141378353152a23548ce80e526da2a22133c6f30ede23b488391a711de219442e86bf0c3e1942118c6e30462099402993f716bd0996379837b0ede23c444a80530d72094e9fb8a8e804b051c379873b00a6094c01282cb06f61a9c3b788ed220e5cb416b89d3090a0e22012c1470a76094c994803b04c209948c988f1112a099ca039185004a19fc2e38a9a84cf00ec60142658076197c601426185ae041c617425790c621948d388ef115218548c942538de61394240842104a6148c01142538a761964029932900761d9455b8c19183a093ea138221807e0b320a3c5350dc601a49fb8d85028e076c11082318f1249da110c2310a6a4ca42108c231572309c12494272ce20b3411088f083b7014c29a8cdb016633ca0a3cd8527ee14d403486e3132e4b54118883526520f040ed8c2b0ad6051a0edc53500d21294029874108422ae461382492ce20aec323865f0dfa08b4478889508324bc410f914103b508c629a8b6d265208c20a3c6e1094a14d4029967d0e7e0b2c2108b0719f209c42c886f50fd633f43238146849314d45c3424580a6140c38592b6828f14d458382bb100e225450d97010bba17cc0a38680846f18dc11b4243a08e0e4c7ec42118096011c25a41bfa16e3fd41c9807c827b34ec09e8391072a41020adc7410dc61bec0ed4053882e14bc32c821100a606fc0ad84a70ba605cc9fb963d08fe090c32382bb0c6e010c5c186f12ad20b32121cab5151a2b5416586e102222bac33a826c8483028416b41bf8ba606fc0ad8773042230420dfc1bf02b61dcc1088aec837f014c1bd815b0ee6129c1088b57173631420adc0530486091431b80532c7a123424786c30da211fc9fb865902b61bcc12291eb11de219412181bf0a66091c54584e51a96448c1208a94848f0dec37991eb11da441c477863122f2264c30f82d7286a15ac56e4245848606fc3b9805327ee4a944769107048a2b7cb968b50848b014c0df8533254a23bc432963d091a123c36186d127ee1964379815b0ee61d9c29a84e51a96448c120940c848706fc29985d300a61bcc0ad8773048a4a9447788650cb24fdcb1e8c030da21b0c247848d04850916b1e848d091e1b0c36893f70cb2014c0ad86f323d623bc43288f1112a06fc29985d30c0e2acc121c4e51a96448c1668241878e09020dfc5d300a61bcc3b984a7037e2ac40318bf2837f4fdc3b98053094e06fc12184210c6e2a22121c421168506fe3b98053094e2b0c31b8c468313139422588ee82b74fdc29982110a6a00ec0ad806900a6129c0c48ac90c6e31920c4c53503122a443188ae6831314d41bd863716d2) (q (ReplayFast.packedGroup 6 0x1e3c0b981b30af6559a050c6890d1e00fa04bc0f3035d023e0aa810c810f0b2c39c88ef11da23343cd860c80ef03548db93450252097c2294051953e006c03b8051154a2ab429395b9154501de00d8051154a2ab403b8aaf010e2aac32f8097153a11ac233808f078a2aa4378892f153645fc4a690d925ed023e0478077155e021c55596711541025e00d808f155a01dc5578087155601445529747254a2a8c29e8aa0811f23b43cd801b155a021c555808f2d15021e0288473154901de02888f91549014603b95df00a101de03b8aa1010e595c551408f8db22a7a043ca9f0036021c5558aaf155a149403b8aa125f61bc45549207161e2a72043c01b155e2ab4292807715425d1c54e8a9f25f61bc41e28aa880ef006c5578aad0de601dc0438aae80ef2a8c97d8a9e80a3014403b8aaa80a315d454e801b15422ab414d84a300a21b5ca2e87791545021e04384791539021e54f801b155a4a94479879d21c901de00d8aad153e18a4b08407180e2105401880fb2d310066375801880c719bc18484e90d3900ee3378653007e156a00cc019266e014a00cc06308e619bc32993ef00321c74390869d0bae2a0200cc03b00321bf4187872c8077194c464847308c649fc712803b0ab619bc34e872901e1018e029801700a60d0c1a0851e80a7006c061403f82e6081a01dc66f0ca6081c20b841b017a03a2012d00720820a0476b401b9b0a006c01f802527ee2a34031853515ce014c5728ad515b61b84550912106e62ad416597150222580457580071589006e01f8053003600ec4cb8af88077018c01f805300364ca455b80050cbe00fc029891d06f600ec9fb8a8f059601dc56391cd1c0a23bc47688f321d6204488391790c22187c043885911760236ad082bf01ad021e19e95ac80ef00fc029809d154500ee02986e104a5006e031803f00364fdc29a803b132e2c0a01dc53500d219f401d815b00ee55dc55c8235017101de29a8aa4807714d454886e109064ca4164853515720dec35986f116020254552401b80c601dc371803f27ee196429d9329106a00ec5598a8b15be0dec165865f06be107ca158e0510b2496444a88ed02c6441c1ab826f0c22187c139801b011a0b5c36f808706760c5499c86d2810f50ac47a879f0cbe24440438398811b058c32f89110ad6023456e90ed010f07cc0f88a9f01ae04aa00dd42b11de20445458915010e0b5c2b58add0de202340bd90ed05d60afc0f88c9f00350236300833b0da62a7c301813305820a8a043c6df010e0bc42d08a9f2d9604aa043c6df05de042c2d2407780c600fc9fb80772aee021c1bd8095013a0b34ba18ab0810f120c291835f054246bc47696010a16441c30f9577010e45e404e8ab0810f027454440778906148c01f807706f60d7c15091af11da142c883861f22f22a1203bc03f26522a6a039c3df2c01018e01f802515e21b8c383803f004a2bc403b8a67007e14d4583802515e22b8c03b8073163255dc56086e300a62bf4291811f15320b2c41a8601010e027410c8ad306e22c54b00840b0b2221f444091d300c6215c44a920d110a11042b285bb0cfe1a14308839322f101ce37d80530f124a44039811e80ef00fc5574063807e14d4583805315fa2b8c2918b0b27ee2a6201fd3f700c600fc6c281ff06a2014c29a874900d21a645aa86e9132e08ac6568077106901ce039800b0f124cda01fc03f00c600949fb808f011a2d2464181a90ace3202046c063007e02349fb808f00a600141bd87670a6a025c90688f5239a0a84290803b02860f146234097ae5a265c5a8408fa652265c601403f80c6009404693f7007e023c9948b2e811f025c1bd808f020d025e138865f0eda0ccc40085dd024900fe32f803f04e21db41bd83332ac220042ee8125014100fe9948bf91702025c29d82bb0c8e44dc01f80e4812f041ca1380ba807f4b1c01f408d80c614d40344063804a014c29a86e325aa1e2429d93f7265220d4031808d0c8e197c31b82bb012e1b8407e82491816154c04a8387059a509c8fa811104c223c41648895015903f603193f726521e2429d86e3106a18dc32382bb012e014c07e8c09170a0aec323809501c903f637082bb0c8e1e2424185230cd605945f48b7f0576197c3238095070e0b34378942702224bf413082c9117602b620c9505237d025e37180530a6a2cd45998b310cd6148c37d800b165a15546bf9064811b009496a806326524fdc3c48535011a2e345e68b2706f6014cb96920d11ea025c65a81471269025e2918a42811b4b543c4802500c64ca429d878300a614d40468097183a30446138095013a5034ba18bf2812f1e243c180530a6a0dec0d4940d27be02541c3821d01321c8c2fc8cbd05822342046d3f725aa1e2401280632652014c29a8b6916ae2ce45af97152c0202745a140638dc620d499493f70a761e243c180530a6a018c67e8b7b187a03f46758ccf0dc209c416586010906148c37d800b17c604cc1168087011a0b042aa82190766455c63b84dd2c021b4443d888110ba4834250835706ba040c1bc8163036242ac056805c810f002c04b40638dc620d499493f70f121e0c029853500c6330465c8c1516b202cc0434063a7ee1e0c371883526521e2429a800b00c6076c61582370c0208d404b4063a7ee1e0c029806327ee1e0c15d86470dc6) (ReplayFast.packedGroup 6 0x48a012c04705ce07d421c87e304a21f147fc89f506063d12006c003001e04f41c98e1320960d1438786e70992074c26580968007003c09e80030e4e4212001c13d00063f5c820800d1dae00cc00780cd02921c94845825507e2012415d802526f2167ca33404984aa033401985b30f660fc40a480bb014a02247d5908903ae3c3a006c049008e40a418b8f8e800741047eb813d001e000c7c783210276011c00780cd001a0c8c10a400d9dae0094803824d0019000e7eb800f1dae390c06686e705ce04f41918201004a401c19080031eaa03bc17c8727210a05240068823009640a484182fb2545000e06682e70282000c0064201827a3f5c00783230dce0bdc100832104290c8e12a872521150c86392872721160fc484242019c86012c024908320520bec190820128f617442644215819a0b9c1818f5502823b5c0198e170f4e1f243d993da801b00cc17380bb0f4a485400687f31eaa08541819006863f0b1c28b800e863b0a2446f88ed2e710c6e14487b48633034449643158a7e559a185c47311f20c2c23988f916320c5440591df00da006454c8ad327ca236c8e9928515c50c5647c8473163219140fd805315c620bc471889500a21bf47c1834505a60e1c2ee891f06621a0411f865d16290c4eb0c88f915e623f43c28af9000a18a4b03430b860a2b8a178c3370c450b8e29485250009075629291a70f365bc48f8408386a2014a03dc08300f613fc0ea42d98a4e4cea0c2d10d11c6238446d88071022447c0c2951e855b279c47693812402442a144d1a70f3619da06bc61f01ad066674796e0832b1b441718415006103fe37b8787236903b644a86152309036638c82ac8143352c166403b8e6200ec395408b956e2acca258ab0803300640ca878d19b605ec06c8b63000a1b649c6852911c221745e382d3068a022c1bc917b197255049b583b302061cdc493408b81b22d8c002817b003206543c68cdb0a5203fc610938d178e0d14470885d0db22bf4b3b86b10116338439b8d010229022e07f8c2102f6001400c80d916c62bf4b3b82cf0d6206543c68cdb271a236c88f88b301da09c4326852911c62f1c4039259145a28c4045820d2256040c1ea84e30141022e32686d905125bdc2d4808b2a420ed4acb4019978e065406c8b6302f619bc37e8f8308aa177467085b5076600620cacceb000a0c1457e82bb178e01f40ca8ce7061e4f7a0cac17b01b22d8c67580050db20c1457e8bc71c6637ba06cc0d915f9045637285fd12b903660bd80d911c6238446d88071022447c07f8c212a3e039c6708115030a08342a1418584e219343888a5a822b036446d911f01fe3084165818502c609c4173816511c6201c67582bb2b16014c05182c7003655b207fd577178d039e10982712a3e487452d40d9a21a05ea050c17b014233845e392cf05a60d142ee847d022a289a050c5fd259e2f1a04fc0e70fb65762008c56f0a421c3c38d872502c607642a5801b05e21d0c2ab80ff03264d940cc816f031600ec1a58345013e0efc16480a10542065407d80d5018603940089407057603620cad32d10fa220444a920d032a0142136c4e510a506560c281970c0e0a520c2c27106b902861a284a30ea6236c8e980a100d24cac5de40a18ea6236c8e988e3112a0284974850f294e102c62040a1800a2f0c5ca86290c0e2b9204fc6d109225204899403b8a620b6413680a10e1e1c9c18587850076558c04f818505fe150cab381951bbd00ee16c830b0f0a15342a7803a86170b64163870f2dd50b66050834b069a05fa015c173005504163a28105004109b629882d90c7a18cc315817304d90b6629882d9082e15fa16cc0a10e1e0c2c28a82d8861714fc2a882c7039607343a2921f0d161632050c0a1060f58f40b986d12ae5006e00d950c84ff006c13f4039803600e2182c01b2e95026e00d809a8013006c004430180364f5a17ec01b27410bc600d92bc85d7006c6b042e98036502216ec01b27090b5e00d920485ab006c94942d1803648da163c01b0f1d0b1600d8cf0856b006c51442b380362892154c01b1a110a9600d89f68547006c5c742a180362f1214dc01b17710a5600d8bf48523006c629428b80362d12143c01b19f509e600d8cd884eb006c609427380362cea134c01b136d099e00d89b284cb006c60f4261803632da12fc01b19c9094e00d8b78849f006c657424980362f3a123c01b16d5091600d8cf68477006c67f423780362e7a11ac01b17c908c600d8c28845b006c65f422b8036319a110c01b18e1087600d8cc88433006c6684217803630fa108c01b1a1d083e00d8ccc840f006c5f04205803634120ffc01b18e907ce00d8c7883e3006c68841e180362c6a0edc01b127506de00d8936832f006c61d4187803631720bdc01b19d905ae00d8ce882cf006c685416580360dda0adc01b1651055600d8b7c828f006c5b0414380362bea095c01b15dd049600d8ad0823f006c582411b80362afa088c01b1625043600d8b168217006c66f4107803631aa07ec01b175903ee00d8caa81e7006c65340f180363212074c01b16a5039600d8ae081ab006c60240c38036312205ec01b13e5028600d8377014102ee065924a815b02b405d90a7092a3d7a05dc49709263d8a056c6cb215d004e00d80128143586400d871b0e1e1d1415580a12a1a))) (q (ReplayFast.packedGroup 6 0x3245f1855d058e0e1c31140cf805e00c42ae82c701050326017855d090e153420b831e817300240178529019101b605c8750806303740678009005e14a436c8031183a055c3a88bf32d8e236a018c0cf0062058c004802f0a521b649ae806d0ea2236c8e98157001200bc29480ee819f00c40b18009005e14a436c875111b6474c06f80cf01c103e61e2940c819f4d7487591d317c605f41c0935d005e15748fa940d019e45fc4a683c504b643645f881352341033e004802f0a52033c077c48323e22e72070c02f001214a436c8c1d187a120c8f890fb1d7a0c7206fc009005e14a436c855d0ea2236c87582c7001e00c40b1874501be30f48fa8b8d281a024c0b240dfaae61b44b1e403180620376004802f0a52157436c96190ea2236c8758307187a47d45c6940d000e02545f992a5182100c6018806d1839033e6758277070215748fa8bc3281a4d7416d8fcc80db55dc5e14031801200bc29486d92c9e1d42017c02f11f200c400486d900da033c3a788db21d60374296862502e6591c0fe80df254a2fcc1bd9569237631ba06fc00918220dec8dd9569198d037600486d90e9e236c87581fb08c2037406f8af918b61b24abb8c1c81bf0024293944b18a255dc5f9967506b103760049519254a316a067c02f08c200bcadc80090c9a00bc0368af9001219345208ace80db002447c806d0c1e56e400c915105b101b647c806d2b7233aa036c8f908c231dc66e8008806356e45e1806d0012149c5c68be306f62c3ca8c82d9173a2edc46d83c521d600c2036c0091786149c5f18b0f00da2e72018d1b917b500be00480cf005e4cec46d961923a6033c0178cd702ae00c2067c0dd184e00bc0048cfd01934cec05cc6a111b500c68fe8c64805f00242938cd70a422c0c9bb88db21d600bc67e80312c8e32f2018d2a508f23192017c0090a4e586466b400980120e1c1034009819202e41438031005e037c2ab9089001603ec00490b3035610ac2c440c98192065c05c8287006205ac01781f1058e0decb8a90b70aaa033c0ff40df8192065c017837b2bbe07c2064d577040d02e60178581040d017e2a081fb070e02e2018d657005f017c017815703e100be018816b0192065c0178163041e0decb5988b3021903260b8802e80bf081cabb81ff005e058c103820f032e00c40b5840b28da21f443d8881235e483447980c903e21c0c1c5805f04a60b2c1ae826f284219e486d8e8103a618fc0b3405f840e0e2c017820f05e6017c0b3864110190326379866706f6461a018c173005f081c06481f1005e1df4143402f819207c4017961902d500be10380c903e21c0ca1080c903e2055c0ff82070716083c2428743005e506c9f08093023208a402a8166805f06d407780c903e2081c86d8123032e055c0ff840b0716083c242873d005e077431f80df02cd00be06481f10cf2081c4c5815703fe0e2c0f18119024e04b40178167047e15f407082a6805f081c10786f50cca015401882290e3600ba077c0c903e2081c86d838b038e072c31f8167055e037e06f871b0cd9037e06481f102ae07fc332820f0dea081c4c585070246065c205838b090a1cf4381803105be0ce41148009033100c612982cb021a09c401883c1040a1b7c06f40cfac0203ea064c0ef01921d9c2ae82c7019e081c07c816b0a9e0e1c85b40f9840e1d9c077855d26ba083c37980c90ede23bc43282c7090a0e1c71e805281df081c1c382872dda033e064820f0de6081c0ff8667230e044c47888ef11da215c43291070246065c077838701f211140578129050e07ec0f180cf0232462c0b54129841e1bcc0ff80c90cce461c477886501de448c07d4123a6ba081a064c37b0191044e114820f040e360411f816681f3081c107861f22f2094c16980fb090212d408c84b881df081c10783c707963f4c0b340cf8a7e033a06fc58f287d01561e5866500a9033e0b981e8819b1bcc14d40cb8bbe0b12064c20726ba065a05dc23106f608ea05cc2d3002e04cc38491bf017209741a181eb09c2136c05b9010814b0a341f14097ad4606c2044c4a30ea9012e2ad907e8093120c37984e51611011636b8044808f1b9401c404584260cba019cec10225009609481e680230b840ca400d8572100406f85390e4e002c1b48052800704f4001800d0022009401989391d6a3eec7bb80cb001e1c943938fdf0486095476a87b3035e0c940eb8ef4806700347ee4025801a04f401283450dfa370c007871b05550096012877500a1009613180f8802304f4001800d1f76003c75a8dc302a21c94393836b1fbe090c1f880111dea073c0128fb7050206bc08b834500a100960d7815127e9004612a80cb006601146a0925f05760a043de8fb710921e9c2f78ead0b3e25aa006c0030726003409e801102a2033c82581d302d100460018393001e04f47c08725209a04ec00183931d860324006801103ea1f9c3f28033001e04f439382431daa53f40124011801e0e4c09e80110e4e411a008c00f072604f42af904b2092011c7d38725209a0fc400840478726075c0c98f031e8a366c24b842b2085004609d8047019200cc1c9801129fa47bc012cff90496541481040118faa09aa006c00307263b0c0648033001e04f43928727209a090c1f88149001a3e04023904b004a157c82480111f4e06bc181929504a2) (q (ReplayFast.packedGroup 6 0x18202ad0d304120baa027c03d00a500d60299577057601f407792cb00a60e040be836902e255cc35e80ef005a02c401a813503ae078a013c8f903f656e401382a30136013c31b8050809f078415d8242804f014c01e80430db2009cb8b88db23a601545608c2105764a1403e8bf701de013a02ad71711b643acb388b82804f14dc01381210a4e3fccb9e8391032e41f2013d0b50a4e006432f802700a1013eabf854501ee5962021c04f00862e02027c64500be010c6038ab317f20aec0dd4043807a010c48c970900a2506c9f0805f023208a411f8ad515ba01542308ac2808700f457182bb008655bc571864500be321c02780050116058c0b6816f08c2312c3308d210816328ca36818b283e21f2045c04f000a017c64381fb15c609c4322957f18963484651808b01220774a0d409183c604643108ca9012619d411f863a811707a40f380b70232049c3108ca901264f7c17a8e22809f14fc296851902e6146c247820280872b8c3b888bd0c0e1184625403d84b603241c683790dce0e041c3803d0246013c04580430c5d022e5608c07001e1b6411191ca809f0e041c6838704b603241bc8b91009e010e36c8b80807b0e3401e801b008605cc18a404f8cbe191492286f31705010e1c680c90702096c01e826b0c8a0de4230808b0cbe010a01ed5b90079010e0de91d0807b03241c0838d04b61914230827d057601f414b838d0192096c021838108de11d4322846104fa0e1c15d807d032e0c3c007853703f60b9c01e8513009e0644058821a809f191413e86e703ca4d5c0a981b1009e10d4217809928e60dc471093d4807b07ec2ae81df03b215c401e8fa51df63dec7f78091056e04fc04f800f1d76069c79c403d807a0a046ab8ef12a1e09dc7524281856e25e46da8eb104ef10d421482bb026201f2021c4610a7a0e0427d80c50c8a09f4322827705761a7c36c8043180d09f60458ac084ef4f5432f826b842a301a12dc0c902eb0e041c382a281930e34064838702ea096a131c2b71169096e11a80510cbe18b20c4c1e1023e0394092812b02220624a154243ab72118400c820b84fe07cc13886470e7e102c35788bd0d0503260648175870e0aec02840c984b60e3413183790ee209c441880c900fa003c1478293052e0e1c0ba88a70bda236c35282cf223e0cbc1ad820d07360e5c1218ff7035640c452f8f2282eb2ebc36c96770a52149c19782c917a20064106820b02e903261bc8771117a048c30384610191098e32f8379004e096e1c3805084af27ac4c442558c8a568445e879b03aa484400242538dea17ea128c6d924224bbc9b5424d8822027a125c37b0559090e473879f11b6447c1ab839705923b92052c6f309ca095c8f640118cfa0042004c0a5001108be3758008822b0454004406380c6002200dc67d003502e605c800880b30164004421b8cfa0ac210ac67d0609083e8f28008840f1404004410982120022102c67d08a1080e33e821a840313d40044101820200220ffc67d1afd07f628f800883eb13a400441f188fa00220f5c67d27e1075e33e931083a719f499e41cf88aa002203fc67d00fd06d61eb8008835f0a3400441998a8600220cbc67d2e9d06561848008803b00740044193adb200220b5c473001105a633e8a4482cf09f40044157aa9600220a8d27f00110536903800882931cdc004414590ee00220a0c897001104ee2368008825b17c400441298bfa0022091c67d058d044e34a8008821f1a4c004410d8d1a002207fc689001103ee337800881f3194c00440ef8cfa4362070c69b0011037623b800880db118c004401388e20022008d26504ee0e8433c838301c255dc0b881b5229609ec06e8725002208bc00940118cf210c41d0838300da193c0e5953d062210dc00840dd82e257cc8a580ff001203744ac84c72aee44fcaf740e1889e0e0c07082e326e655dc0348527177903869b980e12aee0922070c0e12aee0a82070c52301bf55dc07e4013a776037c9b9800901ba256486c817d261a4d748a58013026a57bc988961281bf19e410140dd82e2443a043c6db010d033e309823081931e1c73e40b9868a043a036c383028900be1bc82a6801301b4004802f08c2311a004c009005e2b7a004c06d005e002405c8787195902e6004806d005e5b0465640098012193433380c9017200bc0048c831c162d4205cc0090d92477c05c40c980da00bc2c08baa80db0324aef80c900da00bc0048069195a27241448c4711da47d407c40c9805e320c06480cf02ae00bc623800900da00bc98e89ba819f03240368009019e333c46f8c1102e23a52067c0c900da002429280e3005e32b2064c02f00d102e60178c0280db01b4017800480db00bc5d5806d005e5864656406d8ece01b4163838705e258dc029406d805e2b7c00481fd18061b243128c46806305cc0a6402f8062002401785290db202e406480cf00da33aa067c009005e0324067874d110e00c446f90e5199d033e241802f019200c400485290db2237c3a888db23a647c441e8c76819303241c5870302ae02e40178009271a238443280cf18b65084aef8cb509ca352c6718fd30c7e0f1c08c84810961033e0ab8009005e4e3446d91d30a52120c8f888e50f3a577c8728c508193055c05c8009005e14a49c688db23a603bc5e140b9ac32033c01880b9005e) (ReplayFast.packedGroup 6 0x191400c808316224f5401e4083808a005cb8b88e3112a001c3228ded2b4100a600b8007008a00ac32280830032031c07380ed00d250cc01489bb23ee11fc2718c87078e1ada076c083008a00ac00c80e716aa031c003840b002e5c5c46d91d311c2204432281fb01da148409a8163035a321cabb8387180e0bf4165971b0206457c6548e3705dd04d62c0946d190d03b6b708581190d039e015804501060064003864501cd031e0228083005600640038645018e039e10a8b11006a00f2063c083008a2eba055cb8512320142041c007002e00ac04186610155020eb8b88db21d64a9432295770086290473c86a100d216045fc4043aaee5c5c46d90eb254a010c604804b812a5ce2021d7170e02236a01ec30b160d005e00380450c8a1a8c36c86db002e50cc01e8041165e2d5448c8a8a8083010c034403d824e1b6c36c9577163d005e36c802b0009001e0158017008200ac022801700325c5c46d90eb010600f41bd804b000e55dcb9c404b808a031c091802b002e00642c191df009500f6b8b88db21d619148c491bb0de6181401e83c51761020e0158045002e006432f86450105031e0158045002e006432f864508c2020e020971711c622545ca9577070e2fac1bd8821237609bc8ff8c5880831b64002403d8c8a46ec5e04017802e1184022803d0082005c6258941061501063228673189500f60418017007a058c2308645018e19cc293840711c60d640768ab0807b020c00b81fb007a56ec1c395c700825464063cbe712322b0a020cac512322fa201ec083002e07ec020803d2afe031a020c083002e07ec022805302ca006c0d980c70a8a457c02040c780a224645bf408382e2477c9ae804b23061b4436286bd02e20e0413d801703f605f49ae91df0e8e197c2c2857703fe5a740f3808309ae060c1618b4f01574f54028408389923f4200bc045016e048c00b817106de01369ae804b806a014200bc0450246014c322804b0a4a1d4c472879d11b6474c00b804505ce020c60380ab182a4cb4878804d049a0942055c04502462b0415d807d016e000406440838c8a14943a988e3112a0c7451d80570bba2544558800700a1015e9ef96e88097005c02280b7024600ac02591df0dce30ac06780691572197c07186d928a6302c2ee80012681012e0228123006a012c0b8935d00a1012e022804a802f005c02b404b8246014a00bc017008a048c32282e70096149446f875311c22174432808315c61b640288007013a2c541298af0810719140228123002e012c292875311ca1e744718895100e237c1388a1b041a020c5d786d901560f145ef8def24ae17749e3807481572ebc8728bba81070114091803d0105012e01e806900962f44041c09d0c45012e32286d92a3224641bd91bb00a22b9c8e78b00802f011400b8c6912322b2200bc04500ae00f417386450a4a237c3a98c4b11c21b6442e88651742005c35585fb0d8e315200bc04511be1914292875311b6447c02b8ad31742048c625802b2852020c1a280170095020e19d8391002e4b4462a4057808a048c041404580561ce4008857500ae02ac02280c711f22d045f686db27ca0b2c47188e111b6201c408911f2bbe313c24295b1172e318c9638c6101ce2b22063c57511f2315a022c0ab00ae00ac06386610022014c189878705762d6c60b86db030a0114a29820d2bd6334a063c0ab00ae004402987870c8a2072055c057002205942ba855d03a60e3401580ab05c6191446e904903de10cc00140ab8c8a0aec1898525256a07bc1c980030866421a02bc03d26e615d4008802b2bbe15cc02b80ab018e001418986d9057609545f58c4d065e09445ca820d020644aa063c6450ea6238c403825711ca1e7446d91d3112a215c2b98743026a2c444dd89db018d04d6322875311b6474c470886510ba238c44a81351dba31044548b930c2a5634967413585ce2b0c56286d900a2094c0498acc815719149b9857300ae1d4c46d91d311c601a4b3e86d9015643c4a2d80ed159102ae32280570ea6238c44a8c57062619848cf95b31779015e32282e305d201a415d882f0a4e238c62b8895177a56ccaf2402bac3214c40b9963f2b72048c09a80b7007a58f4aa486d10056072c0fc819d034205a410d8056805758f424686c302e658fc01e95b9027200ac17f80ab020a07ac93992e08273074c51e4135ab720c1c02996190245049e01e93648203102c1e440478dce011a07bc1e105764fbc893935300f903461e383cb1fa60842065c1730a9e001c20e402182ee0082064c197061e1cca05bc123001d02b63cd8289271a001204fc0c309ca0a42048c46508be01ba045d5ef0669018606582448053191429281d52d99002e00581e7034a4222005c1e703da03448598f9500c21294014855d2bbe1bec0fb800b2162226418c85a30916048c7b28117032a3bcc0fe402980c200a4005c00b211100a60f381fb1f2a01842528faf01d642c447f87d910ea00a4277406183ce07ec03082b900d216ac0ce908880c3079c15c95671f2a3ebc07590b32162079c0fd8e67011642b425580610a52148c130408b83da04e410283f502820a740804061827e4f641f484ab1d3100a60f381ed2bbe0c6409184d901a203e40fb80bf07e602b40cd80f9029200a40f381f70df610ec31e801303fa07d404c820f0466)))) (q (q (ReplayFast.packedGroup 6 0x4117804d02a202741c2804f0db204cc1c382cb00be01e40228c6919b601940cc86e50bee178c0b181571619017e165837b2a9a279c37888ed239a318a027c017047608c405d8247048a08ac13c82cb0dc2164437896312d510136124804d000201a4b2b8bbd148201b45cb404d802e2f42022c01719e602ccb2b80188087000443086c9172e05345e54003870e0d1c1a4806f058207d406d8002808332ec4ef8b66805b04cc37383451f0600b4094861c807f302c60b8231019e038a01ac01700d208ec01e8cdb0a4e4d8466088db23a65b840368c68805746e41224027825a06d43138200804b0004036401b800205aa008c00102be10040b58504801f157400d800f0aba006c00080f901f600fc008401b88024f22008c0010aba0e341bc80f900360044047815d036607640a78e590262372200dc55d071a104c74e82e30542148c07e400f80021574008815d000204f4070800e802f00041c6814480234fbc0fe4007845e000600880010246005c10a865f0036001c2bb8027230a22ec87580250056464c14d402b800e004400b82150cbe461445d90eb0eda55dc8c98274804b197c8c288bb0eda22f44018175057607ecb4d8581054605c4093827b004a056c08b81b1014610bc141846904260902013c0010022048c2bb8017042a006c0038027025616040284027ab72050c0fd865f0de6464c47888ef10ae21942308125081607142218a19015e058c0f281e90232096c8f6809722be1254249842f1ecd00060138011000e010c0158007004e0004064807d0576047cadc81fb018a144c0a1812b0a8a0494205817f286a0264088402b804e00040088007026e07dc077807d057e0af415d81e1023e076c0db865f2b720314289814302561514b38812511e2102c42b8a1902024c64221402789c60004003803500560d441bd8053009e39ac0208249023a009a020c37b002e001c04980410002001c08f80a7048901061bd865f00be0b5c8c388f111de225443280410d7204ac6a584610249010647888950d720442015c65f000e000400b802b00a608c415195b900be099413a91930b9e23bc1e3846110ca3f4c0508294806b001c00881e10082085c09380348083005c0088001000e08ecadc80190906078415d835100a6013c230827f03e6082c04d805f043203441698345271e386411f821080030044003855d0246010405b8045000203da022c0070022157409180410087078415d80c900f901060208017000e010c022837b285623b48d388f1112a1ae4025c1252c02050a022c04300820dec1a880110aba048c02780bf1e32098c1748d41216a10cc76f404388f2010400380430c6e0492021c04106f6197c1a880110aba048c00b8007239a23c444a918500861484b23963d00a60624361848d0372041433a823d0181010e4d696570255010600880070082085c08d86b9117643acb38827500960a8a020c0110aba048c015c171024e013200fc4830a46185a008c017000e00442ba9619003e0a5413288f9046209b4aef8274803f001c47c801f023e09c42ba80112c3223e411582790816198416a95df008255c42c78591058a09142f9802a808309c42ee802b00c24f7c124402b8c8e08ac25d93c70c4e083497c8a1b048a5724400401f802e001c2ba86f7008200ac37286570086577c2b9801f0bba4f1c39894f7046e262c967821e803f001c0089619002e15d4020802b0086061caef809f0522049413886470a46120c16a8237258e08842c8865d0dea467c4759571117e22f41d1841110ca45d48d3880309661714286828501d6007a021d6192bbe010c0a182610c0e139445f82a110ca4b1c6a5825e808719ac13686470255010600396190aea005c15d81250286577c136812a8057501c00b80072c320104ad0866b005622f40a1810b2bbe200c13882a104c24a3c2728043028d010600b8007002258642ba8187024a041c29195df071a15cc04f823713160104021828b02ca089410990088087577c2b986f72b7a0e343a182d3012608e41a292cf2156071c7e0807f00cd010609281072ac2421482890af0516554c446402b8cd60acc15a81c1028500a630a861f05960dec0698356802f005c003802b0052030c07480bd008203c4021806901aa01141279619000a102c33080fd00ee110442888bb230a039203bc3c707963f4c07940458596198437992a51c0a0dec47888ed11ea4e6442b8895220e1e7c0dd9179044e0afc06b4029800e005c0158043002200a2021c0e901860104078866111f2093c8c988ed220e037c06a972d01c9010602180412bbe093a020c2cb0cc202f41bd804100d2473420f8e0511da23d442b8895220e1e7c8bc82270c22187c0464041ab7207ec002814b02c6573c07e402b800e005c0748575049e00ac2a2804101e201dc07980e50352010e07e957701a9010601581fb000e15d4127865f002e03a48c988ed220e0394b96859701a900ae2ba80298246005c003803501c9005e003812701aa005c0618575049e197c31a80e4802f001c09380d5054a02f40728017000a07041bd9619049d005e09380d504e2191c15d840b2876093c22b80f306fa03f2003c645005601140038029024e020c00b80051cf2010200bc00701061914a258017010600a409380070056010c0554083802e001c33080450056) (q (ReplayFast.packedGroup 6 0x55dc01e814903320ecc10695050936138c045833b19960094041403d813a00ba01cc009001a00d4001802b0a521b649c688e110ba00dc0098019090600ec019803880771b9c1a292cf0da6138caea933e80730274030403780120034b25817301b100d602980370086003401a8a6700a900d600680352aee013a01ac001000600d404b4037800600ac029864d003600644dd8025008900360008037000600ac04785290db24e34470885d10ca01fc272848126d655041d9814900ea00e41739369000212cc258800d014500e600080a7009a006201bc0250006595c00c8087011e00ce692802a801f000c12f8301001d00b601580fd0006007c20582368053000c291801f03a200a4145402780060a54132807301a9002e000822f008d0026004800100790026004807b0015002600d80250011006e000804c802f000c1bd8294802700040894011800208bc18e400f803e03ca001c00300ed002e0008013006500260408008800701e400080030dfa05ac01596572c7a11e4aa4806f0d7611fc368806709ca002c00e80692492063c2ee82290076004494d400b88f221fcb1e4003801e0004005803902920f0c1a8816500060004005816b00560194031803902920ecc370811509c600fa005c00b14ce01ba007d57700d5002e005801b0055002e032800b0002148c27284a50daa1b7404986fd004a019c013817900d1002e00080650a4613942ae84a50016004489393ef0dfa005c0128067081605e414c8069020600740139263005a00e2005c00100ca148c272855d094a002c00790ca801700040058037035601041a2816103e24b3a020c00109ca019401c8149076600fe07a806d00cd00de272855d094a00dc01c8001213204540488080806f000405c402f80fa029c02f40218a0e0b7424180f0801b0f1c00e400b801607340e481a503460082005c00100da07dc01f800d001600040d281a303fa004c04c80410e69002e02e800d007e01640fd800903f2001c0c68521005607bc271856d0e32109c2158569110e00dc017800a806f06e400080fb03ee04bc0e184d509be0c9c03882e5006d017600681fb00120004070405983f60024000819f034a07e40fb934d026603840ca81fd010a0d1c7a7403f801a001c0d281a30a4200040fd802b03f207dc0f782b900261594443803f00ba01060e18020807f00ac844802f808e0a2405440219db20adc789400d800207ec006800f80da0202006c001039607e40fb8195001a12dc78b803f01c20102006c00f03f6072c003819f034a1484000802b03ee07bc07081fd085615940a488870f360034020802e801b071c006842b033e069402c400d8a4207bc0fd802b0aca221c3cd80010aaa10ac0a481f703fa03fc07081f9032a072c003819f034a068c006809f0e3210540178001029206e426f8327004204246ba402f805e09641868089016a011a044cb4f011101667aa8f8f21021ab4842404785a2026c035404180020a9c12e81fc801300240208f2508660adc7744041800204ec020830f021e00242138058802f005c0234019802e0062054c017024100e600b8038814f005c05940a3802e02a204dc0170135028600b91a0813f005c2fa4097802e0bb2049c0170551023e00b8bae811b005c62a4087802e2e82041c01717ed020600b855a80ff005c5dd407d802e317a03cc017049d01de00b823480df005c10c406b802e085a034c0170421019e00b81f280cb005c0bd4063802e0552030c017168d017e00b8c6c80ab005c5aa4053802e2b8a027c017180d011600b8c4a8087005c6434041800203ec0078009027610cc7748207056e3c9414f81be806703e406e8062805b0b4cb3783ae801f07dc0fc800101f2004c0314009800200acaa48041080200b4019808103ee057c0ac84ff035e0024003800f257e0c3c0b291d900a900ce00081f100860004020840103e900b6000804108020374037802d061e02c4019850525ee0602019c0010dfa00b408681cf0082100406e806f061e02c47c1815302b20cd48aa8032805b00040208401005a037403792be805b0004020840123f255dc016805280830004015836303ee07c43998041008703ec0c940418002004c035403f9b960034343403d845e014a01ac199041a0612015c02b006a299c1248035005600041178a67170e00d40158a67007a010c028403d802e00d4367802a806b005c0158069000200fc020838702a2013c9f08229008a017c01a8cf9007a032c9bb91c718d1017e01f800100820544027804500d2546402f8b0119aa1b240658c6280bf00fc000804102a200ac027804500d254641bd838727c208a44308d8115e6032c5644045802e330465d886115cd01065d98069007e000402f9519009a2ef201fc249002e08b4000822f017608ec015838702a24f8412282291b020094115402b802e01a4000822f008a00fc11d82310176091c11686f3133223b41248151005500fe00b8045000208bc0208c2b009a00fa020c04100d2011402f8bb308422c8202fc00100bd0106022800102a2013c020805f809a00d2020c37b2e12010437888612372021c548404f802e01a4000822f1856302ca8c8c17009b05cc0b34045802e00041178069009a054404e8385009e017c0228c2b019e2fb45878c1680bf005c5b68b5b14822d02022c01700d2) (ReplayFast.packedGroup 4 0x5402d401b800e595c00d800300560dec46f801d00422cfc8e680ad11d9008600080030056237c003814d16ba1bc43318c3500090076001824b00370004001800900560064009800d003623b48fa82cd02a22e1200dc0ad00550066b2b80068023004c001802b001b0004292822f0019001e00080030056004400380190036011c1bd815101aa0b5cb7a806d0529006e000802b0032000c1af88690022006c00e8151078e033414d912301f9006e00c801b0006004416b802301e6087401780208047000c00882d7006603f4010c01100320084001802b0536148c27280228067000c0158011003200cc078852303a2009414840338002000c00d802b00220064354802f00da030a017c02b0a4617fc052804902c604640f7838701410066000801b000600ac0088007000a098413286f306f61dbc477886522460f1c00e825f004a0f2c0c340118002001c004801b0026000c01582e3001a001499d88db21d600449aa91b9196605445d840118002006c00180a906f60544b9c400d81c6237c00889c900ad000e000804d001a00d401b8019004a0004001803300564e34470885d0db214a4046936b2a82040c1d98149070e249c0174037800200e401b80190012003401a8003005614a436c938d11c221740098483007600cc40886fd0266))) (q (ReplayFast.packedGroup 3 0x260048011001d00360048007001600c40098015001e000c015800d0151003e012800b000e1bec1fb800f002b001c533800a801f03f40158047000608dc8e688ed234e5804150400b8006002c1bd800b003600ac00b801d001e00a4074400f803a006400d8017002a002c000802b000600a40a8800f0352039200ec0030032006c00b800b0056051c0c39715239a23b488380052a3e012a00bc015013a001a00ac0250032006c150801b0059002e000802b003600641328003002a006c00c8265000e000c015800b012a027416680172e86035200ac27304d2099c003835f235e009c0a682cd01aa1bc400f86e10eb6) (q (ReplayFast.packedGroup 1 0xac00782e300060c6c0008007001e00140a6801500062e145e0886100a100160068007001600c400a800f000600ac0048005271a236c87591cd1729) (ReplayFast.packedGroup 0 0x40b58001045e001c005800d0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37942 : (runProg 6 (evenMask 217) (s37942,get4 s37942 0) p37942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h47 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z7510,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4588 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5546 u106 106),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u124 Z2706 124),Z6422,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3741,(R Z7733 u30 30),(R u68 Z171 68)⟩,⟨Z1088,Z4730,Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5756 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2881 u64 64),Z6646,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,(R Z4128 u86 86),Z436,Z436⟩,⟨Z1326,(R Z5173 u86 86),Z1326,Z1326⟩,⟨(R u124 Z2285 124),Z5855,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3037 121),Z6971,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4338 u27 27),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R (R Z5421 u27 27) u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u104 Z2494 104),Z6178,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3263,(R Z7228 u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7568 u30 30),(R u65 Z25 65)⟩,⟨(R Z913 u86 86),Z4632,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1914 117),Z5565,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z6482 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z3789,(R (R (R Z7767 u30 30) u47 47) u64 64),Z225⟩,⟨(R u87 Z1172 87),(R (R Z5093 u27 27) u86 86),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2161,(R Z5775 u106 106),Z2161,Z2161⟩,⟨(R u57 Z2916 57),Z6719,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4160 u86 86),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1375,(R Z5320 u27 27),Z1375,Z1375⟩,⟨Z2348,Z5978,Z2348,Z2348⟩,⟨(R u124 Z3094 124),(R Z7031 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4388,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u1 Z1663 1),(R Z5463 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6246,Z2576,Z2576⟩,⟨Z3341,(R Z7292 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3639,(R Z7643 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,Z4659,Z967,Z967⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5708 u106 106),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2753,(R Z6534 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z334,Z3829,(R Z7826 u64 64),Z334⟩,⟨(R Z1205 u23 23),(R Z5114 u86 86),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2222,Z5801,Z2222,Z2222⟩,⟨(R u121 Z2936 121),Z6818,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4187 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1422,Z5366,Z1422,Z1422⟩,⟨(R u79 Z2434 79),Z6050,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7094 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4516 u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u102 Z1744 102),(R Z5483 u27 27),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2632,(R Z6310 u30 30),Z2632,Z2632⟩,⟨Z3388,Z7429,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3713,(R Z7679 u47 47),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),Z4694,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5732,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u53 Z2809 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3876,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1279 121),(R (R Z5155 u86 86) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z5827,Z2241,Z2241⟩,⟨(R u57 Z2956 57),Z6865,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z595,Z4293,Z595,Z595⟩,⟨Z1476,Z5395,Z1476,Z1476⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z6118,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3207,Z7140,Z3207,Z3207⟩⟩,⟨⟨(R u79 Z751 79),(R Z4559 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R Z5504 u27 27),Z1815,Z1815⟩,⟨Z2670,(R Z6361 u30 30),Z2670,Z2670⟩,⟨Z3469,(R (R Z7452 u30 30) u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3533,(R Z7526 u30 30),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z4600,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1883 53),Z5551,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2715,(R Z6446 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z176 1),Z3760,(R (R Z7738 u30 30) u47 47),(R u1 Z176 1)⟩,⟨(R Z1101 u30 30),(R Z5077 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2123 121),(R Z5761 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2893 104),(R Z6678 u47 47),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4134 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1331,(R Z5178 u86 86),Z1331,Z1331⟩,⟨Z2304,Z5862,Z2304,Z2304⟩,⟨(R u121 Z3041 121),(R Z6981 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4349 u27 27),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u87 Z1597 87),(R Z5425 u27 27),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2499,(R Z6193 u30 30),Z2499,Z2499⟩,⟨(R u124 Z3301 124),(R Z7237 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7588 u30 30),(R u65 Z30 65)⟩,⟨Z917,Z4643,Z917,Z917⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5570,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u117 Z2740 117),(R Z6492 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3797,(R Z7773 u47 47),(R (R Z254 u14 14) u38 38)⟩,⟨(R u87 Z1177 87),(R (R Z5097 u27 27) u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2193,(R Z5782 u106 106),Z2193,Z2193⟩,⟨(R u57 Z2921 57),Z6740,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4166 u86 86),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1381,(R Z5325 u27 27),Z1381,Z1381⟩,⟨Z2360,(R Z5990 u30 30),Z2360,Z2360⟩,⟨(R u124 Z3098 124),Z7038,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4400,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1694 65),(R (R Z5468 u27 27) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6262,Z2585,Z2585⟩,⟨Z3355,(R Z7342 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3645,(R Z7648 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),Z4670,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z2005 104),(R Z5715 u106 106),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2758 53),(R Z6541 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3833,(R Z7832 u64 64),(R u4 Z345 4)⟩,⟨Z1235,(R Z5141 u86 86),Z1235,Z1235⟩,⟨Z2226,Z5809,Z2226,Z2226⟩,⟨(R u121 Z2940 121),Z6822,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4258,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1430 124),(R Z5373 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2438,Z6070,Z2438,Z2438⟩,⟨Z3158,Z7114,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z739 79),Z4530,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1770,(R Z5488 u27 27),Z1770,Z1770⟩,⟨Z2647,Z6322,Z2647,Z2647⟩,⟨Z3417,(R Z7433 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3722,(R Z7685 u47 47),(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),Z4702,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z2064 104),Z5737,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2833 117),Z6594,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3880,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1302,(R Z5159 u86 86),Z1302,Z1302⟩,⟨Z2249,Z5833,Z2249,Z2249⟩,⟨(R u121 Z2977 121),(R (R Z6882 u47 47) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4298,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1497,Z5399,Z1497,Z1497⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6130 u30 30),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3229,(R Z7151 u64 64),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z755 79),(R Z4567 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1827 4),Z5533,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z6374,Z2679,Z2679⟩,⟨Z3477,Z7461,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z7545 u64 64),(R u1 Z15 1)⟩,⟨Z879,Z4618,Z879,Z879⟩,⟨(R u53 Z1891 53),Z5555,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2725 53),(R Z6454 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3775,(R Z7744 u30 30),(R u1 Z186 1)⟩,⟨(R u87 Z1158 87),(R Z5081 u86 86),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2131 u106 106),(R Z5766 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2900,Z6694,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4149 u86 86) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1337,(R Z5183 u86 86),Z1337,Z1337⟩,⟨Z2320,Z5871,Z2320,Z2320⟩,⟨(R u124 Z3086 124),(R Z6997 u30 30),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4356 u27 27),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1612 32),(R Z5430 u27 27),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6214,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,(R Z7253 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7629 u64 64),(R u65 Z34 65)⟩,⟨(R (R Z943 u23 23) u27 27),Z4647,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5575,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u117 Z2744 117),Z6502,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3803,(R Z7788 u47 47),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1181 87),(R Z5104 u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2211 u47 47),Z5789,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u57 Z2928 57),(R Z6778 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z535,(R Z4170 u86 86),Z535,Z535⟩,⟨Z1389,Z5331,Z1389,Z1389⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z6018 u47 47),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u124 Z3102 124),Z7070,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4408,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1706,(R Z5473 u27 27),Z1706,Z1706⟩,⟨Z2607,Z6286,Z2607,Z2607⟩,⟨Z3373,(R Z7382 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3680,Z7655,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),Z4674,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 Z2010 104),Z5721,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2781 117),(R Z6553 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3841,(R Z7849 u47 47),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R Z5146 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,Z5816,Z2233,Z2233⟩,⟨(R u121 Z2944 121),Z6832,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4274 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z5378 u106 106),Z1447,Z1447⟩,⟨(R u79 Z2443 79),(R Z6090 u47 47),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7125 u47 47),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),Z4549,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R Z5493 u27 27),Z1789,Z1789⟩,⟨Z2659,(R Z6338 u47 47),Z2659,Z2659⟩,⟨Z3424,(R Z7441 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3729,(R (R Z7694 u30 30) u47 47),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),Z4707,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5745,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u117 Z2843 117),Z6614,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),(R Z5164 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2264,Z5841,Z2264,Z2264⟩,⟨(R u57 Z3010 57),(R Z6931 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4314 u27 27),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1533,Z5406,Z1533,Z1533⟩,⟨(R u104 Z2485 104),Z6154,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7187 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4576 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1838 4),Z5537,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,Z6394,Z2693,Z2693⟩,⟨Z3491,(R Z7483 u47 47),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R Z7561 u47 47),(R u65 Z21 65)⟩,⟨Z888,Z4626,Z888,Z888⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5560,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2731 53),Z6466,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3783,(R (R Z7760 u30 30) u47 47),(R u65 Z208 65)⟩,⟨(R u87 Z1164 87),(R Z5087 u86 86),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2154,(R Z5770 u106 106),Z2154,Z2154⟩,⟨(R u104 Z2904 104),(R (R Z6708 u47 47) u64 64),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z493,(R Z4154 u86 86),Z493,Z493⟩,⟨Z1368,(R Z5189 u86 86),Z1368,Z1368⟩,⟨Z2344,Z5962,Z2344,Z2344⟩,⟨(R u124 Z3090 124),(R Z7008 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4368 u27 27),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5458 u27 27),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6230 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3325,(R Z7286 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3632,Z7639,(R u4 (R u1 Z39 1) 4)⟩,⟨Z952,Z4652,Z952,Z952⟩,⟨(R u102 Z1968 102),Z5580,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2749 117),Z6526,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u87 Z317 87),Z3823,(R Z7796 u64 64),(R u87 Z317 87)⟩,⟨(R u32 Z1196 32),(R Z5108 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2217,Z5795,Z2217,Z2217⟩,⟨(R u121 Z2932 121),Z6791,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4182 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1393,Z5336,Z1393,Z1393⟩,⟨(R u78 Z2390 78),Z6030,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7081 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4416,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1734 u38 38),(R Z5479 u27 27),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,Z6298,Z2613,Z2613⟩,⟨Z3382,Z7423,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3686,(R Z7666 u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z999 68),Z4688,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2014,Z5727,Z2014,Z2014⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z6560 u30 30) u47 47),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z5150 u86 86) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z5821,Z2237,Z2237⟩,⟨(R u57 Z2952 57),(R (R Z6845 u30 30) u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4286,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1470 u30 30),Z5389,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u79 Z2447 79),Z6102,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3200,(R Z7132 u30 30),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z747 79),(R Z4554 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1805,(R Z5498 u27 27),Z1805,Z1805⟩,⟨Z2663,(R Z6348 u64 64),Z2663,Z2663⟩,⟨Z3430,(R Z7448 u30 30),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3735,(R Z7704 u64 64),(R u68 Z167 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4717,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u104 Z2073 104),Z5752,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6628 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3954,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R Z5168 u86 86),Z1317,Z1317⟩,⟨(R Z2268 u60 60),Z5846,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6944,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4330 u27 27) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,Z5413,Z1553,Z1553⟩,⟨(R u104 Z2489 104),(R Z6168 u64 64),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3258,(R Z7199 u47 47),Z3258,Z3258⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4584 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u68 Z1854 68),(R Z5542 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2700 124),Z6406,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3501,(R Z7502 u30 30),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R Z7511 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),Z4592,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5547 u106 106),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u124 Z2707 124),Z6430,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3756,(R Z7734 u30 30),(R u68 Z172 68)⟩,⟨(R Z1097 u30 30),Z4732,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5757 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6650 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4130 u27 27) u86 86),Z440,Z440⟩,⟨Z1328,(R Z5174 u86 86),Z1328,Z1328⟩,⟨(R u124 Z2287 124),Z5856,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3038 121),(R Z6972 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4340 u27 27),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u87 Z1594 87),(R Z5422 u27 27),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u104 Z2495 104),Z6182,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u124 Z3291 124),Z7229,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,Z7576,(R u65 Z26 65)⟩,⟨Z914,Z4636,Z914,Z914⟩,⟨(R u117 Z1917 117),Z5566,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),(R Z6484 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z3793,(R (R Z7768 u30 30) u64 64),Z228⟩,⟨(R u87 Z1174 87),(R (R Z5094 u27 27) u86 86),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2162,(R Z5778 u106 106),Z2162,Z2162⟩,⟨(R u57 Z2917 57),Z6727,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4162 u86 86),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1376,(R Z5321 u27 27),Z1376,Z1376⟩,⟨Z2349,Z5982,Z2349,Z2349⟩,⟨(R u124 Z3095 124),(R Z7033 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4392,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1672 1),(R (R Z5465 u27 27) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2580,Z6250,Z2580,Z2580⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7644 u30 30),Z88⟩,⟨Z970,Z4660,Z970,Z970⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5709 u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u53 Z2754 53),(R Z6536 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R Z7827 u47 47),(R u4 Z335 4)⟩,⟨(R u87 Z1215 87),(R (R Z5138 u86 86) u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2223,Z5805,Z2223,Z2223⟩,⟨(R u121 Z2937 121),(R Z6819 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4188 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1423,Z5369,Z1423,Z1423⟩,⟨Z2435,Z6054,Z2435,Z2435⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7107,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4520,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u102 Z1750 102),(R Z5484 u27 27),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2634,(R Z6312 u30 30),Z2634,Z2634⟩,⟨Z3412,Z7430,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3718,(R Z7681 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z4695,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5733,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u53 Z2817 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5156 u86 86) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z5828,Z2242,Z2242⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6868 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z599,Z4294,Z599,Z599⟩,⟨Z1479,Z5396,Z1479,Z1479⟩,⟨(R (R Z2477 u47 47) u64 64),Z6122,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3208,Z7141,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z752 79),(R Z4560 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1816,(R Z5505 u27 27),Z1816,Z1816⟩,⟨Z2672,(R Z6362 u30 30),Z2672,Z2672⟩,⟨Z3470,Z7457,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,(R (R Z7530 u30 30) u64 64),(R u1 Z12 1)⟩,⟨Z859,Z4604,Z859,Z859⟩,⟨(R u53 Z1885 53),Z5552,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2721 53),(R Z6448 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3761,(R Z7739 u30 30),(R u1 Z180 1)⟩,⟨(R Z1102 u30 30),(R (R Z5078 u86 86) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2125 121),(R Z5762 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2894,Z6682,Z2894,Z2894⟩⟩,⟨⟨(R Z462 u14 14),(R Z4136 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1334,(R Z5179 u86 86),Z1334,Z1334⟩,⟨(R Z2316 u47 47),Z5864,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3083 124),Z6988,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4350 u27 27),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u79 Z1598 79),(R Z5426 u27 27),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u104 Z2500 104),(R Z6194 u30 30),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u124 Z3302 124),Z7239,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R (R Z7596 u30 30) u64 64),(R u65 Z31 65)⟩,⟨(R (R Z938 u23 23) u27 27),Z4644,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5571,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u117 Z2741 117),(R Z6493 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3799,(R Z7775 u64 64),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u87 Z1178 87),(R (R Z5098 u27 27) u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2198,(R Z5784 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2922 57),(R Z6747 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z529,(R Z4167 u86 86),Z529,Z529⟩,⟨Z1384,(R Z5326 u27 27),Z1384,Z1384⟩,⟨(R u102 Z2376 102),Z5998,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u124 Z3099 124),Z7042,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4402,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1698 65),(R (R Z5469 u27 27) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,Z6274,Z2600,Z2600⟩,⟨Z3357,(R Z7353 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3647,(R (R Z7649 u30 30) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),Z4671,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 Z2007 104),(R Z5716 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2760 53),(R Z6542 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3835,(R Z7843 u47 47),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z5142 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,Z5810,Z2228,Z2228⟩,⟨(R u121 Z2941 121),Z6825,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4260,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1435 124),(R Z5374 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2439,Z6074,Z2439,Z2439⟩,⟨Z3175,(R Z7115 u47 47),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z740 79),Z4532,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1782,(R Z5489 u27 27),Z1782,Z1782⟩,⟨Z2648,Z6324,Z2648,Z2648⟩,⟨Z3418,(R Z7434 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R (R Z7686 u47 47) u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),Z4704,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z2065 104),Z5741,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2834 117),(R Z6600 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1309 u30 30),(R Z5160 u86 86),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2253,Z5834,Z2253,Z2253⟩,⟨(R u121 Z2979 121),(R Z6883 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4306,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1498,Z5401,Z1498,Z1498⟩,⟨Z2481,Z6138,Z2481,Z2481⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7157 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4569 u106 106),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1828 4),Z5534,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2690 u60 60),Z6382,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3481,Z7466,Z3481,Z3481⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R Z7551 u64 64),(R u1 Z17 1)⟩,⟨Z882,Z4619,Z882,Z882⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5557,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2726 53),(R Z6456 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3776,(R (R Z7747 u30 30) u64 64),(R u65 Z202 65)⟩,⟨(R u87 Z1160 87),(R Z5082 u86 86),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2147,(R Z5767 u106 106),Z2147,Z2147⟩,⟨(R u104 Z2901 104),(R Z6698 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4150 u86 86) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1338,(R Z5185 u86 86),Z1338,Z1338⟩,⟨(R Z2321 u47 47),(R Z5914 u30 30),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3087 124),(R (R Z6998 u30 30) u47 47),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4362 u27 27),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1614 32),(R (R Z5454 u27 27) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6218,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3319,(R (R Z7256 u30 30) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3617,(R (R Z7631 u47 47) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z944 87),Z4648,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5576,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u117 Z2745 117),Z6506,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3805,(R Z7791 u47 47),(R Z303 u15 15)⟩,⟨Z1182,(R (R Z5105 u86 86) u106 106),Z1182,Z1182⟩,⟨(R Z2212 u47 47),Z5791,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2929 57),Z6781,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4172 u86 86),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1390,Z5332,Z1390,Z1390⟩,⟨(R u78 Z2384 78),Z6022,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3103 124),Z7071,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z701 78),Z4413,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1712,(R Z5474 u27 27),Z1712,Z1712⟩,⟨Z2608,(R Z6290 u64 64),Z2608,Z2608⟩,⟨Z3375,(R Z7397 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3682,Z7656,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),Z4676,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 Z2011 104),Z5723,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6554 u30 30),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3854,(R (R Z7850 u47 47) u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),(R Z5147 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,Z5817,Z2234,Z2234⟩,⟨(R u121 Z2945 121),Z6837,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4275 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1461,(R Z5380 u106 106),Z1461,Z1461⟩,⟨Z2444,Z6094,Z2444,Z2444⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7127 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4550,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,(R Z5494 u27 27),Z1796,Z1796⟩,⟨Z2660,Z6342,Z2660,Z2660⟩,⟨Z3425,Z7442,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3730,(R (R Z7696 u30 30) u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),Z4708,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5746,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u117 Z2844 117),(R Z6618 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1314 u30 30),(R Z5165 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2265 u60 60),Z5842,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u57 Z3011 57),Z6934,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4316 u27 27),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u78 Z1536 78),Z5407,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2486,(R Z6158 u47 47),Z2486,Z2486⟩,⟨(R Z3237 u47 47),Z7190,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4581 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1848 68),Z5538,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2694 124),(R Z6398 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3495,(R Z7485 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R Z7563 u64 64),(R u65 Z22 65)⟩,⟨Z899,Z4628,Z899,Z899⟩,⟨(R u117 Z1909 117),Z5561,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z6474,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3784,(R (R Z7762 u30 30) u64 64),(R u65 Z212 65)⟩,⟨(R u87 Z1165 87),(R (R Z5088 u27 27) u86 86),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2157,(R Z5772 u106 106),Z2157,Z2157⟩,⟨(R u104 Z2905 104),(R Z6710 u64 64),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4156 u86 86),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1369,(R Z5192 u86 86),Z1369,Z1369⟩,⟨Z2345,Z5966,Z2345,Z2345⟩,⟨(R u124 Z3091 124),(R Z7015 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4380,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5459 u27 27),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6232 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,(R Z7287 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,(R Z7640 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z954 87),Z4653,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u102 Z1975 102),Z5582,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2750 117),(R Z6530 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3826,(R Z7802 u64 64),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u32 Z1197 32),(R Z5109 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2219,Z5797,Z2219,Z2219⟩,⟨(R u121 Z2933 121),(R Z6792 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4183 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z5338,Z1394,Z1394⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6034,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7083,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4418,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1735 u38 38),(R Z5480 u27 27),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2621,Z6302,Z2621,Z2621⟩,⟨Z3384,(R Z7424 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3707,(R Z7670 u47 47),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z4690,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2021,Z5728,Z2021,Z2021⟩,⟨Z2806,(R Z6561 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3873,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u121 Z1274 121),(R (R Z5151 u86 86) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,Z5822,Z2238,Z2238⟩,⟨(R u57 Z2953 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4288,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1471 u30 30),Z5390,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2448,Z6110,Z2448,Z2448⟩,⟨Z3204,(R Z7133 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u79 Z748 79),(R Z4555 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z5499 u27 27),Z1808,Z1808⟩,⟨Z2665,Z6350,Z2665,Z2665⟩,⟨Z3441,(R Z7449 u30 30),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3737,(R Z7727 u47 47),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z4718,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2076 104),(R Z5753 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6634,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3970,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,(R Z5170 u86 86),Z1320,Z1320⟩,⟨(R u124 Z2274 124),Z5848,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6945 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4332 u27 27) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1557 32),Z5414,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2490,Z6170,Z2490,Z2490⟩,⟨Z3259,(R Z7201 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4585 u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5543 u106 106),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u124 Z2701 124),(R Z6409 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3503,Z7504,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3530,(R Z7512 u30 30),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),Z4596,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),(R Z5549 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2709 124),Z6434,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3758,(R Z7736 u30 30),(R u68 Z173 68)⟩,⟨(R Z1098 u30 30),(R (R Z5073 u27 27) u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),(R Z5759 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6652 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4132 u27 27) u86 86),Z450,Z450⟩,⟨Z1329,(R Z5176 u86 86),Z1329,Z1329⟩,⟨(R Z2290 u106 106),Z5858,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3039 121),Z6973,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4344 u27 27),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1595 79),(R Z5423 u27 27),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u104 Z2497 104),Z6186,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u124 Z3295 124),Z7234,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R Z7577 u64 64),(R u65 Z27 65)⟩,⟨(R Z915 u86 86),Z4641,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5567,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u117 Z2738 117),Z6486,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3794,Z7771,(R Z249 u14 14)⟩,⟨(R u87 Z1175 87),(R (R Z5095 u27 27) u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2189,(R Z5779 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2918 57),(R Z6730 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z523,(R Z4164 u86 86),Z523,Z523⟩,⟨Z1377,(R Z5322 u27 27),Z1377,Z1377⟩,⟨Z2351,Z5986,Z2351,Z2351⟩,⟨(R u124 Z3096 124),(R (R Z7035 u47 47) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z694 78),Z4396,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u65 Z1689 65),(R (R Z5466 u27 27) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R Z6253 u30 30),Z2581,Z2581⟩,⟨Z3352,(R Z7306 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3642,(R Z7645 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),Z4666,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2003 u47 47),(R Z5710 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2755 53),(R Z6537 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3831,(R Z7829 u64 64),(R u4 Z339 4)⟩,⟨(R u87 Z1218 87),(R Z5139 u86 86),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2224,Z5806,Z2224,Z2224⟩,⟨(R u121 Z2938 121),Z6820,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4254 u27 27),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1424 124),Z5371,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u79 Z2436 79),(R Z6061 u30 30),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7108 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4524,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1762 u106 106),(R Z5486 u27 27),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,Z6314,Z2635,Z2635⟩,⟨Z3413,(R Z7431 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3719,(R Z7682 u47 47),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z4696,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5734,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u53 Z2818 53),Z6570,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,(R Z5157 u86 86),Z1282,Z1282⟩,⟨Z2243,Z5830,Z2243,Z2243⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6879,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨Z1495,Z5397,Z1495,Z1495⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z6126,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3209,(R Z7142 u47 47),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),(R Z4564 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,(R Z5508 u27 27),Z1818,Z1818⟩,⟨Z2673,Z6366,Z2673,Z2673⟩,⟨Z3471,(R Z7458 u47 47),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z7538 u64 64),(R u1 Z13 1)⟩,⟨Z864,Z4616,Z864,Z864⟩,⟨(R u53 Z1887 53),Z5553,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2722 53),Z6450,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3762,(R (R Z7740 u30 30) u64 64),(R u1 Z181 1)⟩,⟨(R u87 Z1156 87),(R Z5079 u86 86),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u121 Z2126 121),(R Z5763 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2895 104),(R Z6686 u64 64),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z464,(R Z4146 u86 86),Z464,Z464⟩,⟨Z1335,(R Z5181 u86 86),Z1335,Z1335⟩,⟨(R Z2318 u47 47),Z5865,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 Z3084 124),(R Z6991 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4352 u27 27),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5427 u27 27),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2503,Z6202,Z2503,Z2503⟩,⟨(R u124 Z3307 124),(R Z7245 u47 47),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7617 u64 64),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),Z4645,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5572,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u117 Z2742 117),(R Z6494 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3800,(R Z7779 u47 47),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u87 Z1179 87),(R (R Z5100 u27 27) u86 86),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2204,(R Z5785 u106 106),Z2204,Z2204⟩,⟨(R u57 Z2926 57),(R Z6763 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4168 u86 86),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1387,Z5329,Z1387,Z1387⟩,⟨(R u78 Z2378 78),Z6002,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3100 124),(R Z7052 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4404,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1700 65),(R (R Z5471 u27 27) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,Z6278,Z2601,Z2601⟩,⟨Z3359,(R (R Z7361 u30 30) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3649,(R Z7650 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),Z4672,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 Z2008 104),Z5717,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2762 53),(R Z6549 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3837,(R Z7845 u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1244 57),(R Z5143 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,Z5812,Z2230,Z2230⟩,⟨(R u121 Z2942 121),(R Z6828 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4270,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1436 124),(R Z5375 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u79 Z2440 79),Z6082,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R Z3179 u64 64),(R Z7117 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z741 79),Z4546,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1787,(R Z5490 u27 27),Z1787,Z1787⟩,⟨Z2649,Z6330,Z2649,Z2649⟩,⟨Z3420,Z7439,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,(R Z7687 u64 64),(R u68 Z161 68)⟩,⟨Z1018,Z4705,Z1018,Z1018⟩,⟨(R u104 Z2066 104),Z5742,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2835 117),Z6602,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3882,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1310 u30 30),(R Z5161 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2255,Z5837,Z2255,Z2255⟩,⟨(R u121 Z2981 121),(R Z6900 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4310,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1499,Z5402,Z1499,Z1499⟩,⟨(R u104 Z2482 104),Z6142,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨(R Z3233 u64 64),(R (R Z7171 u47 47) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4570 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1833 4),Z5535,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2691 u60 60),Z6386,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3488,Z7472,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,Z7557,(R u1 Z18 1)⟩,⟨Z885,Z4620,Z885,Z885⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5558,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2728 53),Z6458,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3778,(R (R Z7753 u30 30) u64 64),(R u65 Z206 65)⟩,⟨(R u87 Z1161 87),(R Z5083 u86 86),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2149,(R Z5768 u106 106),Z2149,Z2149⟩,⟨(R u104 Z2902 104),(R Z6700 u64 64),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4151 u86 86) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1339,(R Z5186 u86 86),Z1339,Z1339⟩,⟨Z2332,Z5954,Z2332,Z2332⟩,⟨(R u124 Z3088 124),(R (R Z7000 u30 30) u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4364 u27 27),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1623 32),(R Z5456 u27 27),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6222 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3321,(R Z7262 u47 47),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3619,(R Z7633 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z948 87),Z4650,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5577,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u117 Z2747 117),Z6518,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3806,(R Z7793 u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨(R u32 Z1193 32),(R Z5106 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2215 u47 47),Z5792,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2930 121),(R Z6783 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z543,(R Z4174 u86 86),Z543,Z543⟩,⟨Z1391,Z5333,Z1391,Z1391⟩,⟨(R u102 Z2388 102),(R Z6026 u64 64),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u124 Z3104 124),(R Z7072 u30 30),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z702 78),Z4414,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1720,(R Z5475 u27 27),Z1720,Z1720⟩,⟨Z2610,(R Z6292 u64 64),Z2610,Z2610⟩,⟨Z3376,Z7399,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3683,(R Z7657 u47 47),(R u4 Z144 4)⟩,⟨(R u4 Z989 4),Z4678,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 Z2012 104),Z5724,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u117 Z2784 117),(R (R Z6557 u30 30) u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3861,(R Z7851 u64 64),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1268 121),(R (R Z5148 u86 86) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,Z5818,Z2235,Z2235⟩,⟨Z2946,(R Z6838 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z583 68),(R Z4276 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1464,(R Z5381 u106 106),Z1464,Z1464⟩,⟨(R u79 Z2445 79),(R Z6098 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R Z3183 u30 30),(R Z7128 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u79 Z745 79),Z4551,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1802,(R Z5495 u27 27),Z1802,Z1802⟩,⟨Z2661,Z6344,Z2661,Z2661⟩,⟨Z3427,(R Z7443 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,Z7701,(R u68 Z165 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4714,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5748,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6622,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1315,(R Z5166 u86 86),Z1315,Z1315⟩,⟨(R Z2266 u60 60),Z5843,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3013 57),(R Z6936 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4326 u27 27),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1545 78),Z5408,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2487,Z6162,Z2487,Z2487⟩,⟨Z3246,Z7191,Z3246,Z3246⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4582 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5540,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u124 Z2697 124),(R Z6400 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3498,(R (R Z7487 u47 47) u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R (R Z7565 u47 47) u64 64),(R u65 Z23 65)⟩,⟨Z905,Z4629,Z905,Z905⟩,⟨(R u117 Z1911 117),Z5562,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2734 53),Z6477,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3786,(R (R Z7763 u30 30) u47 47),(R u65 Z218 65)⟩,⟨(R u87 Z1167 87),(R (R Z5091 u27 27) u86 86),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2158,(R Z5773 u106 106),Z2158,Z2158⟩,⟨Z2907,(R Z6712 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z515 u15 15),(R Z4157 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1372,(R Z5313 u27 27),Z1372,Z1372⟩,⟨Z2346,Z5970,Z2346,Z2346⟩,⟨(R u124 Z3092 124),(R Z7021 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4382 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5460 u27 27),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6234,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R Z7289 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,Z7641,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z956 87),Z4655,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1977,Z5583,Z1977,Z1977⟩,⟨(R u117 Z2751 117),(R Z6532 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3827,(R Z7817 u64 64),(R u79 Z322 79)⟩,⟨(R u32 Z1200 32),(R Z5110 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2220,Z5798,Z2220,Z2220⟩,⟨(R u121 Z2934 121),Z6814,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4184 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1406 32),Z5339,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2428,Z6042,Z2428,Z2428⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7090,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4420,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1736,(R Z5481 u27 27),Z1736,Z1736⟩,⟨Z2622,Z6306,Z2622,Z2622⟩,⟨Z3385,Z7426,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3710,(R Z7672 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),Z4692,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2029,Z5730,Z2029,Z2029⟩,⟨(R u53 Z2807 53),(R Z6562 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1276 121),(R (R Z5152 u86 86) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z5823,Z2239,Z2239⟩,⟨(R u57 Z2954 57),Z6852,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4290,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1472 u30 30),Z5392,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,Z6112,Z2454,Z2454⟩,⟨Z3205,(R (R Z7136 u30 30) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z749 79),(R Z4556 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,(R Z5501 u27 27),Z1813,Z1813⟩,⟨Z2666,Z6354,Z2666,Z2666⟩,⟨Z3445,(R (R Z7450 u30 30) u47 47),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3738,(R Z7729 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z4719,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2081 104),(R Z5754 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2859,Z6638,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4125 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5171 u86 86),Z1322,Z1322⟩,⟨(R u124 Z2276 124),Z5849,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6958 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4334 u27 27),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u87 Z1590 87),Z5417,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u104 Z2491 104),Z6174,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3260,(R Z7214 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z814 1),(R Z4586 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),(R Z5544 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2703 124),(R Z6410 u30 30),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3505,Z7507,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3531,(R Z7522 u30 30),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z4598,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5550 u106 106),Z1871,Z1871⟩,⟨(R u124 Z2710 124),Z6442,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3759,(R Z7737 u30 30),(R u68 Z174 68)⟩,⟨(R Z1100 u30 30),(R Z5074 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2121 121),(R Z5760 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2885 u40 40) u64 64),Z6674,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z456,(R Z4133 u86 86),Z456,Z456⟩,⟨Z1330,(R Z5177 u86 86),Z1330,Z1330⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨(R u121 Z3040 121),Z6978,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4346 u27 27),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5424 u27 27),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u104 Z2498 104),Z6190,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u124 Z3296 124),(R Z7235 u47 47),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,Z7586,(R u65 Z28 65)⟩,⟨(R Z916 u86 86),Z4642,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5568,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u117 Z2739 117),(R Z6490 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3795,Z7772,(R (R Z250 u14 14) u38 38)⟩,⟨(R u87 Z1176 87),(R (R Z5096 u27 27) u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2191,(R Z5781 u106 106),Z2191,Z2191⟩,⟨(R u57 Z2920 57),Z6733,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4165 u86 86),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1378,(R Z5323 u27 27),Z1378,Z1378⟩,⟨Z2354,(R Z5989 u30 30),Z2354,Z2354⟩,⟨(R u124 Z3097 124),(R Z7036 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z695 78),Z4398,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),(R (R Z5467 u27 27) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z6254 u30 30),Z2582,Z2582⟩,⟨Z3353,(R Z7333 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3644,(R Z7647 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),Z4668,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 Z2004 104),(R Z5713 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2757 53),(R Z6538 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3832,(R (R Z7831 u47 47) u64 64),(R u4 Z340 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5140 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2225,Z5807,Z2225,Z2225⟩,⟨(R u121 Z2939 121),Z6821,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4256 u27 27),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1429 124),Z5372,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u79 Z2437 79),(R Z6062 u30 30),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7109,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4528,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1765,(R Z5487 u27 27),Z1765,Z1765⟩,⟨Z2639,Z6318,Z2639,Z2639⟩,⟨Z3415,Z7432,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3721,(R Z7684 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),Z4701,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z2061 104),Z5736,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2820 53),(R Z6592 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3879,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5158 u86 86),Z1288,Z1288⟩,⟨Z2247,Z5831,Z2247,Z2247⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6880 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z619,Z4297,Z619,Z619⟩,⟨Z1496,Z5398,Z1496,Z1496⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z6129 u30 30),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3211,(R Z7149 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z754 79),(R Z4566 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1822 4),(R Z5532 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,Z6370,Z2678,Z2678⟩,⟨Z3472,(R Z7460 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,Z7541,(R u1 Z14 1)⟩,⟨Z877,Z4617,Z877,Z877⟩,⟨(R u53 Z1888 53),Z5554,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2724 53),(R Z6453 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3763,(R Z7743 u30 30),(R u1 Z182 1)⟩,⟨(R u87 Z1157 87),(R Z5080 u86 86),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u121 Z2128 121),(R Z5764 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2899 104),(R Z6688 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4148 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1336,(R Z5182 u86 86),Z1336,Z1336⟩,⟨(R Z2319 u47 47),Z5868,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u124 Z3085 124),(R Z6992 u30 30),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4354 u27 27),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1611 32),(R Z5429 u27 27),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6206,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3314 u96 96),(R Z7248 u30 30),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R Z7627 u47 47),(R u65 Z33 65)⟩,⟨(R (R Z942 u23 23) u27 27),Z4646,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5573,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u117 Z2743 117),Z6498,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3801,Z7787,Z281⟩,⟨(R u87 Z1180 87),(R (R Z5101 u27 27) u86 86),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2210 u47 47),(R Z5788 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2927 57),Z6767,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4169 u86 86),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1388,(R Z5330 u106 106),Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z6010,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u124 Z3101 124),(R Z7067 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4406,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1703 65),(R (R Z5472 u27 27) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R Z6282 u47 47),Z2602,Z2602⟩,⟨Z3372,(R Z7367 u47 47),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3651,(R (R Z7651 u30 30) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),Z4673,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 Z2009 104),Z5718,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2780 117),(R Z6550 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3839,(R (R Z7847 u47 47) u64 64),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R Z5144 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2232,Z5813,Z2232,Z2232⟩,⟨(R u121 Z2943 121),Z6830,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4272,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1441 u96 96),(R Z5376 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u79 Z2442 79),Z6086,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7119,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4548,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z5492 u27 27),Z1788,Z1788⟩,⟨Z2658,Z6334,Z2658,Z2658⟩,⟨Z3422,Z7440,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3727,(R Z7688 u30 30),(R u68 Z162 68)⟩,⟨Z1023,Z4706,Z1023,Z1023⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5743,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6610,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1311 u30 30),(R Z5163 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2263 u60 60),Z5839,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2999,(R Z6916 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4312,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u78 Z1532 78),Z5404,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2483,Z6150,Z2483,Z2483⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7172 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z758,(R Z4574 u106 106),Z758,Z758⟩,⟨(R u4 Z1834 4),Z5536,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2692 u60 60),(R Z6390 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3489,(R Z7482 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R Z7560 u64 64),(R u65 Z20 65)⟩,⟨Z887,Z4624,Z887,Z887⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5559,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2729 53),Z6462,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3780,(R Z7759 u30 30),(R u65 Z207 65)⟩,⟨(R u87 Z1163 87),(R Z5084 u86 86),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2151,(R Z5769 u106 106),Z2151,Z2151⟩,⟨Z2903,(R (R Z6706 u47 47) u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4152 u86 86) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1340,(R Z5188 u86 86),Z1340,Z1340⟩,⟨Z2342,Z5958,Z2342,Z2342⟩,⟨(R u124 Z3089 124),Z7005,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4366 u27 27),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5457 u27 27),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6226,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3323,(R Z7277 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,Z7638,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z950 87),Z4651,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u102 Z1967 102),Z5579,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 Z2748 117),(R Z6522 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3808,(R (R Z7795 u47 47) u64 64),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1195,(R Z5107 u86 86),Z1195,Z1195⟩,⟨Z2216,Z5794,Z2216,Z2216⟩,⟨(R u121 Z2931 121),(R Z6790 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,(R Z4181 u86 86),Z546,Z546⟩,⟨Z1392,Z5334,Z1392,Z1392⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z6028 u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨Z3105,(R Z7079 u47 47),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z703 78),Z4415,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1726,(R Z5477 u27 27),Z1726,Z1726⟩,⟨Z2611,Z6294,Z2611,Z2611⟩,⟨Z3378,(R Z7401 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3684,(R Z7659 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z2013 104),Z5725,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z6558 u30 30) u47 47),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R (R Z7852 u47 47) u64 64),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R (R Z5149 u86 86) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z5819,Z2236,Z2236⟩,⟨(R u57 Z2951 57),(R Z6839 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4282,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1469 u30 30),Z5386,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u79 Z2446 79),(R Z6100 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3199,(R Z7129 u30 30),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z746 79),Z4552,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1803,(R Z5497 u27 27),Z1803,Z1803⟩,⟨Z2662,(R Z6346 u64 64),Z2662,Z2662⟩,⟨Z3428,(R Z7444 u30 30),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3733,(R Z7702 u47 47),(R u68 Z166 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4716,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5749,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u117 Z2846 117),(R Z6626 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3938,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R Z5167 u86 86),Z1316,Z1316⟩,⟨(R Z2267 u60 60),Z5845,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6943 u47 47),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4328 u27 27),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5411,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u104 Z2488 104),(R Z6166 u64 64),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3247,(R Z7192 u30 30),Z3247,Z3247⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4583 u106 106),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1853 68),Z5541,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2699,Z6402,Z2699,Z2699⟩,⟨Z3500,(R Z7500 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3587,Z7567,(R u65 Z24 65)⟩,⟨(R Z911 u86 86),Z4630,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1913 117),Z5564,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),Z6478,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3787,(R (R Z7765 u30 30) u64 64),(R u65 Z219 65)⟩,⟨(R u87 Z1169 87),(R (R (R Z5092 u27 27) u86 86) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2159,(R Z5774 u106 106),Z2159,Z2159⟩,⟨(R u57 Z2914 57),Z6716,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4158 u86 86),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1373,(R (R Z5317 u27 27) u106 106),Z1373,Z1373⟩,⟨Z2347,Z5974,Z2347,Z2347⟩,⟨(R u124 Z3093 124),(R Z7030 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4384 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1659,(R Z5462 u27 27),Z1659,Z1659⟩,⟨Z2560,Z6238,Z2560,Z2560⟩,⟨Z3339,(R (R Z7291 u47 47) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3637,(R Z7642 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z961 87),Z4656,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1990,Z5586,Z1990,Z1990⟩,⟨(R u117 Z2752 117),(R Z6533 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3828,Z7823,(R u87 (R u79 Z327 79) 87)⟩,⟨(R u32 Z1202 32),(R Z5113 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2221,Z5800,Z2221,Z2221⟩,⟨(R u121 Z2935 121),(R Z6817 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4186 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5365,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u79 Z2431 79),Z6046,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7091,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4514 u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1738 u38 38),(R Z5482 u27 27),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2623,(R Z6309 u30 30),Z2623,Z2623⟩,⟨Z3386,Z7427,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3712,Z7678,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z4693,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5731,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u53 Z2808 53),(R (R Z6565 u30 30) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3875,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 Z1277 121),(R (R Z5153 u86 86) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z5826,Z2240,Z2240⟩,⟨(R u57 Z2955 57),(R Z6855 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4291,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,Z5393,Z1473,Z1473⟩,⟨Z2467,Z6114,Z2467,Z2467⟩,⟨Z3206,Z7137,Z3206,Z3206⟩⟩,⟨⟨(R u79 Z750 79),(R Z4558 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,(R Z5502 u27 27),Z1814,Z1814⟩,⟨Z2667,Z6358,Z2667,Z2667⟩,⟨Z3446,(R Z7451 u30 30),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3739,(R (R Z7731 u47 47) u64 64),(R u68 Z170 68)⟩,⟨Z1077,Z4720,Z1077,Z1077⟩,⟨Z2083,(R Z5755 u106 106),Z2083,Z2083⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6642 u47 47),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4126 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R Z5172 u86 86),Z1325,Z1325⟩,⟨(R u124 Z2278 124),Z5852,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3036 121),(R Z6970 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4336 u27 27),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1591 79),(R Z5420 u27 27),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2492,Z6176,Z2492,Z2492⟩,⟨Z3261,Z7227,Z3261,Z3261⟩⟩,⟨⟨Z833,(R Z4587 u106 106),Z833,Z833⟩,⟨(R u68 Z1860 68),(R Z5545 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,Z6418,Z2704,Z2704⟩,⟨Z3506,Z7508,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37942 ok37942)
