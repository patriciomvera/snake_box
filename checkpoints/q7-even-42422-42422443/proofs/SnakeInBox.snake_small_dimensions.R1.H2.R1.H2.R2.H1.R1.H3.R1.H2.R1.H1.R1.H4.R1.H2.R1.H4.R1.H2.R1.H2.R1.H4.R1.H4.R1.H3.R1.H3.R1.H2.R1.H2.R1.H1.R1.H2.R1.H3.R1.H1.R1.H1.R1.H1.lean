import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36869 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440975) (lf 1153030367398641702) (lf 90119)) (node (lf 12013887651) (lf 1135006072748081204) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 9298167919530025418806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 124809066807384) (lf 1958091) (lf 1958091))) (node (node (lf 2885902347) (lf 3391869) (lf 104466221875262) (lf 2885902347)) (node (lf 11476967565) (lf 1080987066475348064) (lf 11476967565) (lf 11476967565)) (node (lf 6107603027) (lf 8265123241897275113548) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 12617613324) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122323) (lf 17046741118) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 138552290541646) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 1144052852273938516) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153056760108089528) (lf 855765299369590804) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 120407194820747) (lf 119855827861588) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548469) (lf 8412679166894570913844) (lf 1548469) (lf 1548469)) (node (lf 107598678076771388835266596) (lf 1022435872601735188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 792721501656055840) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3359067) (lf 104465416306736) (lf 1204363)) (node (lf 56628540153895) (lf 102265185271866) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638143177) (lf 927843783457488954) (lf 15638143177) (lf 15638143177)) (node (lf 16175177933) (lf 1022435875957178438) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155211) (lf 131950455947269) (lf 17181671612) (lf 1155211)) (node (lf 1450033) (lf 12080283700) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 9372026965513663807564) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 81373390077966) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 1135007170716205110) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505339063) (lf 139652339056726) (lf 135802505339063) (lf 135802505339063)) (node (lf 139103322218701) (lf 9372081014206750490710) (lf 139103322218701) (lf 139103322218701)) (node (lf 208915598835820) (lf 7969714098252183502870) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14832378005) (lf 1080981567373705302) (lf 14832378005) (lf 14832378005)) (node (lf 139650796044446) (lf 9298239976024551850036) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407143297191) (lf 16845586458) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 855771896439357472) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3457381) (lf 972874282844225584) (lf 122887)) (node (lf 3825541159) (lf 1135019266887614540) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 8412679170193105797178) (lf 14698504331) (lf 14698504331)) (node (lf 17114734831) (lf 1044959922616074328) (lf 17114734831) (lf 17114734831))) (node (node (lf 927828394254614662) (lf 139648580960263) (lf 13154107460) (lf 927828394254614662)) (node (lf 12148170915) (lf 125356540198966) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 8855419053356566134862) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 140750105985038) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410069) (lf 1144016568389681157) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 131956831289446) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 8855464099248444571744) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 140750106050582) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014166282395) (lf 1144039658604183652) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624729795) (lf 8265060179407863906358) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 1022435873675477028) (lf 15638257893) (lf 15638257893)) (node (lf 3260711) (lf 6789194542823244169252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646727) (lf 3441009) (lf 108863999754296) (lf 1646727)) (node (lf 15637815465) (lf 138549069316180) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 9372026955618059157562) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014896) (lf 87970325725196) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1543675923) (lf 14630469637) (lf 15571058792) (lf 1543675923)) (node (lf 101716973740197) (lf 113263388508236) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332377) (lf 9372081009808703979598) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249001657) (lf 87970862596116) (lf 17249001657) (lf 17249001657))) (node (node (lf 50031738707987) (lf 113255335444485) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 8043699249423435006004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214430691488) (lf 1022407284762116108) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3227907) (lf 855768597904474138) (lf 3227907) (lf 3227907))) (node (node (lf 1297089471455625232) (lf 13825720398) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878448541828) (lf 1144014369366638646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909411) (lf 1044959919931719728) (lf 909411) (lf 909411)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 17181229094) (lf 155659)) (node (lf 10773132748219717271556) (lf 927841589400289334) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646665) (lf 8855473083357955145782) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 15235268670) (lf 2056395) (lf 2056395))) (node (node (lf 10403045515) (lf 3506557) (lf 140750643232836) (lf 10403045515)) (node (lf 12685025421) (lf 1135032461027147876) (lf 12685025421) (lf 12685025421)) (node (lf 6107586627) (lf 9371927886321861476428) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 990899679556829196) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645284720644) (lf 1008905281637974068) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 15033172052) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439131) (lf 9298140915524447191126) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007707) (lf 14765162516) (lf 1007707) (lf 1007707))) (node (node (lf 10805797013) (lf 131948912214021) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 8412697181293080428596) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 1022408384944848918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244303) (lf 828750298675085344) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7305793455477668479024) (lf 1597587)) (node (lf 100616656707747) (lf 1026922980225876026) (lf 100616656707747) (lf 100616656707747)) (node (lf 6107537483) (lf 8412643141396086767674) (lf 6107537483) (lf 6107537483)) (node (lf 1941733) (lf 15235481688) (lf 1941733) (lf 1941733))) (node (node (lf 13758505101) (lf 1294343) (lf 1153029269497610302) (lf 13758505101)) (node (lf 16174686377) (lf 125356405981236) (lf 16174686377) (lf 16174686377)) (node (lf 12544308436063486509076) (lf 1135020364117213262) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852564565) (lf 82472901722126) (lf 7852564565) (lf 7852564565))) (node (node (lf 118209782210711) (lf 1144014369970962486) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (node (lf 1135030266232520908) (lf 9298167939321234718810) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9445872513900345131228) (lf 747680007824130070) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684796045) (lf 1026940570868416602) (lf 12684796045) (lf 12684796045)) (node (lf 4228259873) (lf 7600896327959819272246) (lf 4228259873) (lf 4228259873)) (node (lf 9076843046387410583718) (lf 138001327063072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293467) (lf 108862389141536) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1171591) (lf 3457383) (lf 855787295641944120) (lf 1171591)) (node (lf 7046766629) (lf 981897979068366926) (lf 7046766629) (lf 7046766629)) (node (lf 1495254455082893324) (lf 8265123232001670463546) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 17114718415) (lf 17181728862) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 12214902838) (lf 140752253911108) (lf 3288473615)) (node (lf 12282388627) (lf 139650191573046) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 8486511193479468286030) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 9530228750) (lf 2089207) (lf 2089207))) (node (node (lf 5973155865) (lf 112155823800325) (lf 5973155865) (lf 5973155865)) (node (lf 12416639145) (lf 139654083887216) (lf 12416639145) (lf 12416639145)) (node (lf 193520556818464) (lf 9371981940512506298464) (lf 193520556818464) (lf 193520556818464)) (node (lf 1153061709118554302) (lf 17181098006) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 87421577519247) (lf 1144040757645852677) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 9371864823832450269238) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 1022413883576811558) (lf 15638257833) (lf 15638257833)) (node (lf 3309873) (lf 990893084097576996) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3539313) (lf 14765457464) (lf 1646725)) (node (lf 3959775267) (lf 1026938373388664918) (lf 3959775267) (lf 3959775267)) (node (lf 12322920480632667160590) (lf 8412643151291691417676) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1153054011597586608) (lf 1153011673955860492) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3422773267) (lf 15033171973) (lf 17181769832) (lf 3422773267)) (node (lf 103916265447589) (lf 123158993305676) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792317210304249880) (lf 1080981565829988436) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248985305) (lf 1153011674492731412) (lf 17248985305) (lf 17248985305))) (node (node (lf 10671579283) (lf 981897977524863054) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 9371864822732938641460) (lf 105015911276699) (lf 105015911276699)) (node (lf 811043) (lf 124807187382286) (lf 811043) (lf 811043)) (node (lf 3514795) (lf 17181130778) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954577) (lf 15033679968) (lf 123705863954577) (lf 123705863954577)) (node (lf 98530627489893313900199942) (lf 8855401025763917086774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 15235219512) (lf 811083) (lf 811083)) (node (lf 3522881) (lf 6789194543922755797030) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 828759094768107568) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 1008906382693105718) (lf 12148056227) (lf 12148056227)) (node (lf 5973286981) (lf 9372080996614564446262) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 140752723623998) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 3408255) (lf 14497054808) (lf 13624369291)) (node (lf 15906349221) (lf 1144040759793533030) (lf 15906349221) (lf 15906349221)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 14765096972) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 918834388602028086) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 16912449620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020867820241050) (lf 9371954913417183887446) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056411) (lf 8560262109091584475156) (lf 2056411) (lf 2056411))) (node (node (lf 10403094669) (lf 139646903238740) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 9371927873127721943092) (lf 69823216705591) (lf 69823216705591)) (node (lf 65428391796839) (lf 16845553686) (lf 65428391796839) (lf 65428391796839)) (node (lf 3227925) (lf 972880884343177248) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3375457) (lf 108863462883376) (lf 106501)) (node (lf 819747502366670982) (lf 927853684028194892) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893214411) (lf 963872580610719802) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 1859678) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 117658348478550) (lf 17181425726) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 139650057355316) (lf 3691421747) (lf 3691421747)) (node (lf 65427317923927) (lf 8412679181188222074958) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007269) (lf 7305658328797149446158) (lf 2007269) (lf 2007269))) (node (node (lf 7896026205551489900678) (lf 102260219002885) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 126458870415456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001999) (lf 9298185953719744233562) (lf 53332690001999) (lf 53332690001999)) (node (lf 9335178535360133824700) (lf 101165136543766) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 846764701211852940) (lf 1144034161180262490) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 175926021586976) (lf 8412553067204515938358) (lf 175926021586976) (lf 175926021586976)) (node (lf 62129454243913) (lf 1022435873407041568) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359011) (lf 127554087092256) (lf 3359011) (lf 3359011)))) (node (node (node (lf 204807) (lf 3342697) (lf 140750106329144) (lf 204807)) (node (lf 11342766245) (lf 1135020366399242318) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629957) (lf 9371927876426256826426) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577312605488510992432) (lf 5903624713299868942348) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 13825515598) (lf 17181491270) (lf 9731956877)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068054) (lf 8486529207877977800782) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783975) (lf 140747018584078) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 1008918475777507404) (lf 14563877015) (lf 14563877015)) (node (lf 833265998702641304) (lf 9371765743541136310324) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709890961569) (lf 9298194966416557129828) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249067249) (lf 87971265249306) (lf 17249067249) (lf 17249067249))) (node (node (lf 720663361889681550) (lf 1144046255673950320) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 55531042086981) (lf 8855364996966898057270) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 15235072038) (lf 15638241449) (lf 15638241449)) (node (lf 3408183) (lf 120958896865316) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384601) (lf 3473779) (lf 120958627856440) (lf 1384601)) (node (lf 1532075) (lf 1144031963700510806) (lf 1532075) (lf 1532075)) (node (lf 130855776895174) (lf 9371873843126332932172) (lf 130855776895174) (lf 130855776895174)) (node (lf 958515) (lf 846777894411108364) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 15435874309) (lf 140753058463838) (lf 14161191059)) (node (lf 134702591025301) (lf 139651667968076) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272265) (lf 1135026961187029076) (lf 15101272265) (lf 15101272265)) (node (lf 17248887001) (lf 7969822183543728963604) (lf 17248887001) (lf 17248887001))) (node (node (lf 12550627475) (lf 1080977167783411717) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 9371873829932193398836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 1022405086275698708) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 1153011675298037792) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 16912728188) (lf 1335331) (lf 1335331)) (node (lf 118211393167559) (lf 8412697182392592056374) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 140752723574840) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260743) (lf 828753597209968678) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 12617908272) (lf 1138823)) (node (lf 15369314469) (lf 1135007172259708982) (lf 15369314469) (lf 15369314469)) (node (lf 14564270279) (lf 8265060181606887161914) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 1044959921273897028) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 2097340) (lf 9887797105876965343236)) (node (lf 1062946280492531852) (lf 100067638165556) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 48933972369477) (lf 8855473095452583051340) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 972854491634925580) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 1008906381149601846) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 125358687682646) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977997) (lf 8855473100950141190230) (lf 123709890977997) (lf 123709890977997)) (node (lf 1711436586065756268) (lf 84672461881366) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832328845) (lf 1008923973335646294) (lf 14832328845) (lf 14832328845)) (node (lf 140200551833759) (lf 9298185932829023305780) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563847118798918) (lf 1044959918186889238) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 140750106132512) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155205) (lf 3514795) (lf 14765391920) (lf 1155205)) (node (lf 1035927981061849222) (lf 1008918477321011276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198019) (lf 1135009369000935482) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 2097379) (lf 8523735143) (lf 8523735143))) (node (node (lf 711647915559436422) (lf 126454441500774) (lf 1153049060707205182) (lf 711647915559436422)) (node (lf 3959873587) (lf 12214501430) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 9371909873022863589454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 846777894545326094) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797335) (lf 1080966172666970117) (lf 2214797335) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 126459138850916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 9298239996915272777818) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902398014) (lf 891816090379272214) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 990895282450497676) (lf 1135030260460388448) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 97322144410151951708749891) (lf 7600977392753112088630) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13282128667113555558440) (lf 1022408385884373028) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227941) (lf 140752253616160) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1106053) (lf 3506539) (lf 8560145035292481929272) (lf 1106053)) (node (lf 11879653541) (lf 123155906297940) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 9371954898024021098554) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419363505) (lf 82472767504396) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456909) (lf 1089620) (lf 14496284760) (lf 11879456909)) (node (lf 11363716797751741530148) (lf 126456320278586) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777753) (lf 9298194954321929224270) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7969669061156398088212) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458905) (lf 1135019265344110668) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957909034) (lf 8855274923874838855732) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709823844512) (lf 9372081023002843512934) (lf 123709823844512) (lf 123709823844512)) (node (lf 17249050849) (lf 101165404979226) (lf 17249050849) (lf 17249050849))) (node (node (lf 855771350710796430) (lf 12080889908) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125907840344261) (lf 981884780365381686) (lf 125907840344261) (lf 125907840344261)) (node (lf 909421) (lf 140752723427366) (lf 909421) (lf 909421)) (node (lf 3440955) (lf 1153029267752779812) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3449251) (lf 891817192441036862) (lf 1138699)) (node (lf 11879669925) (lf 1080983767940464730) (lf 11879669925) (lf 11879669925)) (node (lf 130855776862350) (lf 1080976068271833164) (lf 130855776862350) (lf 130855776862350)) (node (lf 811091) (lf 828739303558807564) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 16912523388) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 123159127523406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909905947) (lf 1135033558256894036) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153056760913527000) (lf 120958896734228) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14698373275) (lf 1144027564110495822) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021045) (lf 1135006070466052148) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 1022421578950361108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 8560036935707285307424) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 963869286907691060) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 9371927874227233570870) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941707) (lf 124807858847814) (lf 1941707) (lf 1941707)) (node (lf 3457357) (lf 104464745218086) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 14765309990) (lf 155655)) (node (lf 8338730055520019054755) (lf 1144013272002838580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 9371954895824997842998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 15235514556) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3416479) (lf 1044939579771912254) (lf 9597722763)) (node (lf 12685025445) (lf 1135030262003892320) (lf 12685025445) (lf 12685025445)) (node (lf 5704933443) (lf 8412697194487219961932) (lf 5704933443) (lf 5704933443)) (node (lf 2056437) (lf 120958896668684) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 17046683655) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796967) (lf 139651802185806) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388194831515674) (lf 8265123247394833252438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153055660596461752) (lf 990899680093700116) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 120409073901723) (lf 123154362794068) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 9298122882434240004148) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 124809334915092) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293453) (lf 1153018272367902752) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3391835) (lf 990896383437815856) (lf 1335435)) (node (lf 10846928731713944436742) (lf 963872585442574394) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1044953874296258756) (lf 7896134307331279798330) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1974509) (lf 124809335324742) (lf 1974509) (lf 1974509))) (node (node (lf 13758472331) (lf 139647037456389) (lf 17181409374) (lf 13758472331)) (node (lf 7583703081) (lf 117659824472116) (lf 7583703081) (lf 7583703081)) (node (lf 12544182333624451366932) (lf 9372081008709192351820) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566565) (lf 666610816484802574) (lf 8389566565) (lf 8389566565))) (node (node (lf 100615985488019) (lf 1144014369366392837) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 123159932829786) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 8412724223781565628506) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719069) (lf 846767999477399574) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12684894349) (lf 1135024762902249558) (lf 12684894349) (lf 12684894349)) (node (lf 139650796011678) (lf 9372026952319524274228) (lf 139650796011678) (lf 139650796011678)) (node (lf 135805189808295) (lf 124809334964250) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195163) (lf 1153025968949411872) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3506533) (lf 120958090985520) (lf 188423)) (node (lf 7046766631) (lf 1144026466142371916) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 8855401027962940342330) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 15235514462) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 139648581034110) (lf 127556503011396) (lf 1187857)) (node (lf 12148170899) (lf 126456051843126) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 9298140911126400680014) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 104463134605326) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1144016568389681159) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974313) (lf 138553901154406) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332690018337) (lf 9298185957018279116896) (lf 53332690018337) (lf 53332690018337)) (node (lf 1153061709118619886) (lf 104463671476246) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 88521357582479) (lf 1144039658134208519) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161600707) (lf 8412634131997808754742) (lf 14161600707) (lf 14161600707)) (node (lf 16175145191) (lf 124809335046180) (lf 16175145191) (lf 16175145191)) (node (lf 3309863) (lf 96768029491236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3457393) (lf 990900782021263416) (lf 1187973)) (node (lf 15637881001) (lf 139648580960340) (lf 15637881001) (lf 15637881001)) (node (lf 43435743043599) (lf 9372080998813587701818) (lf 43435743043599) (lf 43435743043599)) (node (lf 1085498367919587504) (lf 7969714092754625363980) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812111379) (lf 14630821978) (lf 2097372) (lf 1812111379)) (node (lf 101716973740181) (lf 13690896460) (lf 101716973740181) (lf 101716973740181)) (node (lf 103971162662587912732344344) (lf 1008923970718318676) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577798361) (lf 7969714097152671875092) (lf 16577798361) (lf 16577798361))) (node (node (lf 50031738707979) (lf 113258758045774) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559987) (lf 8265060178308352278580) (lf 105016045559987) (lf 105016045559987)) (node (lf 827491) (lf 1022418279878557708) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 1153029267081691162) (lf 3260675) (lf 3260675))) (node (node (lf 10805829785) (lf 1294420) (lf 10805829785) (lf 10805829785)) (node (lf 1026932878649892996) (lf 8043744286519220420662) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1007727) (lf 140752723509296) (lf 1007727) (lf 1007727)) (node (lf 3375425) (lf 17181212708) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 140752253665318) (lf 286731)) (node (lf 10773348921001831055364) (lf 100066162016310) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528773) (lf 9371981917422762115126) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 16845881406) (lf 2056363) (lf 2056363))) (node (node (lf 11476787339) (lf 3539325) (lf 13289095238) (lf 11476787339)) (node (lf 15906349233) (lf 1144039660281905252) (lf 15906349233) (lf 15906349233)) (node (lf 6107586579) (lf 8412724216084984234060) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 882782499087351820) (lf 2056439) (lf 2056439))) (node (node (lf 10268876947) (lf 1080962874132037637) (lf 10268876947) (lf 10268876947)) (node (lf 34638307581975) (lf 15301640276) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 9371927891819419615318) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007675) (lf 9932881940) (lf 1007675) (lf 1007675))) (node (node (lf 10805797005) (lf 131950455947348) (lf 10805797005) (lf 10805797005)) (node (lf 4228341815) (lf 8486484157588052852788) (lf 4228341815) (lf 4228341815)) (node (lf 9003056068993060733092) (lf 124807187447830) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260687) (lf 1153022670414479392) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3539291) (lf 107763951239216) (lf 1597603)) (node (lf 127004935774371) (lf 1080966175754420282) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107553867) (lf 8855364999165921312826) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 16846094424) (lf 16980484301) (lf 16980484301))) (node (node (lf 1679501) (lf 113260301967438) (lf 118760007204926) (lf 1679501)) (node (lf 16174686353) (lf 126455917625396) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1144027563506171982) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 846764700405596174) (lf 7852564533) (lf 7852564533))) (node (node (lf 6715326495144419672198) (lf 918836583665713157) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 138553095848026) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 9371954915616207143002) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131196) (lf 96767089967126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832279693) (lf 1035947770123173978) (lf 14832279693) (lf 14832279693)) (node (lf 3825606689) (lf 7896044233139708969014) (lf 3825606689) (lf 3825606689)) (node (lf 9076870067985174806694) (lf 1022424878290599968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211553) (lf 118757993938976) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3211625) (lf 12617973816) (lf 1237127)) (node (lf 3825606697) (lf 1008919576832639054) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 8412697184591615311930) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144046262788341966) (lf 140753059471464) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 2214731789) (lf 12483338298) (lf 14765572166) (lf 2214731789)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 8855446074954330406990) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023655) (lf 127552879132686) (lf 2023655) (lf 2023655))) (node (node (lf 10268893333) (lf 963882476215304197) (lf 10268893333) (lf 10268893333)) (node (lf 12416639129) (lf 139654889193596) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457315872) (lf 9298240000213807661152) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 1148555360443678910) (lf 140752253534230) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014032031895) (lf 1144040758115811430) (lf 105014032031895) (lf 105014032031895)) (node (lf 46734412128323) (lf 7896134305132256542774) (lf 46734412128323) (lf 46734412128323)) (node (lf 16175145189) (lf 124807187578918) (lf 16175145189) (lf 16175145189)) (node (lf 3375413) (lf 8560118002699601379364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253521) (lf 3359091) (lf 12348801080) (lf 1253521)) (node (lf 3959775243) (lf 1035945572643422294) (lf 3959775243) (lf 3959775243)) (node (lf 12322920488879339945998) (lf 8486430127586663841868) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974965) (lf 91268860657676) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 15033475168) (lf 120960775340120) (lf 10134659219)) (node (lf 103916265447573) (lf 126457528238156) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272279) (lf 1135024762163740756) (lf 15101272279) (lf 15101272279)) (node (lf 17248985273) (lf 96766955749396) (lf 17248985273) (lf 17248985273))) (node (node (lf 10671579275) (lf 1008919575289135182) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 8043708256622689763380) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 15234875406) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 140752253567002) (lf 3547567) (lf 3547567))) (node (node (lf 15100813465) (lf 15302115428) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 9298122883533751631926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 16845832248) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 8560081975002093977638) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 8560118009296671146032) (lf 1138821)) (node (lf 15369281699) (lf 1026920781202620470) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 7600977394952135344186) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 15235317828) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 1802428) (lf 7453250302387237781643)) (node (lf 15906152589) (lf 1135039058096914544) (lf 15906152589) (lf 15906152589)) (node (lf 14698569923) (lf 9371954907919625748556) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 9396011020) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 927841587856785462) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 17046683732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820175514) (lf 8486529212276024311894) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056379) (lf 140752253517844) (lf 2056379) (lf 2056379))) (node (node (lf 12684845205) (lf 139646433132551) (lf 12684845205) (lf 12684845205)) (node (lf 105015911309471) (lf 9298167918430513791028) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029942616103) (lf 1022435872735952918) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277077) (lf 120958896832544) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3408225) (lf 990900781484392496) (lf 172037)) (node (lf 1035920284480454790) (lf 112160789921868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 981886979388637242) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 2056286) (lf 7584211047) (lf 7584211047))) (node (node (lf 87420906365067) (lf 119857371734106) (lf 990910678028714046) (lf 87420906365067)) (node (lf 3959857203) (lf 102266795671606) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 8486466157483194499150) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007221) (lf 91268994875406) (lf 2007221) (lf 2007221))) (node (node (lf 7896026205551422750854) (lf 981886982408585274) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 9371972930014716657754) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 990893083158052886) (lf 2089087) (lf 2089087))) (node (node (lf 990879889287708812) (lf 1026943869403299936) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1441185969377509408) (lf 8855274924974350483510) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454243881) (lf 124809335013408) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457315) (lf 17181179936) (lf 3457315) (lf 3457315)))) (node (node (node (lf 204817) (lf 3359083) (lf 104465953177656) (lf 204817)) (node (lf 11879653543) (lf 1144027565653999694) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 8412724206189379584058) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662171696) (lf 6051198665889813790732) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10805715087) (lf 13825064967) (lf 140752253927494) (lf 10805715087)) (node (lf 29140480991253) (lf 119859250413626) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 8855464089352839921742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 5903633724897170210836) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 1026932871938015237) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 7527109350565335220276) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 9371981942711529554020) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067233) (lf 7969714100451206758426) (lf 17249067233) (lf 17249067233))) (node (node (lf 855771900802187414) (lf 1144046255808168048) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 112713432342723) (lf 9298086854736732602422) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175145161) (lf 16845684774) (lf 16175145161) (lf 16175145161)) (node (lf 3424567) (lf 140750106165284) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646745) (lf 3506547) (lf 1044956072177893432) (lf 1646745)) (node (lf 1400971) (lf 1008926173902405722) (lf 1400971) (lf 1400971)) (node (lf 113813011087502) (lf 981896874993287244) (lf 113813011087502) (lf 113813011087502)) (node (lf 974947) (lf 7010591487311040937996) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 15436128358) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 13825114190) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272217) (lf 1144034160575987796) (lf 15101272217) (lf 15101272217)) (node (lf 17248886969) (lf 990893083023835156) (lf 17248886969) (lf 17248886969))) (node (node (lf 14698111123) (lf 1080977169192976462) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 963869282075836468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 1022407285298987028) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 846768000148488224) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 17046945918) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 8486484158687564480566) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958125) (lf 124807321976894) (lf 1958125) (lf 1958125)) (node (lf 3342663) (lf 8560118003799113007142) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 972880885416919088) (lf 1204359)) (node (lf 15369412773) (lf 1144014371514466358) (lf 15369412773) (lf 15369412773)) (node (lf 15638012103) (lf 8855355991966666555450) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 140752723673156) (lf 8389501005) (lf 8389501005))) (node (node (lf 1207006482449645572) (lf 112159246352389) (lf 120960776110168) (lf 1207006482449645572)) (node (lf 1062952877965000844) (lf 102266661453876) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 46734814781461) (lf 9298194953222417596492) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 120955675066380) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238889312262) (lf 1026920779524898870) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107957911) (lf 126458199326806) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 9371981935014948159574) (lf 15101305051) (lf 15101305051)) (node (lf 208915598884980) (lf 6789122477532624715798) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14832607387) (lf 1026938371845161046) (lf 14832607387) (lf 14832607387)) (node (lf 105015844192414) (lf 9371972909123995729972) (lf 105015844192414) (lf 105015844192414)) (node (lf 108203214782563847118798886) (lf 124807187480602) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 104464342564896) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1220741) (lf 3375461) (lf 11811930160) (lf 1220741)) (node (lf 1384489) (lf 1026932875830526028) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 1144016568389894202) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 2097403) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600770206283894702214) (lf 131951999623280) (lf 108864805060676) (lf 7600770206283894702214)) (node (lf 3691405347) (lf 117659958689846) (lf 3691405347) (lf 3691405347)) (node (lf 103366625961301253300994070) (lf 8265123242996786741326) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 101164599672846) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 1080966174076698682) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 131956697071716) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 9372026973210245202010) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544365527102) (lf 12617695254) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 990895282853150860) (lf 1144037459715145824) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 13356277955) (lf 918834385179476022) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960348811304) (lf 124807187562532) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309861) (lf 140748226543648) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3285391) (lf 1153025970560024632) (lf 1187975)) (node (lf 12416524453) (lf 125354929586260) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097464460) (lf 9298185936127558189114) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419347121) (lf 675616916227932172) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879587985) (lf 14362386518) (lf 127557845188696) (lf 11879587985)) (node (lf 11363716797751741530132) (lf 131953878499386) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287348821) (lf 9371981930616901648462) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 1153003977911222292) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942553) (lf 1144026463994478597) (lf 14563942553) (lf 14563942553)) (node (lf 11585104751532957909018) (lf 9297996781644673400884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214430691488) (lf 9372081028500401651824) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 17248952545) (lf 828747000140202010) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 12215107638) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 1026920777310175286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893027) (lf 124807187660848) (lf 893027) (lf 893027)) (node (lf 3473723) (lf 108862657576996) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006739467) (lf 3187075) (lf 12752224318) (lf 1006739467)) (node (lf 12685025451) (lf 1135026963469008986) (lf 12685025451) (lf 12685025451)) (node (lf 1071970524325265550) (lf 1144026463994544204) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811059) (lf 8560117989505461846028) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 16912449543) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 125358150811726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909840411) (lf 1144040757645852756) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153056760913526968) (lf 140750106034196) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 102815008776339) (lf 117653516222469) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548475) (lf 1144013269855010868) (lf 1548475) (lf 1548475)) (node (lf 107598678076773038304280644) (lf 1022424877485293588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 846773497706709024) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 981883685417205812) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 8412724203990356328502) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 1540195) (lf 1941675) (lf 1941675)) (node (lf 3490125) (lf 855775194974240806) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286727) (lf 3490127) (lf 11140841510) (lf 286727)) (node (lf 1351717) (lf 837769596852715574) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 8486529194683838267446) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 127558584074344) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 3441021) (lf 13154877508) (lf 11476770955)) (node (lf 11879620749) (lf 1144037461258649696) (lf 11879620749) (lf 11879620749)) (node (lf 5704933395) (lf 8486484170782192386124) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 140750105968652) (lf 2007267) (lf 2007267))) (node (node (lf 10182836929063844724740) (lf 17046757502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 14362001492) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825607806998102042) (lf 8412697199984778100822) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024123) (lf 1153029266679037972) (lf 1024123) (lf 1024123))) (node (node (lf 120409073868947) (lf 125353251864660) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091061) (lf 9371909858729212428340) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229124) (lf 1044959918052671508) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162383) (lf 101165807632416) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3440987) (lf 855780692532379696) (lf 1597579)) (node (lf 10847144904496058220550) (lf 981886983952089146) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 8043708259921224646714) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 124807858077766) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758472331) (lf 1294341) (lf 990899682912272446) (lf 13758472331)) (node (lf 7583703057) (lf 119858847760436) (lf 7583703057) (lf 7583703057)) (node (lf 12544308436063486623764) (lf 963883575726997582) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566549) (lf 6124994650483552600078) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532435) (lf 1144014369836744758) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 125358956118106) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980386013) (lf 8486511200076538052698) (lf 16980386013) (lf 16980386013)) (node (lf 141304224522429) (lf 7305658333195195957270) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832377997) (lf 1144031962157006934) (lf 14832377997) (lf 14832377997)) (node (lf 4228325425) (lf 9372080995515052818484) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 1044959918455324698) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244315) (lf 107762877497376) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3359079) (lf 140752253747248) (lf 319495)) (node (lf 3288670245) (lf 113260301549646) (lf 3288670245) (lf 3288670245)) (node (lf 1495254455082893380) (lf 9298122885732774887482) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 17114718439) (lf 127558584336488) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 12080021509) (lf 17181474884) (lf 1140973581)) (node (lf 12550856883) (lf 131953610063926) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 9371927887421373104206) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 107761669537806) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 927853678659469317) (lf 3825475609) (lf 3825475609)) (node (lf 101717107974297) (lf 139653412798566) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556818520) (lf 9371972933313251541088) (lf 193520556818520) (lf 193520556818520)) (node (lf 9445881521099734106302) (lf 14765178902) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014166282391) (lf 1144039658738401380) (lf 105014166282391) (lf 105014166282391)) (node (lf 14161633475) (lf 8486421108292781178934) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404841) (lf 1044959919126413348) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309867) (lf 8560081973902582349860) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1253509) (lf 3482023) (lf 891813887597920312) (lf 1253509)) (node (lf 8560118009301034123428) (lf 981902377114878038) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232104501263) (lf 8043708269816829296716) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011731837104) (lf 90169349013516) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5570207763) (lf 14630469639) (lf 15570108510) (lf 5570207763)) (node (lf 103915996995749) (lf 117661435084876) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691760790363645214744) (lf 1026938369496236116) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577667257) (lf 990879888884105236) (lf 16577667257) (lf 16577667257))) (node (node (lf 1270046982567772170) (lf 963883575726948357) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105016045559963) (lf 8855355988668131672116) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 15234859020) (lf 843875) (lf 843875)) (node (lf 3293443) (lf 10335535130) (lf 3293443) (lf 3293443))) (node (node (lf 10805829777) (lf 14362591318) (lf 10805829777) (lf 10805829777)) (node (lf 1630279) (lf 8412679167994082541622) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 124807187726392) (lf 909387) (lf 909387)) (node (lf 3408193) (lf 1044956070835716132) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 140748629196838) (lf 548875)) (node (lf 88255274414891845003001860) (lf 963870386419318838) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 9298239977124063477814) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 1022435875420307518) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 3359103) (lf 972886383780364358) (lf 13624270987)) (node (lf 15906250893) (lf 1080990365010231398) (lf 15906250893) (lf 15906250893)) (node (lf 14698602707) (lf 8486511192379956658252) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 1153029266142167052) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 1144013270325116980) (lf 12147925139) (lf 12147925139)) (node (lf 65424633159703) (lf 15435874388) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 8412724221582542372950) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072827) (lf 127553281785876) (lf 2072827) (lf 2072827))) (node (node (lf 12684894363) (lf 138547525812308) (lf 12684894363) (lf 12684894363)) (node (lf 8523341883) (lf 8855419039062914973748) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 1022425977131155478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178773) (lf 891816091050360864) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 990899681972748336) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 1135009371282964538) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107521091) (lf 9298086856935755857978) (lf 6107521091) (lf 6107521091)) (node (lf 2072813) (lf 1859804) (lf 2072813) (lf 2072813))) (node (node (lf 1171471) (lf 10603888645) (lf 14765506622) (lf 1171471)) (node (lf 131953274978448) (lf 131953475846196) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232775721043) (lf 8043744299713359953998) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852433461) (lf 87970459942926) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 918836583665713159) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 139652607492186) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 8486529214475047567450) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445872513900345000124) (lf 990888685111476246) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607381) (lf 1080983766396960858) (lf 14832607381) (lf 14832607381)) (node (lf 175926021652528) (lf 8043618185729653817398) (lf 175926021652528) (lf 175926021652528)) (node (lf 1908841) (lf 15235022880) (lf 1908841) (lf 1908841)) (node (lf 3244321) (lf 14765260832) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3228009) (lf 120958897029176) (lf 1368199)) (node (lf 7046832169) (lf 1035941174596911182) (lf 7046832169) (lf 7046832169)) (node (lf 1495254455082844172) (lf 8855419042361449857082) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 12483354682) (lf 13288325190) (lf 3288473613)) (node (lf 12550824083) (lf 113262180548666) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 9298167932724164952142) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023639) (lf 17181032462) (lf 2023639) (lf 2023639))) (node (node (lf 10805780631) (lf 963882479503720524) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 819754093865517108) (lf 12416622761) (lf 12416622761)) (node (lf 193520556769312) (lf 9372026976508780085344) (lf 193520556769312) (lf 193520556769312)) (node (lf 17249067261) (lf 1044917583902130198) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014032031887) (lf 1144040757645852679) (lf 105014032031887) (lf 105014032031887)) (node (lf 55530505150531) (lf 8043708257722201391158) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789388489) (lf 1022424878693253158) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424565) (lf 855787294299766820) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3391859) (lf 127555697705016) (lf 1384593)) (node (lf 1342104577679573002) (lf 1080981568917209174) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 113813078204559) (lf 8855365009061525962828) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 96766418878476) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 15033491552) (lf 140751984640088) (lf 10403094675)) (node (lf 101716973625493) (lf 131955086458956) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 1144031961552699476) (lf 14564384969) (lf 14564384969)) (node (lf 16443580633) (lf 990888684977258516) (lf 16443580633) (lf 16443580633))) (node (node (lf 12550660251) (lf 1026933971449659397) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 8265069185507607035956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892579) (lf 16845488142) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 140747823890458) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 15436333158) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986883) (lf 9371909859828724056118) (lf 113812943986883) (lf 113812943986883)) (node (lf 1007659) (lf 124809335210040) (lf 1007659) (lf 1007659)) (node (lf 3457347) (lf 846777896155938854) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1153022671488221232) (lf 1335429)) (node (lf 125906229436579) (lf 1035927980457377846) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 918836584202731578) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 1022435875822960708) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 3473791) (lf 1540190) (lf 1155085)) (node (lf 846773498378748044) (lf 1144046257351671920) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14698569875) (lf 8855464088253328293964) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 127552744914956) (lf 2056403) (lf 2056403))) (node (node (lf 10256632912558071889926) (lf 100064618512438) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730988573316399126) (lf 119861129461846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224362949183415074970) (lf 9298185951520720978006) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 140747421237268) (lf 2072701) (lf 2072701))) (node (node (lf 14832328853) (lf 139647037456468) (lf 14832328853) (lf 14832328853)) (node (lf 140200551866551) (lf 9371954894725486215220) (lf 140200551866551) (lf 140200551866551)) (node (lf 65427989127239) (lf 124809334931478) (lf 65427989127239) (lf 65427989127239)) (node (lf 3293461) (lf 103364831199264) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3473761) (lf 8560181059691454447664) (lf 303109)) (node (lf 8486322021408760414342) (lf 963882481047224396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698520779) (lf 1026922976333430842) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 15571116136) (lf 8523751535) (lf 8523751535))) (node (node (lf 113810124972175) (lf 123155906617440) (lf 140752253861950) (lf 113810124972175)) (node (lf 3557187619) (lf 112162400469046) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 8855401038958056620110) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 96766553096206) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1026922976333217797) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 138553498501216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 9298194960918998990938) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902529118) (lf 828744801116946454) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990895282853200020) (lf 1035951068658057312) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175925618933792) (lf 9297996782744185028662) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454227529) (lf 1044959918857977888) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178789) (lf 990910676015448096) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598033) (lf 3391851) (lf 990896383974686776) (lf 598033)) (node (lf 12416524455) (lf 117658348077140) (lf 12416524455) (lf 12416524455)) (node (lf 1062970472097464516) (lf 8855446063959214129210) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662138928) (lf 7231790286609372577804) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11879456911) (lf 13825531982) (lf 140750776680518) (lf 11879456911)) (node (lf 31339638464533) (lf 123157785346106) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270018969750) (lf 9298185947122674466894) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114783927) (lf 6789077440436839301140) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393365) (lf 1080976068271767557) (lf 12416393365) (lf 12416393365)) (node (lf 34638576050203) (lf 7600896326860307644468) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345441441) (lf 9372081021903331885156) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358904033) (lf 1153011674895384602) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 855771900802187406) (lf 1144052852273938439) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125907571876035) (lf 9371873831031705026614) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175145129) (lf 1022435873809694758) (lf 16175145129) (lf 16175145129)) (node (lf 3359035) (lf 990896382632509476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646761) (lf 3539315) (lf 140752253812792) (lf 1646761)) (node (lf 12550758563) (lf 1026940572411920474) (lf 12550758563) (lf 12550758563)) (node (lf 1071970524325265550) (lf 1008918473160163404) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974931) (lf 7305739392490930634764) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 16107217008) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 117661569302606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905540248) (lf 1080987063388209236) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248755897) (lf 855787293226024980) (lf 17248755897) (lf 17248755897))) (node (node (lf 12550627467) (lf 1080977169327194190) (lf 12550627467) (lf 12550627467)) (node (lf 12685107381) (lf 981883680853753908) (lf 12685107381) (lf 12685107381)) (node (lf 59930430971973) (lf 1022408384810631188) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260681) (lf 7305658338692754096160) (lf 3260681) (lf 3260681))) (node (node (lf 3422904355) (lf 927840489888661556) (lf 3422904355) (lf 3422904355)) (node (lf 127008023060679) (lf 8855419040162426601526) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 138001461510206) (lf 1941731) (lf 1941731)) (node (lf 3375437) (lf 855787294433984550) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 103365904941104) (lf 1335431)) (node (lf 8412526037914533249156) (lf 918836589168787514) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 9298077849736501100602) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 15235334214) (lf 16175177957) (lf 16175177957))) (node (node (lf 1207006482650996740) (lf 9060384773) (lf 118759873036376) (lf 1207006482650996740)) (node (lf 1062952877562298508) (lf 112162266251316) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 48933972254741) (lf 9371981929517390020684) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 140752253452300) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 1035927978779656246) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 131955757547606) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 9298239994716249522262) (lf 14832853197) (lf 14832853197)) (node (lf 208915598884972) (lf 846764700942467094) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10805747853) (lf 1035945571099918422) (lf 10805747853) (lf 10805747853)) (node (lf 139650796044470) (lf 9298194940028278063156) (lf 139650796044470) (lf 139650796044470)) (node (lf 108203214782563297027211302) (lf 1022421579353014298) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 7969849211738563002400) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1351813) (lf 3391845) (lf 127555160834096) (lf 1351813)) (node (lf 2751782949) (lf 1035940075085283404) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 8043744288718243676218) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 124809335472216) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 131951999639664) (lf 118760409858116) (lf 927820697673220230)) (node (lf 12282405043) (lf 119858981978166) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 8412697195586731589710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 990893082621181966) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 1135009369000722437) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 138553766936676) (lf 3825655861) (lf 3825655861)) (node (lf 69825364418639) (lf 9372081016405773746266) (lf 69825364418639) (lf 69825364418639)) (node (lf 115457101795695841518534718) (lf 972880883672088598) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357615255) (lf 1080989262411497477) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624713411) (lf 7896125297933001785398) (lf 13624713411) (lf 13624713411)) (node (lf 13282160193960214593576) (lf 1022424878559035428) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3162407) (lf 91270471270436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3375473) (lf 107764488110136) (lf 1253511)) (node (lf 15637749925) (lf 126454441230420) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 9371972912422530613306) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419314353) (lf 84671790792716) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 792721505079378060) (lf 14362001415) (lf 17181638744) (lf 792721505079378060)) (node (lf 11363716796102272647188) (lf 138550948364346) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348761) (lf 9298239990318203011150) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001705) (lf 6789122476433113088020) (lf 17249001705) (lf 17249001705))) (node (node (lf 14564139161) (lf 1144026463994478599) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957843482) (lf 9371783757939645825076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589652128) (lf 124809066274904) (lf 140752589652128) (lf 140752589652128)) (node (lf 1157564759124345056) (lf 855787293628678170) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 6509830169) (lf 12483543098) (lf 6509830169) (lf 6509830169)) (node (lf 8412634141899923931268) (lf 1035927976699134006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 15235153968) (lf 893003) (lf 893003)) (node (lf 3506491) (lf 14765293604) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812045835) (lf 3219847) (lf 972881985733853246) (lf 1812045835)) (node (lf 11879669901) (lf 1144034162723766362) (lf 11879669901) (lf 11879669901)) (node (lf 1728595) (lf 8855401037858544992332) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 855787292689154060) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 16912539772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 126457662455886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696389844703002698) (lf 1135039055815114836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153056760913395896) (lf 104463537258516) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 120407194820755) (lf 117656804573268) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091067) (lf 8043744285419708792884) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 15234924564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 96767761055776) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1035926880945750068) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 8486511180285328752694) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 1859772) (lf 1958115) (lf 1958115)) (node (lf 3539277) (lf 108862791794726) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 127554489745446) (lf 548871)) (node (lf 55528894275619) (lf 918834390145531958) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 9371972910223507357750) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 17181728956) (lf 1859755) (lf 1859755))) (node (node (lf 13624254603) (lf 3473789) (lf 120959433932868) (lf 13624254603)) (node (lf 15906250917) (lf 1035953269224816740) (lf 15906250917) (lf 15906250917)) (node (lf 6107619411) (lf 8855419052257054507084) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 107761535320076) (lf 2007251) (lf 2007251))) (node (node (lf 10182981044251920580612) (lf 98961684070405) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930775) (lf 14630469716) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439179) (lf 8855419057754612645974) (lf 121510733439179) (lf 121510733439179)) (node (lf 1040507) (lf 108861583835156) (lf 1040507) (lf 1040507))) (node (node (lf 8043618172539877081226) (lf 126452897726548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2072765) (lf 8265123228703135580212) (lf 2072765) (lf 2072765)) (node (lf 9003074085041039229092) (lf 1022405086409916438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211535) (lf 7969822190140798730272) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1153025970023153712) (lf 1335443)) (node (lf 10847144912192706764806) (lf 1008908581716361274) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5302231115) (lf 8265069188806141919290) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 140752723689542) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187981) (lf 1294469) (lf 882809986878046270) (lf 1187981)) (node (lf 1369155862660448272) (lf 123157382692916) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12544308434414017740820) (lf 1080977167783460942) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 7305586271203111387150) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145171) (lf 1144014369366392839) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (node (lf 16980353229) (lf 8855446081551400173658) (lf 16980353229) (lf 16980353229)) (node (lf 139104127525053) (lf 91269531746326) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14832607393) (lf 1008926172358901850) (lf 14832607393) (lf 14832607393)) (node (lf 4228325409) (lf 7527109351664846848054) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394278) (lf 124807187529760) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 990899680899006496) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3424615) (lf 140749300285488) (lf 581639)) (node (lf 3825541157) (lf 963883580558852174) (lf 3825541157) (lf 3825541157)) (node (lf 1495237412451287052) (lf 9371909862027747311674) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911055) (lf 127558583386206) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731791) (lf 12080685108) (lf 120959433162820) (lf 2214731791)) (node (lf 12282388643) (lf 138550679928886) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 8412724217184495861838) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 14765113358) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 927853682484691020) (lf 5972959257) (lf 5972959257)) (node (lf 12416639157) (lf 138554572243056) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457315872) (lf 9298194964217533874272) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 1153061709118619838) (lf 10067099670) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 105014166282383) (lf 1080990363466727526) (lf 105014166282383) (lf 105014166282383)) (node (lf 8338874188302428700867) (lf 8855355989767643299894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 140752723410980) (lf 15638257865) (lf 15638257865)) (node (lf 3211569) (lf 101166076067876) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384581) (lf 3506545) (lf 118759604551736) (lf 1384581)) (node (lf 1400875) (lf 1008923974879150166) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339946054) (lf 8265069198701746569292) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1153054011731804336) (lf 738667311011233804) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1812127763) (lf 14630838362) (lf 2097246) (lf 1812127763)) (node (lf 99517816152213) (lf 119860458373196) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438467608) (lf 1035945568885194836) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248985321) (lf 8560009907512451268628) (lf 17248985321) (lf 17248985321))) (node (node (lf 1270064574753816586) (lf 963883579015348302) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 103916399648923) (lf 9298077846437966217268) (lf 103916399648923) (lf 103916399648923)) (node (lf 811075) (lf 16845471756) (lf 811075) (lf 811075)) (node (lf 3416479) (lf 127553684439066) (lf 3416479) (lf 3416479))) (node (node (lf 15100813471) (lf 14631026778) (lf 15100813471) (lf 15100813471)) (node (lf 56630687948871) (lf 8486466144289054965814) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 1022421581366280248) (lf 909355) (lf 909355)) (node (lf 3473729) (lf 140748494979108) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 101166881374256) (lf 286739)) (node (lf 11342749859) (lf 981884784928833590) (lf 11342749859) (lf 11342749859)) (node (lf 7047028807) (lf 9372026953419035902006) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023323630321834) (lf 138001460740158) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476885643) (lf 3383707) (lf 108864268386374) (lf 11476885643)) (node (lf 12684927117) (lf 1135033560538775654) (lf 12684927117) (lf 12684927117)) (node (lf 14430134467) (lf 8855446073854818779212) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 118756651761676) (lf 2023635) (lf 2023635))) (node (node (lf 12147957909) (lf 918834384642424837) (lf 12147957909) (lf 12147957909)) (node (lf 93694038668630720082395158) (lf 16107044948) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126020867820241098) (lf 9298167937122211463254) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089211) (lf 17181081620) (lf 2089211) (lf 2089211))) (node (node (lf 14832378011) (lf 139646433132549) (lf 14832378011) (lf 14832378011)) (node (lf 8523341879) (lf 9298140896832749518900) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 15234940950) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 12617777184) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3318163) (lf 8560172052492199690288) (lf 1089541)) (node (lf 127005875298467) (lf 1144016570537721914) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107521035) (lf 9371873833230728282170) (lf 6107521035) (lf 6107521035)) (node (lf 1941709) (lf 2056412) (lf 1941709) (lf 1941709))) (node (node (lf 1215980696489771014) (lf 10604306516) (lf 12751454270) (lf 1215980696489771014)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 8265105228598277226574) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072821) (lf 90169483231246) (lf 2072821) (lf 2072821))) (node (node (lf 7896026202252887867526) (lf 927843786880041018) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 125359358771296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 8855464095949909688410) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513899808129212) (lf 846777895082197014) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832607373) (lf 1135026961925505114) (lf 14832607373) (lf 14832607373)) (node (lf 175926021652512) (lf 8264979114614571089974) (lf 175926021652512) (lf 175926021652512)) (node (lf 62129454243941) (lf 16845635616) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277089) (lf 10738188320) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3309929) (lf 103366441812024) (lf 1630343)) (node (lf 7046897705) (lf 1080977170870698062) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849541) (lf 9298140900131284402234) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657386792662171752) (lf 5682263784414951669772) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3288604689) (lf 13691297868) (lf 127556637229126) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 12482936890) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972895731106496662) (lf 9371954909019137376334) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023607) (lf 140752253468686) (lf 2023607) (lf 2023607))) (node (node (lf 12416393367) (lf 981896878013235276) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 9297978767246163886132) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474265) (lf 9372081019704308629600) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304359002337) (lf 140747555454998) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 105014031999119) (lf 1135039056553410672) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 8265069186607118663734) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 1022425978204897318) (lf 15638241481) (lf 15638241481)) (node (lf 3522869) (lf 12617809956) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646737) (lf 3424627) (lf 17181376568) (lf 1646737)) (node (lf 1400995) (lf 1135024764445753430) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 9298086866831360507980) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 990888684440387596) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 15301910628) (lf 17181671518) (lf 12013707411)) (node (lf 134702591025317) (lf 138552156323916) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384921) (lf 1080983764853276756) (lf 14564384921) (lf 14564384921)) (node (lf 16443449529) (lf 101165002326036) (lf 16443449529) (lf 16443449529))) (node (node (lf 14698143899) (lf 1035941173053407310) (lf 14698143899) (lf 14698143899)) (node (lf 9224227824150619963546) (lf 9298086853637220974644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859779) (lf 124809334865934) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 90170691190816) (lf 3178761) (lf 3178761))) (node (node (lf 1008894837821472912) (lf 16107421808) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 118210990497987) (lf 8265123229802647207990) (lf 118210990497987) (lf 118210990497987)) (node (lf 614443) (lf 1044959920468590648) (lf 614443) (lf 614443)) (node (lf 3227975) (lf 101166210285606) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 855787295105073200) (lf 1597573)) (node (lf 12148088997) (lf 1080963976731164726) (lf 12148088997) (lf 12148088997)) (node (lf 13490512069) (lf 8043699252721969889338) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 124809335308356) (lf 8389501029) (lf 8389501029))) (node (node (lf 1206973497100812292) (lf 3506559) (lf 15570796648) (lf 1206973497100812292)) (node (lf 1062952877965000868) (lf 1144052854421438588) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 981902380672499858) (lf 9371972922318135263308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056371) (lf 17181016076) (lf 2056371) (lf 2056371))) (node (node (lf 10256777027746147745798) (lf 981884783385329718) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015777091763) (lf 123159664394326) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020317460381850) (lf 9371972927815693402198) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1711436586065756268) (lf 1153049057888632852) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684845197) (lf 981902375571374166) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866527) (lf 8486529193584326639668) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 124804636852246) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 1044938478381236256) (lf 3326229) (lf 3326229)))) (node (node (node (lf 565253) (lf 3490145) (lf 118759067680816) (lf 565253)) (node (lf 1035927981128999046) (lf 981896879556739148) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13758980235) (lf 1080966172667183162) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 16846225512) (lf 7584211023) (lf 7584211023))) (node (node (lf 113810124955787) (lf 126454441230343) (lf 140750239809598) (lf 113810124955787)) (node (lf 3557187603) (lf 113261912113206) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 9298122896727891165262) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 990888684574605326) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 1035930177802911802) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 139653010145376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938767) (lf 9371981937213971415130) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529086) (lf 855787293360242710) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990895282853200012) (lf 1080987064931844192) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4765294659) (lf 9371783759039157452854) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 140752723378208) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195173) (lf 8560262115688654241824) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 855785090578890808) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 119857371365460) (lf 15637749927) (lf 15637749927)) (node (lf 990904631520952460) (lf 9298167921729048674362) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792527921200) (lf 666609716973174796) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10805715085) (lf 688133) (lf 14765719640) (lf 10805715085)) (node (lf 11363446580124630417428) (lf 125356808634426) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1108003719927611542) (lf 9371972923417646891086) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781975) (lf 82473304375316) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1080976069815566412) (lf 14563877013) (lf 14563877013)) (node (lf 32439015923739) (lf 8043618184630142189620) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589652184) (lf 9298240003512342544486) (lf 140752589652184) (lf 140752589652184)) (node (lf 17249050865) (lf 96767358402586) (lf 17249050865) (lf 17249050865))) (node (node (lf 855771900802154638) (lf 1144052852877934716) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125907840311491) (lf 963870381587464246) (lf 125907840311491) (lf 125907840311491)) (node (lf 8855486620552901755048) (lf 1044959919260631078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391803) (lf 855774095462613028) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7379454317793767374980) (lf 3252619) (lf 140749837156408) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 1035947771666677850) (lf 12550758539) (lf 12550758539)) (node (lf 130855776895118) (lf 1026932871938080844) (lf 130855776895118) (lf 130855776895118)) (node (lf 974899) (lf 101164465455116) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 16912449541) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 119860592590926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 1144039658134208596) (lf 1794139) (lf 1794139)) (node (lf 15638143161) (lf 12617678868) (lf 15638143161) (lf 15638143161))) (node (node (lf 14698111115) (lf 1135020364855738446) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 1008905279020630068) (lf 12685107381) (lf 12685107381)) (node (lf 59930430971941) (lf 124807187431444) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293449) (lf 91270202834976) (lf 3293449) (lf 3293449))) (node (node (lf 87650737709102135901454371) (lf 98966650388532) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 118211393151171) (lf 9298140897932261146678) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056429) (lf 124807724630084) (lf 2056429) (lf 2056429)) (node (lf 3440973) (lf 140750106181670) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3342681) (lf 140750106263600) (lf 1597575)) (node (lf 1368103) (lf 927843788423544890) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 9371864826031473524794) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 16845946950) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 117656804573189) (lf 14765490270) (lf 9731940491)) (node (lf 1062952877964951692) (lf 113261777895476) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 64327135043605) (lf 9298239989218691383372) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056518695862450) (lf 140746884366348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118208171548823) (lf 1035927978913873974) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091735) (lf 138552827412566) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353243) (lf 9372026971011221946454) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756268) (lf 87970996813846) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684894357) (lf 1080981565829988357) (lf 12684894357) (lf 12684894357)) (node (lf 1144019321196298398) (lf 9371981916323250487348) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 128108608413863) (lf 15234973722) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277079) (lf 990896382364074016) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1613957) (lf 3424613) (lf 17181311024) (lf 1613957)) (node (lf 3288670247) (lf 1080976071359070284) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 8265105217603160948794) (lf 14698504387) (lf 14698504387)) (node (lf 16175194343) (lf 124809066037336) (lf 16175194343) (lf 16175194343))) (node (node (lf 927828394321764486) (lf 138549069406332) (lf 14765555780) (lf 927828394321764486)) (node (lf 12550840499) (lf 123157516910646) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 8486484171881704013902) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800663) (lf 12617629710) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 1135009369000722439) (lf 2214797333) (lf 2214797333)) (node (lf 3825639465) (lf 139653278580836) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357932668993614) (lf 8486529217773582450784) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 141304358953151) (lf 103364160110614) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88521357615247) (lf 1144039658134208517) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161584323) (lf 8043699250522946633782) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404901) (lf 15235055652) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227943) (lf 8560036937906308562980) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384583) (lf 3408241) (lf 990899682509619256) (lf 1384583)) (node (lf 12416589993) (lf 131951999451220) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472097415308) (lf 9298239979323086733370) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731837160) (lf 846764700271378444) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 14362402902) (lf 1802334) (lf 1204243)) (node (lf 103916265447603) (lf 139650460008506) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287332425) (lf 9372026966613175435342) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001689) (lf 846764700808249364) (lf 17249001689) (lf 17249001689))) (node (node (lf 1269787) (lf 1144026464598868044) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 918833285667848244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752589619360) (lf 1022398488668962828) (lf 140752589619360) (lf 140752589619360)) (node (lf 3162371) (lf 140750106083354) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 13691502668) (lf 6509830161) (lf 6509830161)) (node (lf 1026930679425286276) (lf 1080963973643927606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892971) (lf 124809335144496) (lf 892971) (lf 892971)) (node (lf 3522875) (lf 11006623780) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1812062219) (lf 3375485) (lf 120959031279678) (lf 1812062219)) (node (lf 12684976293) (lf 1026943870946803808) (lf 12684976293) (lf 12684976293)) (node (lf 5839167571) (lf 9371909871923351961676) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 882808890453426188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 17046683653) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 131955220676686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696389844703002650) (lf 1144046255204073556) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1108019664322756792) (lf 990896381558767636) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 102815008776331) (lf 119852807913477) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 8265105214304626065460) (lf 16980091067) (lf 16980091067)) (node (lf 107598678058756990325784612) (lf 16845537300) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244301) (lf 990888685782564896) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 1080962877219536948) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 8855446061760190873654) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056431) (lf 2056380) (lf 2056431) (lf 2056431)) (node (lf 3408207) (lf 891803991993270310) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p36869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3442657c5390a7632ba942c7110e1e4a146959287997614f468152858e221c3c65692839a1614c46624cad8a6614d4656518982a204aa3bed1890ef94a0654783e714a149fe1c68b4aa4fb0e2c608527b8d7a1b14608527985660ae45a752778626224c93ac8790fa549ce29481baa4e31aac437c87910de19fa40dc87710351e1643d8784a4df206c936c8770f59490e93692431a1149b629c853d198549ae1c6838f1769205636184b9102a1662934c87d0ef9499e0948334a4cb056c931c0db00ed49862e5865ea4bf174c32f525d814e0a6a92dc77d10fa1e6a92cc52f1a09495e1e484a0a4ab015c10592538f6e1dc23bac775020e216c3c9519189d2015c8c8881ca4a31e243dcc8770f71493e4e089c500ed493638787130741492e1558076a49306bc14c5247a2020eb2922c15d00ed490e29d8cb68e2f441435285dd0e2d490624683c307fd48b638885130a221804916523f82da44361bd910ca47b0b3416591d4a4771c2c1c88836a28b15248a288208e771c24297873aa473036c0f7481390f2204a3efc7eb0fbd21264328848a46f05bc0e951a38e160e448d1473b871a1cea91ac3fd0b4948ce44687d50e6f1c1c39b867706b148c64198546a45f452443f522d8d1e1d2a915c5f70be60e6487952298e160e2c8d15227890e14ac27e5225910620ca911c6bd0c721cd2910c0d50175487e30286990a2948761f38598a43710c422a5219883e01da90bc71321f20dc487d82cb059a47623d0c87b0f4148563d79213a322015a87cc7130c1a09d413b90f8a423188432f48578c6a1cd22f8c8570be1483e3208742a41b188c21d91f0a4171b4c3a152098e0a1afc39c51d78e261a7416582cd23ae145a903c7130a3605e428985110c1a1a741b947678ece22028dcc7090852186c8dc51f582da47d2901c62f24054816138837b240702ac14d5201911e20828ffc7070e7547f631e873aa3f719043a451f99102220c3f248378d821ce23b4c769106d04ce0798132a3ef136c25e51f58e260b141c9836ca3e71c4c1cb874a89ab1b6c19c44cf89aa1a3c26751f18c86183a8f7c43d087200b28f6c7070e2e47ae8d691e98e0e1af431c87368b3b15942ce51e78ada191c1fe86d70b5546f621891bca3cb186c390c6a50e41214e12b82510b0d1db63b688530be1478e2f8887f111e214a8f0c56d0ae208ca414c769105146ee38991baa3bf186c8eec53b0e0e476c38b887f0eda20844469124a3b714ec215863d0e0e19ac3378735228613f2411c8831045476622091d7887e00b28eac437086600b28e9c7352287450c41151d181220f1407d802ca39f0df43168296a39b19d439a51cb8ade15c401651c98d7e14f439a51c7910e1fe643287f8a38b05ec0bf802ca38719448e0c8811106217a8dfd0ff10b946f63179170a3770dfc39851b991221d9c411888d0eda21fc38b866f09f946de31a91b58e0e1cda8d9c56b0c5245c28d8c6db02520cca8d7c0ab053146b68cb888c908f21e442351ab86f60daa40ac84910ca20528d4c0d90559469e2f8882710ca215a8d2c0ab0539468e15c8358a34311fc25c519f891a1b6c09484d68e6b1c1c39a519d89fa11248cdc821111e1fd28ccc821232f223c43f519581d604428c9c04d0461464642d8774a31f0eec200518d807a09440fc821c85ff0c7c1a842f585ea1a2417f518b809a094c118518990fa1eaa8c3c48d0a21461607880ef0d3d460e15f836aa3030af4199517f8d221a742664fab9f5610547d8517d8076055403b45a18ada1684307517b8d660be28bcc04f078210c41ff5177809a09bc1195175a2e2183c3888186a2e7094c1288296a2e31c4c138860e9ef308fc1268f78a2df0c741cd516d809a095403b516b886a183a8b4c04f083601da8b3c56d0e1e1b4434f516586a2458e35982fca2c306240c682fca2bf0ba41a847b790fa1eda8adc25122b545760ac81eea2b701340fc8234a2b31db438fc87f0e3d455e138829d03320dc28aac70d0c4a1ad43955153a2a61c7c43f876d0faa21ac1ac85eb0cfd454e2ed85df0cfe0d6443788790fb1454603584f490b31fec2f8876910b1453e23f84db0971453636684ed0999452e0be81810059442624687112212145c21f8400a293223c3ea5147a24615128a2c88f1061450e3b38890a283109c22450f7a1ee145a89fc3f7005944f619e83aea27704a42685139857e0bf289bc5630c320f4425482d50b0144d6410848107a21db440384a0a2670254102829ca2631c3431683870d5e1caa897c4db0a8944b62b58584a2571e7443b8788a2531b6c34f51278e2205bc88451258e0e18f421587350cea13f23f4c3b10ed71dac3f45123a1fe20c2890c71d0bbe0d6288fc3d70059447610b8076a2371c44246843b0a1d44563889108a2231c1c88d47d78e0e44543b6887f22221f5c3b3889122371ce439d866b0bb21c62888c35b0ce2444288cc891222f220c3eb51158e0e1f54446835b0cee1ce2889c2b306b144461ae85df0e31443e383882110461db43b3887f11221c5c2ec8734a21b09c41b7510b858a0e8a884c43b220f123428b48558be222444418854a20b1c2424084fca2070eec20b86b107bd44063f190ff911e223287ec769112d43ee28a869d06e143e628a90f78926125401650f58782101a879c6d50e953346319863719a1) (ReplayFast.packedGroup 6 0xd7e385835e8e3b1c1438e473d8e0e1cf2280c7090a011416384850489fb1c2427e44ff8e1213fa281c7090a0515f62b1857c8aff158c2bf45818ac61602970c04f25c14b3631192cca313012c8c4522180924882953c56d254d4bbe3108840a40b18bc9025241809e4902886c713221948fe389923ea3f71c3c8fd520f8e1e483a905c70f24154bb6128919290a715ac4295195807646528c7c04f231d473e13891ce8267012c09951c98c7a4722883c711220d461e3889186a3071c4c8c14233809a08ca11ac04d046908e602682388807013c2014407809e101a200c04f08010ffe02783fe880b013c20250f5809e43d23a3c70f0e8d1d1638787448e931c3c3a447438e1e1d0a3a5c70f0e9543ce38790f2846f013411b45138e22144a288c7110a210dce38983728a2f1c4428b450f8e22143a28ac7110a291cb6386872c840715c410143c78ade0f1a05ec0490179030602480c08b5715b42d5412d809604b2097c04b025d04c60258130817f012405f40b9809202e205dc0490175044601d81108257012c09545878ad6161a2c5c56b0b1516a62b685a88b4f15b42d345a58ada169210ec03d04390f7601f83dc87b700fc1ed43e1807e0f821efc03f07bd0f8e01f83e286d71c4c1b5436d8e260db21b7c71306dd0dc638983708b1315ac2c4458d8ad61632398c70d0e611cbe386872e8e571c3439547298e1a1ca296ec70525b94b5e38292d68b0b18742c2521f8e22487a8f0c04d23c1440e01f91028ebf1d7c00852eb8172022c974c08d0c1d4b9e201856f07861a7a972c69f01fa407a971c60704ee09d434f928d891e1244016501f8c0e407a87ec143006e4a3280fc6050126472a7cccf9920a20eac80f459b8c72166a402c7070c7a11ac39e90fd10094b861e08400a5bf1a1434686f8a5bb1c243858c4ea52b1ac42b585870df6096c94a52db8d62172c37c52d9950614bc53d52d78e121c1c69e52358d9a190c2b685c324694b0e96192d5809e133a969c5710c0e087414c52d18ac615946a852cf884e11aa966c2ab10814b2e83b83ab1f7545661a59158a5934b2429a8533196d4b26666853d1a1d4ab61a5812106691c0e9568702a58f1b3426886870df94b1631c8b42a5871b3426784d107861002956c5350a5e330a381cccd0a7634a2380c7010d021c0a955c43d016e024a947c4f1251d4a960a8814f0df94a5637c86fb02ba0d42919c643244b10c423b51ab89de133a8acc34900ed444e36785d506921bea880c64324bd42e638291589fb343fc41d4881a44a220248dc70521712236447888d23d11c7e35186170e0a1c7a3e9c6a30c2e1c663828718867f15b419f40598fb221e43e98312805f38ec02c929d005e1a343ea891b255a24049608e1092371a34907839c8fab4ac4463402fa53a01642b688f9007e161471d802f12361f5249bc42b220908c601c803d0539016647c803f0b0a38ec49b87d5253a016400a80672582231c9588231067e23bc4798f718c2e1a8c8f649c18d8e454a49bc8f9007e161402c801500ce00bc118833f138224da78bd101075d246e399806505a2019c1a8839d0d4e4b0448d833d20b53ba63d0816493831a9c47788c911e6247630b838f23d9246e48d891d0c2e47b249bce3b0fab4a94480471b8e0a1c6a19fc5c30d964a9a017c03f0b0a00bc4e0929d11de076c47c86170d4e1c1401c803d25824b0c38c887f1102223c44187d50fca0ec41508299067e099c8898936938338ec367920f007e161478b89c0939709ec307402f807e161401788ee9083190c332433f8b8618fc330402f91f2272c94e8f172582185c2b186a70e0a00ec01c802f007a00fc32692c31ee23f647748e690e3204fc06588871102219444188410fca15f42d6841325560a841d6833f0b7621344278877105e1dfc3bb80970002015a78bc8f91396240430b85630d4e1c1478b85ad25293c5e320865e939723e471d8f171395465e243853909fd272e36792c52356272c2e188f2a1731c64854d1972465272e01f89cb258242a24e5d2ad139542a685c85792151200e4328802a58b1b3c95686170d4e46ac48092c3a3da4b061c688caa3570b1413891aaa57f14e439a4f179e2e170c479838911f2185c36786a71c7647b490789009e2f23e4960857925560a841c4861700761a9c38292bf1e2d45668ac87d4a5834aac15083890c2e00ec01f86a70e0a3c1495fc71905aa4af6445876b0759272e95489caa51b127494652bb89821a7a95cc2cf0d3d4ac635992b0a56f0ac419e8310a56b180c33252b3884a11c2958c03b007a0af41a382faa55f08f46eb528980ae4a2404e529d807200f4138929ca55b19043a252ab807200f4330860305314aa631f865ea54f18fc2d352a58d92483a951c6430cbd2086410888f10621512950d19b08894a7e36684eb0df116162b586b10b96161294ec37b05394a6e4328840a5331c3c389839c8ee721dc3b98056a4a7015c9298208a52f1a8c30b856305f6081494ac57d0e324a4e41f887911094a460a78076a4df49bc2734817902e1e6643d8798a51f13cc03b526382b2498a436c88310da19fa3bac77500ad49b60f0926d0f394a36946810710321e3e43e878ea51b1044274528b80ae025c944d2690ee14a16070811699731c3c9428caf995e14ac296852f197132be6578ccf0a6e)) (q (ReplayFast.packedGroup 6 0x50a6243847f19e5509e94684d0a84b1a44a11c69d09a144ee20b913aa84307cc104541f8d4e2e2292ccd1724b23432a0ed1ff224615221b7c27106dd506e3448370a83346b438e541788fe1292a0ac647045e16aaa09c10528231e3c3cd540f8542025414d540d8c8e183aa05c7cd05b5502615893aaa80f0cec1d754058492484aa01c61927951e063c08792a80301ac15653ff8852112a9fed213103a13929fdc6af0df14fe6316837d0e554f5636793d4a7ef1afc39c53f58c361c729f9c0f302594fc633a85e509f92e861a38ba086270cf41588312a7df0d1c9f053ed84e20dec1b553eb8cd61c623a2c6d5072a1d129f4c60306e54f9e316872aa7cb0b1434f53d58d664f529f1c6470dae0ff42d253e1857a45ea9efc82927bb22249edc6a50e354f6635b872aa7af0b1c11953d5868e1bf29e9c5df0e314f4615e834705ed4f3e065809ca79b120427f53cb87a216029e4c21b05f94f1e1d193a8a78b0ddc8c153a986ee4ea29e1c25905594f061b3869ea77f47bc307531b8d724c6a9dec719235a1ce29ddd2e306e14ee636b869ea6cf191c9b353518d624d429dbc5e909f94ed63648746a7670ac435393aa96b30ae45ac53b18c364be268cc6c50d8e34629d7c14b02554eb610d8586a7571594362886ea7530afc1b653a78d4e1c6a9d2c5db0e314e8e3bc887ea7431dcc3c451f788fe47da5acc2b116b14e7e306829aa73b121c2408ce8a7370ae41ad539982a204c29cbc255046d4e562f08734a7270afc17c539186f64c929c7c2910c1d4e360a6812aa717086c9c4c6290b194e1e31383dea70b1a9497e919922494e0e0bc9216a70310d49b0537f8c5a0e1c398537d88fe12829bdc27106d54de621a851d0a294dde15f869ea6eb1a9426d871b1102151a9b9c6a30e314dc62938730a6df09c48c1536d84220a5a9b5c48126a94da60ac8076a52f10d494b53518d964d429b3c3fd08e14d6e35286bf09b64d6c2a35365877e0f6a9b1c6d10c8a1d0a9b0c62f0156116a887d10f09fa17742f2935f8e3246b439a535d8d5a21ba9aac6a50e2e443c27e889126a94d6e41988310ece43fc9acc7190bb21cd29abd0ff09fa4d562f28734a6a716b41f285a4a6a317049a4534f905213fa9a4c5a50b5217cc429934923254d368d68718a6972034444534983f2161a9a3c2b326814d161dd83fea6874bf4979d2f311114d0638c933fa45e0d6a986c3d1094211143fc880a8a431484986533d8c8a1b4420c84210b494cee12b9192a67305541a8533783fe464a99ac82309f94cce3598350a663189435a8728a65f21ec23a43d98c4e0f64896532d90da2242988c62526214c761e8931ca657022405c5329829e04aa975c6af25d54c9e13185d6a64b09c41b8523189b61c5c918532386ee0dc2990c25f06a14c7e159835aa59702240605047a596411a8cbc619232d4c769139124a637086c17b53199122208c89253178a46158238bc8230ece1c5a98ac3d109b611fc35484a082330464989c7990ec54c4635a912ca61f1494396530d8c561ca2985c08901754c262188470a60f1b243a1530588522132981c4a12603203442152ff8a3e1ca297ec61b0e314bee8cc871aa51310ec94452f9a3321c6297bc64924154bd6293862b0e5d4bce3b48544a5d718ac2938728a5a7121c956c42909f94a5e28c850ea513146c287528584c2175a931c42b09f9489e25088091049487630d91eca34b133c266849102554676246850ea32f0f442bd515f8d92455e32487429003200440984b8a2a7035405f44738c0211ca89dc3bb080544de41484fca24b10a4882512180624a22884c705252d43ee384919ca1ef1c4c8ab488f8e0a454a441c705224121f6355913690f7012497548798ad64b4a40ac56510291c5e382871690ef1c4487b48758d864872439c04f221121c638990fa90d714ec892459b8aca166a432c6db2275218e36692ac90b7010c942485184be498a427c707232d2136384922685ff053c17f48458c5e469241bc707106d20fe12d915e86bb1c2c1ae457b8ac615ea082c033020916662b28598841700d4105420d806a0832104c0350411026e018809a812f00c404b40998062026204ec031013904660218118822f010c08b411b8086046a08ac043022902be02080ae816301040584225808a0892111c045044504260198108844f011411341078066041a1f5c04707d50fa602383e88e731c1c39c483d910620f23bcc88f0ef11dde44787769073223c422401190b600423e0c85b0f811e0642d87808f17216c3c547f190b61fc23b0c8770ec11fbe43b884c8f7f21dc3df479d90ee1e723c8c8770f211fae43b87ee8f9f1fac3e7480d907220323fdc8390ff517c643285f0877321941dc41f790ca07da417c86510c51f3643c87cc901321e4404481f90f220fa3f0c7e110a11fce3f0881e8fdb1f843f9426d905e09b23e4c82f109d1f1641787c88f8720bc3e147bb905e1eea3d1c87d0f451d7e43d875e8f7b21ec3de467f90ea19fa3d9c8730cfd1ec6438867e8ef321ac33f43b98fda0ee2136c7c504d907de3d981f68eef1ec40fb40578ef2015a3b8c77700ad1dbe3b880568ec71dbc02b40118ec600423b2c76500211d863b08010a5e30f4430c86a90896025414e82050b0147f638391fc86b31c2c1ac43618e160d821adc70b06b5) (q (ReplayFast.packedGroup 6 0x3e604880f9030d30fe29c852f187d556661e85331891555e8c695558c5244b2aa9c151098a04baaa8c3bb07bd553e21d84768997190c15644c98992132c34f554d8f561e3c082554b84aa08d28cac14b2329552612982610b51551e35386a315515516165827506d54cee2d5933b0b49550e31383d70b195506317829caa7f036422c553d8dc21bac34f43d38c420f4c22c521782f2147490b553b93c214d44f45539809601240ec55358306475ca9a5537886a14642895535830609dc1b951d78d3a475a13bc60d04ea09dc43b553382be121c282553187a253da9aac4810a764d52a97c6c1236954b621a850eaa57009c10e55298d5e4fe2a93c63f0b86197aa92c78b0f4d548e30f837927b14ec63678332a5a71afc243910e8cd34ec496946678cd217cc33348758aca21d2a90d1990a05547e38c951da332498aa8dc82124c5546615886c70ef108961248224aa2f3df47cd83a51f095456443882f0c9d475e28b844123ad544e24684ccaa230ff436b84cca57f1afc95f53e58d9e4f92a87c629053554362138466a7cb1c4c9f2550b8fbe22648da550984660cc2a83c38f2369541609484ce8f8f09340668097054e49a43e35503a36a179c1ac5501858a0daaa7fc5eb06ae21b2954c5bf255153f6320920aa9f74d941ed83bb099953e694d8826a9ef15eca7ac44529e71fec42154f1883e0f8aa77d26329db20a4444871ca9d71c3c36a94e9857a1a7a433c7fb10cd539e31a86150c9d53962d682a10ca1538e34882f6a9c3086c3148296907b20f442f54dfa1fe46d2a6ec2c3021a0be2a6dc29f05360844139802ca9b316bc2bd54d78d1e1bfaa6ac6cf068e4602a69c205052d53460ab84f4a99f05e4a66c48d26f14eb631493aca997172499b85aaa99304b41cc812ea98f17540178076a98b03d407b94c38dda1b8c34f411d804e008408e9426a9830b5410454bf825e52f607b80f50d3d52ee01180d3038602e2a5cc5f30c02116222fc45f0bf2115aa5bc2c1058e0d42a5ac2cb04ea0dc2a59c213296318a42c354af8f320452a56c5fb0c1a116aa54c2ed022111e635c858c88e711cc23c54938c8a1d2a924c7710f8a0a9a434c07500de19341564225808a00d40f99255044a1ef43da87630b6a082a3f4d0e710d23ecca5487e90d92457c3a18747295617cc30183990a860a84a49909921ba057441f9248a957278429889e4a95321a43f4864d0a823ecc2a190dd295601bc03a94a8a95713d4038806b29530ab481f54a780ea01c427a540180e25002007c115001e088a434c7e926c61b248af874710d201bc069840521ce3b34868846515ea12dc4f081c51e9121a636487430c021d1c8af87e90a8221a40ad81ef038207140e390e71d9a529c289949aa94f3da403f8f49034a068474b8f0f026e529c298852d28d1529e06280b10f0f1e1c934809690d3193443494a5855a097c130870090d31b244348742a70314749c052258c924892a51c5f30c02116aa4dd49b0a5614c457b549b962a14b457a47e9a9361fa4150920b10d3180c2f98868a943038ca324869a93e21a414d549f834e438aa4ec1a30531492684c924921c5495601a85b10b5e4952a4dcfb30fd2482c2fe86030be61b4c3a392f72926439c150854321324374871815d24921b4c387883f07320c5c4f086ef0a5a1a7c24689e6a9270eac83750098f0a02ba434c1a521c51fa625592f70da61d1c9b19009292652741c4920b0c62526c30a86530fd221a2a4ec64d0a82439c7d9852d01b60ab4038825f03de41bc0e081c7038a3da47668f4900fe04eca34549ba9264d8c97b90092416180430185f329364d8497b8ae0a93719347d980db034e0694a4cc2ad292b096414e5493a6c64bdc804920b0c0617cc7c19045034a41140d3829aa8af184ca2b5009a07e077c0ee864d292a0ab403a823b04c2096412990e721d23f8c8048035008a426414494931d2e02f401280790802025c868877f292f103c3b9549581b2035487394938956150c74b8ecd21c6437403d80970efe1dec3ce8785016214b423290d1098a3d2442d94691e1e06547b4549180ea0ab28fcd13d23f2523e309948d8d4e1c62a45c2bd28a552262fc860d052d521e31694858d6e1cc219bc247006a010c09d9212865f0cdc348832ea90718bc22e54818f221e22a3fc0f90d3d51f60fd821ca8f704140048096a8f31ac42c34325864a0c6c34f54778efe025aa3ac0e3020d51ce04580bca8e31e6ca37c78f020d51b607081070f1a1e6442d47958f761e52a33c07b28cd51ae9348786a8230414a088116a8cf02c4a338786a8d3039c0b381170f3a1e92a33d2690131519603e809702ce1e843bd40bb8106034405d4737a1fe452439b54638d361a3419a54618ce619eca2fd1b5223344641ac545d8876145a89fd28d284e1334092913ea8b709c49c8837b057e0b2c14d829d28b3096410e5457a3861c62a06d1ef28195156158833d05b1514e3678330a8a3036c8ae544f827250cc07387890f3a045a90cc03f243151362c183e2a89702d41d054498862511e2919360a88b123426854438a5e2c52a20c48708fe33c2a1fc5330a72348aa1ec5d9236950ee949857aa87319dc1ac543781ce0452a1ac0c9018e3df2a19c07f016150c63218476a85f38846ea85971c8150b606a924d10f550ae3b887c90b79) (ReplayFast.packedGroup 6 0x55061628370a8b318bcaa094590535595e0b78516a69b4d348da565380221e9c0b35255858a4e422d9c5b324a9531e2e994c6a81b15b4a0653bb8e264eea42ac70710a955663049656aa17184cb29546f828651ba178c15505e153be29694eea9971a44a6552e38e264b8a973c04f25cd43ee21490faa9ff1b04a8542fd87020bf29bec6a526f949b6073926c987f30fcaac411d80ca04722f6c5ed29fd51862f09460a46314ac918531d8d524c7243cc5f510f159663229658aa5f18d4a9755bb828256eaae6c4172b9956f609e95bcab5f04e4ac054c181aa56baa33c0c528cd1dde12394c083ef15a40fb45678ad21dda1dcc567077158fe20d963eac430e14b105609886e5822ae7c25b2b9d0c860a58320aba31074ae85421847a50821e9c43307a5557e312955eab4317d4ad0565d82aa52a2a45c347291521d631d8874a553187495454158db250522cdc6bd0b35216e09b885a8a431d642905551882e55426f0c0d11bc1556e1cc955aacb71074ab554938da2524a9c5c6b927154d1620b9344a5db07e4976518f882e463aa85c3912a16468ab2cc6d1267521562b2885523d1595e07d8091030d59561ca9500ac5b0b0cb16523da3aa48f40b88370aca74d34a975651870e1cbab12c6c92c49593e0f281e300ed550e8a483588b9b17341ec42fd8d72086c422954304e609bc01682c3021a0bf29ecc4350a3a144a1c1c38327b1517e2ec85df28bd593636c85aaac97172c9d6524584be4912b01c3db2c060f7ab24c6d70b51591e121857903e6082ab22c07500de132aa39c0d525d302f4a3992e8ac871b2c2d25641801a02c2b1fc59f080158f627584cea89b107ca26563b8c46198ab1cc0d5265558de00f83deac6b17cc3018296ac671b3426b563182ae056c0dd562f8122023c307485390a608cab16c2c1005958ae32184310c42183aabfd57f05b506160c2802cac53186cb13c429088958963a8920ea6ef1c4c9bb562385820b0c8f756218a4e5212b0fd39122e258760ba81712395586e31092332c33035443d5617884e11128e0d1c10ca514863578520ac2b1a1c34786fcac2729c4529853714f958462b286330ed95576312955cac1f22648ff560d8426080a9c3d38708b5115e22b845b0c4e5542b05c88725361602a6cc61129b15826052809384e6024ab03c63f0cc551c607094708fe7053c18f812a8f2f0f6caf683bd08e113a63cb87f309d10a061498280ac0b1e24ad5547f87fe51d420140fb81f651fa04cc07b018a0262b01c6270b0d513e0f98222a4db01fc0638139289e51a4296926cac03106403b55ffa4d25652afec6e50dde4612afdc4432bd11df63be8098903b484c40e84e6abf3484c3d781e0ab931ba436f94bc853f1084ae44295852a17ec14f42818502183aae4c15b2b9151be272946f10315536aa681e0abef107c1ef55f58836100aaf9c1ab053557c6aaa821cabdf01ec04b55ed8776105c1ed55eb883a13d2af4c07d0131579e36995c6a4db04e49368116abcb056cacdc0d303dd51c609b94712b35578e19195e184aa0d42aefc07b018a02c2aeed4bd025947ee3a891faabb710641ff432181d6073c096431786420c5c34f55d984ba45a2aebc6d50e8d57563248748a92f011ca4b55d383f60b3a177c2ef05c21a7aae8c45307b5573e170821c85e3044417182f10d3d57361dd913b07fe51d632385a6810f04fca3a4085810a021c307477580661dd2ae5c1cd265555b6311956ca7e705449f955c98072035c03b55c78c921d2aae2c3992325570e360838f067a491c8da54878706521aae0c3bf07c156fe30e92a288db11b4237860eab7b12d408b55bb81c60b5408255b98056009c1ef8073022156de037806d07be56d6015821ca31303cc8c4515180de4542ad9c0230171083611e81f3041956c6131825b0b0d51b609b946c88bb188422e55af846656b601180bcab5701fc05755a9a2e608ca6edcddb07563792ad0c6072b41569e1a38e24ab4b0e1c6fe55a380960134a31551b8902546a502ca05145e0e2c50d4a05871a0e3c50255a1853a564414d559f9ae2050c6d8559d826e566e0708114ab1b20bc4134dbb8af236ea957d58d1c6936e66dc92af1b8956660a3813f1b011e4e3c98106ab2f034404180b8ab2b032cac9c07d012d56462b5857128b136e612482431b71563e01b80351b7956362098e12a4a707cc9294df98b2e37e2a3dc0cb1ac91e3e3b9876f0efe1e3ca3d558b88a60f82ac4c0d50559561e1768e249bc3020c05e4dc99b92378411f8dd69b9309341218dc8ab0b36b4ac1ce290a8638c287ec79f022d205e07190fc89c7045c40b84e2ab03032c03e80970efb1df40f04e258ad615c4712557fa2921f2aabec139022d55ee02380431b1955e605a8476aaef17bc28155758ad615c412e821caae736ac24e8db0aae314acab7c48709fd55b61558664aad715ac2b783deaad315ac2b69327250a36da6f7cdc51b0a0b546f755678ad615b467b8cff0b5e33ea943c891222e0d6a71fc1c30665377e6d98ded0756377a0c0c53d149505f60c0817d2395389612d821c9be31aac2bc82d89bc71ccc65792869b6f36dc6f883ab1bc5365e7128e3f096a365aab2c2530465558e1318350aac315ac2b6807300e2175aaafc3872abb1ad4398417382ee05cc016555b8c9243ca9d6c6b92759)))) (q (q (ReplayFast.packedGroup 6 0x5e1c60386b1105a14fcbbc84b1181612842e083c92aa920b6416876107961112bc3c6a50c261c643f7c7ef110d5aa615c86a50c261c6444287cd110e1c145588b2d28aa120410293ab0fde2d14b548b3eaf0b1d4c1c09783acde41eabc0c3d108895dfeb16869eaefb17bc214922917f15deeb8a96c317f15de635287052eef11fc3e157758bd619ec1ac576dad9e0a94bb65773ae2a4c7c5a857718a365a94352861304da1c6443f91490ea62b2415c971502be461c590974d88fe5d32bb6c4452eda1122bb7c6132d9e58a422482a52edb0f2c04b875f0ef55dae3a989f2aed351541d6820505420a62bb3c38120f55d9627597638d9a5112badc4b110dd09b6136875315bd09b6bad826caec31b3c35983470dfd5d7e01c803b03655d6e3a9975aaebb13cc275812eaeb70e2491f89f2a9af1a1ca6b5323857e4c8a136c75304da2b7ab9bc3d12c2d09b61369736aeb30f2489657378ea65d0459654d3acde4f12136c75304da2b7a3f7c7f907a258a2136c26d2d4a1a94309871910fe48043a982c52722057cb6196f10f072bc42ccd44916050ec62d786c50b3109b63a98adf0fde09b4b5286a50c261c64445876b075a0ec40a296a50d4a184c38c887f24021d4c2a0837b0f060cf45e48523289202ac5ea8e830efa5bc23c1c6a50c261c6443f92010f051fbe136875305422b7c9028af08f075d64240815f0a061094a238af084db5a9435286130e32222c3b58887105e1fe43a9854104da0eb41d89737028a07843d687ef0ca658a432b863307a20f3c12785b884db1a94309871910fe221444387f925360a8c152826d232e2b7c150887f24025b0c0af975b06f622143e686a515922cfca2a82710c52534a136c2a108524804b6184810c261a94382962908920f441e7809500fa564c3bf87830fde16e4b08826704da07d49d58bb7180e0deca87575b95be5d66886966f15615d5eb37936eaeab511c5b4571f87a25c7aba9c6890d221bfaba8c537126d5d3e0b7922cae9b1b1c447574b867a0b6aba4c04d009e16aa3e0c60d0531088e11187c10f3d5d1e0b78a2aae8b01d41194b5996b24eaab78c4812de15d0e0679248ae830decb9a573f88521122811c1792cd53dfe7bf9022ae7b07e4119538386ee4e0ab9dc6d32a2516263148588ae73146c0bc9186ae6f032c32985e508915cd628d973382f25b2ab98caa5275a2c92b97c037006211323bec07d01961df27cfc3a507563e7ab96c6272259504ea098114ae57038c082554d81c604fcaa65729806600dc25357278b5a5c965668ad127c62b62b91c2af06e55a561ca9694adfb0984156483990ea20e432847c38aca5bf23b2c7c30ec95c8621d8512a57300a401592b8ad831aa430a96c1232d5c7e25393ff01fe02540d8421582de59ec10a85130bf211e2b8ec3d108521854b8dc7f908894f4635993d0ae331b84178571781fe12927bfc3a71efd3ed624e8fb4a95b0e0405594ad24055c561c5939aa9e753cc9ff571389425c4640687b2ae1f05bc288570d891a1a7aad8c3810d724e2c9d6821b27924c6cad8841f052a029c8be570b8252074ab84c2c9005916a636c85a8ae0f18dc32757058bde0d7ab81c3df08bd58863159620a6034c04253483d907a193ab80c16f2a6d5bfe1339228adfb1b0c43756fb8a4602aca5156f98a465a0ab38c2c12ce15bde32286d10b4d5bd620e83daade70bf4b5d56f18856140ab38c26f2ce15bbe2fc860d05395bb61df96e6ad7715ac314938b2d765b9ab75c03d00720a52b72c0a9014602e223cc4792dca161ab74c3bf2dc95b9e9c593ad2dcb107c1ed56e38862116ab70c029030d5b7e07d8186a7931ae49e4516b8c4245aa225c42708955b760c8829cadb7084414e56d983220bb414a56d781e61fcab6ac2c527d95b4e29180ab03754dbe1ba936eada310ac28256cf8c6e194ab66c27723ae0dc2b65c5110a261a743068370a23f1ae488f56c986e6180c306874b0d1e145ab63c82f0ca55af635483d12d7a5b0e24096c2ad8b1b3426852f1a5361fe497856c38852140ab60c83d0ca15afe3bc883aad7b53e42c056bb877a183ab5cc5f30c021152b5bc3bd07c15ad620e83dead671704b58c6cb0b4d447e313912d223e161ab57c21500595ab61de83daad570814b54c6b10b824d44b53c5870b16105c1dd862707b55a963a9875916955a8e0ab8110ad43013c1fd802cad3f0954119569d8c02145ab4dc5af1ab120e641c885ca65f180c303860d265d5a662408502ad2f0f1424b5695aa02180c879569388be116c01f91d4ad231c24240886cad1f05b4b46511f842a447ab46c2c507260dcab45c38f2a5d4cd695f84870a724cd444856898c461992a71c68129c54db6137936cad0f02d4239568581d604b2b41c0ab03ce06dab40c6c121fe45248da85e7245159fe3e9887f229243fc351861726820d7433b85e7236959f630b86a30af9476621a851285871a7416191d90a2d59ee28d9679ace605ccb3bc5110a261254220802caceb08bc1015673892610fc2875483886a02aca4156718422080ab37c3a3073a59b60b6966b857e4e42b34c2f529120a540c88514accf188cb2ac271052d1d163a286032ca9599638c887f22920e3436092290bce4d32aa1c87f0bce550ab31c48d10c959861389500acbf106c1ff53838a364e0a94bc48d252d) (ReplayFast.packedGroup 6 0x340a9a9c4270c9e4d4c23353b7910a21fc4379201276d605e8d691c8b02b445c3b393d306b1604e0b79720b01f053c097550b8c6a542aabbc16f301d0d86abb8360a47748ecbdf88930bc221bac08d26901395b2e1bf96cab01f1b5c1fe95112312135ac06c16f220d50f6382886d10de2244442943c909f213cc05d143257d602631a92beaf7f1c2439a88932f7e2242416c6d91059601e15982dcb00b554422a5485870a5212c01c86f104a13f2c00d7c90c024672bffc603053554b628e952caffb188c14c57fb8d3a5c2421f8516aff3221440484a4a87b50f438c57f7836e5c84bfacde103a905de0bb84410a2d5fce311829a8b3b18e42ce4a678a72299abf8c43523395fbe8ca81b0a9071474a4157eda3324f32bf5c6110be15fa61f08422a983094ca6057e7858a5f960bc9390afc70324ad55709858e5c22bf0c16f230d5f7eb5b95c10a2d5f46be8920b02de5f5a3ebc38d0fad5f768ce860124155f6e306843f088208c401657d98a3e521abebc601220d5f560c19186afa71b4c34f57d187365e6223cd6af08f15f3e172869eaf9b143c0cd8516ad9705e428f96caaf9705e488a57c98da61d2ab42c14b2d095f1e1fe86d70c8e4cea42ac63910a95f16bdb8a38a7971a443a551d3a3a64492980c61926024f2abe1c8292249485690a9390af8314ec49b57bf90de5ef641193b6af77190c331467f8e0e19fabdcd45f2cc95ede1bf91f4aeeb1c2c88b9774af6b14e49b557b38db24a9a0c0c18114cd5ec631a861326995ebea6f887eaa07450c93154618fb2540a33fd4610cfe21bc3ef95039126540aa30c5eb28c15eb6b488890af3b5e7456a57ab83ae074c04480bcaf5318f457c57a7950a29cc29d8a4a883f107cab557a58836133abd1c4d1099e123c20057a1853a07e4ad4579f9bc20742bcec38d166d5e6e21a851d23395e663698746a92301bca4857978daa0e643a3579586ee485a87cc17921f15b261cb81832d915dd6bba886caf271b4c8f9579188fe23fabc7c16f27b15b8e31096e2af1b10c422c578b88624d82bc4c381057e09c4b0f8845042248f2bc3c3d118a50f569c596e707aa53ea879c39921e559861be9660af0b18dcb63541381c204dca095313a626045abbed6a126755dee1be937aaee7056c0f74345857a043c1a282f8aee319142d2576f883a0f8a42cc8592c2d20d64178834aedb14b44109124ad5f00fc01e858c88f35abc23c5767872e48fabafc52d126d5d662d693e290cf11244338652aeab0a540d582f4a63b120498e42158eb60852ba6c3d11a2d5ace21a845aad532214b52c80909415a0e0aa8110ab63049c24880fca4cf1b6c93355378e361f3c44553a98d2a1a64b15521582da0e8a4e0d3ad0cba56c2493c16d2751248e0f08045242923fe382838b0572270240ec26d0f07181434f459985721a94ba643cf882a207210ac2150ea62d221aac6cd0d660afc971932285870f3c222426d85820b0a10ac26d2d4a1d4c30986a50e32221c1aa976b02de146c2898425110a085429f83890c0254dc0f3975f230e1fe4bb88ab115e2241459082b32cf65de4bc08b45167e08bcb59453f82de146c0f3972106bb07540e991951bc206ca10ac16f1246146c0b78513084a5aa40b7851b0a221a1ca9b81e72ebe59cc4828215167d0d561aa853f0ea60d74215878286bb1d4c596435584da0d74b5286a50c261c6443f92010ea616641aa969916591666bb588ff06ba0e240f396a50ea609b435286130e3221fc90091490a7e5a0c493815f2e162bc45968b212ea21662493c35f0cfa0accbb3435d8a7e5a94352861304da1c6443f91490ea6249c2f7842506b20accbaa96a50c2609b435287192ed614fc493887f229217bc1ae815f0ea6248a493c53f2ed65a94352861304da1c6444287cd0ea6249c13397592eda057c1ab81e70d4a2ac457885230c5e02aca24944703661824300860501fe465416e81d1040a51cc14c576d8d4a1c6443f914924024d0498f867d2ecf140c5c857598d4a184c38c887f24025a0e59684810a06057c49149278c261c6443f914906b20d74159815f1562248e57889038a460e04b4148ff84da1d4c493826d2d4a1a94309871910fe452429f875311fe240cbb983572d4a1a943a9826d0c261c6444287cd2ed6079c43f91492ee6057c5588af115920cf429180ab05b603fc0d9490384da1d4c1a9839d2ecd23fe9148ac88a7f1d4cbbd826d2d4a1d4cbb589232ede14fc1c481e70d4a184c38c887f110e23fc90083552d862cb247fc6cf0886452490086130e0a5844b548ab105660d7c0af970b165a2cfc5a28b210d6218a42e09751225a2c0caf6882d8c8e169229fc6a50c261c6443f91490a7e17bc214835905662e4229fc6a50c261c6443f9149110e1fe42a0977d04d209acbc08ab105664c7c35286130e3221fc90088851012221c41787f9165a23fc4818b3f0c52120489281612eda1ac4447882d0a7e5de42588b4509421704bac577da2920d641598ab0aedf248cb5287532ede5dee2148b2caedf0d1c35286130e32221cb5482bd07024c6c59f56a98ff2184cbc0492384da1d4c491892787162b22491c75304da5a9435286130e3221fc8a4977d24025dec4428809110e20bc3fc87050a825dd4bc296a91246249c5fc8b51090244940b18161056621bc1ac82692ede)) (q (ReplayFast.packedGroup 6 0x1c443c18516903b1acc388848d0da62074883594988fe1afc33f59478d7a1cf2bf5c68f0e85478e117964c88f3124c24a85f908f119ee240935c8cf3158cbf546738ac6185c8f187d2889b19e433686730cf6223a223c44d0bba111aca2c61b2e7d59968f292932805446635196649237246cca28671223165168da866b1235650e1c8952ea6e718649b959419052225c41587df320516ae2d585a70782597ac9fc6b325da464c12a82f6ae1b1c44b86593d81fe0b72c9dc67d0cea19bcc10c38d2a87517cc1095430e3164e6359803d00760beac9bc16d26454a0e6579282ad4f28942958a2288f3110421a84788ec31b4432297712d4e169a028c7910ec2014408248598ac62162c9aca0f2ebe2822c99c0450f7d64c63209210b0b30e04c2c592fad3a1d2a8d7c62f235d64b633e8504b25705b4531543b8c2e50ec3e95927b24e1152c94c6172a3d649e0d78458b22f645c8cb592584a60ab2c91c3e52ee16486b31919f083221cac8fc5350a66308ac8ec38d26994df61e891e526964df2c8dc5351849646658a853d15ed645e94991e4b22b295c29c8a54b2270f94c88c64308e14d5e9009356b21f5d7c8a1d143319d64360af93c6b2170fdc23859098c7a2b32c83c635161d64161c78836b2070e34a1c5901a35a47fac7fc6170e41505e26d9416a82b0e3c8f48ad8824f60d41fe9367282a049c8f75439a3fe1ce42f39438b1fb05e428b58fb8fde1f4a42cc3d10c3221623aac755241d5b962188643246611c4b72955130c163e6360873cb1df11fcc7758f782de4de2c7ac48107a2129ac79c1cb036163c629d91fcb1df136c25058ed889a0334329567f871a59fac75c61107a26196c3291e4a18f0f4486352a18c220f4421492a1224948ee360923aaf6b1afcbda58e98c6a47faa8fc4812a3d639e3908881225d5fb6bf68720b1cb16bcc2e58e3890214b4a8f571f89025c7a99dc3f926756376c6e874aaf731b04bdc58e1ad3a43cac6fd0f331bb05bcb4e58d78c5e635ac6dc15f233163663098720a3335b0c8cc91e4b1af5becbc4459d808e01142ce4ee99dd21e32c6ac523015661be317986eb1a70e348da98d1a35a4f6ac67c63d0a761cd2c5ac42b316963361cb8746b19718dc58158c9a37e46d2c63cc5b263a3072c62c5cb0ccd630e3209260a9f34494a7c9402b183147488d58bf8c9211c2c5ec419080562ee21d850eb1731b3437f58b78c3619d433592f92559498630e9260a4bb188c92e56dfac5e5b7ac5ac63d266962ce31a9334a5ff187c3ab86af25fd62c6364874d22ad62be298912eb15b14ccc55c6bf10ad62a607482b5314f10b42179882b14b05bca2e58a38c2615144408718b1431d6c96d589f8a5e4daa436c2b10d5a21b2c4ec1e73125626e36098998a5e474ac4bc52f312b47fc38b8890b1271d6cc45589182b601dc20c8472aa0f1b04a83588f89d6155ac46c3f108e5622e275855eb11319bc38c58878e9a1fa2929c6c90e951efe11e9252801f1e743df800eac3301ec05744cb81aa586426580be826304c409586cd2979416e1d4905aa9e7465c1e894f2a7f34fe43449214a1f321c428f90f8b10b04440d8588380221e9c0b258818c6e515a90ad21527d961fe3219210b0fb121c29b9262b0f759f494987d2b0f31044b1458778a6e19a22f8c4290be14f4e88b876727a648a28b5c71122d54b4e29792d2823b017408e570f8a365c3ac16c6bf30594ee638893b8a8071aa4a01459d8d7a1672c30c6212f19465e3549196aceb0b1cb3a55cf83f6573a438c51f06fe05e41b8868930c221c28b4d16900ee61d60248472b0e72c7c5a183e716015cde30c9736b0e318b4b2857718da25dc2c37c45b08be528c21995f7242161b62ed948cb0d70e6c3a356a7a5da5a9a35bc3850a4a1adac34c047008612fac33c48108fe342a8ced19d22364b82b57c51b2339189631296aeb0cb221cc31c7f92c2d21662138858b0c317e4398585f90661512c2ec6330c9d616e03f9468b0b302ac14a58578e1e1b4c34f84d722fe0544a5e812ab0ab0f242d69310b0a71d54a7e5851a4025d7ac27c0ff0369504609b9410b09b05bc0e8541181c25042c25c6152d9d4cfe99f871ab06b1b5cc1a472f8a4a1cbac24ccef0a5e33d2c23c51f2fc161166a5852f1a71518693a9460b08709bc8c943dd87760f72bfbc1e72fed610605a80dcb07f190c23a54e58c2a194aa70c6350c9d4efe32193be89c704f42714315808a010c18a472da75a5394a7046b78d6e1cb291dc2b90e1614bc240923ab05f14d48fe5319a6321cf2a81d82f0a76540ac1ec62d070560ee1c08aaeb07346d48f4863d19b160de29792acb06b0ff426b5833a3d22d02c18c5350a8960be31e853b0e7960b631e853d0e795ee615c83912f7160ae2fc86010cc160a613c82870c1d609e31e8b00b04b03b4b515823a32a0742b89c56307a25c4a2b4c51b2fc10aee2b482bb0ef15f5e31391d52fae00b2a87c2712a1d052e0a5812eafef146c0b797f6afaf0f5c22a46b9afae482a23cc6b908f16086a2f934cb03f1204a1e53b98ada4ee269fcd3f07a23232baac6230cc142e685c8358a87b50f42ed85e1269959a6baa9668b03b06ac14a581b8c261c629b8c62b26e14e8e2b193a30fa560661fb83c6a817502c4425349a25a57b49a453b9891a4ee2681c48108fe) (q (ReplayFast.packedGroup 6 0x27cad38ddf203e447604f88390bea24146d3501f937e38d26efc6070bea0aac14c4da786961bcca63409fa03e44746d3809f035e377a04fc09f223a542630385f5053144764df88392ad20dec41c809f1202447280fc56d0ae2407cab29508aad3381432e8e06aa13407c71f95a30d1a17f430286070d3617d419881c52a120e84118961eaa1338fc0e2818d24aa0e8280fc09f203e52762fa8607052d407e04f901ea497095c1194ddb80da01c40f7409f8d1a1a146ed86ff2aea027c1c086850689027e41c868d0d0a376c37e86ff0cba174caba803d2b461a6c1c082f9021a027a6edc03d2b4620e434685fd0bea1a1492586fb0cc61d6cac882831bb5492e01e95a30d1a17f42fa86850ba61754378956d0cca01dc9528e3ea03f181c2fa949c937f26fc41c868d0d0a16b4ab486ff2b4617f42fa86631c7e054480f924b2cb65422925c03d04b2492a942c0db1c91407e34685ad2ad21a1437f85fd0bea20e433189bf00d201d4276841d250a54242b685712aca38fcad1868d0d361a14ac88283050a0be407596850642653480f55099b7e15e470952858d1a1a6c2b685712a1126fe41c868d0d0a16b4ab486fb0eb61bfc41c856b1a8a270c4df864d250956a62b685712ac94a162d68de91c5a093cb2d92af1bfa069c6d681df03ba50aa88ed5a30d1a1a6c154828923c24a14198409fa39617d42b794db013e4472ab4c5ad0bea20e42fe95690cc54af695e87d2aad315ac59f8839169616b4a31875b0dea0cec30b86a3166e0a8438c888b0ed6560c1da5561ac3a0dc2a31c5fd0bea197a71fc56d0ae25594a314ddbaec20d1c342868d0d3615b42b882f905ee055c71f8259050a376c155823301d601dc19884ed0642660cb424e3f8d361a1417c8da71c7e53740ce8189203d33460d78cd0a50b1a34303869b0bea0a6494282a9066a0e84ad48123039e407a942c6070bea0a6415491e09bb35a6c6aa48758c662d1241cc83910ea36de3798e3890eb20e46db868d0d0a376443a86f91c4f085458948758dea21d47254dd986921a3434d86930ad615b43428d5319ee085472592df09e213ac9738e270b2e47846ec4e4785660b626dbd14d1c7121d6ad38dc70af2596c70d48398d1a1a6c3428e472ac220e466d88750dfa65d42108331066a36dcab48e49838a07ba6dbc56d0ade1a3434286fd09d657d42108db70aa255a26dbc5fd0c0a1a646db81c50a1e11c4b098e4890eb20e443a914d1bba154c6d683ab1bd14536ad2875c90eb569443a4cdb8ad615b4037806d0bad21d63ae88470eba15ac7238839042a33dc2d686070bea21d440f967d040a0a5c14c8cd18346377a43ac8850fa5211e10a8d00907315b42b58e470b5a2d242fe8605054209849429589083611d4ad286990ad615b48a688471aa6355466b8cd11a2e184c41c4847908e356466d86a33101211e30886330ca2218442f88470ece1f4c67088751a41662610a8cf6b30f063c1b84e3f82b6034c346869b03de071c71f59858a5634cacc0c37f15b1391e34685fd0c0a1a6434d86930ada1a14ad286fb0dfe66043ae84f10a9e4b9c2878471330a559c7235985842a33b4655853719e5660e0e5901eb3031a3434286fb0dfe13ac3ae55a98d1a1a6c2b6857104660cc4ca683a09bb7181c2fa856d0ae256a26d3cddb1b4d65fe1bb82f6ab5356a4a31597d842a33facbdcdc30af2385acbcc6050ad617d42b7845b07c165de1a386070bea389414b59758d1a15ac2b6868504ae1bf421085d6b2e71d74ab3c2152acd65c610a875cac9b191c1fe964c9fa30b547e8596f89d64feacb6c61323b965a60b69968b2d718a42e09478b2d30e4c162827106e5502ea058718b2cf0bac1a85129ae1244a2cb2c6c90ea61d0acb1c5d30baa01da869c3e721a56586766846521a161d60279874ac67013c025848d2c65657e369848d32b164be324992eb2bb488c56c595b80c2017427a59578c86013c024992f886211d2368c6450da25d22ba3c41908e159deb39914b2ced57662e19642aaa700f4aec52b78832554c262802907fd2746360838f256d22f6ba388bd13a264bcb9c9956b2b3012c02784d692e725d44b9802cb2af2a5454085352f96293ac97c8bd13a22a54c978a6d0a662a02c97c9d1117a5d1c0bc8a9531ba29b429e8a4eafab086c94249d1ae8e22f4bea89d303062744c9757d5ae8e060ccab97d52e422c7429e8afeb2af5d1c28d8183166614cc29a8b1d222a2bfaba3c8bd18c25d1c62a85330a6a310c515912718555d1e28d88bd18c25d1c615853d145615a46215747ae8e5c82903c6db058e1a7a45ed207117a22ea3b0c6b10b821d8245ec39715b522ee51588bd117605e4c97c37b2d9963f60bc98dd8a365c82903d8dd325e481c0bc994ea40f63f4cab92071501655e2988a6cb1fb293cae3843b0d1e63f2c97ca2b31bb64bc36498dcb25f5b24399868f091a1d1cae38c43186e30ac298821518a95b260c196c90d221a74c9753af81d64ebab00c04f2c0165563168730b2a714d487357138d525c4aca8c53121b1653e88386012f9155de2469576a137421c77c849d2135590635694088fdb121c3e143eb80ae1dcc3f687892c820faaa0dc62d06fa09c4a0d8730b29b0cc40e58334a77364849dc910708825feaca5c2b30d4e42e2bbfc6b30e221814220977e8f07) (ReplayFast.packedGroup 6 0x360634686850dfd35ee0a68e489aeb0c8c6cc4d739c7a12d46ca4d5d88fe129a6a4c44328ce3592668d361195b15ac2b783e0980f15acaa849cd9c86388c25b8d949393015c34686990ada463c26b8caf138732b46f14925924a38c24c8c6a3287524a66cb8929095e12cc6c649299c4212dc6c9492588ca3872486c68d0d3221f6025804f09a500ee024803a909756942944839a4d2564a3f0c61929ed1efe12694968f6f12ac42d4661818a58622dec38f158915ee0e181ee89d30114121876e85f31a6c342828305f2564224fc2610cba175a0bdc16b2395027e1c78ab280af015c1c4883913e5015e02b8e0700ae027c708810986f60e7202bc09f0ada0424605856b180e05ec2d695a51822185c3e98887105e015c150865d09d2303a02bc6070bea027c2b58109180e5694608817b0b5a127c3e98887253659f4102829900ae334224fc17b013e042424f85ad013e15b4605856b180e1a8cc3d8205293a0a8432e8c0f0c66515a0bdc17b013e042449289291b4e027c1ce8df282f7027c084856d181615ac603817b0b5e303c2fe85f50af60a0c331457b813e04242bd8b510ada302c2b58c0702f616bc60787571822027c084856d181615ac60385af181e1a3402b86850dfe13643e988851012221c94d85fd0c0a17d433182a1257a596cc938bc910fa2f822bdc10902f61a3402b86850dfe596c02b869b0d0a0bec04f856b180e06b4cbd417b813e04240bd849fab4a30420bdc09f021215ac6038e050fa6221c94d967d040a05ec04f856b180e015c34d86851bde44245a8417b835a3912076c33d257900ee01d85710ade0224076802c821305ec1bd810882f7027c0848057073a379c19e8381156104266f98109013e0e72084c0571bca042404f817b067a24346d3417b8d36181c1b88de5021215b4342993905ee0be40bd915b093d0426025804d021113a63198650893f4ebc084cd8b0612372a02bcdb70212015c34686852cb61be202bc0571b6e1d6cab38e34893717f4302847085d301cc03a835080af015c084809f05d201cc03a83510ad615bcb1083e080af36dc04f8d990ada015c6ac810905d2105cb2d942f1a9e1a3434c8d0109b6133469042e9aad6042202bc1092cb636dc96f81090ad6554402b417f9c6a105471440578eba36dc174911d0542097c02b8e1d081e103472040578ada15ac6a986a30c2e35243ae864d013e36646db817f1b7204241e4833b0fa6221c445929b0ed615ec2dd87e100ae15b42b58d53013e302c30392bd07120e2c9e28ad880af27344e4833b06a204d402b81df07690ba604f8d991b6e0b6e70e8e350b2e374211ac56b0ade14741f0423188860f820bfc1092cb62644084817f0ad618142b7944707c105fead28e25040a04241e4875d069e05fc5a582218c2e1a8c106d60b0fa505fe2b5825b1c4a0ba4084809f1b3236dc2b689c51aa608c420b817f1c0904263df810905d23892084c7bf021236dc19d809f0bfa15ac2fa84e9180e083407f82eb1b4a2e6c12f82b10cc21d5c6aa86a72a6e0b6a106c2350dea08d404f856b09d2301c2b68d53138636646db8db92b1e1efc11081090c9a33dc10a8d451ae635d46bd8d5d1b02127c24d8e3d0e4a35549ed85bd110a212c9d587b7056208326bdc49d09c2360ca1581df034e35c26bacd731af638540a18e172856077c0d38daa9ae7104c20a8e14841b36d46b9820d1baa12746ba4db59b7a08346e64da582aa659a6ccc56d0ae2552a274c109046a1d6c11a86990f7e088427486051b0a5f34294997a9b0b18142fa99268f7f1efcac387bf203e06ac71647bf8f7e08846c28ddf1b3135ce6e0849d1ae536662b58cf71b7637da6c2c7bf1b4a0a1458986050bea11647098d9907a236126d2c5fd0bea36dc33181089b3315ac6ef8cf69b0b377c63d49919b6e4b7a3dfc6f5046b04246db9462844336dc72586f51b6e386404f8e41046a08840398e1b32ce453211ac6070bea096c12f82971b6e390470c86070bea097c12d82991b6e37e40d48d84844336dc70c8e41082200dc084864d013e15b42b882351bae01146d289051c3608841a8996705a20ba46c28dc5028612743df8991018601da110c045082200dc6db833b013e15ac2b6813502b205540a78db51b0a366424e8cf719f62f84680822106165d0c95e42318bea181c11885fd00ee0aacb1d514d9b0a37e624e8b129b4b36dc72584e98eae04220bfcdf91b9504260bf95a51c4a0b441768db71b4a38646c28e4b0eba1bd42a08e410822050c24e84e9021136960bf95a51c4a0ba4cb98e0682ff05fc6d29567229936966d28e1b9b6e38126d2c17f1b6e386c392819b035a1d7437a85412ace38647208da5102e361270dc17f1b6e56943ae95671c89371eab98d7082ff36dc2b58e4b1c36371c2bc8b3e82f705ec0bf91caa03f181c2fa829c9bbf38046fb849d1aed369e303869b2ac126fe0e3915c9073027c303869b0ae215bc4808ac9120a0e2c56f91c506e5027ead289bf13ae377c04f88390bfa17d480f86f31b4e0364332511d8bfa17d433186f30cc926fe6ef88390bfa17d488e89bf0512198a4dfc9bf1c09447688e809f04c6377c04a8039137e20e430286990ad60d2c2e981af032e02ac053851522b2493c4d8899512be185ca79511d9bbe531c06c911ca98f65dc04f4ddf9072))))) (q (q (q (ReplayFast.packedGroup 6 0xeb419e88a71193556c4644da78c920e249294d93920223d26b9c6c90ea6455a480c02f09c7138c480402f930a1d44017498580c6019c1c396eb0c3e0ab248ed73723365d7a11dc23b1d89238e292875930e11ca6316872891b710ac8d3975e91b31abc3ac930e8fab49bc0f0461f8c3e1abc3ab872a89c7236c47a87d511f2138c477803f11c623643ab908907a24bd446748e38faa0e1c47c48db80c6019c32682ad0faa23e41c396ea8fab247432688db1b4e238c3ea88cb123a523c43f91490566236c317864d00c600e401e806725820d641338d9291c735cc46d8985007e236446588c905721b041c8981f2906238a6b9c8db123a19346d349858d421a943518d731309369e0318039007a019c31782711b270ab414c48db91b6364c48e88cf11b2479443f90ff2d16232246dc8cf11b2232c8f2887f21fe369c46392c10566247446c86a50c2647b4ca488f311b629a447798eb322e5d644684da7923a232cca192b11191247648e88d89b3f18fcaec402f8c4600ba49dc6a50a76547a48ec8f5123a232449d92b127b621fc8a490ff0d4a1c5496091e91196231c47994390566652431188db005e48d43ad88d10a6a23aa6c9d969114d24ee311929c923b2474352806300ce0ab4bdc8d93127524763528067002a0c048c9833f11e600fc2c2891d11dd365e31084589b270decb754d8f856233a26c6d1ad3035362e23294669afb04a41974d75912a20bca704d73807a00fc313858c9adf491c8ff46518c6a19423bbc61f0eed35ae2979941306d29a601e803f14d135a64e8821f067d35961c7950a9ac718d4309935e8cd314e43344d5f88524cd208cc043023119d633a885699d3158c9384ce3a28a4c12656c6130e39301e7b78fb10af23e92602c19b22292f76352979097571a94309951e9043136c41047958c261e525a6cfa71f6a3b92534c6b127111eb60a28ef08f471b4ca2247958a62639a3c3d0c321b61274786478187ce468203dc07b018a1e1cb0c47778eae594235ac6db0d660af4b8646258c2647b22d0c38d23d1138e35a862489371d64cb7441f809a012c34e868f06710f7612b841b0b3e175a1dbc41707b90dce05e80250046022c04685a12e8a100217cc7770f2a56ea16dc6192a6108ee86084652175054e11d8dac807708ec6d6803b034a38b202ac49d28e100ee02a803b1aca0334062823b018602ec34d86851b5a363c6b58ddd1c5256a46e883731bd238fc18482db02a635f417c82fb093a36fc16a8b4c85b738a46c7868d0bfa1a64303869b03de071c0df8e3109a21d2c16d8e0886e756a46e88e291b1e1a342fe86990c0e1a6c0ac89bf03de382419c81bf061638c4268874b05b70dcc2598bab071a015a02ac03b1aca0334062823b01861a3434d8dad1ad637740ad80492b520b6c20c805504be49144df917d007a0ce48b2838106a10156346869b0d0a0b6c349856d08324b9c2558d6500aa03346ee95a91ba2363c01d8de9061208ec6d6815b018a35ac02980c30d1a07bc0e381bf02363824ae38d9f0f36015c073807d0f460e340b242db893601566b280cd1bba03146b595a91ba2012411d8dad02b6363c01d80c30d1a17f434c869b0ada1a1402a80690842106416d83b7137e362c70483390f060c2c37a8e3109ae1d0c6578bf2876f35940668ddd2b5237446c780bb079218142fa84590ad615b46f48e3f061230145e283d117b90156ad48dd10092056c6c780bb0ad615b42b7840100aa491403b8de91c7e096413083091b7e38d416d85791809015600980bc807700ec11d8dad0aaa38e201dc68d0d32134401d85411aca031411d80bb079217f430285f508b236b46c78d6b1c52079c718847100aa030c1db930b1b3d00ee2a08d65018a08ec02a80bb079218142fa856d0ade57d422c8dad1b1e35ac7148e351c6212cc0f383b71b3e00ec6be849d19c50ede25980bb0ad6039c2718a6907a228d211dd47b04760a246fe4223876e0fa208ac223022908ee0678ddc846b032c04387812bd108c620792128177384cb2d8e13083e02ec71a82431ba202ec11d91e082ff0354ae540bb9c5205fcac180ba82ff384c2b5856f0462384c11a80bb0ad615bc6b7823502fe36046038cad0176051c19d87ad1abe33a46b2876f24d257a46b14d5f9ad2384a3d6c17f1b02301c65680bb028e00cc3b987ad03c202ea674c033006a00c46748d5e995b32b46ba957a9adf562ca3d4d698ad615bcac5477581c61dd26b1cd7d032a367a603cc071c253586131921899d33584ac38d6299c71a342b5856d0d0a339c6728ce30b5e1be43ad8ce899a3051c09c8d92995b011c0228dce924b35cc711423599a2384a05dce131b5a249411a80bb033a65e205dc03f0bfa18142b5955132f2365c23880ba9393020c04481b8846b36b465685531c2624940c781a5034208d4ab5807301a6012401f868d0bfa181c2b8856f1b1a07bc01681c703864aac3a589c91c6124966d689251ade069c6b4449f8ad615b424f4cd18c0a33426d2c26322f9366617995749b2f15c42b780490106365a656ce132cb632b26cbc02d0d321a6c0e181bf01f9363602486990d3607bc6c581c301f932b6709841f25bd08d611a921e924b384c2b68cad08c2463c4924d8b82f607ba6a4c4610a6a5e9a0bdc16902f532b67098d49015632b26a4cd491959) (ReplayFast.packedGroup 6 0x172c48793690432453246bc8d712631a94972934b3035241e12d8350915b0e348da8891222e220e3b3844b8e3619c444141a991c623c4225897f113a146c4a2898f0d7a18e40d4875b1312184c45686a7120e4a3c498871d071a5eba456c6130c721af444e8625323a0e244989217115906a628d803100663a7478981a92141251647887531ae65f744b0967312f6101c869444b91c61a9401b803327b6221440484a32e52357426c847d11c2146c944952d128a463c997894b08962592987c6c90ea93c0e8e38718928b00dc7819086802f186c00b930e91c7238c47b490fa5b64cccc6186bb0d9e25144ad890f27070e3ca8153778a4a1dda9b4c2ab0ccd4a8e311875b259a4b7c951535f871e47a29adc63907ce14f440a5353a30a5a8a999c5cb2b7d4cbe3669512a61f00c401b93fea5f300d401998069e0700c401b80331d1206a478152f5890235aa972c4812e51112e30d8719110e1fe422552938c2e1f4c9498800889700c401b844a802f1fe400b52e38d4a1204b94880b0ff200c401b861b27fd200601a80370d461602200c237047201d401584008c771b0c0bdc3e70c7614dc21584871002119a009c01302f54b7e0099962903b004c40e52c180265dfa95ec0132c9d4ac60099600a253004c894529d80264ee2948c0132ced049e0098126a51f004c9c1528d8026635a941c013312143e600990f8a2d3004c8b4527180264efa937c0132ef9499600997d6a4a3004cb66524980265c228a5c0132295491e00997fa86ab004c1aa524580265e5291ec0132f11487e00996a0a23f004c88f5217802654d2903c0132de547ce009967884db004c13651ef802659ea8f0c0132479475e009962285fb004c17e51d5802658b28e8c0132489472e009921684ef004c13b4173802605ca0bec01302f9471600994daa377004c8eb51ad8026503289fc013227d469e00993baa337004ca13516d80264a328b2c01325c521e60098878a2c3004c972515b802647428acc01322b14536009928ea28b004c93248518026214289cc01323dd447600991d490ef004c43b5119802645b2016c013005901de0098076a2134fbc1d150fd8c820e8a844c70f2fa5416e0098697059a0b2c13893be9f6b177c2f399010e313e96249848d080d3e8ec80981a9f3f18f435f85310e6a448cc574f8b8c8a08ca028c03300a119ee384867a8ce71c143394f7f806a64ca778c54125053b9635499289d8b1a94a8f4e138d4a638a703c6a31c2506163058e06811f023c0c24eb38c2e4462728c6a71c8d35263998d48937f034c4df45ab8c0216aa725c571240d392621895789c8b1aa4c7a4e438c325af2720c53326b538fe3599160820b04dc08242238816088a47ac2bf11e90de63598378847b08f4a2740158d92005271ac0c72b5538c61cb96c89c4b123cc0c4e218c6a632a70ec2c92b610d1635983449c371acc9c94e198d664dda70bc6b329b9385635994ea85ef1acc17b4e138e0a4e8a708c6a5303d382638493b6938318744e04e078bf64cba702c3812cd137e6321961a9bef17e4bed4df387025b626f7cf9f1efd37a61c796809bcf1814aac4de58c2a585a6efc01308420984932410581c204126eec3bf2bed375e1919328801b04dc07084b7001a43f26eac767222e0acca4685df06b1373e35f98209187012402784731185373635791ba8e631abc3984dc586fe55724e9c58513a5230e6e288c29b970f4485f4dc5916a22ac29a90de9b831b342694dbf896a43620c2c01304ea06126dec6210c8610c422a83c9017646f26ddc3290d3d36de0f982f885f71acc17d47f18dd61b84a5e478b81a645721f4c6212a4d08962308d492f4e14b453e40b1847e010c09e8415044a4922006c78b0fe202c400683e89b6b0384ade4da784b60bb4a95965c9b27032c74b4a698d9e1bfa131c0130d1e1be4b0a826326d1289e19793d70665284629e8a64930b032caf44901806600c472848f98c6e20bc401935291eb1acccbf48f391e63e8c1d28f8a91e70eac82d48efa8424944bf140a58c5e09cc052829891d7004c348869d32b2606401648d1950a28441c88a26919f053c999813091970c7c17f86b30261231e0e596d6895300d4a02437986f244e2251c4a90cde128a453c5dd0e39138e3ad866680d3004c03b924504c21bea033c61d0b9651e2032d5650669018e009804b252100fe183959c807b1a9497c9698807317cc301829c805f11f447f401389c600bc0318067055a004c1c096ea802f221c38e40158ea66332009c013119e018c0338901055a00e401e803f0c5e232414c401380ca234427180132926240447a8637130a23e430d88c7002a019c00b8887105e193c2d696f72b8a229a00bc61b2919004e48088f50c6e261447c861b118e1a9c031806900ca004c05e8015002e00fc0338233080223cc11d88cb11de1194475900491df240447a8637130a23e430d88c70d4e018c0328013017a3acc475c7190b2e5452465c98511f2186c353803d1fb61c64443882f14d2193c2bc88ee9193183422c406589c6229c4c288f900ce0054aad91931b26369c32488c700ca1a9c3098dab24a60e241a88d7311920ac446588eb054a523c8fc833d27a6221443f81dd10be1f348a482d92452179c32782251fdd36ae36491f29b4f261447c88c71b26523c445876b1b4e)) (q (ReplayFast.packedGroup 6 0x2cb2aaecad307222af2aaccc5107162fe25e6cbcd21423092a9bce2f034e37faa9ac5f50c0a11627f9c70f07413fae35982e70d3d3dd602380451ee93fa67f58fe9049a08fc7f94fe99fd63fa412190129fd70904127824b1fd554c618f980eaa5712044a94dbb898636ea006c4650019548673b8ebb20d6418482e8eef0816531e23294c68e531d3435787290e9a1abc0d393e6aa3f01ec8a054f78756412aa7ac5e12f7d25fe4bf91b4a9e7185441787f9088a615432754ed8d4e4872a75c56b0c52183aa6ec6b32f9d536e35f85330e71531e062800c8293050c0a381491db951ee29484972d2e06ac1df8458a8ef09ec145846c8f1f00cc3c7547181c255f2a31c4b501c251baa27c15b09e9373e15986a71b9d415626d98ad0a66451a7eacfd520aa0b5477f54478a724492a02c02328093f7e7ef82d520d52d4615982b916a150ee58b8539164550be36086bd0d7e2f9aa15cc470a563142a13c0d500ed50869df8a671509399e72b8e7905aa399a02cc2b90d8201649cd540d80960134197540580420b3a9fbc5af19194fc62618334876f0edc2384d5d88fe5c446ae53278a5e29fa963d327258d4fae26c96a4a26b1aa489a96c29de3451cc744b878a823bc25bfc6370c662bf25becb7f0a5e14cc5be4b7f970e14e45bf53d7972a2e442958b84a7931aa43568b9aa64f1b342678caf0df20ff49934a6794ce29ca9e2c6a90af94efe9df8a7d0a5629c29dfc5330a5e2992657c6cd195d43762a190dc995f5e9437c43118d820c420c0c18114a62a142988a708303060429a8533148d270e65789c2a77717bc1ac53b9805200ac1674ef19a9214bc52449c393863bc469553b78af2104ca154bb7976e0ac45ae53a386fe23629c9c5dd0cde13f29a7c6a72f714d2e2d69752a6633f3482482d51de94c5e33d8824a61f123484453038d660d1c37d52f9872a575a962c2b306b11d3e21f92c08d6f1d3c35b48818a92220438e52a78056009c24b528f80d60d42944c6150cad49968c9825504ae1bea908c42922570f44a7a9402a1a70f44981940291d7243c47550a1871e1b0415c8de928be21fc38e4f178d5a0accca44e838c2a61726dec16b0361363630d94ed260926f60ea81d903c604ba4cfcd8d3159262631c88ac92ff18e431a8b4080a309bcb064007877e0f7a002c25f04b60a52000c007000a000c000805128ed25ee1c78f17320925c61b894b50d360b34938496d8a3e4dfa093c48d222a049cabb45e18bca1784c01496581ce059a4b0c759266125562b586b10d3d254e393852f269d252e393852f2f851e26cb486bd13d9045629787270e7247fc41493f0815f18a4a3c400f857a0bda004c23f001e1e240578009001604524a2c1572bd524e61ce81d2926b1b0439388290a5e1c1c24084fd0bca17a439e886d11211c9e29788970e7214bc44b872723fd20de36585c10fbb1ac437d47278a5e225c49a98e90fba1c9c5a0863d0d7e1b044a947dd912e222429791108e4f1f74393852f112e252a3eec7dd0e4e225c29793f7163d1f76393852f112e24d491a8b428e4f1ddc41b893912aa1c9c392852f112e24d43ee94392a4e660241bc8370a5e225c4a24955927220dc29788970c3e2516c8391fe927314bc44b98e9111224e44aa91fd0e7247fc33585d90e3225124aac52f112e4fda4a2cb47160248d458f49398a5e225c8ff8897111214bc2ec92c527d61ce241bc52f112e22244a288370e7247fc35f8939258a2c7c91a9826927320dc49c861e906f225c29798e9126a2d048fe8739106e1afc4a9cac515fe226c58e4949822647da4a2d8970bb21c8249cc93911124f6c297889731d224d43ee94390e7247fc35f8949128a2b624a4c54109ee25241be92c492932524318856d237924e644493db0a5e225c49a87dd287247f48ff990912722bf24a5d82723fd25261bf8528927314bcc74873923fe1afc1bf8938928b6424568923515b524e6c138b1f246a2d1a49ac639328d243e1db95c12ede1332485d2332b2e5b8a478c4292a424bf2471c3870c3d235e128973c914744acaef45c5845a1714bd948a184e602840b592aa913f098412992a6913b188ca93489b8db2191cba4964d045e049c8b6843d26cd049e36c86472e92049a3b2c52d0a5e2c0a11ec0450eca08f21bac3752cd609c415f93c90c52086cb6e480f866a073c19848018c3a172c33145f18e1217c2051c0a324c9173636f935283531a9c97c401791c6005c0d444a38d9a13acc50401791e2235c2518017006a17342d68801101e1af444d98cf112a227494d967d12a5226e40786390d7a005c44d8949113b1d6cc6a489b806e2644c69895312da24d42918dbc901f1d6c00b98d5261e256a400c8d7094620022e6c8d709461734400c9bd0c2e1a8c4008843101a4b944c445cd91ae128c3ad85cd0f9f5bec90845cd802e254c30b86a31002210c40692e51291128e00b86b11136148c251889d0f9e17342e5889e8f9f00c44c486a525ca203c17e80ab0f9e242c74192f906f624e244fc75b262e138c4288700913b017c02e88a10eb6172c96d87010d9e4eb41a844a389b213ac251875b00ce172c4879931113a228cbda889e894700dc0198989133e128c403944924025d444b8490f89e213cc291875b09c6484412c94a3015201da44dc94912aa226c240875b00ce) (q (ReplayFast.packedGroup 6 0xe044c2874b294e4544387827f0f5e399c28381b302b63d9e0f781c711dd3a1e73382ad0f811ed63da8e769ccf1ebcaf880272d2d272e14589ca84973a1c1258fc10492404a6f7d2130ee61e7c3bf959d012e3962543d4f71ff123be748807b1d8d1ebea6e90ce8b6337bc8344233a94e1ba436f86f50de24544387864d2ace251420e8c0709ea110c317813502a23dbc05796032aa2009401584332ee20ab41198fe91e4a1d2c1c08e4d08e202f481295d90f5e16c47868f67207a3f8476588ef200d16c62d885b5150d1ebe729921322421ebc0f089d92956399aaeccfe907d53dbe387827f089e06ca603c41d2ede0f6c05783bd04fd04b60a8812c9703301c7d48f6f1f5e3c7c25b8b80ab7756ec34d85fd0f0656fe1b29252ab771c3c34f873f06ce5a7492955b184c240aaad1c2592055564672e8f8e9e373c6c7c74eb59cea40ec7758eb51cda40c4a638f2aa9ef28542d78a12a95f07441cd539fa7de51f48c68334a71f0964a3e918d28a50a3613e828d0c1d04b6387812d27321b54a5e52e9a9ee3e3a84bc5f9273d3b762f997fe9dab3b5476e44058832101213fc27f271d387e0a88e1ea04b1d0438792e903a13e86317845a9f033e041d283ab1f413e0681283a71f01422e2b185651aa5412689c84749fdb2abc54d8a991546551c47f4f3b864e524a2a5c54b15562a9454f863b15453cbe88e93608a9752bca4786a711121da42a58af916462c5cc3b8ae88a97526c2a5430b9e5e41241858fec8f8317e43e04ef79dee422c84b8f3b212a3afc740840f298d563e03d8ebeab1701d40309283038e571aac1d04b20f60e9480c55179d6a01ec73650bb9e36545a829c413081e42ea41ac8350ca53c6e78d904a9d5b04fc0a28eee8fd7545c75d83ab0752414a1f5ceb11dc23ec47c28fa91d5a55b471b8f7700660504207859707d5088e3f5822286570cac0ff82389f9f412c77b82d51f9d3c368368fe105aa3c32abdc2d520d155de0d98289036955ce95c81291fc93dbe7b78ee0aadb3ebc75684651f51555e775900f05aa3f0aaa6c6132a2a523a7b7cf8505aa3dba7e5cfcb1dc152be5808b1f168618ec5954775827e1dd2758c047008a010475851678046553272ac033006e00c472a50cfabe251f4a574fef82d2084c0164e4d9c9a3fba82cd0cf0816430a78dc3a720f536860238da09dbb3c6c769813b1db93fe61d483ab20b13a1e1258e868f6b396473287b51d2939360678e4c9fdf39340668e609ca700cc01a80311ca53f9601296e0864f5bdc8b382cf83fe0c9c1674fc99f92091c1278fe49e873fbc8298f4306123fe27f7cfef1e620c147934fef860e0c2c7f7554d804e061aa9bc6d5144d4ae62b792b8a06b3784aad95969d4b010c7524fcb9eee3e147a88db71edd397672e904a880711dc239843908053c960218f249f07033c7c14e379c6e3e0a76ac13f1da91cfe387873f06c61a7a7e2c0a700ed092e126824504963f147e5502fabe200ac0fc947ea05340a4817840b206940a6209840f20513a1e7e28e86a95f15c434f4fc5aaae3fa2743c247049e3f1272ec3ab20311ed60a28e871cba39acb2380e7061252bc3da548182ea00b22ffc40f0bfd3c9602380451e493a9602280411d494fde9fb8c8a9f933f241249072a1bb013412980768af7034c0a6857a9f7b437487342438492090c7de506fa0de0e9c8584e35a90238d23d6c1490f5953861fc9658a86b02240e681869e37050409f81371e35509e74b95ef1d9940ae02494269cf7013403b4e75a07a104c81542319cf608c473a53d78eba4c0e36495c6a25b43a420790d0a04340f4127900e9d871acc1a686fe9c9b3df40658e6c818f031c73080c51d59031e06580c71c993aee80783a720413aa63679302807f3aec754803f1d85409e77783a71df93b560a281391da9405602480d100ed3e0ea1a8eb49e43096412f82fa8caf07ac0f680768cab195c2ec86549db340547c183a7204d3ae631a94e1285e6322753c5f70c12116a738d06f07563eca6c8c13f1b2138de0648eac9c5f3cc41d58f1e9c57013c20b80769c3f1c3ca64873f2979382e7b3954d1e1937fe06e80769bd73964aca8f189ba73d9caca8e949b5f053c191812e9b4301047534d91828604dc7904d7f8272051c76c4d679ce201ec75c4231808e08c265cc0f3025d2df6310921a930b18a43d0c6b1225916ee388870d0a8216ec5be87a11c66150c7178e2b1afe06ac0ca841902ae14a427a8d671b42110c25584c5130a36443bf80e70f3a55f23d0cb7d197238cc7178dff035e066c6b3870f1b4201f4aca80e30ef61e840b3852f1adb14ac5904cb996fa16ec71984ab0e221c342a085431c5e38ac2628d9128e21e6c9348dff035e066c6b38da10a52032cafd4b7daa6e36ba3dbcb7d27ad17fe02180330ec61e643db84f48b7738bc30485ff08e238cc65c868b0d2a1c442a0870f1386135ca9b8e3b1b5e387cab995771bd635b42dd8dd3049e55b26b6c0cb018e359c6f08d6c9bd705146e9c6f51bd516ee023870f0e261c343b887c90eba1bc437a864d1c6e37ac2dd83a70b2e382c6e9832d073955de01980311afe06ac6b35573881e55b63788e36aad319343ae4cb98c1217fc23886950d1615042668cb91c65559e0ad95eaaacb067414d55618e1e17fc2fb870d0eba1bc433147658eca) (ReplayFast.packedGroup 6 0xfc9da80171cea05fc6d0979703825244a0080c709ea4c842a08ed503c307847d94e0ba89a382a797c03f002e39d498386030be6193476d8f0d81b60ab40c694949db75244a00855d09e939d601f8017260e180c2f98ff903360a6a705c41d2ede1ac482986fa907f04fc09c8eda87ff0ffc1218ead1fdd0ffe7868e0a802f00fc00b86af260e180434385171ece15041ff8fb31d2e3da4ac0813f1e1d0ffe01f93070c02005c343851702590fae86590df08ca3b1a096c03f204e3dba00bc03f260e17f42f9936322be10149da86c90e1e193481281b11e5e15042788017107e404c7a18283025a454c1bd80c307fe39d437b905322de2784ab68f0f21d204fc12183ea9ceb454c76a87ab93c255b40f0c1e11cea1eaa41fd0251e5e00fc279854103624c1c2fe90591f663a5c7b4883f025a5604ad7813f1db520fe98386030be65e5c41f82989e5f00fc364864d32b645447979491280201a2797c03f204a3cba82cd025007e3a1a797c1b103660e1c29484f71e5d414e37b93652ede0c5c94a5025807e4ed481290278aa2438a812c15b0d92529c8a8944f08421bec1a883992ee5404e27986c9202603547a15013a60e17f4364870f2f2e52fc0e84f4389e613c47a142e785ce0974a3e500fa3aa458a803c9552d69400e0ae84f49ff300fc8714fefabf20fac82c4fed877e125a7f2c6ef2bfa0bc49a98497069a007c8a64fe1892e25527e3c63313d93f0e342869b0d3245827e0d60923a93e0e317829a9c6f02ac0d9423d9f0638da0f9c1f30479374e81c8dd301923b1a7c5c6af27cd3dbe01f87291ecf14a48714f4380d2017c1564dd39ba640e2798d49109e93cbe7268f199e1e3da477bd4a11d2d3aee7ee957b1e113ad606a80689d0f39c481f4e75a4d2509a739c5c900ed399e99584728b3f167c19a4e1f887610c42944def8a3a125a6e9cf4520d2400c7638009827600226d0c1cb27e523262fd88c89af7596c5c04cb9817a0742603c45f004a10dc9c34b818bea181422a47b584de21da3d7d1d522f5052e075814a8f0b08cca75403f807e1e143a986f50c9a1ebca5391a92b211ebe0d290928f0b1d4c3269151294e0ab4326803f22a2529c3d792530f0a055c37a959103423d9a004c30900111e163269151294e0ab401f864d0f6a1e14543c6f52b211ed63788a87007e1bd436f874d0f6a06c40dd852902de4fcc0bc9151294e19343d79253055a261414a939f07352a1e01f86f10dea1d343da81b1037614a4285864d22a2529c3d7870f2cb65dbc05798292b211ed63269151294e1ebc929944f02b635ec0f78419038e3bda3d7c2ad1db91e1631794a722a2559c22c82ad212d00fe01f8785035e38b23c2c753294e454401f864d07020ab443c43ff808636821f5d0532bf108ce20e96ac807f1d4c01f819704650d9e20e83bf2c0508ce119803f0dd21b7c1b383eb0336117a1f5d1510e960d94317870f2c5e1934a5382ad01f6107427a805d03364e0479793611bce00ac3e08fef07bd0d9e0cd94a284671934a539151055a1ba436f870f007e03ec37882330c92571c60395cb130a11dcaa787848467454432694a7055a1c3c01f8193031a1ba437a86f104661d041b28e1f2b96301c1b3819b1f5a0fac20c83ff2ce63f921f5cf6f20710d9e8a8818d2b961934a5382ad07321ed411b84051fd2066c81c854b07d508ce8a8864d294e0ab4387803f0326063437486df0dea1bc492994930be6180c202829906ce26143d7869d05f2514c3e497ab261608ca3e4c151197108ce32682ad24a6180c2f9829905f22614a4997ab046657621b3c0fb083a5dbc27a9365275a084c42981510d3e0cbc1b395d28f6b4cf4bb896f707fe00ac8c947858f825a5c3d7403f807e068c37a8289035e16e67d690390a970eac834424b8a5216c2119cf43150e3aea01fd4a70dd21b7c37a86f122a21c3c32682330be6180c3a082ad053200fc4c287af0d3a092c0a895c9025e514c17cc1f91f15092e11987410c061c3c37886e9294e00fc2f9864d22a20ab414c86490c8a101437a953725da092c0e980bf0702173475a95d88497056c0f7838103b256b4af8403f8be6180c32694a722a20ab414c86490c8a10143a086e90dbe1bd4378870f2ace251420e8e4d09ea0544a9b81d325da02fcaec824b0886545c01f83a9075639ca01fc09d0efe1dec3ce8785204e586401f424b883a5dbc1ed9365275a443495c42338dd21b7c3788233130a529c8a8870f0c9a092c3178459086a0e04743424b8dd21b7c3a58e1f0de208cca5391510e1e19341c085cd1cce0ab43a686df0e96152c0d9852909ee1bd476a837b07021bc44c294a70dd2454438787c104963934be6847d0d3a124c3da954f2e8e62fc973947f0b1e2e0417c80b9073601e418085b907563bbc7988e771eb20384a3245b99caa39d47758e6d2aae00046f742f99caa57140f882f90f9216e402180031e32519472c47c9875641b4209905c8b731dcc3b8877f0f920eac6e985b91f8e15e482e42f99dd6403c7e182f91ead2e067268ee11cc252847a847b58f6a576c5c080bf1d6b3ad47b7ce2f075654823dace4d1daa39541cc81d1017a008c03c95c52dee10147928b810f6a025c3bf877320a63c347f6454b8702529c8a8864d09b2076ca27815b034e4cf40f7958b055a1f04289854a9ccf)))) (q (q (ReplayFast.packedGroup 6 0x55843a0827f04ca0b3c84484c1001908e611c88ee88eb06342d8445788ae18bcb594457a94613b4009862b2bca301c218845708e935ee9f28130980f0e1c0098d8a8c573a9c2768c07294635ec009864d0c5606cc87186cd0dd21d7407d95bf030d18ae36680130d5e18ac22d837f1bce06ca6ffc2290669362e4f889e913c2278c4f388f38c26384a009c01311471bd48714013802616e60d185b88bfb0e1c3ae454b9e563bac81885ff2079004e00984c7833e16e2200c71d0d4a5fe2125c473098a07420ebc6cd03ae1bec2e88ddd04950d9675d83648027004c47781c7215a40e41d2906887f75ad4aa8848f09ad0eee9b295ed09ad004e00981b286cb3c24a088f4485cb09bc8b6424baaa2135a11ece9d1e263b3c7a588a310b5004e00990e283af1b34343910309ad072e4798ed8837f463414c4013802607340df8e6f0da6571c3a598011bc217cc300845b0e9a092a009c18d0025017e23981cb2575004e0c9816f0d9a1ba4009847309820fdc277805e839718142fe847680bf55843748473009e1064378819700be37fa009c1970de2037417284ef09da075cab081cb047a193400984c126ca3eb4006c54b0019004e0e5836532b2135c00980770d3e017c1fd83bb073239d21ddd3b929ba100413242e5832e13bc37884ed03ae55840e580dd08be0b9426086f10886072c11e8fad1d460eac6c542e5b2b2135c03b83bb00bd075e17284c703ad0b9637484ef0de213b40cb80dd03ae012c261801300ee3adc387949321123b6c19582e504c93b6e0b6957300bd07fe38993c080bf017c0b4816b002600b434f81ff03f60992768c26505ca574a737c64d1cdd1d963b285350a5e2bda118c23110b53ade3268e74846300cc3cd879f24d20a8c1d593cf046139be3748e749b1739bc8218eb71b1640ca75ed8110f353a8e7998ebd1de641cc8318ea320e1003675b8eed1e5a410c81990290019259603f89649d47103c0064e75a6fe1d726f7ced128ce3a7a41ec83d0af9368672b80991d451f261c68aca880b3e04808905707523e22194d259287e66146a242398366056c2aa959a843346dc8df865083c355041d1412d83aa0744194839c81834bb411c82c105ed00fe10c80ae802f00fc8af803f0c9a005c0ab87c92d0a03040968191200e3cc2096c03f0f92030400b96850c9a04b498385fd0e1e06b430185f3053a0784afe965c83c34c1c12c82f9292217f4364870f035a065430193631cea4d4cbea86fa825b193401f80170f92030476d9685260e17f430086030be61b240ab870f01b6067c78692390a263f9479740c1802e03040d58017007e03043e4819d1bc24d8c20281e0818300fc98386030be6005c06081ad0535030600b812d007e030498341e1807e3f82096c03f260e18042f9845b025a00fc98386010a2617ccb28855d1ecd04b600b8189007e4c1c300851303c204b23e4c03f260e180c2f9801702ae1934bcb814b0f9252446d08195035a06ac0d0829d2b4607426d0cda1033a3b6a6d0d3070be6180c76d819f01b652623e4c0171ff200fc98381ad03563b72060c1931db9005e01f915f1ff2005c6f78151007e3d7c3e494c9005257446d08de126c6101438786c9260e17f4a6280c10dde3f4c9cc832d1df63ac4787823d1f663fa4019813f1ede15047f74fd3807e005c6f78f5f0f921b2498385fd01821bbc0a894c91b42009c7fc93632f2e08e47e98efb835e0a1477d4fd3807e37bc00b8de126c610140a88f5f0f925324013979704723ac436493070bfa0304377870f298a3fe401495d11e1e08f47d98fe9006604fc3f48fee9ebf005c0d28ff88f93575c9cc87c92fe93bee7e98ff720a23bec6db8f5ea00f13cc06c82ad0512097c7974def807e457c00b8de126c610146f78f4313c13f868af855d1edf3d0c3f48a4a9e8765848734f2f8d924c1c2788f430c06437473ac689066a0dc4c354def802e02ac6f7458d842616326f7c03f002e3dbc7978e751bdd3cbe01f80171e5e3dbe8af8de09e5f00fc73a81d102de61c401f855d007e3d9a73ac017034a00fc9da93070382180428981e71edd37be00b819903a11eae37b8f988f0b1e14aaa4749872e63343a4869127d1005e01f93b50d924c1c2fe80170d6603049b1915f080a1eac6f7834d0dee05742f986030c9a0a6ca48902b225a3d2474b8f0f21a2439ca638ecc9c17584456c4def807e4d8c00b87ab0d921acc37d82f50842193412e821b0bad0306387815101811eae1c08016818352f4a644017802e193401f93072972107406094012df613d228cc6132382606a07ac1cd2595030601f93070c0617cc14d803f260e005ca5c80f529460304291915081834ed48af80c10d921c3c05f80bd2f2e009401094052d6a37bc4aa40c18d921c3c1b18397017e03048a88025004214647f096b481eb00fc9da80f5002e4c1ca51819b0f5503d6364870f02a2532401480f701ea401a3d5c03f002e4c1ca5181e103a2148c3f489e883c318042f981e12ace11620f0c5512945005e01f93b5002e39d40bf864d22be3cbc98385f30c06404c7868da10bfa4d8c20286c90e1e5244a0084f50a82066c28d829d04b2382c0f09167043a1e8437b8ed5018e1eaa0f0c64d007e4ed498385f30c06005c73a8f0d1b42500497c93211daa524427a854102fe031c0f050138c9a) (q (ReplayFast.packedGroup 6 0x1d0402f828b2859017e326804100d204943ae86d30e1e1d04374800d03e20234912954f08ee017c14493530a520d8c07c81b2824b4bdc092408d8d661d743a0870f030d01a6020800d0c9a0234034819b02fe4f5c87140698082088c32693d7001a023406a82ad04be5244a0080490d9a01a4341868728ee135c0e1906f1f65088e006864d0082023406a82ad04c2097c1298283039e071c88a838104f60a2c36680af07f6031429495772d4603bc078833509ae4a6423640c58862649a046c04108e60fdc027808d0336064c0b58169005a010423984c1098a193425590e30dd21d7437a908903f60d92046c0410496069c00680410496036c0cf8473009e4a0c12c84c508322144255836480ff10dc05e404180821934062848d00fe1ba43ae90890da6657cadd81771ce2180421f925324920e6a03fc0c5011a010403f412586f60e8203fc00d03e23ecc24684f702ee39c49108233218a438c76690e70956066c0d68f691e1e01fc93680e31e92059c26287a521a23d0c11140c5801a010426c82a1024a18dc4f0408da702023402080c483e3056c91c40c5801a1934a00923905164d84144838106f61b3430486010866117cb5a86b12dbe4d4cabb408d811a14740cd837b0c9a0034020875d05421364062949316fe04964f18d8514a229ec2ff8a82818b193400686f10082454cb04875d0da61c3c37482a109b21d041cd89cb086604942d28b7f018a36145414125809e130489440c58b4a2dfc4f18d8514a217fc53d408d8a3a06bc020800d22a60cac9b1920b2972463c7b7404183e2010400680d5009219342558283292202f48e8828b07020094010816b011a5bd4b5191071b1655dc0e18364808307c4006864d05060a241c0812521c61ba43ae86f50de252c4387976f0b9a3f248348ec71d223f7487090bf1e120104062841302820b543c74125801a0dec1c0827b0542069c0cd852903aa1c442468e7103a2180411984c5024a04a41ce920b0dd21bc43c2832716fe3614580823b167a2bbc1e88b1083e3003432681f101aa02f4156828b007e009421b96b5324d07c60f88241001a1bc4276828326c20a2405782cf88665c0a120d0e303e35e6c00682a10c9a069c0cd81ad035e07540638ea30dd21d7437a86f10e1e1d04bc981d12b920a0c02584c3098a0e044e590892ee2447422782cf03e23f2c7588e5304820ffa205c13f0ef909065bf82411b0a2c02120ceb10476361475682410a5a119469a8ecb0b663aba120ceb1219a3c2c835900508163f7c74982410f1d1196296846510b62e3a751c1a7033607540e884c51e86074409481090fd22be2743c54b21c539c624697cc9cdb184c8e18cac9c5f123421a97cc9b0b184c8e08cac846318d43198a90801b003411885f50d321814b2d8d851b771c94be68d8bb24e14a26c2ce39046130166c28528846300340d38230918f1d9457c479b824a04a43cd45f78bee182422c485ba0c23c1c16a8fda8f375374ae9473f87024632118c2310de21bdc74345ff8a5a546a195c22521cd08c600681a704620cac7d9454b980a14a2195c2310656131400681ad035e3c3c09f80331d2e3934874903f049a4344a4b877f075239c4aca90b1118e3da2195c00d033608c4006832b035e3a5a195cfb309563da47a4813901ce045caff879a846300340d386e90dea003427784ed035e3a8c118854b024a130c09484c521125dc419587eb00960e5c0e780dd1da201da2a5cea3046200340d7819b035a1bd439284ed0956074c0df85290886152a0dfc6cd091a06fc26b454b9c9a152c7708f511e3e39842ff885a837f0e6488388730b7217e43068761037e5bda2a5ce4d0a963cac7ab8e6d1dd60384abe85ffa4b657a22a5c3ab1c5e3bbc73b8ebd28e108c6751870f001a066c374872509de1b341188dbb1b1508c600681af035a1bd439284ef0d9a13b4255873f09ae123429484431daa39342a58e2f054608c47708fa90bfe3ec22a5d0210a9508c676a8e2f075608c47774e4b886262fa39fcea3001a1c9437481ad035e066c6c587410982422439f8eb71c9614a275bc4c1009e22dc1cd4e4b8982013c38786cd0c5e0e6c70e8e4b223a09fc22c94b107f5362eca795e71b1523061e496a8916f05dc923459d9182167445b4ea7a5b22a5a751c00d0e4a55a274eca090a6a286a737cfe705aa3c52712d249066536eea5e8dbb0255089611297a7170e294a5dbc69b20b52d4631a8fa281834e5c06047ad827e1eb2065cb51176d000606580009bcf190cabc4d7f8c265c1a508c53b1421301e09f8d7e9147190c984481d89d64cba315c75b266517460a6928489371b3424d45b9b2be207201fc5d1007d0be612882f8898f10e471244758c325c7a058c0350161115e30a98ec84cb1a9ca0542398dae49ba0ffc62f2479024630691e0802714bc35e936a801b228c26385b900261934006848d04721444048818d1d0d024624686cd2ce658cc28792c10a220244302871109da1bc4374875d01f607fc8948f3b233a615a11cc6af26fd003600690e2830f11cc02f8477009e475a044c6bd23a500361bd84ef002638b4ab086e90d9a00340988dbb08ea08e2006c38109da1b3422b84ef00260e1c716864d0eba55843748239031a03ec6f38e4d1f5a061c00c808901ba01dc2d886e90de213b436683bb1c5a) (ReplayFast.packedGroup 6 0x186489a971309420d5c2f8880a8b67188411e8ccd184e4f6c1c6887f21fe47a42d98cc882ff1364330852902fe1c5c35293db110a21fc40490ff15a60e34c9d91e909420f242c2877d246a31941e88cbc8efb32141e88d2c8e2f14a40bf8cc30c46190c33186f1108105fe297817f0e2e4e1444887c9022905fe29784ed09b205fc1c687270d071da42a390ef20861bd41d5907082ff1b3460e817f1296161493581290775198626c8621047a18fc6618c2527b60e3443f90ff23d216cc65f463f8c4214bc2a58c2d26d61af456c85b38c7e170c331454b8a5e12041c699410e4e045427e880d112217bc212911706b2649c3389256847b4bbc37882308173026405c823d164510de31085cb25be02a4034423d8a765f04219994118ad02e604c84d90172101411e43ff8d4a4f6c1c683fe880b14d4baf976d0866650460e40b983ae026405c84d90c421bc40e685350c7a198c300992707922cac35293db110a21fc40490ff239a128211ec535047a15146278831071a43fc8fe41cdac0e02ca05cc5350cce1bdc31084ef09da199430099270172079482340b38a6a5d7cc8799410d7a2b6204cc1d709b2073437880b30132353c6678d2b0d4a08c42408404813302cc0e686f103ae136404c854b09da16149b286e90d9a558421b869e8a9713640eb81cd0de202cc04c85b30c8658ea04cc231198a338424080990d4a4f6c460858484631884bdd40998c42198c3008643324e33841e4809881672cdc0eb84d90166152c69e8c8904624f6c30d8585110e0f24c31454baebe5db441493dd194508c669e8d331912049609293da8167073437881d709de13b426c86210462019c2c283c907ae00fc33180b300ee275c4d886a5098902ce37a805b03ca02a406e94a30166066c0d68213005a38741ce87ea8463075c31081cd0de213643318601324e0f2411886a5098a2cb2118cd3d1aaa1aa426241cd839a075c27784ed09b2152c11898c50b6508c6321866104625d52330cde70bf22102118c23113ae4b7a2d9ccc519c231c4c7d8cd68a974bbc6628ce112f2120435293db110a202425083c90a964b7c333454b8c4202a4a5c8664839b073459b44059926186c38c8885101212841e483d10b0a35120e6c1d70a9614a43338e3b09de1b3427686ed0dee17542e585b325be4af41c080a726a606cc06e81cd0cc210122a5c4ef09b2152c333466188c21d922a5c5cb0a9517f61a680768a9716cc31085ad25be02a433294b90792152a2d9c9d7138a26c430b8e128a9711842a58d551a66026635280988a971aa426289911a79131624092272ebd130e9ef975e88cb0fdc45144378d9a019c2c2879b077510ce8ed871b10fe48041b1d0ff10d50c9e36684ed0e221234bcd97e102de5f340d782330b0a1f0439f833f10e6135c3cd970d29861ba4c15424b82525352120c5c11309075e1bd81d684471a9c9a141d783ae1ba43ae87251ce9075e1b1800d09b20e1c11180f903ae2a5452f8a81152628fc1258a4e83af088c07c848d0e2213dc36697e102de06b40d781a7220e58cc0bb8e4d0e9e10fc3e082050482075c67a9953194d075e0eb8c551a96323c850966517fe3504358912883af3da40eb83270d4a4f6cc9d888510123bdc2524327b2a633720ebc1d718bd092e35285352685090667f8ba31ed23c3c74b810128c9088e2948241011a2d24877984904464f6c1c690a110fe092c193436591362d021b1c5fd06f638bc975800d06c6297c5498a79152a28ac540838d059d0d8e97584ed001a1364120808d06c6262c67f9849186e42848778bdf035e069cc209159208d0d8e006808d06c6313469d93db21420e3443f8327864e2fd21b1c00d011a2d241fd824b84960b3c85093db17fe21fc193c89b21fe60ca167c52f06c5092e62a822306c502360468cff194e612461b8cef085664ecca084fc811b0c9c046824b071a3132125c24b071a12041678c2a811b0c9c3528365189a330404693db0c7a0ffe7da90a886cb092c1b2836318a90c9e1938d3a87f70e3456d43658902092c19383631996650493143638e2e0cae4488114864f092c2408cdf059f54749ed424b849614bc29d8cca849735342968cde811b34ec0468d26844731541118c608483356c6a58cfd18be34e4c22838d0902650408a872709fa22443b485ef0bca445c2a394ff06b2076c60682b31742411a11ed2f327b508c62e585d50b5a4b7c927991712bd088e2978c4c83e314bc53c41d7a7b622243b48c1b306230ac07c8c4d0a5e4e120bfcc4f0a5e05fa0c3c63d10b105fec638c4e824b471cb9b40f98a96446a05cc5cb2c6e4b7a04cc4810942201c4049201110a5d7c3e98cd6811b14d4660400d801a569400686050bea02ec1e499271c5a066c8838528801b0e1c0064069859e116a02fc09928d61982020c0491d6900360068069011a58e4046804100be579c326875d00d2049488a800d01aa01240f8864d2922565c15680b923a20a2c1c08021087a075cb5180f8824b010488a808d0c9a003403480d503e2565c15680b905160e0401f8025087a4654b5a80f99b1606ca046c04100be579c326875d08c212ac23984c5011a065c0cd81930479023602091150082017caf3800d00d219343ae847307fa08c423082a105123a1c2218def1b0a3a9a02fc0690082003432681250eba))) (q (ReplayFast.packedGroup 6 0x1b84375814f2bb903beb8c80ef2a7925964b2952528651ed6388843b0f6a216a107c20f040509b6136917a98430abc8bd458d8c52163260ec3e307c201d4ada4697804e0442199c68b0d2e0cca373c6e70dba1a7a606cd7531d13016a17873497ff0b1c3678954979f1a9c3528b7a944f1b3c5134bb38d6653a25d0d42f0e712dde05380dc96b318d48e94a858c6a602c2824a818d5e4f9252cc2b32ee9213e31a884e94a7288451483d11439292e10980668bfb0d3c2fe49b5aea60bda4d9c6870d1e1be24c8cfad21be150c86b4989a5be1be24c1d1952f3d092612493b692bf05bc289495984de00b248cc32514d12426388920c9183500499048b5a3b64b4a453c4db21b12236982887390521c9a21bc5d3086d216e31191f090b317e43008664847f0934122823f1f7d152e5e7853b17dd0d96297848129e9075e86a90f10b2e40320dfc4210cc504ee20e845e811b260c4d983d112a1022604695a5011102e605d80370076365402180b8811b02243028e71011902e609d80e7262502360448e2d09da0224ab58c04811302e4046808909de13b4006854b166502e60eb837f011a02e445a83648173023458481d7011a06fc1bb80b932d20d944dc89bb134e2464484879b8d820e3c1588e108d071f7cb0741d7870e075a202c22f0059075e04481bf011a5894202923503ae26e44dd88cd136a18fe35e8988880b02340df962506ca26e44dd89a7086625aa1b2c1bf0112075e27784ed059d06fe006808d166502e63209792811b0dec04680b90ea253f205cc387080a02240468283051600341c083650de251e405c848d1c5e62945a38b0f27b6221c3fc8aff16765cdc57640b9837e02e4aad93e303ad0d9697b97972fa202e40df408d870e0232059c12907390236046808909de13b42a5836501660b3c4668981101a2632059c4ed09de0224046854b06ca0aa415582cf256223346cf838d0166203447340b3935e252c059895932ae25da062c3c90189152eb1982ce86cb13b42778089011a2414167c2a9055601da046c3870eba023400683a106ca003454a408d811200340468cff19fa30dc4068cef071a0b3c858408d81120234167800d0d060d961fd90b0859f58cc2468283073a09ecbf0816f1ce205dc0d699211c3a10fcb3a802c811b00341678d3b1a7231349ed86a52f7221fc5fa90ff011a0e348f48364859f00342a5863f0d060fec1674683801a2d2231fcd5b18be61141c690b68a97003404484d90712152c1678b488a970e246ad8c5f1296327c145854a81f320a4be04089811218fc07c800d166503e61bd80f88cc329e42968a4e81f30e1c04480f90c7f19043a8968881f303e4202c00d13dd03e6044800d01f206feb128b0e81f306fc07c422382de16e20dfc48d01121c3c36684ed2fc205bc73881af0d72653c3e086e90de206fc3cd970c81f30224b12800d01f24bdcaad86f127c60e040ebd2dd168e1a949ed8885165212040eb8aad16822b1415993aa83af2ecc5ac8ad881f3589405ccb4727b621fc900809996525d7c57f408983ae022497f80b90112026426c840514b21b342468e19299e03e45318a61148a27dc51985350445101605c809914b2022420280990172298c5108a61148a0e3429a91fd112237541c089f6880b630407c40b98112075c97f80b887ff0e344ee40b9817202644f440b9811202e407c83ff013213641bd84050d4a4f6c43f90ff229218fcc819343143918fe29a89e0880b28b4528838d0a6a60c489191fc87ff075c04c8089152e4f6c44387f90172290c30d83ff01f2294a1ffd6172e6e0f242c28a8a817302240eb8621086a1474a66819708b5022604c81d701721014044837f14ae29642978a610866291491a823d14ba1a0c519408981720dfc04c89e703ae026405c84050112120426c8a8307fe292c35293db047a221451c880909420f241e8858514fd16ce35e9898811314bc2d989e1246a08f4044989f270a1af451e4089951e022452045b3886627c2202ca6306fe216205cc09910b602e41c38a5914ae28844068a608173216c0eb8099070e02e4539870709b20ffc2d9866087ff10cc54140b981720ffc53d8a49144a4f6c91a838d10fe223453b43ff8c7a352453d83ff144902e626c80b9080a14bc240863f101a4e1450e463f945a35ac520440589b208f431f40b981721884202485b8132298c1c3885a8eef149c3bb485b8132075c42cc85914fa13642408a970d4a4f6c442880909420f245298585047a2a2cc7d8a4290b32a1453e975f105222249ed8a9690831c749c9871a8e2f1a9c5bb43278d824e0a0e6c5cb252902661bd809882ff1c1c35e932d2445022631c808881330e1c0eb8099064e2c4c584817f039a1c5c583880db2760e3429781153282224427e8767114d1c5e6198c210a5e48d411e8ad9182a1a0e8dc9222839b136461c8cf119520e34297823d0e4e14a4341417f8a6a18f4588843318660e3445691fd0cd619dcc0a88908133075c1938098817302cc2e181cc81334b5c0eb84d9013202e40bf85b30cc232046948cbb1892186c3529235071a47b469246618902198435293db110a21fc40490ff09420f242c28717071a47a440692351a7d203663383d1198d1c5ebc38c188cc3324462b8ccd0c8648d46a385650c721af433088011a85198624086a907a2) (q (ReplayFast.packedGroup 6 0x45ecad0424796f22d9c1e88b9882a70224701803702b21a1471c8553034a333c0a9923902fa212a0a9c089017317d401b8607034a0a6a044c037034e38b202dc49f0cba524201bc0371bf9015e8ca814b0642522a01bc0371c5900ee2758088806f00ec01b80bb07921a3430286990bea1a1402b86fb0a9e36ea02bc0370de238e201dc0370dea38e201bc0571c0600dc0ca803a806f38b401b80571b021a6c8bd95750076066480f40578076066c716403b9c5a37f4342868d006e1bf4392803b01760f2430286990d3617d43c18d8a806f38b402b805b017200da02dc1ad006d015e71681ab006f38b4ac28037007602ec1e486050ad617d42b8856f033211640468173109500deac2805b1c721bcc02b82471ae202ec01b828302a636b4ad48dd11b72248a208c2850361015eac28e390076181434c86070d3610441b88517293a015c3a692030a51104671c803b01760f2430286990bea36ea19bc0bb0ad625344be83d11335065e0e888b08173561c80f403b807637f202bd5a700ad016e05d8e011aee205c6cd403b80b6064c02d803b1b0236640d68381232a02e201dc05b1c72091c2a0856d0ae21bccac382eb035a4654b4f8337007636e46c48196866f33446c34197817600dcafc8db280b7065c02d8e390eb6360466d96fd1b0254241c09574832f15040cb4247817610447144057848e015a0cbc197035e360a02dc05b1c59091e1ce809f048d016e05d83c91c721bcc9578d710ea61d6c2a08037033606bc43c828302a656a46dc8dd1008a016c6bc8db1066e464202dc0bb079218142fa99270d360d1c1a5939104be5244156902b00b634fc3498a53048d35c6acc959e94a7015c05d856b071a294a43cc1af01760f2495780370ada15c472688792a9637246e880451af236c46b883371b2935e62b685712a96374402280bb006e35e243cc1af06920d1c43c4d95828646426bcd5992bf11a4e346869305fe56247e1433781760f246e34247817638346bc88171b3902e601d80bb0ada15bc71e8da31b8637b46ca8411048e0cdc073879f017256f425595f51c45361e6d8813d1b0d362602280431b113f26108827924e13efe3e48af09f7b008c00c802104e649c24e5c65913953ede34495552b9d3ec612b98429e23003400b4ee78db60cd2185d5512f19098e36684cf0d0213440278caf04c50c26184813f028e3c42184cfb702863b9a02cc39100b10c1e183830b1e6e0c247fa4fada43e5522791c5fb256900267a5900b20ea41140048ece860f0c2c18383051e45231e4638765164614ec59b4fa389a21a0434e91a69f1308c43109607231d3ce68488f39212933be3108cc508b1301e6038cee8b3f167c5344f27899e013c8cd46818d021a1c2684ed3a1ae3c2424e90be9b0702ec6c18da3102e38f26c8c129023e0d42677cd9119de04f476947ad808a010c79341499f12436c20990bc8233038408c41458f5a05240a24f87a31e01fc22c806f25c13d4636d8f5080ff5e3403f8458828b3e1c0a081451dc53e3e2e396b09f13104420a90c29edf0a147b74f8189de13b403b4f6fb24a080a3d0c5c10f413da61eb94b89ce70e3c36092772a0d171e2e38e729ebf08545bd4f578a96300a7a8c129284646c279fc1292f3d3cf637993112b9d3cc6ad28f30813f0e3404f4f3b8a5a3e5279cc5431f1d3cce1cb91fa9e6309c43168edd212e183a797d09d096a3cfa796c06d251d12b6256975a9e574f5caea4f1f873a42da671c52b19c50d8e2a488331062208c1b147818d861e02789d117258920d641a85489e1b4c5c49b4f078da2556c324870f0876183c139826f10ee53848a54efb890e14ac70441838726060a1ecc6b10b9e0f6225bc4af096e3cf277bc6b10b9e261420e86fe907b184441e4a85890e2a12779c82f0ca13bbec8c85390a762bd2776c21519e5302e36186c718153bae1c78abc9dc31b1c6c744058db220b4a3a83f9080931ee10a8c7a96b31afc29c8b589da318d47684edb871e2ea276cc42b0852304a6bac6bf071a35d4c164eb58a763ad26bacd75112105fe2b2817e9dab0e3478b4eb588563ad2768c6bf0a724c62765d26b24f90fce32383f30b8e590a07bc0f72d2d172636585c9045651d2763d14b10ed08b636585c904590edeb5b83b69d7b053ca5f4ebb816a45a275bc21f29153ad6ca0992d1a813ac635e88ac9d5f20bcc2543bdadce4e2c012802b077a21da756d08f211a12cc79c4ea787920902751c5ad13093a5e35286a318693a46c30913b11453a1e1e487a09ceb18bc14084589c5f191cb584e258d221bf26ffca4b0b0a0f5c0164def91262244bde867a9bcf16b49e24183830654e490b48f98c2a23e26bac47f1ad50c4615c946106211c5e35287169ad71ab452c4d4d8d8e0ae44374d4b86fa0dba6a4c3a91f6535061c6928723fd34fe0ea82ff03a133d667a8f9482fb1a64346817c88bb10d422e417d8d3605f43c1400981920022116c22d28e934ee2fc86010cbd34e634886fa9a4b1a1c34786fa99eb413c1d5901c99e350347124cef980e36447714cdf995a4f6c52f4cdd9ea2564c7304ccf81760f24a9a4ccb93ba0e2c4ed432f84b60cba664cfbd1f6533162fc86010cc533062e1924a997f0b1c9d84cbd8d1e1a746ff4cbb8d9e2eca653c7310eb9327e76e963a992317ec301866298bf) (ReplayFast.packedGroup 6 0x57b4312855f02ca234c57e83f50b3e090419d91590de62bec1d780c30292645c72285b7027e57e20b2c129099e123c34386db07fa512c1f8846f016e45642738165317232f42eb43cfa3ca21fc4428809110e20bc3fc919925c61a94240849f0c6a357c2a08c371dde23741c680e916360fcc323879704822c6430283d1079d30de31a8d5f15a1305631a8d5f32da2c1409484cf159e22b435e8af307fa2c325b3ca13146b65a40fa4a138a3614940fa85230abe28d45b38a1332f92d9e29285230a3607d42af8a35151e0d845b344578d6217043149348879f39142db84570942050c1e749718d4a35921b0c6a5303621fc8a490ff24025ed4240996d013e0e74a8591b70c4a19dc559836102be074c0ea897115762adc6e883f327c6172408f8eba96cf027c55c8613283254ba549c7670e392a3e713855e946b28d4cbe8b0f0adf5ed435285bd151e2f1c5f4861b23be47b45e88c09242a191c1fe856e951f16f43608e11055e485251ace27146a1a94c0d887f21fe18d496b9507156a18d4352981b10fe43fca8388852f6a1204cb6861302da10a471c8dd10596485251acab9145b5a2c44887671959284e5628855a1422b6a40dcbdf214230da40bcbbb214230520fac1f50bdb1d4c2af45a186ee386a2cec5371d8907d60fa851b13cd139e36786b11dee1e5c263858d02c90f5633586a5115a30ca0fac51b0a4a148c712881703ea2904530848108522a4c51686350c2a4cd453786cd071a38646e383d51c522a3c2d086bd10aa22444118d6b2d8628042f682bd068e0e04354931b15110f561c68429266a29bc2408b671432225444988910d820ae43fc88091046445c6b583611402057c1c0845307aa2a220faca132f6a07d47008a3f143a28d431a996d146238a451e86bd31a507d650997b50d4a4b5c2a0861b23be07d45158a4f14da42841c68a1723da38a454641f5a3ca21fc87f91df1c4607d42738e2913c1139ebda89e483eb479444388490ff221fc44291992f6a167407489ec82cb00b479380eb1c3903a631a880925c6186c21486a50902159435e961110de634c04081f501d20594c4187a50796206c25084a730f2050c2734e23ad16276a509ca3323be388c5108a5f148a18d424f88ad322a1af47148a5c902f14944f88e250a36149496b852313c6277c4f791e510fe22148cc815f23be186c21497b50d4a120471c925523ca21fc87f88872536205c716968b142a4f8c2d685c1232e284a71cd0ff0aca1af48f4961110de0e2413397229c5b5a2c5064e298c8e4d9ca8883fd23c6124489c4e258bea157a70cce192249388e50590a11441380651f8a331c02281c1c88a1c9c3320a444b98e89c2b1a9c4fb4e0db1b64f1a701c6cd22da336a700c6a52a16281a6fec635312937e67538b3e9bdb121ca814dd1956e2aecbe38ac2896f3ab425b8f2e9b9328445244dc78a76294201bc0371f79370e01b8fc8939700dc4e54dbb806e3af26dcc0371e0d36ce01b8e748f6b00dc3da4c5f806e317a6d8c0371fd532ee01b8cba8dcf00dc373428d806e0a32484c0371211216e01b885a976700dc5d94dad806e54f2077c03701dd2a0601b8a809af700dc6bd4da3806e57726cec037297d0a0601b828084ff00dc13f4d9b806e4c3a6ccc03726a5173601b85cc919f00dc46748cb806e232a3f8c0370fe1365601b9828864b00dc19246b5806e1ad26c5c0372251362601b970c826300dc09844cb806e132a6c3c03724e1360e01b91bc9b0300dc8b54d79806e51ca6bbc0372c5535c601b8df899b700dc70c4085806e021207dc03701f511b601b846c85df00dc1774317806e0c5a178c03705e1334601b95fc899300dc2644ccf806e3852657c03727c921ee01b887a981700dc8c24bb7806e45c25c0c03722e9183e01b860e8d3f00dc34f4b798c72634a5bac53b228624da2d0ca2d0b422a3a5b3d50714312a168f4859b07123ada535ca5310fe43fcc558a6494a7606ca4786a516e927362fd86030cbd0ef61de97de916f0094015843f10ed1e0e45b87828ce73ed4339499b8c7a541a4b8c09f23d22b0a4a6d0a12829018e12f80d500c524a6311827102f92496537853914f501960138064924718d4c808cac923359ac460490d871a289243cc0371231212e10a8cec902f5a2c50447d5893a430234dceb318451a6604f8e268d27235c01c468d8d123892342c41b2481181e35f8a6a8c0b1a9430d9917269a1afc58c45f5842a298a2f1d42f2369178629c8a848ae31a7445b456fa996590a05cc4ed017115b63118bb68ad71afc60543678d0e0d9a24fd1b9316e215a23acfc122f5114e3548474866f1b3c9cf40f181e251ea190c681258d09260a387d483e700d412440a388a6028a0bec71312e1054e2f185e081771034a3140b98d0232ba044c6a921a5016e01a81f2806f02ec044805b00c202e401b40bb82a602ec1e48b8100b60224027804b09d6273419b4153806e022402d855100c202e6346869932b2513a044c08900b6013c0258037121a06946678929066d022605d83c91702016c025804f121a249419b405b80b60224701405b811200dc02d869b0342069466780b9064200dc2a880890bea1a1437a94510e5605f4294405b81121a3434281530dfa360402d85f51b0200dc303869b093e45ecaba8296893f181c2fa95648643)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13cc275854f057602041b096a3005200848ca86cf074233c471d8cd0810315042a784eb09e6146c15d808106c3005c4f7408193de27cc1b0808121450d860cd81af010229ac7dd8f151eda3a7c24f840a8103645404089e485770d840d6968527a253547f982ba86c30e049f742bb868e0af435986cf16ce368c1d0833505f24c1a07ec3f514d90206bda89e6802b1b8c0fa84eb09b20d8400a80170a360f54291846f16261b8c0fa84d909d60d8400a80170a360f54291846f16421b8c0fa84eb002a005c26c84f306c2146c1ea854f09e2148c23798670d4a12fc56487050d8e606c442887f1012204c90082bb09421294c34975109ce05b41a981d115e21a94c0d887f1262184c382842923320f2c07198830102584458180fd168912fe00b8b2c88df28b431a816d0c261c1442a86a53036221443f880921fe11bcc048481177a128421483c907a238e45f2824117cd0f5628d86e303ea13ac00a801706c2136438283d50a4612fc53e8a4314e2298c8cc937d23ca1204352815f151622149e387cd14060cf4158940905b25aac54844bf92e2203a1eac523143618d444e8854802b1b8c58783610dc607d428d84bf09d6005429183d51a0e15bc68f43d58dc607d428d8361097e00541ea8b4889cf5d74166921481fb1b2c05a80b700ee191c2e385c91f1e1694c92926522320fe434386891f3200b40d680fc87ab5ed41ea44bf89d6153c26c8a17097e35cc9b18a4e897f297c53c8a0d15290fd629c8a7886c31b8c0fa84eb0a9e1364291851b06c235cc9da9363002e0e241fa8d1909ce12fc3528b0e89cf310c6268c2b02f62b6225fc3f51a320ae4594939d111d0fd65ef8be9178e2fd45e886a530ed0d8640d851b0a461b8c0fa84eb0cd20d842738b1309d6139c1fa861309b21c143529867102e250c60f8c47128210a4363981b23324df4442887f02be317449c880910260aec089975d094212fc06f83cb07ca620c9a880811c15205e1c582b90d4a184c5ee8c7f0e3a223c44286bb0d8a202468d84a108ae5d32273c63512e2139c40b8d5f214230c21b0cac909d618d442a86a5303621fc87f8b7706c22f8a5bbc6bf2f6a55748db485597762f646af8bd68cd313ac334885518c233fc5ee8d1e90ab2154334cc0f17be2fa45e38bf50d4a19a240dc51b0dc607d4275854f09b2206c6b99363002e285c527cd1914f229b4527817b1519206e37181f509d6146c291881b16ee298c3529867143628bc47f8a7096ef203c352889d140a542a40dca95103629e4506d7b514d9227650797b51419203ec8a8a33093e295a39fc61b0c2e3252371c6e30eb62272371ca3509e213cc167875b146a13cc3718a270cce175496f86f7318a3c8c3678623014e2ddcbf9829907021cfca3e880e975b522c46b93d0944f1b8c51a84f309e213ac3ad851b059e289a201c64308052d9e36786b31b465352513c6cf1c76199c37686f71b46289c1628caf066a4a9c6604a278d9e38ec33386ed1b461bdc2ea96250742289a523d36512a91b8e51a84f309e20b3c5238a3509e613c4275875b1c76199c79185d50dda1b8c6ce8b6702da64dc0e88d99202a0dec0d84b67946a1d6c33386f72c4a0e8c0e54a47946a13cc27882cf148d28465089612948f28d4b12875b0cce1bdc1ce81ca94233724b098a110a72291a57ed139321600b257dc38d1db52a3e564838b15bd294ebf781d2946b07d4469c75b0abd18961c78a0e8adb15b490a44538d822fca0fac5ed02cb05940fa851b0a4a2caa0fac52502ca2d1c0b285250a462bbc29281f502ca189422988d316222d6456e927f1c3214ec58f88650d3a2c045ac8b1f2a0a0ff451a86bd168528d65ac8b1f2a0a0fc409486cf090246dc44888231ad65b0c0af81d1016e02d489f9159155e60ec509c21105ed234e0b28525079d114e29281650a462bbc29281650c4a0f3c588926b08a6386429d8b0088a714940b286250a4607d41e78b1111a61b34935839d15ba120456386c12d16225444988910ff220244118d6b2d862abcc1d815f03aa114c05b8b3d227e00acb7348d3a4d63b4458f462582ca146c2928b2b02ca14945a381f532d21494291816515de14940fa8165079e2c4431285250a46146c96b816d09022b1cb4588930d820d543668aaf0d5a50246c78b4308ae2cf2312cb59163d0f3e423855e82cb146c0b283cf16510f5628d8b28879f059428d81f50a460f3c1ea8b2d160e1e5c09484cf2bda2b9c56986250d7a2c9c1fe824115ee63ac592479795a6189435f8b148c4b18d445643d5946a0f3e0b281f50a360f3c1fa863507aa606c43f90ff0c0a650c55e4605ad162eb2273cbd9214230ca1facc5119e62fe4776838b0b32622c68543cf8a3605b41e783f50d4a3baca858abc88df18d47758b150d7e46d21facbd92d1622443b3966b14a50f3e776855e82cb07d42918a1316ce05945a483cf18f2306c35297b5071a31f438d8433025221fc63684cf21fe0ff48f48c98879f186c58786a5079e47748cc815f2e160e248f68aff1c522d021e7d7b5163905965b38a1303ea148c547816515c65ed4cb68ae50252133c56583cf07fa2b821e7c6351d622baa0b2c51b03ea149496b8a1316ce2a3ccb68523182a4b8c8cc815f23ca222c3b5888510121a942a083cf10ca04a436d970b0d0e1a7426781d10712) (ReplayFast.packedGroup 6 0x1a84212815f042607ec293818f013a02ac1bd84e9018e5a541868a451e76295a063c37b04e2211490282590fdd0276055862f06f61584a5a816d00464814b1c818f018e09c40b883df1702113c29391cb1b06116c350842502be21140fc821303f600ac274809d1b06075a076c37b239615841ef8d83004609c4a5a816d02e218bc5c0845b0d421094902963902be21140fc821303f600ac05581db0376149c22780ed023613a40ebccc90e261bdc0ae86e50dde169c990869f0e8a125c26082251e86075c52644e996122a0c5398a7f0c2e00f208dd2050156076c063837b0376149c04ec6f5180e0274b4a96251181027690280ab1caa110c0b887130eba089432e8dad242a052424b83010956046c04e8da11cb63a2c02a8e9882371dfc934879d02363ca42748f4c81db076c055837b0ac252d40b692052c7209c41ef91cb1b06116c35081bb0a4e55141c4815f108a07e410981fb04b227a407687ef866e4852076d69505420c345308a0b13ee03b452d430d8fde28645288a0114f62a2419e82b10a5a158c79a8ff1061a3c323f7d6250fde21f44ac8a1690fb0cf46b347ef93f627fc47989f48d430deca5a8271108a084c05581950d41116e2b0827106f6211410980ab0a46116cb6986a1ab72117a22dc7cf03da0dec1388845278648121efc0ab0c5e18041ef852308b50f7e300837b0ac252d40b6920504e22114109802b04b2472c05593612972063cadb83df2d6a1fbcb2286a08fdf190415646a186f60ab432c8cc92f4e42522b0c56102e30b340b893908ac302ac1bd827128b202448d98845240a096431786a127221a4416285610cb20732350c0ab06f609c4a2c8091236605c40ba8f69005915860489401055a044406d953f03620f5ca4044a38c3a172c2c286b10f9e1d6c96d81cd2dea444c00f93692299126e3ad9853094629ac24d929f0d661584c4e86a11a765abc54b8a6714c629f43f78a8a8d431d6c535929f09d61b34343887d31261c04c4e86671a765abc4288a910ac21a8430d89e313ce24ec4f046a1b126079c275875b14d64a7c34386cd0946126c3808561312621f446786671a76214454896af1462371c3508a60946334ecb578a7a919f29ac251849b15111a861e88a7b0852449441387f915121864222456189d61b343ad8a6b253e1a1c43e856116be1b8c2ad45618eb629ac33386a109d61b343ad8a6b253e1a1c43e86b30e0238ec12f8a311b22233c191833f0ac128c63ad8a6b253e1a1c513c4eb2d89158651385608d4313ac366875b14d64a7c343887d0e02126c3e78a8f01b61a1c35981592642219412f86a100ee34ecb578a91148228cc51b871b10fe4804be08a3096bf29acc2987cf0eb64a7c35984eb0e0205643438a8f264221945214a9187e26442547c75b0cce29ae2ea8a4f0ba6195cc494a678c36551c38c4a4f89d624da3e7c0ab0f9e172c3ad852330dd28b611d8f0b093a43623e7c75b0f9d284e0ac9320941b00ecc5c472b8982123401d84eb08e217e4218872b1ecd27e6920851092e31924bf598ba92b3184c5078a09141614b4bf6495789d6005a4a1ca350ab5250651a8558926f012c96a4879aea621e49944931abda0eee1dd84ed099d237622183c92bda4acc222489d8e9a44c2438d39122164432436cca730e12156a43862d2be5213e75493ef27aa174ca6848378d9a3622282c1ad05f50d5e1ab8504903724dc762882b0bbe1f7c914480f8c2a5c1a3cbc2051ca102ce0ea80b303a1187e246874f220d0d8e29a975f10520d8c1d487268bd30e4415c85630d5221bc44991b6870b0e141bf88d90bd11016416804f080917a640783850bd25f145e045e9901e2b9435f861f0f2e46dc4488823112618d41c2827110e217a4b3694872cd614940af8c8118ea299c9e645e986fe1afc383883708fe206c6c7886d109e17a46e28525266a3202427c8d9191520de35f870718ea31cc5af8525090e363c6e28c76903723645b1480f8c5a203c1c2861f0f2e0dfc4ef863515ca4cd42128bb7109e057c301993706e20abc57184870a661afc8db8def1539203e1c296cb15cd187e1c2837f0f2e2b9430f895721f2321c9d18c8f0d7e14e439c88970ed244bc63c43859596206c40783850c3e2bb240dcae51596203ca43852515d24154571480f901e2a7240bc67106b1203e3cb8ae51e2e2b8a3cbc733071e3efc1bf89df23ea2ad2334c753276917863a695288b9305bcc6e456f8a563222273c2111c0512fe97d84fc893f14ac24391f709b6504c252446f8582284a205c2cf0c4609c41bd9667053609747e240fd81fa2a521eac15f0bc1072e15c8a9881d3027c547408184e62562020d4131e29005637181f50a9e005404085230a3665a4bcb84f309e213ac26c83d501d22c4c35298673036221440484a1165a2bc41e483d116421a94c0d887f24025d448cc815f2292221444386cf15be2c0c59f86b108160e240ea80b5008245640e5440b889a102c2f38633258a2d145588347106d102e30985f106ae5de41208b4481d3150431a879708161a94bda848130362b94443888510fe46643fc880909420f241e897b50e0a237458c80e904822c6a205cae307eb357c58243d5af2e2d245948b1d2f6a2c3a1e5cd492161020637181f50a9e0aec04043618a7227e215dc37b2131020600a86e303ea)) (q (ReplayFast.packedGroup 6 0x3d415c922917ba099c2f7887d05ca449c18acae52f022c62172c2e516722bacc7d8b2685cb1a949d58481164a2b9c2d7991681eb2b0456194d907920f441db8ab4814b02d42e3955b0c921c3c172930307121b248af876130ea03d435880a481eb184c55c8b0d057203d45718cad110e1fe441788dd1d463a0a07ac6290862392421e860f04ce09cc1ac886b0fbe2a84445948e814b0a8418a8ac3007e08dc1d882af056625540288a992716086c9d696e9014a03d21d8d8d9110a1a94309977921722aec13388cd156a0ec43788784862b636443f9149110e1fe444286a50c261c2c15c8bdd24524e6c13385e704d609a418a8b1b119a5aec5758aab11ba3a8caa6431582be49d436293ab062a11f424084850906517447096528a3335cc309870b2ab62c2455f8b3131b21a9415c888526824eac0af847d0902517459143b1995a221c442882f0f9a3a0c2d686ff275a52c419d879715310b962f685c7016a192492983890d92184c1d882e50d62556c387851904ce179c73685ad0f0a1bfa2f6c5c7016a1924929838905ca556c38784310c4e183c1338519995a21fc8a48359245219c456186330a310ec619d83ad15261f92172d55b0ec103d6724886a816b0ec42a080b5163e556c17287e90d6261d400b864908c21c3c07a8b2b0a562c443b084db21d600fc29487d9086239241ec972d27120ab495e86f304fe33d21d8cd7316690b966b98b35016a171c385864908c21c3c07a88cf05722c7c5888b3d0d8e510426d86a90ac65c4c3bc8aef100e10c4c7780ab0c5e0f24464860e8457079c2f640b59ae602d4af383890c921b4c2e3955b0e1e61d417284311c92047c11583e507ee18bc160860f04e621ec93c862f0c1e099c1ac87db10922b1c5a18b3d0c660ec243dc6b323aa1a7a21ec62f04de183a1dbc62f01565e32115c64905ca10c4c3a95e70da61c3cc9781cf0582135a08fd7c723ce0ff41f9822b1cf6047c8d542e58c92449c29480b5076e2c445778dcb167902d6c3a870f0c92556c36991271ae62c4417288cf0b8e23342948b431656233401f86b1057215943628aef0c2a02d443d8f81240e53ac557843d0cf644fc3fb88dd0b1902d605a80a711dd233eaad8ac6919b10c472494eb10f700fc139826f1f0244fa172c3fd26a10b06317860f04e60b92060c2c1070259c410882f701821bcc9f1486b87b21ac49c585fd04360f5c01691d518160bea2e3c7ef15ba21ac2a08f2b07121fbcaad86490e1e1c142e3887b15362acc4668ad10d4e0ac4a4786c7110a3bec569843b314a124c24a847d01023b84a758ad690fb10c4317860e90f7457caad912709561c142308a9b15662b3c56986a705620cf4a478481110a49d4a048ad92e4a479c1fe86f1043e133c089830e8b8f457c43d91270d921fbcaad86490956184c382846115662b3c56986a50e42120444288090b8e136401d86f10dea1294b9280ff18424eaa2e3c613159e1c84443882f0d4a233425586b308c221f44678acb1c92171c31994570b5a16bc37f8ad707b217f22e3c8cd0956118456c972507fa171c08f84ce919f539494486332e4d21f63098acf0e42221c3fc88cd054221f456588dd31f64e2c56b487d87026164901821104e644fa43dc86b0fde005c5678ad10c261c8444288090d4a63bc1e486490e1e21ec150938b15ae4c5456584311b66616243dc8851012505c07f847f09b6556c55986c7110e20bc324887b15963924bc78ad30a56382482082af1e420ab243dd4e5262a18cc56b876115b121ae3f78d7315a91fbe3248daa8fc7153c51a47d9a276392a07ace3115ba5e3c0b78b0101ea445458f45058a0a0bda07ac70b0fc638c447e8b1116022bbc45b84db2ab62b1c15c86c72e262cf43b08b430aca5b9c07a8aaf0fb2556c58047d995ba2c0415987110876192479583890fde1f645638b110d8e4d723f7c2b3258a2b1c5888aef04ce1b1c26d971329d62cf23f1c47d08fe517465440f58a3603d23a4c04f116e101a3a3c6ad2eed143e28985110c025faa07ac75326c625c4b3997dd080e6594300850f0a261a3c3a380f50c821d247a18c2c8e931d4ccb286010a26057c287868f0e8e0e243a491490fc61f64385897101ea11f49b196732fba101c3f782b310d6005c67e8d570d5a1f0c68e486b8ab658540ed94068fdf3d0c5b74749a63e2aba01bc6230e2200dc3da4745a8fa1b9a397c61b0c7a14d497e88870ff2200c350d1410ceb01ec96741cd8c3a0732339c48108524c321bfc37f0e5d17460b687488ac31f6c44a943889d314bc41388950cea13f226ac1f50ab1130606b81ee895f0c6c268444f904e225443543df88ae51f2079c0f327190c3626484d4849334ecc8841fb8c8621ea0ebc4af049105560a795e282670554483412b827250da08dc147082a150cafc40ed8c4600da04ec561004609c41bd94b502da05c431783df170202ac8e58d8308b61a84aa29205013a17440dd8527084a0e240af8845042603b411284e9023627ec52b8a7d149229ec53a86ad0c7a19ca08dc501105222243938a9727b6298a076d695025604cca0087512415031e2a19066813b0dec2b08271296a05b4317845b0d4221141099205015602740dd806900e648e204ec0ed0c5e0dec2b094b502da008c902963904e221140fc91cb07be360c0b88b8108b6) (q (ReplayFast.packedGroup 6 0x4c03b40c7818e41aa11dd0af0a8642aa0cbc0130c8207fa09ec0fb092d023626e81dd0a8d01861c58ab680bb1844c72404fa28e1cd2025c6f519e901263248d82803f146c287401d8c3219ca00dc297035e1f02009c01330ea2352009c0130092013c7a14019836a0a3c0d9401380261d4c024804f08e62354009804f00960064476801b0a62007426788de803b23b429896250476005ccaf88e68037004c00c88ed0036007400f805d1e22425202ec04f219a0124764804b1e8e133c86c813d096a265cc2d804d82de3d9200fc05d00c226b4caf84f50b8e436200ec7510025006e368804f116622e4caf88b10a620f9c8664019803214b4476401980261b44046804f0032006c86c90cd0bfe1bc44c3859921c9006e04680130036013c02584d9099e00743a889a0803b013c024808d0096136426789a307d63d1c30990cd1d8a02ec78581ad2129006e027804b1e8e12ac00d80171b7e433200dc019090e12ac368987d104a204c3a889c707ce1b0c2e384b8803326e4b128b09175626da009c08d0026006400d801d003e013445a97b51611013629b89bb0956017403084f5114e265200fc01d011a006400d8013003e26ec4d2852d126e13644ca86a51dca1314c5189c50792274a00fc08d0032006c009801f009e65b44d0897d1b3e4d5435e899c803f00640468013003614ec027804d009624dc8ed86f10d9a1bd4b24995908fa1a7488783350d821af448f401d811a006400d8013009e012c00e963d009e01244d291df15ca148c1f5401d811a006400d80130b1e14dc215804900965ed48e48891115e208c0f3953303a1006e009842b0092012c4eb801b149e268c3ad88bf139e079c1ea81d0803726344eb89b900365d7cc8789a30d9a20a436099590e4e107c490401bb16a275a00cc08d003226bc009804f0092263400d89b9003a0faa00dc01b117d006600c801f2c66260200fc019011a007c5848981003622ba00fc0130a820174027804b00c226544be84f50a6a43647a384b521990066046801300ba013c02480610d4a00642a083eb003a26c429a801f132e13d4453401f809e013402589370d9a1bc437a99592c92439423e869d13563b9c0bf8599122e3ffc1819064803b007c030851d07b658cc00e85350a62269200ec06100ba150427a804f0092012c86c8a2d09b606840ca81968033023400980191376269cb198999239222443b391e512a25e3c28e88c280330234009804f0092012c00c89b11166079c0e8815f02da24cc00e963d132d007629e87d68037012402581e73099006602780490a360faa009c049009e11cc00d8019003a007c4bc8977002625ac23189690b661d6c4b945b38092013c23989630092013c23985b312ce1afc35286350c266474ba0892e8b6715a445544638092013c23989790096118cb1e896688c75ed44b140138092013c239897712f2118c4b180490096004c4b397b51c8225a40ed984d1155004e0278d9f2c6625bc009896888c725dc4bc897512c61a94231899f0a5e259cb19896888c718d435298d9133e21fc6b1896721fe1aec36091ff32b2244c20fc389083d023604684628b3301342cb900488c71d34482423b9342657c4d6408d8eb201240278473009602344b1896b0eae25d431a8463099e08ec26d896688c71abc4b58963009e0134378995b00765924b19937112de25a42d989468477012402784730096133c4b3853321b102363ab804f009a007c024804b00c21abc2cc84632c661b3449b995909b21bc437a803b08fa1a749b8833507b608ec988808d0bda245419389808bdb17b44a783d1135117b6bb683271221118e024804f00963d1c02e806109ea43642f685c71d92433425a846312fa0e1c4b69371132e2b9427483631d5d17b6584899912da1afc5ba89a68b8f268426d898a8b3314d429e853b133258cc4d3458f842a265228cd2f30e39127e53e851f152d121630d9864890710ac338867d0a5a12fa21ec52d24c51086364874d27f50fe60db982503750ede36b86472e924f8c21091e704ae0edcc1a815100ee226c37684712d0e182409843b7a7c6191c37886870e550c5632d860e85cb19340e5d8b1014903d6b76938a814b556c0178ac5039603d4af383890c92449c01787ef0e1e2ca41728573161e2b6c05298fb15d90b960e587ef01ea00bcaad95e707122b6c5878b3b05721a942408761111e1b145a041cb805e2d1a07ac02f168e00bc3f7955b15b62c3c58e86a508fe23fc56240a585722cec3518617014a42e205ac2b303950296133887c805f1924929838930ea1b2405280b50b8e184caad870f01ea2c2c55c86a30fa60ae49e98887110a21fc9a0885f0ff21f348a4815f2452099c2f385ef10fa2b8c22284490c9e02542d685af0af24aac5869455062a5dc45508b0507f200bc43d40f58c92494c1c48d73016a171caad80f5157e146418a8599162d03d605a85c731b221fc8a4888510262024352864924a60e24052955b01ea0b9456083b7156a63ec98a8abd224e2aea1dbc58f2ab61924230870f086210f4317887d1ba236e41338abd06b24b141d8c677093d0b96c6c887f2292556c324870f24522f7413385ef062a21f41724315823e0ff4b4342e5910e1fe4309831481eb02d42e398d910fe452444387f9253622143528649014a184c385955b0e1e) (ReplayFast.packedGroup 6 0x87401584970a3e479c11290948a3f21d428f85648b1b2c246a28e43192515965838c891a665b042d78d368a3f298c5218e4315150ade15a817107be19341c3862d0e1a557c01f82b72f6e2a04162887121ee06640ba82131e6200b426e84cb07860efc120cbb708e6090432542b7856a027457883df056a0e1c8aa82b70852193404e92150d22115c5588615007e09c40b8862d0e1a147cb9f8445012a0f24798829d1e7a5004156811101b606c41b48f1a8a3f1c243fb8b1315922d142409640856f0ad4b658b2c856b0e1c48b82b7056a0e1c28f852530e2655477686872e1e17d228fc2b7056a0f7c32685e10a3e2cb2293cc0b01f606c21fdd75f2b1a5b3a15bc2b5070e0adc1fd8917070e18b43f788d919250fee15b82b507be19342a0889d0bc2149c57842b7856a0adc44e8ade856f0ad41c38f8b0eb2245c59b8ab116260acc1ef8387122e1abc21484430e1218b438684810d5a27cc15b8b450aca18cc1fd8b3f123e209c3d8975f260a1aec3628b0316422b2445081291262131c2c6887687f716bc16d42b7856e209cbaf93051606047c59042b78c2a10a43fc971d1bf2111215ac3df070e18b41fd86af1f161d649b882b5056e0e3439d881909ca2c242408e190a7627a41c6943b15f22a9c08f86ad0566170459844e58c2a18d499a852f1296139240cc38d15c612043e48ae88e770e341c3862d1f161abc9b8875907be18d42f7842908560e1440c873b23d2319c51c811f191920661c68891222e4b1454e44e58e4e3bc4a0e84e518191f2629791370e4d139641487fb028e105427281df0a025cfc41c88188b831af433f42b7870e1abc9b88ae7071a2c1c1c38f8b0eb20f7c5919055162a0adc30a86350e662a944728af711c2231c15984270ac23504401882f12250ade1c683870c5a0f7c15b8b27023e279a15bc6150c6a47a444a8891105e445cc728aa5164a23e496242b587f62b4c567896b070e3e2c35793710eb20f7c15b892b12d61f241c386af26e20f7c31a85c1056a2b622e0d3e30b8228749508a28925725ac3e483870c5a3e2c35793710eb20f7c31a82b515b2047c15b47c9870e1abc9b883df0c6a0e142149125266a209cb8e891f18810ade24086351db213f44148823056e225c3ff98f108d61f2430a807b21f50ade76c86351826309c27492a129e630a215ac4810aca1af491191d311262244495892d16a619ec41182b5056e4f34c5384fc92d70e1c7c587590a5e2b5247cc5ef29e5238e47c8ad887bf0e1c46c83df11c62cca4b1c54712c50cbe128832e92d345dcbd040559d163a6472b80551cb5031e0638f8487bf238c1ef43438686085c007496797222dc45b4976d16f5258e36d8bb292b305b4138817c928f33944a58d1687bf0e1c48b83df161d24d631e804e87bf2d241ef89470a4e24d4576894b07120e3491f8ada830f1c1c0c349358a8224d4594495191aa163a08fd1e727c6226c08f92ed1f62029c14e494f87a24a6c3fc94032266111a4a3c5410bc124d628f85e090db151c4aa45e1870e18b443643df87be29e41fdc6af12d90f7e1ef8a5f070e1abc48b9371147e2a541fd894a87bf297c1c3862d0e1a09c42f086af1b9a4dc449a815f03323cc414e8259147e5b0c4148897152a0e1c35793710a5e252c9118389168259849f6936f0d960f7a49ac3870d5e4dc42f0827114be59ac6a5837107120b1450b8947194224d45b2494792962a524a1c38d159d25063658456926f13ac115493382de187a497c16f324124a62e9840a92430ddcb99491f885253ca48bc74d1f151fbe293873088b71fbc22d49158d4e186c9a648778a8e21da1dbc3fd076d0df629989e883c309c41be81e11a95244e31a91ff112e1da4235846730625b3ca0e80c92b5610340a382a32741153e2a9854f09a9244615c8358920b302cb41487b828e4ff2009c01310f50b0600982c08fc7004c3f14037802600da26ac01309a9116e009845a91ff004c4a0409d8026027230fc0130c3d23f600989428103004c04048f380262bf2205c013081507d600981f491db004c51a416580260592371c0130dc5139e00984e68adb004c2b64015802600523c1c0130f05239e0098928916f004c45b426d802609b21dec0130779237e009904891bb004c6e148d580263e02467c0131f4523360098ec69187004c6ff47b580261ed245fc013131117f600985fc886f004c21b42cf80260b3a2b8c0130ae122e600996928f5f004c3d74475802611d245ac013201d195e00986568147004c051417d802605f2459c0131ac122c600992a2811f004c04748af8026377a455c0131b49229e00992de8e9f004c3a7488f80264af223cc01308f121de0098d8a90d7004c94e485180264a423f7c01325191fa60098d868fb7004c92847d9802649223ebc0131bed1e5e00992468f0b004c4e0435580260d523b0c013248907fe00981fe8e6b004c88f472b8026481a368c01323e51b0e00991ee8123004c04846738026475a17ec01305f9189e00991d4853f004c14f4277802609da0b9c01302e517b600991c48b8f004c8dd45b3802648622ccc0132359163e009913e8a8f004c8b6450f8026459226ec01322b513160099158896b004c8a644638026451220fc01310a10fae009913887cf004c88e43d5802621da181c01322f900b6009802c80ef)))) (q (q (ReplayFast.packedGroup 6 0x10a427487f9105e17c4b9f94e504ce503a10bc6350c2a1aa4a0183d1242220f441d8843103e16bc87f87fb10c2111ca728095054215bc76e955d0472114c8db416b913a2c4c1ef838700aa5f6444e80f905ea086c5968615040a484459f4105911e13b4ba9841b22fd03e61c383df00aa18b41c194850a4a22749f797d92c421c54386833b042e081410d82112b9e04142b280f904c236b42a380a10ade0a840b58b0918b234ac601858d1a8a0e2cb8e815f0fce06c40ed83b282d7028430a849f160e298c450816b0a4e32aa24fc0a104e616dc5fc8c511a66253c1c587e70766127c0ed8dbc8b6f028430a9211151622840b58cd70a4f06c431b852d0a4d15be0128021014217b2130c3df0c6a18b402a94850a4a0e0cbec83870e1a1bcc6d6847d0a8e123c24880a10bda0a8413094e510c2217c42e881f104643fcc1b8b070c0a500cca18bf084c32c241bf82610d821af45f78bfb17fa53e49f1854a86ff18d46298c49175e5c7444a950684c30e348db8895253620bca01984b198e22844f440f987be01543168383290a149410b81050aca086cae78211070e4fbc03697d92c421c3457182610e0e36b423e8547091e124405085ed0de60d3c07c8bc11832322c36085e881f32b8c1bf86c10d7a2e9c5df8bc5071a4f8c39380f917710dfe3838ae306fe2efc60b85e919050dfe050864d0a5e215c448882306fe057c0d892392922223a2b2c2712646139e0ba84e684c31c3402a96210c5a0e0c44e838707be521429282170422086cae781052fb232246498261192e18446d68547091e124405085ed0542290c0508c93114205ac63881b10c6e149e0ed883484c314b46388a431142151c6d64105913a18b402a94850a4a5f64b10810504c20e1463f856f06f109861ef80552fb2227410b821b0c5a5214292810506521844a10966d040a0e1c9f78261056e0224583852b19d90226c3392110112136c68542b78ac62c2462c8c031a22340ca0186a90e161b1c15c96be84c30154bec889d0c5a52142928105284259b410b821b06520adcae78211040a0e1c1ef838327de1c3431a8c3f0a4e2c241c694030de620ec13090ff0bc5149e38385630a6614bc5838be328061aa46d686c1057220ec23e87788a3f2c1c9828cec84c364fc717412f96120de413086150a3e10a4a7c812e8a3f34ac6918bef0d5216047ec990489bb4a846208d17071a251a22bc055113a5f6458392ad105203a43938b12820b18b402a8383290a149410b821b2b9e5f64b1086b305a20f7c1c3870d0de64fbc370834f020a36b2130cb0906f20f441308d2286f30e14649426187a210a4097cd4531663432082d5c108fa1c346ce86f51e1643647a381492182098408280e1093a1e34a378b0715c61e64671861503b643ec09780950a4d0ade3168055290a149444e97d9070e270c84a412f825e125c1e18f471b6a4332130cb090dea36b486c95c10fa9085e02a838722c60af444e837901d25e0a036c055070e085c036834d05e901b603680552c4218b4a42852500ea085c1c3834300e22274bec86b3032a06ac0d0810d2cd60a74b778295000a020413082f729c659bc07493ad0dfe1a741f184f5078e131c95b97ab0483089485741e18efe3372061c41f036101561c38917070e18b439880550142025415b82b5013a05c4b6583df0c9a0e1c3168525033206ac9c894b51a961a44162802d0712030c1508285292246a448c803f04c20f8cba984d9294e131c7d6864d0c962edc21281e11f9e2d8c5b0852f1de1078631a861510cd030e15a80550332352c1c483df0a4a05c40508387296a4e4416286910d1207840d280a7012a0adc31a809d239e030c1c28615048200fc22b85e3112a1fe422383c92be216b475c4241a8fa573c12e94a72ea5030e16294b5005a1a74348864d0186573cac840c3807e115c46a89510c9646cc1e084cc80ab0adc15a809d04e205c4b6583df0c9a0e1c316870d1e620a74150949128020964088902b00ee036c0dd81b10a4a05b40ba86af1f160154109802d01862a046bd92151182250434884dd070a185412044dd8d5e096479386f1126257c21bfd3cd0a0210a457142418c6a50848a88c052ea622542d68ef2818713749b283c3048101561c38f8b0d5e0ad40b883df0c9a1c34798940102225244138862d053a096403b80db036205b40af81bb0a4a030c815820505420adc04e96cb231a3074a3e821d2ef6485401583890d9e2a0423e849706fe147c02a86f527e10dfe30a861106fe2b8ca958c8a8a3f18d4328821910c2217433586bd103e43fc2be91ff264e08948f38d2c80ab1b3c18083890b5a1bfc0a4831f00aa185428f4055980e3a942b298e900aa224489088230b6e13fc64145658b5a089471793f712a628da28fc6350a3e089471794e510ba1e24a6f451f8c6a63a4b63889486ff18543088c82856f0ad428f93f9056a147c90a82b7056a15941ef864d06fe17841c3870d28fa573c12c8f31034a56422b2c3df0c9a0dfc15a85e10e46147c15b809d04e205c4b6583870c5a595487b829d0d220b2c05081ab005a524446091a907c6098437f84d9294e131c7e7896717290dfe15a862d0a4a0dfca0d82153255147e15a97b710e2057c16282b7013a05c4b6583df070e18b438693a30e622a0487b8199040a463479882a104b2) (q (ReplayFast.packedGroup 6 0x1d9c56797b523ca2b4cb808aca825f043456689dd005e2b7c24d8adb0c2615a4569853b1d8a2b3a086c9dd03ce0434568811f893613ac26a410d805e2b7c4ee81e7002a604c56997b5159d02e654d964b15ad00be05c8acd2c4a2b6c086874d005e2772086c0b922be2b3207cc28d30c102e6b128acf021a2b5456d8957023e21fc900810d15aa1d4c23080f915a61b24ba88ad113ba5e649b188fd038a02e4bd1411f95b6047c54d812f31b22b72097c10d0d6e2b5208fc10d15aa2b6c4ab80f915a610ac356948f15ba14843948421159607d42d6896105b62b5a086c0f915a62b3cbaf88291112589456d98d915ba1d34c1e82b481f32774b128adb01f2621c0178acd021a2b3a07cc0f913ba589456d801704562b52086d62515b603e456898870f2a2b7207cc0f9159a449c4ee40f9ac4a2b6c5678637091a54b456580f90b72441c35c8a9b0bf21d3456e954d31d612142d68e8715ad03e60b789dc81671a94c4f8ad31ac61234c528535159901b6114820e80ab226ca10402580aa588444e810d15e2009402a870d07be19343169485113a32ec086838700da03e40d58089032a59ac0d09621070a151c2b79589068e02cc1d08f1a821b009402a889d070e04bc08f80f901fe1c34589810d167d04be10d93d0823f0f7c31a87070c2a0094316838700aa521407c81ab01121494bec870d023e2c1c5848429266a13a44178653054221542b782670cf2258c672411f87be015401282bd0c5a0e1ca4280f9035602240ca966b113a1494bec870d023e0d1c65d812f164a4154297894b09ba0e248d889ea825f348cbce8b591c3227a4686853b0a8e2284663411f804a015407c80ff070e1c34086c3d10d524f4465d820508fa4c02012c05501f20e1c3169485004a0bb40d0889d2cde3c6a012c05501f21c341c3862d070652140d58295021a06842928089004a00e46bc81952cd62274bec80e92cde0754120410d8d221a3c6d694e2811309bcb6d402580aa18b4a4280f9032a59ac08681ab021e03fc036889d0a4a5f64b1083df0c9a0e1c38683eb023e05fc01280890c060adc11c816b025e081410b83c307da0bc42eb84f51369085e14a832904c104be10b812e8653524414a4239804a131c1fb83e32ede01bc2c7818482d708e458483791a5605ac6a242b7a75a086c9c585cf052a57b4130d02b11bd08e65788239285630ec62892a118b908e68458b3f04722f840b58bf884730ae43858239160e342c35483d10ad6357211ccb1302d75c744058e4481130154316948501f20654b3581ab113a1494bec962107be0e1c3868855053a183c1508205043636c43188547025e085c0448bc9183e0ae40b540898c2a539442f88230a3e022469983292249085e02a862d290a03e40ca966b113a1494bec962107be0e1411c8216825f03e40a5862d00aa52140d08195113a1494bec962107be04bcb3781d3284105fe386862d00aa03e408683eb290a06540d5806d070e00b42f688a10996024a08fc2610102166207cc89d0c5a0154a4285252fb258841ef838727de03e42d082f522f6081410d82110d22047c0bf8635070a085c11c8b09025e0dfca018de328420e3441d88a121fe189c2f182618c8e4cea11cc61504724154a01921110762f8c61e90ff328508e631a83f5160d085e1c28635065204bc10b8b071abe339210bc63520aa3414c4d8be482ff047c1c3805501f245ec15782f5043618b4a428525113a4fbcbec962102d605fc6998cf71a8a345c1948821260905fe1ef80552c4218b4a4297d9113a0e1c29293ef01f20bd4102821b22f60abc08f816b0c2a168415b8089160e33b4295942908ad05ae2928ae318fe0de45e48c971912136c36385630d5214acb48985e823f01541c380f905ea084410d820522f60f7c31694850a4a22749f797d92c4205ac571811f1792325c6448c930d5205fc3628c9d2f8e31c431b85ff107a13649a5417f80aa58840b58ae32fb2227408f8c8909021c241c380f905ea086c64b86a907be18442b1862d290a1494649917b055e084410293ef0ef21ecc41d8829278a5d7c2d78c712f8e327208fc0552c4205ac571838701f245ec15782f50422086c70b83df0c5a521429293ef2fb218d410b85630d52047c5e08c810d825eb4a83411f80aa58840b58ae32fb218b4a428525070e0f7c9f780f91c2e16848bd82f50436084410b86a90c220abc1028239177e14bc240817f140e2f1408f8bb9089e0d8cbc242398d5218442b187070d820d9460b9943112a224c44b929b10de1da49e285810b5a16bc24c877d30624f8c632421795c61a446458bc319061b04c878c69047228ea0b5c055070e03e417a8211043645ec2d08e1707be18b4a42852527de5f64b10816b042e09841d98b0717b630d4214839109c90ece02a96212fb218b4a428525070e4fbc07c8e170b4245ec17a821b042205ac10b826107662ec497a8bf087670f7c02a96212fb218b4a428525070e4fbc07c8e170b4245ec17a821b042205ac31a821704c20b4436098991896650c44a882f29ce16b4b9842618d222c245fd8d230d822dd44f48cc70473228433988ea842f0f7c0b5863500aa0e1c07c82f50422086c10285a11c2e18b4a42852527de5f6410b8b0906fe500c1c6883b21fe47a48ff99430a965f1c5fe42178ac618d430a8217160e) (ReplayFast.packedGroup 6 0x202405584810886158c55882b30cf6040c01e86bb02be05840b1816b1d0a039403d809b01fe3b043bf81b10f3a076c0e19231022e3d020b5c8a1004a1d74055862f018a2c84006816b0b1e2b24137801c818b0314c77416b8252003419041658c2e2cdc7098b0282831c6443f91492402221440480ab03ce148ca248215028203fc0d9815f007a5bc41598b708283120425284d90ab504060128b4a807b5c1401e40e58c5e129c1e4978c803b0e2c19e97688023004400e8c3b01ca65a453140e5803a2b8c0bf816b17c20ac40128d010c3210a419e9373110e22143fc87cd1be2111200ec16502d61aac00e848107a205fc0f884a109b2039448e8217004a2a5c6a781e7079d03960b2817106f609c4012801d085205fc2d6857301ca0b149c8815f02ea5b0c413814125e2338431184051bb2356a072c1f702d6120400e86ab07a205fc0b281f1094e040497280250c3210a400885ad0ac61c24106821719c20394608864727c60ac436585a51a420f94a8c8ee10d8e20ec3fa88250f62500c9ff96c30772081c03e9882842f63ec00e420d82d6007401282171ab107de240801d02d61aac1e8817f02ca07c4253837b04e2009421485630e1216bc0fb820d25364bc4a01862305a6356c33d888526e5083635585730ac6221c3d88a67056230420fbc17f0b5e05941bd8025003a49ec362814117aa303cb61815f11cd07c61bd8271004a0f4430c8429090216b435585630e12202c403880925361fe49789201110a500c9ff85f30c465b0c102809502be0a549c894b5055e1a4416287792316169c0f885af0d8a303a0f8d1e51ab1059600e816b004a004410b8c62828315cc414888914cd0076008817f02d6307c00e85790aea009465186ab0e3222143e69455179265a4521401d8022307c0bf816b0d560074404888502ca185c0f8401d8d5600946518617041a0094651861706f6120435584a702021284138871312b625742d6856309ee081c1698719110a19ec35d8141084a10ac217801d18e21dec42d809b194216bc64e86470b4a57b48438e7f0a52069400a4141804a328c30b871910fe4804442817106f6136424085730ac61c2427b969909fa057c2569391221a31fcba9890f119e1fcc84381c5002a14a200ec42d085e1d7a008c17f02d61aac0088577003a21fc0a08165804a1c646514141803a1fd40bf80110af215dcb1340e5804a275200ec01d02fe004457884290af215dc2b9823914ce5c6c443401d82d62bc490082b30d56158c3848481224a1de407284b1003903960b58af10d5600740b5817f056600442bb857915e2480489286ab0ac61c242408779004a1aecb618163085216b42b984f709b211143fb87fd0ff220243b588871c8a299c07f82d5152e348448780e50a52353c84d891d0a8633845a693e303460ed46ec87c71d1103960f3989d02ca211c2ae401195e208a490081f704d209ac2f785df02d60acc35585732256264c4c7823914ce221c442929b0f9a160416e82d9079a050400880e501c6140a008c0110f2507de2b981f709022b8c113887f0481089e0fb848115c61864214898f1326122c244816b056605fc35585630e1245243b6823932961c641af888502c61f3472882dd049e0504083878d0f7a1d7c2b38593060a089a0fbc16b05661aac2b18709045207dc3bc42298ae620ec43f822928060906533823884531c7c0f841f782d60acc8a481f704520d620fbc6bb02fe158c38484290c321db42c881f7225608e60128d0083ef1864384856308521db4318816b24020acc0bf85ad0d5615cc53385032526221c442816102c64a6c3e694030b020b7416c899319f60f340a081070b4e1e3410f81f70ebd08a61a98fbe843720e43b7421787a218643558719110e1fe4b1441038682040c132417f82fe2c4a107c37b2ccd07c60128ca282ff2bc40b586ab08520b6a0b5cb6902fe2dec0f88887140647940b58ba483e32dec30c83d108525c6a0bfcb7b02fe2da42b993c9003905fe5b48b7b172a24745b8857327920f4421484d909b62e1436698fb0fc22e942d686af27c61be45cf87570b5e2e8a0b5c5251ebe04be0f3855c821b07640e980d3017902e61b089fa816702cc0f88d26816714bc4f4409f89a21a74773402f959e04bc4ee809f15b602e4568810d15aa00bc56f80b3246a2b6435e989f224e2b4a059c02f15be02e45688acd01662b2cbcd843315a502ce04f8adb090a0f241e8858515ad027e05c8ad10d9a043456a89dd005e2b7c04f8ad3091a2b3c0b58a9b308e5e6c0b798a515ba2b2c8838acd291e02cc3008535110e1af4471416b813e2b4c05c8ad10d9a24cc4ee409f82fe2b740b5810d15aa00bc56f852f159e027c6fe417f821a2b540178adf0a5e18d40bf816a813f02e456889dd005e2b7c1c4824b013d05feb108acf159644949508429104e53cc56b416b953604bc0868ad5005e2b7c29780b915a2184c8ee86a7159a358c36086bd15b2226c55940b9805e2b7c0868ad50a66009456e86bf01722b6c309885711221d9c3908ace817300bc56f810d15aa009456e89dd01724b4c569816f02d61474565872f159a22843da416b93ba043456a802f15be02e49698ad302de5c845678acd302e4f6a05cc6a70d4602e2086c10d025f009456e410d93ba00bc0978ad1021a2b3456f91c91122))) (q (ReplayFast.packedGroup 6 0xdac02586890d221a7406b81ef0aaa1bfc1b4825d0b660cca173c18b2cd609c41b882c506d6012c14994b5059a028401681a50d221a2415b80d70e260f0414090fd05ce1d0465381eb0aaa554c37f436b82b2241a173c27103160dc4025829f8d1a0a7c182418b8316012a15bc2b700950a7e12e829e856f062c1b7404b809606260bc87da8097062402582b709e60dac173855502da06da173c2710312012c15b84f306d647d4a878295070e0b9a15bc189076a58c4025822704e25fcc15b83b523ea543c14a83870eba0b9e0b6837103720b9c18243b584e23e0c15b8528870f59b4483436b8aa205c40b6966d3109012e0c483df0096155484c404b83120f3402583df0aba543c1388f8303120f7cbb784eb079a425c76e8295056e5fcc11383b52e8e11c41c380052b9e1b9437b86ef205e0dac754966e87bf0f3413882b72fe6089c3ae90a2879b09c414a82b71f065fcc1138189076a425c76e83cd284214a41ef81b709ce0fe21efd5e508ed0f362758385079a0f7c1fac55521c50f7e5438340879b154400a43b5876a08942758a10876b437c1bf9098870f154467a437f8a9e1d720c4c22704e25fcc15b90971dba543c14a837f2b9e0dac1b883870382063c0bc8189137e1d7423b822521dd06261bf87132a1e0a54ae7838704e20dc40c785571b5a11f437980050cae06240bc817106d607040af82271f060adcae083b508460f0c24b83f121362c1c86f853b14890ed6cc48eed042a340463d86a311e10e1e138950f052a0dfcae783712fe63e0c15b84d502f2369c939437f84e25fcc1bf84d5044e0adc3ae8f9886ff09c4bf9838706fe153c849438786fe09c434699870aad0dfe11382712fe60adc3ae868d06e2063c871436984ba1c4c66d8744856b0dfc52142278d923b74b4a829525da1d0c1da86f32d621bac389950f212e09c47c18387056a36b41cb8005044e1bd43a98371079a09c414a950f1dba0adc7c19695070e0ad41b883b5000a0f3c3a1875306d206ea1e7c2ed26710f36389915d137e063c0c4806f08ee5e8c97395c101750ee62848528876b3b743a1875304e20a54a879097056e3e0cb4a8387056a0dc41cb92ed076a386c10893af06d21c4c35980fb19b605d401683c31ba662fc96543b59dba09c414a950f070e0ad41b883b5031e424a1dacedd04e20a54a8782b71f060e1c15a87430ea609c41b88387072e0da438981bb04520ece4c889e886d305e429442b5872e0da416682bf28fa01c415a8ddb31090ad63a182b5022206e21c3d3cb26f501fe310807e847708ec7cd4385924a2a5a1c1cd6d16590dfe5728539146d02ee86b8ed31e8a432c05d8f0886f3234c3ad8379034e42621bcc75b0aad0d9620397e886c74c8c92a9320853b188c14e435f859e5d520bdd37702f509260748f1e82f7154400a962509b21d6c3e7849b06c6146c0bd8d3d1a02328c6908481255a4c744128d55102618ac9548ce10f0235620bdc49b0f9e1d6c26c84f309e2154400a83630a360d940bd8379059e63120bdc4d928821afc1af8b0715c64ab4412881309720f946cf8cf902f632a4b4388a704910d7ea2084d9059e631433385ad0b860dfc1af935b18de335498e8cc286ff16b42e1840306be56c431c881510b2644a1bccd0915ca33ac98e8d1486cb0d8c2a8801509b21d6c3e7849b14de29045308a7b0d7e449498e88251512204c31592a9250246821b1c3630aa20054279849b0a3622c492143638aa20054b1284f30936348428d8d3d0a6e22c467043619a4a145a1afcd351aa24c7464d4341802a1572199c03f130a173c32b43298d7e121c9ab887f0e3a17642ee933486430ff41db84ce8623019c6ca880083f740b482f83ab1f4d02fe0fd80be8617011c0229000860b1a2469c42f186f6256216ec70b1a99027e36d809e80ab0154112401b8bf2006a16dc6cd12610b661a98eca84831b0412042d5870215ba160c69505810b4eb9089f8856f1c4c798406d84de01b215ac5530fc50a36309873e83ff07fc04e4265876e544212bd3e323ce095c1fe83b7099e0cb4323847b23261b5c8d2806b2b650986365859e849f37847c3424b81b23dba120c391062108e6384836484531ba42e64227829e232a10dcd55002234f210bc62108a908360088a8a840f1a343448691115e1bea0fbc52f323507c6345869509a1075e2758262810f38d4043417f99a259720b5c2a3043505962a1840d03ad05060fa855a822f096423140f3837a03ca081c71306662342027c535009e19ac9a140f9884e18dc30a87f9100619d422440c5868207741d7403d84be0bfa008c011007a1f3c04dc011013a2cdc2b98011007a040c3218431013611942dd81172d6a03e411e409b828215cc0088b13007a040c3bb93c91562188424084f70136318c623942b0c2e1c64bf6888508024dd40af880901fe076c06280ab0361026e5a582b30c4212042b987090c2e1c644428b211dc21d1c5648b450b8602ac04d41418ae6004401e810309b2045e32184310c4211dc45185bb08da5544464921b324e069479c4103807a00443bb8b1302061f4c5a54103960621fc900975f166d039638488da807b00f4008809d005d026e185882c807b15cc58993c90022040430b89f302822d2459b85732792185c38c887f02820594012875d11161dac8a488850f9a) (q (ReplayFast.packedGroup 6 0x1804b2e81f90b4e43d40288213004a00843ae825b03121c4437086f5183a426c04781330a7e317a099c025096e0ce44258ceb16e630c49a78bd6811f00941c482ff096e212c6758ce51ee2339a028c0832e42144c8c386f30dc21804288805703f2169c87a84952cba110434e91d904b61bd491682ff011e12dc0288c1d21362952061c53703a9023e12d82ff07323cb41b58cb881070094010837f04b61b8437586f50de6030c17f87410266020c879808e810700941bf825b05fe1d04099854f0106517424a965d03621e2caa7408384b61c4404189bf2b12425c207965d0361020e12d82ff0f4622dc3888083081e145c049802d03f25bdc7d284b713c9020e3888507212e0c5ca2880828267153c3888281087606946f08f3903a227a2061c02500420dfc12d87110dc21bac37a994f2b8e524c92987490be6180c300840f2cba030c6f081330143317c0504133834a34fa061c29b2922030a047c36b010704cc0d84021811e008421f84932cad00861e280830cb6196438880210fb236b413b860f0a0e424a13bc3c50106008438887d905e636b2010c65b0cb21c4401084410102183a047c0830cb619641e287510dd609dc04783c120f5023e1628caf2a020db4249808e84ef1c4418b90930a0e142430782770741020e29285270de6020c662851301a3069464f4083878a149c37586f319220d241a586e121261e0c69f83830106034448480bc8a6f37840d8452782de14963ad83c50de60d2c29284c1193d149637a875b0a433ce44f443c5878a05e43ed83c58ea20e74074907a87071254284988485e7125404041ab878208ea06ec6d927c25a141d09180801f0d1c007838127c1015e1e284950705003e00782f304220d1c36782bd0d66213c1a28521034206ac29286ff0cba229c66080dd00ae0cd2292c52103560d1c00782f31c2e213c10886cf0c4625143788c9f0cb2149438887d71b29149601280f10a5217dc5d94521801e0bcc849400f868e0e04007406d858e01b2281c75309d6482cc2981ed294a140c0d381a51db9140e3a9988e89d30acc3828893112221bc3b3986c89cf0edc47f404b80963be2272c02513e113763a98179003d13563a9816f003d12c60128a7b14fa28948508a0e895f123c34384cf2c7e62e2256cbed0a562fe218fc31f029e04c2254c8732ebd129e19e957f2451127e7be903b0a8640da24cc011173504662358467023258121abc5ef06ad122e2da864e88f7406c1d48f90810b02140094477a92240aa239c64910f9050e09f81431f39118e283874e88af05446ce42dd88fe1aa416e445380c200ba228d55d2ab1013e31e804e889f5f940bc85c6885b3e4c1d5904c88530034b3144278e0e43fc9ca877885970b2c2c74421871a00ba208c0430951103e013802101f60f52206c21300a21a24a5840c9aebe0322205c3812131101e35a83e287ef131c01643f5a78600e21f1d7650ad2146c8c380f3231215621efc6cd0c3d0f760da8983036d0f1e31e8eb4874f0e04044c62f0156022445c42358c060be4a60829883bf18dc54f40d9a72e080a05fcfaf215e0e9c873906b0dea3ebc85783a720d6036476480bf03be15041d4903b212a439c1e38f651e16097c86c8991035e1c9474982350a520f3607184f728c908d67198443046a132c24e8451218102fe7d783a9207638cc87383a720d603544f486f50ab2153c32d80be878f1bd40d683c38ab20eca06cc0ad03aa3ebc85783a720d60ea481d825f0786036403d8e9287870ab4886962507830ffc4f942df8d660b7c34f43bf8c9a13521dac05514ed0466b6787bf2e0d00ce019811887472cac2968b00870f14cc29a8af4870b31442968c2e870711040164371acda0272199c95704550b9e2e39390859b226c1fe83b72f8e11cc26794bb11fd0ad615a86670f560ad416686650c420afc79183712a46157c0bc8f66859b0ad415f8f2306e2460c16693d502da43f2166c6670ba61bdc70d810f08150ad615f9325059a043c49482e702da273475482b4859b0b34173c641260d0b3615f916308220afc8b182cd04f2460a020c0411e9d0b360b69108856f1d5429442b58746460a14fc34f021e386a149c3830a66510a12ed3ad11664e2a0f7c3c3077e108a0cec2cf2d110326309842b0c6e14b46bf96cf30fa11ac23385450a920934064840f10f5062e291890a82fb2214449935881fb4934ac48623099501a6317806881af291c1f140b98d3a12ba050c4b7099e2792025cfd1209900260258271056e062cb3583710fb60b140508397038a071c01281e7034a02e4149836b25da00243ae817d118e427a05cc18b0096069405081e7004a0adc1cb81c70fb6083ca4496350eba11dc46390ee814309c40c583710d12012cb358691059a0b1434e87db056e0e2406b938d004a48140d2819d041e58d4050815922ba5784ab185a707ea134437c87530172427a050c19d2caa18a4a44820f031652d41388371059a012c050802d034a4814162938d0d121a4434e80d7213207bc37f94f104ba0f1a05cc38501fa0ad414f8635285e245405c429fb2e22c4a12ec3dd2b2e374a0f7c5552ee50676138818b06e20b14b35804b06d60a7c173818b2cd609c41b882c506d6012c16681a5271a1a24348819d03de01c40ad947d0dfe160c05d41ef84e2062c1b882c52cd6) (ReplayFast.packedGroup 6 0x10360128bf687b700945f543cd804a2caa1e2c02516850f0e0128aae8767009458f43af804a30b21c1c025196d0db60128b6e86d700946944365804a311218fc02516b50c76012893e8613009449e42ff804a313a179c0251a110b4e0128d34858f0094588429b804a300214bc02517250a460128d4684ff00946a74277804a2b1a12ac02517a5090e0128c56847f00946874237804a3332117c0251669084e0128cd883c3009458041ab804a318a0bbc025168d05960128cc2829300945a74143804a2e0a099c025171d04b60128b9c825700942944125804a2bba07dc0251a61035e0128b3c8187009466a40bf804a2e62058c0251a2902be0128c5a814b009467c408f804a33aa03cc0251871018e0128ca880430084047816f0e221b8437586f3120a018c6d68079014a145421f84410fb20ba4662841f2aed029601086f30dd61b8404780630e2236b403c8751034e188c0b7945d0e225f343008cc51af204b203cc0252e1e05bc3ae98e105d22304be68511018617e430681af1f6e0a62031c025011e12542498081017e018c48480a506fd018e01286e10042023c05f8507035e146c0d3978f09261254040848d0d3a1bac38886f5120a05bc379833b01ae1d4407d8fa501622c240579365130a04ac0318079119a080c102812518aa314c60c8c2731d6315a092c025166a4f6c44287cd1ca22db45b181251551018e09580630f0d04ae12a8155046e0e640e940638292395403183992a621d044608c071e4a09fc72682431fde04ac7be406383aa074c0318132815f5e3c0b7806f00ea10241748365292234fc1cc922b015e084c42980bd00f204ce72681331efa40ec8188165206d04ce4748143026604ac02380451ff9050e1518b3282670c2409983a91eee3ea42cb8b308267050c77e412babf202ec73040fb8c8a5dc487982e9248102c6010808f2f1e02fc06b87510dc2141c0d781a7092a123437587110dea24140b786f31f4a03ec11d83992a621d0479682e9272e230460381d11e4a09fc05e93651c9a127c729823f00f2052405d8e591cca39ac74780b11d2903ee388890502de0e240ea81d302aa053c6dd834908ee393424f83a91f563dd47bc80fb160a2bcc2988fae81f7240407d84e10ee6078207dcee31cc60f347a940d7804a008404780bf0a0e06bc28d8493092a020424686eb0e221bcc1bf89cb0266096c31186630c620814bc780fb2be20f240958025005e035c5728b0515ea121458f412b804a2d2c5898b03090a2bc207dc6230cc618c452580fb004a2d2c5898b3f2cca2bc207dc025005e035c5728b17160a2bd45518b1f0d5a1cba06bc0250d7e22b45578ed5162102fe2498021092a020434e86eb0dc21c44482808f02de2144b9080bf03660a3c10182551bc234fa05fc025011e05bc289860110a2008cb90978f09261254040848d0d3a1bd437086f302b2079c0f280d721e613143ae8a4b017e0c8c18e810c817f16ac1b240bb819a4a2a047c711017636b4010808f058e5f340bb86d10a161e5a047c0a1017e023a061c0c30e22580c1ed95d301f64de205fc0211e5a1d4c8ae86eb0e221bd41d9819b017e1e8c18f994e817f02840108f2d0dea1b843a9915d0766066c05f40bb825602ec0ac86f50785062685990a5093a3bfa099c9cb2ff904ae05d834b02b2008405086e1091a1bd428d819b13d2036405fc39b017d02ee24980210142125404086eb0dc21c44482848d18be1a7437a86f30176069c283851b033614740d78c0713d203643a880bf0e8209fca7583e1004a0e2419d89f10736337c180831d1116080c3b583d5075a0ebc03c823f02921eb40678e530ee6484c3bf879f1bd6025cace812b1c9d02fe4f495c7295602fa06cc3a1035502ee24980210142125404086eb0dc21c44482848d0d3a1bcc36880d701b20c7411788d7015e02ec1e090ac81771c442468c5f0dc21bd4ae38fa501764e04ae040d98e22317c37086f50de60ce4101840d07420a443a096f70c1e10ec21a90f52d6e02ea06bc9072bc2080a050c37b0041023e012802f13e6276c4ec934f13e1020e352872e80a3214428882d30a2648b434e97710c1a0e6406c4021a126023c3a986e10dd61bd404180210f0605bc0c7852080430094047808306920d2c02886eb0de602842c5851d00421bd4246849301ae069409980a521e6223c322836482671d4c91c829481af1424047808306921bac3708711120a1d4c37a81b1206a34fc2904083804a1bac3708711120a023c3a9805100421bd406b848d0a1236ec0418f39036227a4052979e81070ba40d2808281af1bd4047875300420ba402880d7031e069420f87c10a2d035e79c89e92cae230400dc60d0035030e38884932571028628e805103121c4437086eb0de6028417496032772035a050c0250de61bac028808f0ea604cc3708711120a008405080a502de0e6406140a1811e1bd428e95ed2e761c4405041338a3a063c45b97df2c06161c03782e924564572047c0250dd61b84388890500420dfc3ae8051011e06e428885130d861a742fc860d04060a5c12a91a8811f0094010837f031205bc1d083c120fd020e20f829480a31b8438886eb00a203ec0c486f50de6424c2848dad1f6e574c18c83250172573425b816f13c9014604186e10de6461c28885132e42476434e849500ae))))) (q (q (q (ReplayFast.packedGroup 6 0x283c5838a490d821a9431e97b9269a05e4512418b80aa06341f18733031618945078b070d4a5ee4a858a250ada29e20c5c40700aa06340c5863f08aa2884505935f093622443b3873314be523cbab89f688ab4f6c43f90ff26be276a203c2cd00a9062e02a818d0e66285452e838f0f361b0435289fd2f625ee45468ad90316383451e418d831a1154203418d831a10cc4f044558c7e00bc02a845523d222443b393db19be4fd40c58ae288ab0e24b6a4407913627b21ddc6bd16f106364f38055252e2074af69765080e4654275848d0e220eec361851b17fe461c0af84552136063408f4455944259fc52d43bb80aa5ce44f341798c36116c51b405582f2279c4f4805507760b14297832b07124fb21ddc9e902f2045443f90ff24020eec5c39905326a278a1ddc9e902f2015439983bb07ff127c15d43bb822a21fc87f83ff246a0eea1ffc11510fe43fc2979223320a48d450a43bb94ee4d7c507417980aa5f9c4f48055022a21fc87f888524ea0d4c3998179222a4f1ca6783bb071e54bcc82935f305e22f45268d6913e90eee43f90ff110e200c3fc873314163a745048a07244618f4a869737142a0f949a88ac082f305e402a4115a7b61f4c52d93a719be592c4fb405593d2015444887670b0e4f6c510880d160e1ad48508a0a80ab27a41ff845500aa1ccc5028115096101564f4873300aa0eea1ffc9e907fe47a4c17858b27b621fc8a489e1091a4454132815f15b2253498f8a150d6a27f22c5ca5d024e29122c3c76727b628844fb838d1ba9115621b8b07121a29dc8f593da886f14bc2b3880d112265721ddc7330782279c195c5670655098e069826285f344144f1429fabda1b6c1dd41918d62103c37e85cb093d05d64458899222104ee415888b108103c60af933e81275e5c01090f307320af4a4582f90a0a5d3a048c621053e1c4c65d834727de385c04994b506aa02440788fed08a9024e3898cbb02ea06540c88437012604ecbb04375855649720ffc2712cd60dd40cc819502563e0c70d81ff0c5e52442fe8601000e54fa1c2c17910e107de0fb83848113385c044458383ce047a2bcc8230ece622421e42c38c2a0b0a16ec56305b915de3d0934526a10ca629c8328894719b49d242ef8d621f3c71d858500ce172c96d841d0df6128c9b282ee8aeb545497e45739baa2244a1c922f222115be297853305e5007e3a9801e8acf208c3b388408acb0fd476e450f872a5b5226ec5030a1e1b243a991570ba213742b2861313ca27844f3859d13c515963a985d113dd140e27585028a2f255c281450f8ea6174427245098d121a3437c8f2d05d2558c45581eb11da06d2281c7530a0623f215ac3770569130635a93d1001e084436144798dd221aa22fc0a73081108e3528ae2881f1bfc01086f887ab1c44b87816f0d0e1a3c0e984570ab10ee619e9455075a0814150820e869b0ac4ba54315801e127a175c09532890ab633089e882070e242dd810284971a5c36141e98c9a075e24f909883131c4c0b6845703a103660f481d680af038c774972a80a3136c2ff403999b60afc28793a9077100ae055812a804301440158021069a0d1c38886e10dd61bd437980d90ea2015c231840f20460e041258dbb00721a7428481890e820ab417582ed050206c2175c381303a458a0c4c1d3031227a2156d589295d00e63708021068e1c4406c802b0ea2015c231838120460bbc28b9657033200e418a424b8e2220dc3d1848d0559015e1a6834f20460e043688057296e09bc108967122c60bac12581b685d705bc0c8916f0072494a06cc0210702424c37a802100a200ac1a387110dc21bac3798463081e036441b848d288a0ab6499887881b3408c388846301d259bc6dd80d92cae08ec4f440d98a12074c06c89e88313332c11d40db8736571a02bc6d1296e0844a4491631be6144a028c6f511fe00ae010834d07aa1d6c01580db055900ae01586e100421d3c02b85f926da0f543a986e1004200ac3a7843508f25adc0288463068e1bd4175892107361a640c489e287ab1b84010802b00a2118c300834f068e1bcc91c8921198a127c18ac39b24a5024e22f8735000d00ae010809300560d3c1a694b70a26084471f402b804200ac01181a1034e084445a409380a200841a786d10aa613043c5818f01260f52028c0510c1a09cc137816f07a90436611838301a342845e5405181a2257c37080210e22034442896730046004c37985f90a1a04343a8821100a252441c0936c821b008437080d12ce61c4442880230026143421d86eb068e0d3c1a694b71b1236ec0869023073903463708021069a118c18a80d12cad0c5638880db0846009432c831488471d4415640d18de6069c06886f30042069c34e81a122c60d1c28485530dea127c0e592ed2dee3e942b284232f1e0ef22b2c34d111d0dfe9ed8aa081431c149d9402181420082012c02506fd0e8e01283a2877300941dc42b7804a0ada10dc0250435157e01299708ab7009470f4247804a091a2abc02530711556012927e85b3009416c40f1804a03c22a8c02530e5150e01298268a7f0094c1d4529804a4b42293c02525b9149601287028a43009496b4511804a4b22285c02524f1141e012926a896f0094921449f804a1d7224ec0251a85121601288f688ef00946aa4441804a23ea21fc0251769) (ReplayFast.packedGroup 6 0xbac1134069852a01a20ffc6130a5a2202034c4dd0d920dec04e80ab240a336c17e949103fe01a2178c6371b0903ce1bd80f285db2a9c1e18aa3153e1e5455040f38d9203cc8c186030e9503ce1b780f30cd2143c79693b50dea05b44f4915d1e7103ce28782ed06de03cc78d42ed85e219a418382ed04a60dbc0b68ddb21750bc64ed816d06dd0bb6aa2919285cf167458442e19b0a1392156c12b21c50a36bab809c850f0acc253424d8d4e13a211ac523074d085636e836884131d4ccc44033826e00ca0eac7531c4d03d61c880f4839719f41ab40b98d2202e20e4c62305e105de24d81c8829f1c3c239414b8d9a2542093c28711b903d63e89275222e224c8d185e731f101260248b0e813305f4382842710de21fc251404d82de0f7a024c9ef009a2ca407a8099009205dc4068b48813305dc9ed887f2402072c026809901e901360bb8049009a02cc0e586a50e36222c3b5887f229222143e688870ff205bcbc78ac5071624445ee8aff15da099c2ef8b1d07be4504c068aad012a17e400e40b383961b54bcb839921e6053c91580210c0205bc2b885130662180ca4980b3029645cc0d289688167524c0d381af046a0752026c049169205dc07a86a50e3621fc8a490ff071a640cc1791e90a662d0458e812715fd0126024815f016601341738a2a809b02cc0268e31005d02ce026817701ea1a940598a2b189a072c38d8c2b30a221fa059c04d2ece02ca0c1c47f2a3102ce026804902be05dc07a86a514f2337c240888510fe480421e89e10a1e0dec6fd94b5016659ac4ff40b3942e05dc38294092a322a34be38a6c809b00bc07a854107fd01260598049117a01320a7c48d31bd02ce45d8049965202cc024848102ee03d42a086a50e3621fc900843d029e127c871414f83962bfa024c1771652466407a85411456012451f40b3965205dc07a85410256053c515804999be21fc90093cd04120124059414f965212040bb80f50d4a053c38d887f24024f3421e852f1856072c630414f81ea15041b8812a81bb0d1c06e40f5966627bc0a782ad02ee1a9410a80f50e3221fc87f81830a361724bf08b1d23922bfa0c1c17703062ca449d8afe830705dc352824d03062c72126c17732d2226c21091ed1681060ebda8b2881eb2ccc10a89ef029e0ab407a944902ee186c2ec85df27b665a443f8c1b071a1cda07ac1770c362ccc10a80f50a46146c17640f582ee186c599821513de053c156824d2fc25c04b87818315ca0a3407a8c1b1daa2d92126c1770c2e186c599821513de079c17682e1049a34bc22d82fd189a2e346e7811f1a0d09360bb86170bb2177c9ed843310fe334c39b82fd04990bb60bb8c87086631b2170c177071a2bfc219845b189908560bb89ef03ce00544f78215025d0ab60f382ad0a361724bf0970f07aa11f41c482e1042a1572170c1770d4a4f6c43f90ff05c232d44cd8be885c305dc35f91c9241250f45e882b911790ab60bb8b2903ce0ab460784332f6a4f6c5e88be910fe139c87f85bd23d23022156c1771652079c5a493db08665ed41c786c110fe2bfc58e90ff09ce25fa0a7c9ef09ba13543a9822b09b24d8c0e5979702ee24dc58e814f17ba3134615863b15b1053e5e8814f18110a563b0809c849b02746154209917a0ab20fcc14b03f247ec0e581d51bc25f2406ac56501aa3b720a5c1f923f6072c0ea81d3292637840d8814b175a294a0fccf1b0cd227a49da81f58dea3ce20e4c4eb03e90606aa8917908b105560ab92b0829f18ec5fa413987524dd2098c243071a09fa08dd4932bce1b4cbd14103b04606ca04dcb2d01362cfa059c0b3152903ae0818e0e819b399c0c040bb80764262023c555005d010e37a8031a93e4262005d18f06ce135a000d0bb0002002c02180311ef6093484c86f31f2d010e84c86f30dea3e5c20a847a8063002c0238901006242ec72f8f7b1e3a3b7c7ca80cd0086038409b9313213212cc37a8f90808f002c85d8047068e1b3c6d490990dd62412023c29504b60f3a018d0bb0016426472f8da90fe200c403d8eab03920a540d8814f295100c6005909921761bcc7cb8da90fe21bac0a78c5f0262375c18d8f73061a3e342d4859713d9002e00083a9203100067cd90bb0002405c0678e7d213200c400586f520fa1bcc841824d02364202005c04500863fd40aa8f368003405c7cd90bb2132000479b81f90272010c84c80cf00160824176400b9cfa3f34122800a80033e6c84c8e7d1bea033c35982d12176082405d8fcd03f2000477a80eb05c61bd483e814700163dfc0238ff520f213246d74001819e0b4409f8001001502ee85d8f9b2132082435982e1017607e4176c2ed1dea04fc73e80cf0015082612686f3210507e637986f52106105483e40bb9bea011c02290791fea132419181f92a96168c6dd400b80620b4405d87710f1e002c3dd8ef504120bb47e643b78eb642641db81a700290ff63ad9075207e0eac7dc81eb03da229c27143b78eb6438a132c05514c9095e2a0826507fa0edc12b8491099e156c9c6899081b71b2406d44078d3a5f921f1c6131e0637920c6c12b2125062ea34831282f30e6c334405580aa06341f1818b02f2101c2198a44880f01540c683e3031605e439993db086621fc504920121fe37a41c7879b0d8246d450f89f50bca6434b4c41798c4a)) (q (ReplayFast.packedGroup 6 0x20344fd86a7056615ccaa186bd0769007e27280db003e27cc6e780f180aa279200fc0cf0daa036c27280f1291e21fc8a488850f9a06a4445876b110e20bc3fc861305661a9c454810726824b140af85e70bde007c4f480c502ce4e044ef41678c2653942ba844508920a940b5410789ca523c44287cd110e20bc30982b30d4e0e24ae389e12d9e5c1c1d285ad1ca2081408389df07c60f246f8858913d5041e1c4866913d2139428e97f12956279409c89e281e3132427280f1076e27a2078c0db0566139435383530782375444889f31b9e60bc4f080f113c903761c685350ae5036e06780db01ba276435a800e81bb170c06dc0cf09ca32b443f914901ba059c2f389d9020e0e2440b80da81bb1394656887f21fe276406783530d6a0e04083909907121d4cbb580dd236e47a4303416789ca32b443f9149110e20bc309816701b619c435186a506b2276413383810e5a296a0b3c0cf07122764083c7110d6a0e041a28b6681b7036c4ec89e909ca32b44428809019e0e049f780ff282e278a06dc0cf13b21ad44f240cf89ca171406d89db07160ae4170871b089a4cfc442887f02be1f340bc84f7003e27a44ec8045a29248a4134826b0bce177c9e9885f0fca1f4415c838b0e0a0cf489e80c5069a51540d483ad019e038c12281670f4a1ea43d387910f721f14083820b054e060c245946924260114187417985c20d4c0ed817913d1076e06d81db13b105ae209816a83b7276c27285c501b60e2c9e987e505724cfc38d887f229248a413385df0bde0e6c2a088850f9a221c3fc833d227a0d34a2a83ad03b6081415091af084e5cfc4ef442781fe057c04a812b03650e6e272871b110a1f3444387f913f60cf489e834d28aa0eb406780e3040a0a84a3291af089228da170c5cb13b503c6078911481b7276c2e284e52f7227cc06d838b09ca17141a9871b10fe452491482670bce16e41c0839b20fe109c095920305420b822dcc7530815036e2e285cb09ca0e0484c93d310be0ae41c586b306a64cfc0af85b90d920e5c00b840f0b5a35fc06d89e08b9713942e297b913e5171e27286a51c29171627286a513c5170e1db84e48b83139402a976a843f087c19f4241843e09021fec3892f91089e326822681e7193407940698c9a01a2059c64d0165035632680d480930ff402443b7876e01222dfc6e3009115963268564807300e40244217842e012215ac2b500910dd61ba804885df0bbc024409181220122260c4c1009116f6a188048801f003c02443f58c9a0fd20a0c64d02810096326802480ff01fc02445b79b2e01222dac8d300910de61bc8048853b0a74024435f86be01220bdc17b009106760ce8048856f0adc02445b3939a0122188c3110091083e107804883930724024455f8c9a157a2d7c8010091065e0cb8048806f00dc02445ab8f9e012224dc49b0091100e20180488b53644402440ed81da0122093c1270091169e7c480488b4b33bc02445a39d2201222cfc8c30091117622e80488b3333040244597993e01222c9cc910091164652580488b1b2424024458b917e0122232c465009107360e680488b0f60fc02441bf837e01222c2d64b00910b3e1678048847b08f40244231846201222b6cb7d0091157693080488ab7228c024454f8b8a01222a2c89f00910fa61f4804880cf019c024453d9a760122287c8a7009113a66cf804889cf61fc02444e38fd2012226ed6e50091135e3c2804889ab618402444d39b020122264d625009112ce6bb8048896335c402443d387a60122253d5270091128e92f8048893f1934a00447ba46a0122239d2cd009111562c28048884f47ec02443ffa202012219fc33f00910f7e919804887ab483c02443cf8b7e01221dcc5cb00910ea6326849e874f170c02443978ea201221cac75b00910e4e32e80488723196c024438f8cb201221bfc64300910dbe311804886d3188402443678c3a01221abc5d500910cc62e9804885570aac02442a985520122195c65f00910c6e3338048861b2cfc0088b2c85e359b408942cd8a5e0caa14acb1716125ed459141d7965e2c2c26d8b188227044ccb4816d013a075c799923f03920e24166888510fe222c3e690ff0ed60a545588ac90d4e0ee2166d3a706fd0a5614a99052a0e5ea43b285c724290a5655f982f156d044e0eb875b0575027691f839702020e4c13b86c1071209c40eb816d0ada64dc9c8809d03c20f0c15786910d3a049419e8113045e5d0424d83cd1bda0eca089c54303c214d4c178e73112a225c08988030ed254341f28d9f0aa2134c26c854483af48fcb36837b01e6075c0b68049059a18d41c983892e6a0a5413b83c3079a54bc158833d112239cc41183712722044c092869d144e0ecca2382c6852b0dc4309863505e22a6455e8ab50d4e357c8ef91ed052a2aea178d50b2a5e1a9c4488a9d0ece4fd2166c0f307260e240248101159205b4b368ab10d4e523c8fc837b110a076c84c87cd093e153cc27834c852b2adc1668ac2844f089c14a82eb80aa139214ac0f313e5089e07989f301e6089c12bc9f30a722792113c9e713ca14cc29e89e931fa2782079d767044e0a8402480f309ca0bc44f040f381e613742278069072a089c150804909ca27a44ef89e71b1a36144f282571f8d089e22780692ece01241bd84e513be279c65688870ff2) (q (ReplayFast.packedGroup 6 0x49611183c281670494059825115e102ce264801f05ca2b84079802f04ae13dc0818ae30d4a6364442887f0f9a452457480b30f2a2ad4572838b2e2a088c22680451539095e211981b10fe4804571824515d25d7c57341678d22059c2844251803e0bc400f825103ce095c08f8ae484af0944081812515c65ed45734251805e0e3412840998d4a1afc23f853301310946128802f024a05d43ef990311062242128c25715ca0944574852f0a6a007c571825904c6226c570426398d6449c6424259824a0eec017425784ae14cc5744257824a2b8c35f98d10e71094655a802f024a108cbdc424fb2d200ba125c933003d091619984c884570e9c365840e844f0b3c2cb422584f2164a03ec39d01d201f2108c0e9073a42c2106cde9005d082e305827304de258a101c3470d6629a40fac347057a003c237859924cd07c629e836083db603400f41db8d661c441a38dbb1271061630685fb300a06120e9c1eb03da0de425a850f05520c6a0bcd6b72b821452081c179020506deaed868529ad040e0818569003d040e36180230a36040c0e9801f02de07446f080bd036e06cc03583810495040e00f81d30a3605bc08197f707020d72081c01f2e1e1a3c388851b0ab21a1c22b86c303a605bc289860d0d3a073c196820304220f74147810283a7172400f41a98ece159c9ed8b06832f18dcb6786550bba16b4c918466832b08ac00f41838a4638da0adc6130af214b4c2f41378f2a2c1a08dcf5b2b2639e2069c16f003d03269ed83c480ff0dbc253400583620014181407da15a036c00f81d901a61b3406481a7034a078c84c807d03e2133c340811b288a62e4095807f075204dc26a823104be38aa09bc369049e0dcc19f407faf92524caf385f3049d01f606d801f03b242b40d381a501a601f4be48565099101f606d801f03b2034c46a804300fe42b406481a7034242640d284ab075242047ae8ef51e6e39f409b941100fa51a499884f704b20cbc128812b047a0c1c7ab40d98b4e1692064c55301b101fe00f80db215a069403f803b03b20324be480d509910326856854101b6079403f84ed111e06940d0803b0086056c25590811eba3bd479b8e7d019204dca08807d0a1e4cc4a348259065e094427b852d0a5e0c1c095823117a901fea128681099e150485680db106e04ac0d381a5003e07640f181e504c6046cc5c8183082e52e49298541075201fa0c1c00500ed046e267841b0a1e046c1d4417983ce007a04fc4af013d05aeb36801e82cf05c4b51414faece007a08ac389247e1392083c2f1003d03c6138968f003d03b60b7812a80831edc02040db83a6007a067c2e5003d0326012909880d318d4a2f865280ab184cb67885f0ece15e4c6c8b0680730f3c9d6401f81da007c0648384803f032401c85c700d213941db89e9003e045444288090f9a01545178a0314c62cb4067871308aa019c1e4820531de51545388a1b0d9a0b1406d405589ca01a41db89e90072171c02a89e525a6279a067c0c90072083459640c980d21322048c9d10fa21d9c9d3406980d203b40798a630abe42641bd80ec80d3139403480910d4e358c35f80f0812300e44ec4069844e03b201cc0ed06ee424c076902309ca0324076809100d21acc1bb9099022a015453180250d9a0d5443f8b2d0902057c01c9201044a13fa034c2bf0d661b4c07980691b360ada064c0910b82102a048c4e5012203b41bb90990aa60052048c0cf01920b4400f84e513d202445118a250ace20cc04681151442221443f86a510124804a0b956f109a015e217805681230ddc84c812b00d2009404893c7032a063c0fa85a0819f146c28e80ce81db007c01740c981da03240d3818f03424264083802104d9041e07680c9034e42642a9812a81db007c28e852313d25084b53806980d2065a064c381213203243a980cf8256007c811802e8193007c06490230a36288c1be8a2e8193139400a9420803f007c067810709ca1704bb5832913c9007e06780c9020e007c2728b2d071a17045838a650d4a1afcbd883b6819f032406789f281b7139408a8a6310fe1204900843d13c203b406d820d0b2221b206dc0ed09ca2ecc2c28547151609bcc7d84b31485033e08380c9003e033c27280db00aa0c52064c01f13ce041c3a989e9019e1b5418084e5029e032415e8ccf08fa059c4f094ef0c2e184c26b89ea82cf11f416884e502761f7c2b388110c92571c1c4844b110a21fc4049201255a13f44ef85ef084a0b041ac89e313ca19c41d840c989ca041c3a989e9019e053c2b3885f10661ffc45288a913b24e9c43f920102ce2784064839682cf041c27280cf029e04ec3ef93a710fe480436a95c707124b142f782f8829f1d4c4f484e50daa14b44f095c7071205ac45288a913b21a9c1598dd5274e4cfc3f2885f110e21fc27d80c50ff24524962839704ce179c0a7816713bd05ae3a989e9199e14b44f086490a561c3c27289e5091e12444f18081029e1cac4ef98fb13d5041e84c838113b2007c08380cf0daa13940b589e70e0a1a9c15989e5090e0f54c0d88850f864d8c4f6416b803e279c08384e5276a0e2428189e925ee2784241852d02761f7c1ac89e30bbe3b12083c4e5003e041c4f985c30c6a22b435f826513e6139408385c3071a248c1758256820f033c00f840b13e6036e4f484e5071a) (ReplayFast.packedGroup 6 0xc00b8087165a10ac034981b10fe480444287cd110e20bc3098b7b13262f841a680b916125b3c6bf852d02b607fc15282a30a0210543ba40b980d2606c44287cd010e005c5bd8be128aa08140018b2d002233dc0f3996b19f60284a14811f19d902d63098b131c262cda043c069303621fc87f801508c2000cb4591c9016a024c5a8982f31e2152c5f184eb010d02d6c0d887f229243fc31b84610c26024c9a68b5123da60bcc7886770d76017401a8b2716463bbc0af81e702ee13ac43281291e7e1a1c34a869d2c7a06cc482826080d30bc400a86130cde01a4a7786a5002e02d41c08b09213202e405991df162502e6351890305fa057c10483c71d2d02d635386a5154101a63528003160d0056001801500d202d400b8003002a2cb4309981b10fe43fcb458093236e47b435f8b27162a226c55e40b58006005457b409385e21082034c6a5160d00d61c6835a802b01a401a8015010f079c1df401583ce0054036c16d06f605c4b3696a3036901a601a806903ce07541a040698006108431a803503ce184c036944900d20a8402e891b04ce480c8d78381040a2a7c353948f05664d1c442815f0f9a64f40c14069a89210840f3805d023e18d4309891b15ea3bbc35f99410ac2072c417806880db18d46c280b30c6a357c01a81e700da047c57a406d8542184c38e887f084243fc8f4820d0c6a357c0f3858315762c6c11683bf08be12d201ac03500bb0bc40174035802e184c1a9803500aa0174bce806d154e2cdc353934f23da2afc44d8b3080db2c5c1948b3680bb015401a805d002e0ea41a9821080bb005c1d488a103d2017436d8129001a133c2c783f100da017e4478cc880bb184c38e887f22924804442880d002e0ea40f48003156201745908293168a21342f792c5061a2c4c09c996b050640fa02ec7050d4e0acc3f68b2080ab005c00d4035802e2c0c4068af8802f0b9400b803506662be201ac017000600d41228b22806b005c02f803530360ccc38b4035910e015405980ab0069015641788030ff210ac31b80170c26203cb1484490b5a0f2403d824508d20f94bb88b3100ba261459740358666017c00b80350c5e222c3b5887f2292480444287cd01e601540a28abf21e60e640948b090c025bc40af80db03b23e840d380d480ab005c58b80170c260b9a01ac245154d005e02f861300aa18dc6568887110a21fc401882f0f9a4804b6782a5002e14b4baf843d03fe10ac280867d03ba0eac2358119010e00d416b88c4802f000c02f80930166005c65680550c5e02ac2a08f1101721b4c0798613110e221443f888b105e1f348a4876b2d9e0a845528145016a2af205cc0b900062c5205cc055000604da02ac0b900aa0b940018af72936184c38e887f2402037c2f28d8481bf21348828ca48173015402f861305ca03cc6c285e70c62077c01783fd3295015604980b300be03cc00b862f0156150478882e50c260a8402a86d3153e5234442887f11161f348a4876b028a2adc05ad0f307323d4409480b90c06191419c88d70531015602f80f305ca000c57b802f15ea2a7ca4d84870d4e0acc09d8af3097e1f7c09c93ba802f02d41508017012602cc172870f000602ac3178f3900aa3a040f2946707ea35e475f40b585ca000c05a949b212902d600b80930166017c04bc6c90156480c76e826f04e65f247939195038a63ca00bd0990c26136437a871d11121da42a68e5d002e03cc3098003213200bc37a80930166017c17282a100aa36140558a9f0bce652c1c484532926494c3498d7c81270b942a08443000604ac0c68f110a82437c4c8949b033e068c2558f0911de15ec7a282db1da651b202fc38100060b9484c8753031a02ac22186130e3a21fc8a480f31d02017c75f80d5005e0bf431780ab07021c3c6bc8f8330b20b5413388c9040a02f491483c900de08840038ccf1581000e309816f0206000c359809704460b94bc788b70126005c059871d110e20bc1c083bd2dce4264848908503ae1b2401086ff07a20174237965f2cb22c3204bc0030206006e1c081e88007040c00180f30249000e081800303d20ea40b784f700360a9487181af035a3c6200dd03f04f60a2c6c287110c62183c21d8e2080074e04059861305ca1c74443882f005e07e40018d8504a2612c31890f308a5000e0818f110c264e04059871d110e20bc43f9149110a1f343fc82e502de13dc15082a50546000cca7922d29260bb40d38b7f0d4e55343f585ad0676391c102801b2cae1a1c347840e80075cbc1c48399016a0d641ad85e70bde09ac32784450892025c209807b28ca1dfc06f800301c6039c3b9813502223a840e78ed683f34264010909303f20a849749583034a071cac78e8083f31b24172901904a20e240fc42518c261c746c2887f0bce077c8a492c5005d07e60b781f9245a1d2c0d281e507e90656cb48046828b1a9c01796ff003904961d482ba819f0404063c0cf045e031c00b801f05ca04941d984db058d04961d9995103c1033e06380170329031e28b80cf018e08bc00f8399292624bc12840c7824a033c0638251045d031ebe88021003e05bcbf08f5920963c440d781ad034e031c73b81452b023e12092c33b024a007c12b839904ed095e00f82772f921804c068f5102563c448494125845e0cf400f82e5024a094609583a321bd)))) (q (q (ReplayFast.packedGroup 6 0x115403383d9128a045c04f402d91420a0c049802c813f000403383df016e167c0558283012705a40d84089886200041b4837f0ab65d1c055818080db0f7c25880fd01d501a6000817b072a04bc00f40518126007a00bc6f5002d00f609e869e803702fc06180af016235d423b4017a1c600f4021815d0002006c37b85b30636438c0bd915106c6400c204825f256214f400b86e50b6e04ac8748051035a13dc004825f00d20a0c1808fb31b260224191830b00da3c3c09f81f31fc502267d98d93107e3c3c7a4959d01c21e7c2088e6928ca3d52036cf631e0a5284746406986a2076c00f4051800238ec02181b102fe0a7201ec1af2131006e00b800102ba1bdc18d853d04be0024871819902f616dc8a880ed2562033487340178dca00040ae841d09ea16ac177976e80130004264400580020dec078800509920e540e985bf056a007c0b6921502ce06d2002c14f000203c4146801f242a006c004923f039259b40b6827106f60dd400b82e9000a37840e88d3f007a096c10740178d3a014410780172ea60ee410a40518d221a240e4827106f60dd41b7871307260e3c1548d792ea623540c4400986f60724b3680090552284c08289c3004b04ac84f401b81e2007c90a966d06f6006c0048a13040d006e000801f039205b41b780f1242a1a44b3681cd28b63784344828d03a209c41bd8375254a162c00bc12b00d9005627883788003000400f400d887639c2001c6b13171000600680510006000413f80892cda0e0406780a72df1000600680150006027c000966d06e265a414b80b30292040c099848116b2050c193802506d9000604f80030786006c000800d00a200540018017071a02b41d4823f207e1afc8db889300d22d6405982fd093a21a424f82dd09ea4f5414d4069801a000c11f86bf236e2254417800100a20ea481f836b270202cc30a984b043201a42d698a51a4a26cc4349002815b0e3408180b905e602d435f91b7112a4a6c44983810c2a08642d693ad015a500c16e820527a2103205cc38d017251240598b59076502e608184b71c3202d60598903014f05a411a40178c6a090c1b2810308fe0bfc00b853916b222440598823120651240af96d1075d006e2c1800d0006027c028801b052d027e0068051002a000c05a9969013e040c121813103d23c5c214823e813f000c1e68015001a000c117809f014e3b541d940a7849e02d204fc0a7002a02d4cb4800100a2000c05c83af032a63c444c876b075a04a419d84eb013e289a05cc4810d5a18d41c682b30cfe1af41e2812903c213acb1e853b284a1a04130833b1add029e00a8481016a65a4356800d00a2000c053824302623b54159867f047e1af409483210521029e00a8003289202cc5ac80a6816b02d4006801500060a6c081840d0172045422d80b31c322d6429d83db004a095205cc29b03ce10fc76a811f07b502d631a95c300030004044c00d00a20054001805d020208bc1e181e71daa02d2000c00d00a2000c08086350002224c02e8555045e46d435f80b880030034001822f00020e0400a8003020602e41e68b5901660d1c29180888173079c00180b5823e0eca000c00d0006000411780a78b060eca000d66d05420034028801500060e0402e822f04ee0e740f382dd000242ec06b80a7069e0972056c49d020603ea034c2370206059200bc2ff257e0d92006c003001a0144080400d802a01741c6854100d2000c006852531d2224441180510752225494d8017012f5d7c1e640178a8214941c681651296015405985dd00660db41c082fd01861aa491d825527a23aa41028de6801b01442a08097001a069c0f4400d80ba01442a083a9002a000c00b80ad001a3322056c3b31daa14fa00bc051002d025ebc5806900a215041d482ac80d30054001816f00d2445482a83b280d3000c0f0805d071a14d48fe80691129021e9c080b280d314d49c080f90165015624087c880a3017400a800301e6031cbc7805500d2014404383cd01ae18441fd408780a201540348637000603cc063978f05ca005415282a3079a110424283a301ae5d7c21585ff0ac6184441384df09c20394401876304d64024235405180aa01a431b800301e6031c05580152f1e0b9422182fd007e0f64447808705420a9415183cd088212141d1975f085601442ff882724020ecc26c84df09c2200c418809722421dbc23585491d3649a405683ab033634fc08d4087878618dc07980c72f1e149c17286ad05660f341d184812ebe10ac1fd88271052176c401882f11121ecc2338655032e1654064406980060914117405580060b940f040338bca17bc159838d0d060d62012c8a102da4e4436684eb0595005e2a081e8802b0b1c001c003002a01a4c0d887f21fe00ccb368087002e2c1c21098f0802f0054034981b10fe43fc04391c92d1600cc443882f002e000c309893b00aa079c05a80250172047c5f140b987020d1c70b8235016610b4c2540b5881600ca02ac0550065021e0198017010e157c2054087802e2c4a019c087002e2c4c05c83010006005c0438b2d00d2606c43f9201110e20bc3fc80150abe5bc40af80b50c261674240842b03ce050426c840101fe060c059984b328a0b0c15282a300f600cc76683cb039e3d2205cc017010e000c00a80b90abe03540f3834081ab02d459640b9802a) (q (ReplayFast.packedGroup 6 0x2e4016836900e602ac0c0855a805b00041bf806708aa16bc1eb8285114216442cf810b005902e6000836900720dfc26e83df0b76132c2d74009800201c4039803906fe0564447814d01d6137400485ae810b01cc038888f003d00ae05d810901d64e146c6802a80fb10ec0f64075b14a007a021c001057a0d1c933849b04160e041ba917311aa080a013c1030179004e1f284e88017079c00581c70256004c00083df01e5004e0d390948017079c0958013000a063c0d2800103ca078c00583df0ab613540e195511c5601f419780668017004c005800503ce03a407990ae8017079c007800106d206840c781a5007207940f18e1d02520764005838f0b7635e2005c6cd0a1e009c03a854f06920cbc9618cbf00160f9c2db40278a1e235406c84ce802700040d381a503ce07940f1850f0026165c00080270ab613542d18e2b0d961512013c0390b7600041b4800f071e35e2009c00103c6079428781a7034a165c0f3800107be03c4007818f03b2078c0f2850f007216ec00281a1034e0694009822703b2000403a83d907a611d40138081137a4e3c4224027804e048c10e919301d23c047b090571fae36dc7fd40138086004c20f87f103de125a018c50701ea02e2009c013031e069420f800106f2056491c80390dd61b8401085bb010a284c6dd8cdb01de0fcc01840ef807200042dd8391071e35e403481d8810b056437086eb00020de401c85bb0d3e004c0c781a524720e441c78021064a0c5c18c81d9067e35e400080318b4604aa009c41f04be00041bc8159247200e437586e1010a00c42dd869f296e004c17480ef059202dc1f587d907da16a2009c2df0ce60b8c2de85a913920fb400940ef883e097c0008391071e056434f94b70592138c46f83ed0101021620f800106f2056491c808510ca0ba2042c41f00020de40ac923907220e3c01c86e10b76134426682df01de06f41f78085037100c60008379004203c486f400f807200c40078cc880db0e341c580610a6202fa004c00900d9006e004801a823700245e7407d801201f208cc0090619045e00481908137002404d411580120c52088c00929a504260048b2c820b0024256410380121262080c00908a103f600481f68023002400840f98012147a07bc0090ad503d600482d881e7002446340e9801203a2065c009019503c600489c281db0024a1540eb80124efa073c00930cd0396004852081c700245f040e18012311a06fc0091641036e0048b8481ab00245ea40cf80122c0a066c009185d0326004839e818f00241d040bf80122fb205ec009172102ee0048100817300240d540b580122dc2057c00916b902b60048c5c814f002468b409f80122cfa049c009173501be0048d5280cb00245bd4041801230ea015c00919d9008e0048b12801f0024011802b000a270c00780648057008c871800109da00ec277812b01560b3c015402381760024000801f02de003c0189151002e07c4287815102ae613406d81090a6d003e018801f00021b3c007816f116e15c40378041002e07c42878151309a0cd405e80230b310106000804080df00048a88041b01a467c497853d2c7e0cfa007d0e3001e4544035806f000200ec09580a9055600ae76e819c801f00c400f8001001e13b401d84ef11aa1314287830524ce094c7cc400fa1c600ac00489c30d9e438c000809300e205740a8815720ee003c1dc87dc801f0024000800f13860c040188fbb00820eac737903f05060cda049c50f0a7a04ac27a8369083a1162034c00907390196004824880b30f241e89483016500f623e991723ca16b444293eb29ad00d6360803d069a0a1c3e585e70bd643fc8a487790e7a13e401a403d8d8200f4a368539090e054cbba889131f100f619e86c100b20c4c3e880f509f2296201cc009000200f411780651662041cbce802f00d22a9c59b8381007213045978eb3157d01a60048b37269e15cc6e78abf162e226c24683a72a7605bc43596632cae1ba429e4065803e002459b86bd045e0004178805d2f3a64ec7b891e9165e09342c28aa680970004014801e808f0dbc1bf847307fe143c1af403d8096011c000822f007a01a431c80652f5101a65918b090866634c57c86bd00cb11ec598404b80ba007a023c03d052a08ba01ec009166d00de30d954727790066000801f003200a60b780368033007c034800106fe005c0028089025600f41b781bf09ea513c0ab804708aa019c11996f52bda006401485b1286a161a023c069007a00041bf836f037e513c00f8089025602cc00280172ede0004004804700960e742d8404b801e086c0fd83d1093a252c07d403d80ca01a400f8089025600140048047051241fc0008065050a019c034828904fa007c450836f000a00240238089025602cc8a894a706fe005c1ce800f043600f4049804b02aa08a4304847081270a5c4a58132807b1b3c095837f07fe38ec19584f5289e183c3768157087255dc3ec803c80cb01a400f808902560014000800906fe005c1b788a1008e024c20c83f3094642b423886e90dbe0e7430484390fb21a7c07b80652d2d024e09580932ede454400b84f5289e055c0dd957707020a0c05395cb013e0e9c201409f82d2228404f8402814f42947ea8246813f10141ce90ac8127115403383b9275a107408b828307f10226000823d0112) (ReplayFast.packedGroup 6 0x1b4352921c8013124c24a936502e6147405181b28007002400180bb0072008c9ed888510121a94007801131de016404f40118006037a007c001017600e49ed888510121a9400e40098002000c00380bb0072008c9ed888510121a94007802502120024bb08011013e007622a83c931de037a004c0010046000c084801f0012039c05d803927b6221440486a509b2022425080b307920f446c68455014d002605d8047019d000e0008107004e00740848007001e008c05d86a527b622144048025090200fc02387cd0232115403383c9040a128426c80030676391c00480cc807f1acc1a39761141a1364b8b93e0804f000405d8023003a04240238007004a003c1b7801f0252010c01380b508aa1ac401f94b306fe22840a58e49053d0076003800f003e004eb31816f08f1003e00f8001001e02ec01c80230d4a4f6c44288091026007405f84db08fe505cc7783c908aa2b0498a80b300820b44a0980132f1e0412009c001097a12ec00980f68083004402c8108803b008c007801d0226000405d803927b622143e6880910fe1a9438280cb00822f7423f98ef015e3b841e484550159010600080bb0072036c07094550716113499f8205008a019c00880a6803b008c00780df01762f74363816b0002001c01c80bb27b6221440486a531de0f2422a941701fe11fc16888890ed221fc90080ad262a381c05982af003a00e408480ed109a55c40468056803b000438880210a3a10d417d845d2d720a02007c007001e042400e801f0012136437a803b0046000423d80bb0e0a1a949ed8481110a202425084a5079203fc263845500822b0403780a1275630840814041800202ec00898fb0f5e02cc05b83de803b041c05d8039001e0424067852d008e038c00e8040808f130c01c401d8176206c011400f8002001c36684f70042123400f816f2f36629430f980d016617e43068107001e11541198116801f02ec9fa887f229222143e6811b0072003c06a80cd016a018422680452735003e05d93f511161dac44287cd110e1fe430d811b22820254007973701c6010400e8064801f02b4560801d0125002e30d8518800f003c00f80010052000401c800b000a007c003804b001e011c1bf855d00a6022405993f5110e21fc42490ff00b63aa42d683a7150a00bc593405b80020144166807f0019011e000837f0aba4f540288047059a0d2c00683a70e01014e00f90990076438c029812a8097003c0038039001600bc000800b06fe001c002955d160e4f6c43f90ff23d2012c27483e92bda1574059812b21920f4462590a11581012e4a68bf2800f003c00380010072002c84c803b06fe042400f808901663634025855d014d012e3e9887f240263ec07c40078002001c023400b8016012c156400b803e002c26c805380020da401c800f09ce0ffc1ab805e8017012c05d8039001e002c029852f0799014e00090ed09de011a005c00b076500b605d83af05fe12a403c400b81760144000804b001e00b4059843106fe02ec01c85330d7e002c39c88931122204c88b8053090e12e41f2847080a700040998e3b0966099c13892c505fd00b60258039017600d4446800b026600b417f8ed5160d00b602580048017002c00780011c760e04023802d069e385c0938f988017007c007804b001602ec01c846100b601ac85a81c1038a071c7b590ef1e963b3c299985b00a62592035c0bb07120e3449382fe80b714bc877404b8096003a01ac051017500ae000838104160dd2012c001004a1bcc198835707260e0400f888f2b210096000802502120ee4008809e804b0004012802b072a1bcc1d383b9072616b4002838108de385c02d8b0727b6221c43f801f253643fc0fa8035129a2b0202dc3811c2e11bc00280fb05a60bfc31c86bd071a46d444a929b160e00d600091970d5202cc055985907ce16dc10283c90afd0096000802b0de60e4c1c08025295a5644005801e804b00041c08395007214bc012402f80a20b32015c00107720e9c0158395007214bc0028437005e04b456c8033071a0154052402f80020e5401c83a7077200ac002843701ca00d4002802e806b00042d68395007214bc91188951092166c44891172536224c35e83b9074e14a41c683c3263e0acc0b1816101ae517c33d8ce90d5615f4244803500b500ae0288005079a0036593800d23d23dc42ef889117123c4c625400d8d7a18e49a68f71283d0026000800700fa1b34006802b099e0fc4035850f00ee002476182db08aa026a015c00d005601ae0f2801e80570004006857b07be1b34c4694fb08aa001c03e850f00ee3b0c04d400d80fa02e400080070256119400483b90a1e57dc05484d4801300042ad83f1000e0b3c11840078012001c21d9763301a5f2c00681211996032483d400780020024039802b016601ac0ac814d00e2001c1dc8002800f55440038dc080e300042b681a509a901ae0048039005602cc00083690d9a0dfc2ad83df0b760474236808b11e609d40fe820110c601a4074823a805700e4221812b010a2642004c07100e600e400480b300d602f4447802a817b0024035812b0173264401c406b800201cc388843b003e6294343869d0d1e103c1d392e70b5100b61a7810f07020bd2004c00100d60dfc1b4843100121c44bc7851d2d66134c140806703090026000800900e2))) (q (ReplayFast.packedGroup 6 0x1ad41a382bd004a283417b88d724ce031c5d64013801a00460058007000a0304008801f000216141c086cd1142163c37a976f1c2e0fda008c0010b0a02ac26a95510ab5003600580050d9a092c0058005000e009400697610076003e27784ed00560d0c03b400d858e00e40188003001600b4006982f1122208c04b400d8002000c01c816504aa018c91d86a90b0a030a005c003001e0e34007800d00160f341e18039000614bc163803300a9003e00080390016003417f8003001e002c01a400f8a5e0c7c18e8309000a1c9c414802d08f62b6403c86bd00aa1ab49e698a904710036005801f000a12ac0018007007213dc010848d00265e6c0b7980d314a00c40598425001a0c7c21f83af0d820cf415885350c7a01147ad897b1ce620140a3985a801b000c01c850b001a0db40a485350d8237a4402945f0fea547a006c0030072003444a8893112222643fc880324ea445c3b5931f06b2177c2f3826b001e14d4350400f800a12ac001803904aa0314360818a801b00040018039305e47a412a8213067a090419f400b803e001c00286cd000600e4006800f091a004cbcd98a5016642849fa88871006002c55b400f801a000c01c838d101a003c0088b6b0a6a60bc0d48890802300040018039101a001423d8b8b0d7a18e4c698b06801f00040018039001a20341c680051baa037444891e9001e11ec593400f901a2bda006c0030072003c017800d01fa309431e81a9112201448ff400d8002003c01c8003005e2d5c002837f08f62b6400880b3086201442dd831100190046001805129d9003e000801f000e0014366800300721234009979b314a02cc9fa888710fe200c87f800b16aa2ea4048821f1299002e29a863d009e543426c83e52a250026001802f0071001600580050166000c01c93f510fe43fc004853300a24822004c00b000600e401780091629002e00280b30012000c01c800b05e6023c028894a801700140598009000600e4007800b160d003e0018009007215bc002812b0166136c7cf800f02ca0064875400f800600e4005c0511119001600280030842002c00f8011001203c40018039059a05d458387df27b6003c43f40118012002c07880030072150c8ff889310260ecc35f8011229e2c1cc5a8062802300041f284e90aa1003e87f943900b9002e000836901565e34218837f007216ec2ad83112aa100160028009810e041c005800927ea21fc87f8003160a250c021400b858e0026003802100124e04059800f0036002c04e801e8017001c010800900164e04059800f0036000c01c8f9f002201d4020401b800600e429986bf0d4a186c04c93bd02fa0abc1c4881312924ec2008c0010016000c0039381016600e40078f9f0a6600842498495003a02042c6801b00821aa4011400f800e0084221800f003a004435280231631004600380210886003c00e80d30012000c058802900220e0a007c00101a6001c00486cf0042009c0078454804f2c6406980090006009c0148075070500a601f8187071a099c1b2968d003d009e013800331fe21fc00f90ff2292640c02e40278072034c001945d070d008e1e8803c80370004249800b000e008400181b7003613a49ed887f21fe488c56c8d131b9e2e5a007c7110ae222dc9ec83e1003a2552004c001000e008400784930012008c00f9483005202cc00080470012003c249800b000e008400181b7004e13a401f942f006d004600084930d0e00841bf843b0032535c00895f508e1011e203800e80130004007868f0d0e002c00380210e22115400e811707b23664a2785910011003e00f8001020e012c023845507920d9c0058003314a63dc2bb80b3001e2e8444a88910ff2200c3b391e5008218f4967807b088d012e0018039020e332c01898a531ee1a9457d872f016500de00780370081011e0058003089e007cc5298f70166009c01f804123ca21fc87f804319621a6c5e54043a9b600e2020c3af07063b541b6403f80723e7cc17889511221fe43b3973723ca02c2013c003007200c4352872f15f5002e000800700421c440208cbb00160afc08888f50dce0892005c04100ea002a008c0010455002e3888041197600e4001800b0a6a14cc28880d1323d002e0008711008232ec359800b0d960cfc34f803f266d002e38880411976004401380b30d66000c383942f00161aa430c83d100860814023869f055e012c20784d9008a5c4c23f810c8097000400380030022009c0598711008232eca1786a90c320f44021820500420e4c70240478166001c010869129c60bec282819302f2372a021c2210b0200c47ec85568083010c00080410022009cae084930d1e02cc00380210c1a10ec231850d264606dc274800f218e002e01c80030016136c05880831961010e00080410022009cae080b30d66001c01090230086012c27485a9008e003c35483d1007a00c4853404b8002124c347800700421c440db804b074e0fcca6b944f08ae48dc00f404babea62f4a6b404780022b0401c800309d216a4007800b09b602c48508c408017000c56086c10072011400580c2808b24d401c4043a04601a4020c115000d00fe0008357294e3b0a013d52d0002147421a80070042124c10b80239bba5ad4a6b401d80020ee422a84932dea535a008c0010b09003e00180390a6a14cc2888c231966) (q (ReplayFast.packedGroup 2 0x41bc4005800613cc000800303d616d2001c1070006001c0084003803e003c002800b009a001c00680030072002458393db10fe43fcc178bcc80130024006400f800a002c0268007001a000c01c802f0201001e00586b3000a001c35a8347004a29a4506800e801b000400586b3000a001c006847b0026) (ReplayFast.packedGroup 0 0x10006126c0018001000a0054003801702f60b3c02440078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36869 : (runProg 6 (evenMask 217) (s36869,get4 s36869 0) p36869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h40 h46 h64 h78 h86 h87 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36869 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R Z7617 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z854 65),(R Z4950 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R Z6550 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3874,(R (R Z7738 u30 30) u111 111),(R u1 Z192 1)⟩,⟨(R u86 Z1108 86),(R Z5038 u15 15),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2089 57),Z5680,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),(R (R (R Z6842 u30 30) u40 40) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z450,(R (R Z4250 u23 23) u87 87),Z450,Z450⟩,⟨Z1341,(R (R Z5266 u23 23) u87 87),Z1341,Z1341⟩,⟨(R Z2319 u46 46),(R Z5788 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3103 124),(R Z7142 u111 111),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z640,(R Z4560 u106 106),Z640,Z640⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5384,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2585,Z6150,Z2585,Z2585⟩,⟨Z3376,(R Z7431 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R (R Z7654 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z926,(R (R Z4969 u15 15) u106 106),Z926,Z926⟩,⟨(R u68 Z1864 68),(R Z5532 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2782 117),Z6634,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3958,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1182,(R (R (R Z5198 u23 23) u87 87) u106 106),Z1182,Z1182⟩,⟨(R Z2157 u46 46),Z5704,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2946,(R (R Z6895 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z529,Z4364,Z529,Z529⟩,⟨Z1374,(R (R Z5284 u23 23) u87 87),Z1374,Z1374⟩,⟨Z2388,Z5816,Z2388,Z2388⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7197,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z4608,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5413,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2658,(R (R Z6272 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3441,(R Z7458 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R Z7679 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R Z5000 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z5553,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2834 117),Z6682,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4119 u15 15),(R (R (R Z7805 u40 40) u104 104) u111 111),(R Z333 u87 87)⟩,⟨(R u121 Z1270 121),(R (R Z5216 u23 23) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z5728,Z2217,Z2217⟩,⟨(R u57 Z3012 57),(R (R Z7000 u30 30) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4417,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),(R (R Z5303 u23 23) u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2454,Z5839,Z2454,Z2454⟩,⟨Z3246,(R (R Z7256 u30 30) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z734,Z4690,Z734,Z734⟩,⟨(R u65 Z1698 65),Z5447,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2694 124),Z6382,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3503,Z7501,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,(R (R Z7712 u40 40) u104 104),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R (R Z5019 u15 15) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,Z5583,Z1977,Z1977⟩,⟨Z2907,(R (R Z6787 u40 40) u104 104),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4221 u23 23) u87 87),(R (R (R Z7838 u40 40) u46 46) u104 104),(R u1 Z389 1)⟩,⟨Z1316,(R (R Z5247 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2255,Z5752,Z2255,Z2255⟩,⟨(R u124 Z3085 124),(R (R Z7076 u40 40) u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z618,(R Z4513 u106 106),Z618,Z618⟩,⟨Z1473,Z5355,Z1473,Z1473⟩,⟨(R Z2506 u104 104),Z5974,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3321,(R Z7367 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4926 u15 15) u23 23) u87 87),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1763 u106 106),(R Z5472 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2726 53),Z6486,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3613,(R (R Z7555 u40 40) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R (R (R Z7622 u40 40) u64 64) u104 104),(R u1 Z12 1)⟩,⟨(R Z885 u22 22),(R Z4955 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1818,Z5499,Z1818,Z1818⟩,⟨(R u117 Z2749 117),(R (R Z6578 u40 40) u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3878,(R (R Z7747 u30 30) u64 64),(R u65 Z212 65)⟩,⟨(R u86 Z1116 86),(R Z5045 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2100 57),Z5686,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),(R Z6859 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4288,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1349,(R (R (R Z5270 u23 23) u87 87) u106 106),Z1349,Z1349⟩,⟨Z2328,Z5794,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7159 u40 40) u46 46) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4573 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1553,Z5391,Z1553,Z1553⟩,⟨Z2609,Z6182,Z2609,Z2609⟩,⟨Z3385,(R Z7441 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7660,(R u65 Z32 65)⟩,⟨Z945,(R Z4973 u15 15),Z945,Z945⟩,⟨(R u53 Z1879 53),Z5536,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6654 u40 40) u104 104),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4055 u15 15) u23 23) u87 87),(R Z7775 u64 64),(R u78 Z269 78)⟩,⟨(R u86 Z1221 86),(R (R Z5202 u23 23) u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2162 u46 46),(R Z5715 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2954 57),(R (R Z6911 u40 40) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z538,Z4368,Z538,Z538⟩,⟨Z1379,(R (R Z5288 u23 23) u87 87),Z1379,Z1379⟩,⟨(R Z2395 u106 106),Z5821,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3205,(R Z7224 u111 111),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z695 78),Z4628,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1614 32),Z5420,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2663,(R Z6312 u30 30),Z2663,Z2663⟩,⟨Z3447,(R (R Z7468 u40 40) u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R Z7688 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R Z5004 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5559,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 Z2846 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4194 u23 23) u87 87),(R (R Z7814 u46 46) u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R (R Z5221 u23 23) u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z5733,Z2230,Z2230⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R (R Z7024 u40 40) u104 104) u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4473 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1429 124),(R (R Z5309 u23 23) u87 87),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5846,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨(R Z3261 u111 111),(R (R (R Z7282 u40 40) u64 64) u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z742,Z4705,Z742,Z742⟩,⟨Z1712,Z5453,Z1712,Z1712⟩,⟨(R u124 Z2701 124),Z6402,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3550,(R Z7518 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3832,(R (R (R Z7719 u40 40) u46 46) u104 104),(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),(R Z5023 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2000 u40 40),Z5657,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R Z2911 u104 104),(R Z6805 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4225 u23 23) u87 87),(R (R (R Z7842 u40 40) u64 64) u104 104),(R u1 Z404 1)⟩,⟨Z1325,(R (R Z5251 u23 23) u87 87),Z1325,Z1325⟩,⟨(R Z2268 u60 60),(R Z5757 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3090 124),(R Z7094 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z626 78),Z4524,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1485,Z5362,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6062 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3337,(R (R (R Z7387 u40 40) u64 64) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z793,(R (R (R Z4930 u15 15) u23 23) u87 87),Z793,Z793⟩,⟨Z1787,Z5477,Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R (R Z6510 u40 40) u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3619,Z7567,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R Z7640 u111 111),(R u1 Z18 1)⟩,⟨(R u86 Z895 86),(R Z4959 u15 15),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1833 4),Z5508,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),(R Z6598 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3882,(R (R (R Z7754 u30 30) u40 40) u104 104),(R u65 Z219 65)⟩,⟨(R u86 Z1120 86),(R Z5050 u15 15),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 Z2125 121),Z5691,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R (R (R Z6870 u40 40) u46 46) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4324,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1363,(R (R (R Z5275 u23 23) u87 87) u106 106),Z1363,Z1363⟩,⟨(R Z2344 u111 111),Z5801,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7165,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4586 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,Z5396,Z1566,Z1566⟩,⟨Z2618,(R (R Z6212 u40 40) u104 104),Z2618,Z2618⟩,⟨Z3415,(R Z7448 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R (R Z7667 u40 40) u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u87 87),(R Z4991 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1900 117),(R Z5542 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,(R (R (R Z6662 u40 40) u104 104) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),(R Z4088 u15 15),(R (R (R Z7786 u40 40) u64 64) u104 104),(R Z303 u15 15)⟩,⟨(R u57 Z1239 57),(R (R Z5207 u23 23) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2195,Z5719,Z2195,Z2195⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6964,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z544,(R Z4381 u106 106),Z544,Z544⟩,⟨Z1389,(R (R Z5293 u23 23) u87 87),Z1389,Z1389⟩,⟨Z2406,Z5826,Z2406,Z2406⟩,⟨Z3209,(R (R Z7242 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z699 78),Z4648,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5425,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2672,Z6330,Z2672,Z2672⟩,⟨Z3477,(R (R Z7477 u40 40) u104 104),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3800,(R (R Z7696 u30 30) u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R Z5010 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1967,Z5565,Z1967,Z1967⟩,⟨(R Z2881 u64 64),Z6733,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4210 u23 23) u87 87),(R (R (R Z7822 u40 40) u64 64) u104 104),(R u68 Z361 68)⟩,⟨Z1288,(R (R Z5226 u23 23) u87 87),Z1288,Z1288⟩,⟨(R Z2238 u111 111),Z5738,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3036 121),(R (R Z7035 u64 64) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4488,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1441 u96 96),Z5326,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2493,Z5855,Z2493,Z2493⟩,⟨(R u124 Z3295 124),(R (R Z7301 u40 40) u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z753 u111 111),Z4718,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1729,Z5460,Z1729,Z1729⟩,⟨(R u124 Z2707 124),(R (R Z6426 u40 40) u104 104),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3574,(R (R Z7527 u30 30) u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,(R (R Z7727 u46 46) u111 111),(R u68 Z171 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5028 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5662,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2918 57),(R Z6829 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4233 u23 23) u87 87),(R (R Z7852 u64 64) u111 111),(R u65 Z422 65)⟩,⟨Z1330,(R (R Z5257 u23 23) u87 87),Z1330,Z1330⟩,⟨(R u124 Z2285 124),(R Z5766 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3095 124),Z7123,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4537,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1498,Z5372,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6110,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,(R Z7410 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z811,(R (R (R Z4935 u15 15) u23 23) u87 87),Z811,Z811⟩,⟨Z1796,Z5482,Z1796,Z1796⟩,⟨(R u53 Z2736 53),(R Z6530 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3647,(R Z7585 u111 111),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R (R (R Z7646 u30 30) u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u86 Z903 86),(R Z4964 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1853 68),Z5525,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),Z6622,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3886,(R (R (R (R Z7758 u30 30) u40 40) u64 64) u104 104),(R Z250 u14 14)⟩,⟨(R u86 Z1125 86),(R (R Z5193 u23 23) u87 87),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2138,Z5698,Z2138,Z2138⟩,⟨(R u121 Z2942 121),(R Z6875 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z517,Z4344,Z517,Z517⟩,⟨Z1369,(R (R Z5279 u23 23) u87 87),Z1369,Z1369⟩,⟨Z2376,Z5807,Z2376,Z2376⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7182 u40 40) u104 104),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4596,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1598,Z5406,Z1598,Z1598⟩,⟨Z2634,Z6226,Z2634,Z2634⟩,⟨Z3422,(R (R Z7452 u30 30) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R (R (R Z7674 u40 40) u46 46) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u87 87),(R Z4995 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1909 117),(R Z5549 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R (R (R Z6670 u40 40) u64 64) u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4104 u15 15),(R Z7796 u64 64),(R Z328 u87 87)⟩,⟨(R u57 Z1248 57),(R (R (R Z5212 u23 23) u87 87) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z5724,Z2210,Z2210⟩,⟨(R u121 Z2981 121),(R Z6982 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4405,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1393,(R (R Z5298 u23 23) u87 87),Z1393,Z1393⟩,⟨Z2413,Z5833,Z2413,Z2413⟩,⟨(R Z3234 u64 64),(R Z7250 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4668,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1680,Z5443,Z1680,Z1680⟩,⟨(R Z2690 u60 60),Z6350,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3491,(R (R Z7485 u46 46) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3808,Z7703,(R u68 Z159 68)⟩,⟨(R u68 Z1008 68),(R (R Z5014 u15 15) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1973 u104 104),Z5571,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2894,(R (R Z6758 u40 40) u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4214 u23 23) u87 87) u106 106),(R (R (R Z7834 u40 40) u104 104) u111 111),(R u68 Z372 68)⟩,⟨(R Z1310 u30 30),(R (R Z5230 u23 23) u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨(R u121 Z3040 121),Z7048,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4508,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1469 u30 30),Z5336,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2502 u104 104) u111 111),Z5868,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨(R u124 Z3302 124),(R (R Z7347 u40 40) u104 104),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4921 u15 15) u23 23) u87 87),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1750,(R Z5465 u106 106),Z1750,Z1750⟩,⟨(R u53 Z2721 53),(R Z6446 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3593,(R Z7545 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z175,Z3861,(R Z7734 u30 30),Z175⟩,⟨(R u86 Z1103 86),(R Z5032 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5668 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2926 57),(R Z6836 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4246 u23 23) u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,(R (R Z5261 u23 23) u87 87),Z1337,Z1337⟩,⟨Z2308,(R Z5781 u106 106),Z2308,Z2308⟩,⟨(R u124 Z3099 124),(R (R Z7133 u30 30) u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4552,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1533,(R Z5380 u106 106),Z1533,Z1533⟩,⟨Z2576,Z6134,Z2576,Z2576⟩,⟨Z3359,Z7421,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),(R Z4943 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z5487,Z1803,Z1803⟩,⟨(R u117 Z2740 117),(R Z6542 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3675,(R (R Z7599 u40 40) u104 104),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R (R (R Z7619 u40 40) u46 46) u104 104),(R u1 Z9 1)⟩,⟨Z859,(R Z4951 u15 15),Z859,Z859⟩,⟨Z1815,Z5493,Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R Z7739 u30 30),(R u65 Z202 65)⟩,⟨(R u86 Z1113 86),(R Z5040 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2091 57),Z5681,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2931 121),(R (R Z6844 u30 30) u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z456,(R (R Z4251 u23 23) u87 87),Z456,Z456⟩,⟨Z1343,(R (R Z5267 u23 23) u87 87),Z1343,Z1343⟩,⟨(R Z2320 u46 46),Z5789,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3104 124),(R Z7148 u46 46),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z641,(R Z4564 u106 106),Z641,Z641⟩,⟨(R u86 Z1544 86),Z5388,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2602,(R Z6154 u46 46),Z2602,Z2602⟩,⟨Z3378,(R Z7433 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7656 u46 46),(R u65 Z29 65)⟩,⟨(R Z938 u23 23),(R Z4970 u15 15),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1865 u104 104),Z5533,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6638 u46 46),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3970,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u78 Z263 78)⟩,⟨(R u32 Z1200 32),(R (R Z5199 u23 23) u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2158 u46 46),Z5707,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2951 57),(R Z6898 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z531,Z4365,Z531,Z531⟩,⟨Z1375,(R (R Z5285 u23 23) u87 87),Z1375,Z1375⟩,⟨(R u78 Z2389 78),Z5817,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3196,(R Z7217 u30 30),Z3196,Z3196⟩⟩,⟨⟨(R u78 Z692 78),Z4616,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5414,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2659,(R Z6278 u46 46),Z2659,Z2659⟩,⟨Z3443,(R Z7460 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3782,(R (R Z7682 u46 46) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R Z5001 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨(R u117 Z2835 117),(R (R Z6690 u46 46) u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z334,(R Z4120 u15 15),(R (R Z7806 u40 40) u104 104),Z334⟩,⟨(R u121 Z1271 121),(R (R Z5217 u23 23) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z5730,Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R (R Z7003 u40 40) u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4419,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1422,(R (R Z5305 u23 23) u87 87),Z1422,Z1422⟩,⟨Z2461,Z5841,Z2461,Z2461⟩,⟨(R Z3258 u111 111),(R (R Z7259 u40 40) u104 104),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z736,Z4691,Z736,Z736⟩,⟨(R u65 Z1700 65),Z5448,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2697 124),(R Z6386 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3505,(R (R Z7506 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R Z7714 u46 46),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R (R Z5020 u15 15) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1990,Z5586,Z1990,Z1990⟩,⟨(R Z2908 u104 104),Z6788,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4222 u23 23) u87 87),(R (R (R (R Z7839 u40 40) u46 46) u64 64) u104 104),(R u1 Z392 1)⟩,⟨Z1317,(R (R (R Z5248 u23 23) u87 87) u106 106),Z1317,Z1317⟩,⟨Z2264,(R Z5754 u106 106),Z2264,Z2264⟩,⟨(R u124 Z3086 124),Z7077,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z619,(R Z4516 u106 106),Z619,Z619⟩,⟨Z1474,Z5356,Z1474,Z1474⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5986,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,(R Z7376 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1764 u106 106),Z5473,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2727 53),(R Z6490 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3614,(R (R (R Z7556 u40 40) u64 64) u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R (R Z7629 u46 46) u64 64),(R u1 Z13 1)⟩,⟨(R Z887 u22 22),(R (R Z4956 u15 15) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1822 4),Z5502,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),(R (R Z6580 u40 40) u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,(R (R (R Z7748 u30 30) u40 40) u104 104),(R u65 Z213 65)⟩,⟨(R u86 Z1117 86),(R Z5046 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u57 Z2102 57),Z5687,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2935 121),(R Z6860 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4297,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1358,(R (R (R Z5271 u23 23) u87 87) u106 106),Z1358,Z1358⟩,⟨Z2330,Z5795,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7160 u40 40) u104 104) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4576 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1554 32),Z5392,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2610,(R Z6194 u30 30),Z2610,Z2610⟩,⟨Z3386,(R Z7443 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R (R Z7661 u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z947,(R Z4975 u15 15),Z947,Z947⟩,⟨(R u53 Z1885 53),Z5538,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),(R (R Z6656 u40 40) u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4080 u15 15),(R (R Z7782 u40 40) u104 104),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1224 86),(R (R Z5203 u23 23) u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2189,(R Z5716 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R Z6936 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z540,Z4373,Z540,Z540⟩,⟨Z1381,(R (R Z5290 u23 23) u87 87),Z1381,Z1381⟩,⟨Z2402,Z5822,Z2402,Z2402⟩,⟨Z3206,(R (R Z7232 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z696 78),Z4632,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1623 32),Z5422,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2665,Z6318,Z2665,Z2665⟩,⟨Z3470,(R (R Z7474 u40 40) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3794,(R (R (R Z7691 u30 30) u40 40) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z5005 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z5560,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2857 u87 87),(R Z6710 u64 64),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4198 u23 23) u87 87),(R (R (R Z7819 u40 40) u46 46) u104 104),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R (R Z5223 u23 23) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z5734,Z2235,Z2235⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7025 u40 40) u104 104),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4477,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1430 124),(R (R Z5312 u23 23) u87 87),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5848,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨(R Z3263 u111 111),(R (R Z7289 u46 46) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z743,Z4706,Z743,Z743⟩,⟨Z1717,Z5455,Z1717,Z1717⟩,⟨(R u124 Z2703 124),(R Z6410 u30 30),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3563,Z7520,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,(R (R (R Z7720 u40 40) u104 104) u111 111),(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R Z5024 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2001 u40 40),Z5658,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2914 57),(R (R Z6812 u40 40) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4226 u23 23) u87 87),(R (R Z7843 u46 46) u111 111),(R u65 Z415 65)⟩,⟨Z1326,(R (R Z5253 u23 23) u87 87),Z1326,Z1326⟩,⟨(R u124 Z2274 124),(R Z5759 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3091 124),(R (R Z7112 u40 40) u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z627 78),Z4528,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1495,Z5365,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6078 u40 40) u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3339,(R (R Z7394 u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4931 u15 15) u23 23) u87 87),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1788,Z5479,Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R (R Z6512 u40 40) u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,Z7576,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7641,(R u65 Z20 65)⟩,⟨(R u86 Z897 86),(R Z4960 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),Z5521,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R (R Z6606 u40 40) u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,Z3883,(R (R (R (R Z7755 u30 30) u40 40) u46 46) u104 104),Z225⟩,⟨(R u86 Z1121 86),(R Z5052 u15 15),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),(R (R (R Z6871 u40 40) u104 104) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,Z4328,Z493,Z493⟩,⟨Z1364,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1364,Z1364⟩,⟨(R Z2345 u111 111),Z5802,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7169 u46 46) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4587 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1591,Z5401,Z1591,Z1591⟩,⟨Z2620,Z6214,Z2620,Z2620⟩,⟨Z3417,(R (R Z7449 u30 30) u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3759,(R Z7669 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z4992 u15 15) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1903 117),(R Z5543 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),(R (R (R Z6664 u40 40) u104 104) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z309,(R Z4092 u15 15),(R Z7787 u46 46),Z309⟩,⟨(R u57 Z1242 57),(R (R Z5208 u23 23) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z5720,Z2196,Z2196⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z6965 u40 40) u104 104),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z545,Z4392,Z545,Z545⟩,⟨Z1390,(R (R Z5294 u23 23) u87 87),Z1390,Z1390⟩,⟨Z2407,Z5827,Z2407,Z2407⟩,⟨Z3211,(R Z7244 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z700 78),Z4652,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5427,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2673,(R Z6334 u46 46),Z2673,Z2673⟩,⟨Z3483,(R (R (R Z7478 u40 40) u64 64) u104 104),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,(R (R Z7699 u40 40) u104 104),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z5011 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,Z5566,Z1968,Z1968⟩,⟨(R (R Z2883 u40 40) u64 64),Z6734,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4211 u23 23) u87 87),(R (R Z7829 u46 46) u64 64),(R u68 Z365 68)⟩,⟨Z1296,(R (R Z5227 u23 23) u87 87),Z1296,Z1296⟩,⟨Z2239,Z5739,Z2239,Z2239⟩,⟨(R u121 Z3037 121),Z7038,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4489,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z5328,Z1447,Z1447⟩,⟨Z2496,Z5856,Z2496,Z2496⟩,⟨(R u124 Z3296 124),Z7302,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z754 u111 111),Z4720,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1739,Z5462,Z1739,Z1739⟩,⟨(R u124 Z2709 124),(R (R Z6428 u40 40) u104 104),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3575,(R (R Z7530 u30 30) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3840,(R Z7728 u46 46),(R u68 Z172 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5029 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5664 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2920 57),Z6830,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4234 u23 23) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,(R (R (R Z5258 u23 23) u87 87) u106 106),Z1331,Z1331⟩,⟨(R u124 Z2287 124),(R Z5767 u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3096 124),(R Z7124 u46 46),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4538,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1499,(R Z5373 u106 106),Z1499,Z1499⟩,⟨Z2560,Z6114,Z2560,Z2560⟩,⟨Z3353,(R Z7413 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4936 u15 15) u23 23) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z5483,Z1797,Z1797⟩,⟨(R u117 Z2737 117),(R Z6534 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3651,Z7586,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,(R Z7647 u30 30),(R u65 Z25 65)⟩,⟨(R u86 Z908 86),(R Z4965 u15 15),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1854 68),Z5528,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z6626 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3926,(R (R Z7759 u30 30) u46 46),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1126 86),(R (R Z5194 u23 23) u87 87),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2145,Z5700,Z2145,Z2145⟩,⟨(R u121 Z2943 121),(R (R Z6878 u46 46) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4346,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1370,(R (R Z5280 u23 23) u87 87),Z1370,Z1370⟩,⟨(R u78 Z2378 78),Z5810,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7191,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z688 78),Z4600,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5407,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2635,(R Z6254 u30 30),Z2635,Z2635⟩,⟨Z3424,(R (R Z7455 u40 40) u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R (R (R Z7675 u40 40) u104 104) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R Z4996 u15 15),Z970,Z970⟩,⟨(R u117 Z1911 117),(R Z5550 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),(R (R (R Z6672 u40 40) u64 64) u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z329,(R Z4106 u15 15),(R (R Z7797 u40 40) u104 104),Z329⟩,⟨(R u57 Z1250 57),(R (R Z5213 u23 23) u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2211,Z5725,Z2211,Z2211⟩,⟨Z2999,(R (R Z6986 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z554 4),Z4406,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R (R Z5299 u23 23) u87 87),Z1394,Z1394⟩,⟨Z2415,Z5834,Z2415,Z2415⟩,⟨(R Z3235 u64 64),(R (R (R Z7251 u30 30) u40 40) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4672,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1689 65),(R Z5444 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2691 u60 60),(R Z6362 u30 30),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3495,(R (R Z7487 u64 64) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R Z7704 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R (R Z5015 u15 15) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1974 u104 104),Z5575,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2900,(R Z6761 u111 111),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4218 u23 23) u87 87),(R (R Z7835 u40 40) u104 104),(R u68 Z377 68)⟩,⟨(R Z1311 u30 30),(R (R Z5231 u23 23) u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2243,Z5746,Z2243,Z2243⟩,⟨(R u121 Z3041 121),(R Z7052 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4509,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1470 u30 30),Z5338,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2503 u111 111),Z5871,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨(R u124 Z3307 124),(R Z7350 u111 111),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z758,(R (R (R Z4922 u15 15) u23 23) u87 87),Z758,Z758⟩,⟨(R Z1760 u106 106),(R Z5467 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2722 53),(R Z6454 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3594,(R (R Z7546 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3866,(R (R (R Z7735 u30 30) u40 40) u104 104),(R u1 Z176 1)⟩,⟨(R u86 Z1104 86),(R Z5034 u15 15),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2029 u111 111),(R Z5671 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2927 57),Z6837,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4247 u23 23) u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R (R Z5262 u23 23) u87 87),Z1338,Z1338⟩,⟨Z2310,(R Z5782 u106 106),Z2310,Z2310⟩,⟨(R u124 Z3100 124),(R (R Z7136 u30 30) u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z637,(R Z4553 u106 106),Z637,Z637⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5381 u106 106),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2581,Z6138,Z2581,Z2581⟩,⟨Z3372,(R Z7424 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R Z4944 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z5488,Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R (R (R Z6545 u30 30) u40 40) u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3677,(R Z7602 u111 111),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3686,(R (R (R Z7620 u40 40) u104 104) u111 111),(R u1 Z10 1)⟩,⟨Z864,(R Z4952 u15 15),Z864,Z864⟩,⟨Z1816,Z5494,Z1816,Z1816⟩,⟨(R u117 Z2747 117),(R Z6562 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3876,(R (R (R Z7742 u30 30) u40 40) u104 104),(R u65 Z207 65)⟩,⟨(R u86 Z1114 86),(R Z5041 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2093 57),Z5682,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2932 121),(R (R Z6847 u30 30) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4252 u23 23) u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1346,(R (R (R Z5268 u23 23) u87 87) u106 106),Z1346,Z1346⟩,⟨Z2321,Z5790,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z644,(R Z4566 u106 106),Z644,Z644⟩,⟨(R u78 Z1545 78),Z5389,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2607,Z6162,Z2607,Z2607⟩,⟨Z3382,(R (R Z7438 u40 40) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7657 u111 111),(R u65 Z30 65)⟩,⟨(R Z940 u23 23),(R Z4971 u15 15),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1871,Z5534,Z1871,Z1871⟩,⟨(R u117 Z2784 117),(R Z6642 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u86 Z264 86),(R (R (R Z4053 u15 15) u23 23) u87 87),(R Z7772 u46 46),(R u86 Z264 86)⟩,⟨(R u32 Z1202 32),(R (R Z5200 u23 23) u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2159 u46 46),(R Z5708 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2952 57),Z6904,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z532,Z4366,Z532,Z532⟩,⟨Z1377,(R (R Z5286 u23 23) u87 87),Z1377,Z1377⟩,⟨(R u78 Z2390 78),Z5818,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3200,Z7220,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z693 78),Z4620,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1611 32),Z5417,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,Z6286,Z2660,Z2660⟩,⟨Z3445,(R (R Z7462 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,(R (R Z7684 u46 46) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5002 u15 15) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5557,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2843 117),(R Z6694 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4189 u23 23) u87 87),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),(R (R Z5218 u23 23) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z5731,Z2224,Z2224⟩,⟨(R u57 Z3014 57),(R (R Z7010 u40 40) u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4469,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1423,(R (R Z5306 u23 23) u87 87),Z1423,Z1423⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5842,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3259,(R (R (R Z7279 u40 40) u46 46) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z737,Z4692,Z737,Z737⟩,⟨(R u65 Z1703 65),Z5449,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2699,Z6394,Z2699,Z2699⟩,⟨Z3524,Z7510,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R Z7715 u111 111),(R u68 Z165 68)⟩,⟨Z1018,(R Z5021 u15 15),Z1018,Z1018⟩,⟨Z1995,Z5655,Z1995,Z1995⟩,⟨(R Z2909 u104 104),(R (R Z6800 u40 40) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4223 u23 23) u87 87),(R (R (R Z7840 u40 40) u104 104) u111 111),(R u1 Z396 1)⟩,⟨Z1319,(R (R Z5249 u23 23) u87 87),Z1319,Z1319⟩,⟨(R Z2266 u60 60),(R Z5755 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3088 124),(R Z7078 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4517,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1476,Z5359,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6006 u40 40) u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3325,(R (R (R Z7385 u40 40) u104 104) u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4928 u15 15) u23 23) u87 87),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R Z6494 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3615,(R Z7562 u46 46),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R (R Z7631 u64 64) u111 111),(R u1 Z14 1)⟩,⟨Z888,(R Z4957 u15 15),Z888,Z888⟩,⟨(R u4 Z1827 4),Z5504,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),Z6582,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3880,(R Z7749 u30 30),(R u65 Z214 65)⟩,⟨(R u86 Z1118 86),(R Z5047 u15 15),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2121 121),Z5688,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),(R Z6862 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4310,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1361,(R (R (R Z5272 u23 23) u87 87) u106 106),Z1361,Z1361⟩,⟨Z2339,Z5796,Z2339,Z2339⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7161 u40 40) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4584 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1557 32),Z5393,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2611,Z6206,Z2611,Z2611⟩,⟨Z3412,(R Z7446 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,(R Z7663 u46 46),(R u65 Z34 65)⟩,⟨Z952,(R Z4977 u15 15),Z952,Z952⟩,⟨(R u53 Z1888 53),Z5540,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R (R Z6658 u40 40) u46 46) u104 104),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z281,(R (R Z4081 u15 15) u106 106),(R (R (R Z7783 u40 40) u46 46) u104 104),Z281⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5204 u23 23) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2190,Z5717,Z2190,Z2190⟩,⟨(R u57 Z2956 57),(R (R Z6940 u40 40) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z541,Z4375,Z541,Z541⟩,⟨Z1384,(R (R Z5291 u23 23) u87 87),Z1384,Z1384⟩,⟨Z2403,Z5823,Z2403,Z2403⟩,⟨Z3207,(R Z7234 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z697 78),Z4636,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5423,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2666,(R (R Z6326 u40 40) u104 104),Z2666,Z2666⟩,⟨Z3471,(R (R (R Z7475 u40 40) u46 46) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3795,(R (R Z7693 u30 30) u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R Z5007 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5562,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2859,(R (R Z6725 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4200 u23 23) u87 87),(R (R (R Z7820 u40 40) u104 104) u111 111),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R Z5224 u23 23) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),Z5736,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R (R Z7026 u40 40) u64 64) u104 104),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4480,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1435 124),(R Z5317 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5849,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨(R u124 Z3291 124),(R Z7290 u111 111),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z745,Z4707,Z745,Z745⟩,⟨Z1718,Z5456,Z1718,Z1718⟩,⟨Z2704,Z6418,Z2704,Z2704⟩,⟨Z3566,(R Z7522 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,(R (R Z7721 u40 40) u104 104),(R u68 Z169 68)⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z5025 u15 15),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2016,Z5659,Z2016,Z2016⟩,⟨(R u57 Z2916 57),(R (R Z6823 u40 40) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4228 u23 23) u87 87),(R (R Z7847 u64 64) u111 111),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z5254 u23 23) u87 87),Z1328,Z1328⟩,⟨(R u124 Z2276 124),(R Z5760 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3092 124),(R Z7114 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z628 78),Z4529,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1496,Z5366,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6080 u40 40) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R (R Z7396 u64 64) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z4932 u15 15) u23 23) u87 87),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1792,Z5480,Z1792,Z1792⟩,⟨(R u53 Z2734 53),(R Z6518 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3627,(R Z7578 u30 30),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R Z7642 u64 64),(R u65 Z22 65)⟩,⟨Z899,(R Z4961 u15 15),Z899,Z899⟩,⟨(R u4 Z1838 4),(R Z5522 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),Z6610,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,Z3884,(R (R (R (R Z7756 u30 30) u40 40) u104 104) u111 111),Z228⟩,⟨(R u86 Z1123 86),(R Z5053 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 Z2128 121),Z5694,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),(R (R Z6872 u40 40) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4332 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1367,(R (R Z5277 u23 23) u87 87),Z1367,Z1367⟩,⟨Z2346,Z5805,Z2346,Z2346⟩,⟨Z3158,(R (R Z7171 u64 64) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z685 78),(R Z4588 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1592,Z5402,Z1592,Z1592⟩,⟨Z2621,(R Z6218 u46 46),Z2621,Z2621⟩,⟨Z3418,(R (R Z7450 u30 30) u111 111),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3761,Z7671,(R u4 (R u1 Z38 1) 4)⟩,⟨Z967,(R Z4993 u15 15),Z967,Z967⟩,⟨(R u117 Z1905 117),(R Z5545 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R (R Z6666 u40 40) u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z316,(R Z4096 u15 15),(R (R Z7793 u46 46) u64 64),Z316⟩,⟨(R u57 Z1244 57),(R (R Z5210 u23 23) u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z5721,Z2198,Z2198⟩,⟨(R u121 Z2977 121),(R (R Z6976 u40 40) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,Z4397,Z546,Z546⟩,⟨Z1391,(R (R Z5296 u23 23) u87 87),Z1391,Z1391⟩,⟨Z2409,Z5830,Z2409,Z2409⟩,⟨(R Z3232 u64 64),(R Z7245 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4656,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5429,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2678,Z6342,Z2678,Z2678⟩,⟨Z3488,(R Z7479 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3803,(R Z7701 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R (R Z5012 u15 15) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u104 104),Z5568,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6740,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4212 u23 23) u87 87),(R (R Z7831 u64 64) u111 111),(R u68 Z366 68)⟩,⟨Z1302,(R (R Z5228 u23 23) u87 87),Z1302,Z1302⟩,⟨(R Z2240 u111 111),Z5741,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3038 121),Z7042,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4497,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1461,Z5329,Z1461,Z1461⟩,⟨Z2499,Z5862,Z2499,Z2499⟩,⟨Z3298,(R Z7319 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R Z755 u111 111),Z4731,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1741,Z5463,Z1741,Z1741⟩,⟨(R u124 Z2710 124),Z6430,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3589,(R Z7535 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3841,(R (R Z7729 u46 46) u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z5030 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2026 u104 104),(R Z5665 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2921 57),Z6832,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4238 u23 23) u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1335,(R (R Z5259 u23 23) u87 87),Z1335,Z1335⟩,⟨(R Z2290 u106 106),(R Z5770 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3097 124),(R Z7128 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4540,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u86 Z1531 86),(R Z5374 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2572,Z6118,Z2572,Z2572⟩,⟨Z3355,Z7416,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z828 1),(R Z4941 u15 15),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1799,Z5484,Z1799,Z1799⟩,⟨(R u117 Z2738 117),(R Z6536 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3671,(R Z7588 u30 30),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R (R Z7649 u30 30) u111 111),(R u65 Z26 65)⟩,⟨Z914,(R Z4967 u15 15),Z914,Z914⟩,⟨(R u68 Z1859 68),Z5530,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),(R (R Z6630 u40 40) u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z3934 u106 106),(R (R Z7760 u30 30) u111 111),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1127 86),(R (R Z5196 u23 23) u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2151,Z5701,Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,Z4350,Z523,Z523⟩,⟨Z1372,(R (R Z5281 u23 23) u87 87),Z1372,Z1372⟩,⟨(R u78 Z2383 78),Z5812,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7192 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4604,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5410,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2639,Z6258,Z2639,Z2639⟩,⟨Z3425,Z7456,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R (R Z7676 u40 40) u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R Z4997 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z5551,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),(R Z6674 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4108 u15 15),(R (R Z7803 u40 40) u104 104),(R Z330 u87 87)⟩,⟨(R u121 Z1265 121),(R (R Z5214 u23 23) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,Z5726,Z2212,Z2212⟩,⟨(R u57 Z3010 57),(R Z6988 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4413,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),(R (R Z5301 u23 23) u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2418,Z5837,Z2418,Z2418⟩,⟨Z3237,(R Z7252 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z732,Z4677,Z732,Z732⟩,⟨(R u65 Z1692 65),Z5445,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2692 u60 60),Z6370,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3498,(R (R Z7495 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,(R (R Z7706 u40 40) u104 104),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R (R Z5016 u15 15) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,Z5576,Z1975,Z1975⟩,⟨Z2903,(R (R Z6773 u40 40) u104 104),Z2903,Z2903⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4219 u23 23) u87 87),(R (R (R Z7836 u40 40) u64 64) u104 104),(R Z384 u104 104)⟩,⟨(R Z1313 u30 30),(R (R Z5233 u23 23) u87 87),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2249,Z5748,Z2249,Z2249⟩,⟨(R u124 Z3083 124),Z7071,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4511,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1471 u30 30),Z5339,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2504 u104 104) u111 111),Z5935,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨(R Z3314 u96 96),(R Z7353 u30 30),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u32 Z777 32),(R (R (R Z4923 u15 15) u23 23) u87 87),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1761,(R Z5468 u106 106),Z1761,Z1761⟩,⟨(R u53 Z2724 53),(R (R Z6470 u40 40) u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3595,(R (R (R Z7553 u40 40) u46 46) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3868,(R Z7736 u30 30),(R u1 Z180 1)⟩,⟨(R u86 Z1105 86),(R Z5035 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2083,Z5676,Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z6839 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z436,(R (R Z4248 u23 23) u87 87),Z436,Z436⟩,⟨Z1339,(R (R Z5263 u23 23) u87 87),Z1339,Z1339⟩,⟨(R Z2316 u46 46),(R Z5784 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3101 124),(R (R Z7139 u40 40) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z638,(R Z4556 u106 106),Z638,Z638⟩,⟨(R u86 Z1535 86),Z5382,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2582,(R (R Z6146 u40 40) u104 104),Z2582,Z2582⟩,⟨Z3373,(R (R Z7428 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R Z4947 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z5489,Z1808,Z1808⟩,⟨(R u117 Z2742 117),(R (R (R Z6546 u30 30) u40 40) u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3679,(R (R Z7612 u40 40) u104 104),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R (R Z7621 u40 40) u104 104),(R u1 Z11 1)⟩,⟨Z873,(R Z4954 u15 15),Z873,Z873⟩,⟨Z1817,Z5498,Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3877,(R (R Z7744 u30 30) u46 46),(R u65 Z208 65)⟩,⟨(R u86 Z1115 86),(R Z5042 u15 15),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u57 Z2095 57),Z5683,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R (R Z6857 u40 40) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4273 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1347,(R (R (R Z5269 u23 23) u87 87) u106 106),Z1347,Z1347⟩,⟨Z2326,Z5792,Z2326,Z2326⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7152 u40 40) u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z651,(R Z4572 u106 106),Z651,Z651⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5390,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2608,Z6174,Z2608,Z2608⟩,⟨Z3384,Z7439,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7659 u64 64),(R u65 Z31 65)⟩,⟨(R Z942 u23 23),(R Z4972 u15 15),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u53 Z1874 53),Z5535,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),(R Z6650 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R (R Z4054 u15 15) u23 23) u87 87),(R Z7773 u111 111),(R u86 (R u78 Z268 78) 86)⟩,⟨(R (R Z1205 u22 22) u23 23),(R (R Z5201 u23 23) u87 87),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨(R Z2161 u46 46),(R Z5713 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2953 57),Z6910,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z535,Z4367,Z535,Z535⟩,⟨Z1378,(R (R Z5287 u23 23) u87 87),Z1378,Z1378⟩,⟨(R u78 Z2394 78),Z5819,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3204,(R (R Z7221 u40 40) u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u78 Z694 78),Z4624,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1612 32),Z5419,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2661,(R Z6310 u30 30),Z2661,Z2661⟩,⟨Z3446,(R Z7464 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R (R Z7686 u64 64) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R Z5003 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5558,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2844 117),(R Z6702 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4190 u23 23) u87 87),(R (R Z7812 u46 46) u111 111),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R (R Z5220 u23 23) u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,Z5732,Z2225,Z2225⟩,⟨(R u57 Z3015 57),(R (R (R Z7023 u40 40) u46 46) u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4472,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1424 124),(R (R Z5308 u23 23) u87 87),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5845,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R Z3260 u111 111),(R (R (R Z7280 u40 40) u104 104) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z739,Z4696,Z739,Z739⟩,⟨Z1706,Z5450,Z1706,Z1706⟩,⟨(R u124 Z2700 124),(R Z6398 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3546,(R (R Z7516 u40 40) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3831,(R (R Z7718 u40 40) u104 104),(R u68 Z166 68)⟩,⟨Z1023,(R Z5022 u15 15),Z1023,Z1023⟩,⟨(R Z1998 u40 40),Z5656,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2910 u104 104),(R Z6803 u111 111),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4224 u23 23) u87 87),(R (R (R (R Z7841 u40 40) u64 64) u104 104) u111 111),(R u1 Z398 1)⟩,⟨Z1322,(R (R Z5250 u23 23) u87 87),Z1322,Z1322⟩,⟨(R Z2267 u60 60),(R Z5756 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3089 124),Z7080,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4520,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1479,Z5361,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6008 u40 40) u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3331,(R (R Z7386 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z788 78),(R (R (R Z4929 u15 15) u23 23) u87 87),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1782,Z5476,Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6498,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3617,(R (R Z7565 u64 64) u111 111),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R (R Z7637 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u86 Z891 86),(R Z4958 u15 15),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1828 4),Z5505,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2752 117),(R Z6592 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3881,(R (R Z7751 u30 30) u111 111),(R u65 Z218 65)⟩,⟨(R u86 Z1119 86),(R Z5049 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 Z2123 121),Z5689,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R (R Z6869 u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4321,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1362,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1362,Z1362⟩,⟨(R Z2342 u111 111),Z5800,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7162 u40 40) u64 64) u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4585 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1560 32),Z5395,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2613,(R (R Z6210 u40 40) u104 104),Z2613,Z2613⟩,⟨Z3413,(R (R (R Z7447 u30 30) u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7665,Z35⟩,⟨Z958,(R Z4978 u15 15),Z958,Z958⟩,⟨(R u53 Z1891 53),Z5541,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R (R Z6660 u40 40) u46 46) u104 104),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4084 u15 15) u106 106),(R (R (R Z7784 u40 40) u104 104) u111 111),(R (R Z302 u15 15) u23 23)⟩,⟨Z1235,(R (R Z5206 u23 23) u87 87),Z1235,Z1235⟩,⟨Z2194,Z5718,Z2194,Z2194⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6953 u40 40) u104 104),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z543,Z4380,Z543,Z543⟩,⟨Z1388,(R (R Z5292 u23 23) u87 87),Z1388,Z1388⟩,⟨Z2404,Z5824,Z2404,Z2404⟩,⟨Z3208,(R Z7238 u30 30),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z698 78),Z4644,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5424,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2667,(R (R Z6328 u40 40) u104 104),Z2667,Z2667⟩,⟨Z3472,(R (R (R Z7476 u40 40) u104 104) u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R (R Z7694 u30 30) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R Z5008 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1955,Z5564,Z1955,Z1955⟩,⟨(R (R Z2880 u40 40) u64 64),Z6732,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4206 u23 23) u87 87),(R (R Z7821 u40 40) u104 104),(R u4 Z351 4)⟩,⟨Z1282,(R (R (R Z5225 u23 23) u87 87) u106 106),Z1282,Z1282⟩,⟨(R Z2237 u111 111),Z5737,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7033 u46 46) u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4484,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1436 124),Z5325,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2492,Z5852,Z2492,Z2492⟩,⟨Z3293,(R (R Z7291 u64 64) u111 111),Z3293,Z3293⟩⟩,⟨⟨Z748,Z4716,Z748,Z748⟩,⟨Z1723,Z5457,Z1723,Z1723⟩,⟨(R u124 Z2706 124),Z6422,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3570,(R (R (R Z7525 u30 30) u40 40) u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R (R (R Z7722 u40 40) u64 64) u104 104),(R u68 Z170 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5027 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2022,Z5661,Z2022,Z2022⟩,⟨(R u57 Z2917 57),(R Z6825 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4230 u23 23) u87 87),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u65 Z421 65)⟩,⟨Z1329,(R (R Z5256 u23 23) u87 87),Z1329,Z1329⟩,⟨(R u124 Z2278 124),(R Z5764 u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3094 124),(R (R Z7122 u40 40) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z629 78),Z4536,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1497,Z5371,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6086 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R (R Z7405 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4933 u15 15) u23 23) u87 87),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1793,Z5481,Z1793,Z1793⟩,⟨(R u53 Z2735 53),Z6526,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3645,(R (R Z7582 u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,(R Z7643 u30 30),(R u65 Z23 65)⟩,⟨(R u86 Z901 86),(R Z4962 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1848 68),Z5524,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z6614 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3885,(R (R (R Z7757 u30 30) u40 40) u104 104),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1124 86),(R Z5056 u15 15),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2131 u106 106),Z5697,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2941 121),(R (R (R Z6873 u40 40) u64 64) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4340,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1368,(R (R Z5278 u23 23) u87 87),Z1368,Z1368⟩,⟨(R Z2347 u111 111),Z5806,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7172 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4592,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1595,Z5403,Z1595,Z1595⟩,⟨Z2623,(R Z6222 u111 111),Z2623,Z2623⟩,⟨Z3420,(R Z7451 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R (R Z7673 u40 40) u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u87 87),(R Z4994 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1907 117),(R Z5547 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R (R Z6668 u40 40) u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z322,(R Z4103 u15 15),(R (R Z7795 u64 64) u111 111),Z322⟩,⟨(R u57 Z1245 57),(R (R Z5211 u23 23) u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z5723,Z2207,Z2207⟩,⟨(R u121 Z2979 121),(R Z6978 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4402,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1392,(R (R Z5297 u23 23) u87 87),Z1392,Z1392⟩,⟨Z2412,Z5831,Z2412,Z2412⟩,⟨(R Z3233 u64 64),(R Z7248 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4660,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u1 Z1663 1),Z5430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,(R Z6346 u64 64),Z2679,Z2679⟩,⟨Z3489,Z7481,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R Z7702 u111 111),(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R (R Z5013 u15 15) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u104 104),Z5570,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6745 u111 111),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4213 u23 23) u87 87) u106 106),(R (R (R Z7833 u40 40) u46 46) u104 104),(R u68 Z371 68)⟩,⟨(R Z1309 u30 30),(R (R Z5229 u23 23) u87 87),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2241 u111 111),Z5742,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3039 121),(R (R Z7047 u40 40) u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4500,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1464,Z5332,Z1464,Z1464⟩,⟨(R (R Z2501 u104 104) u111 111),Z5864,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨(R u124 Z3301 124),(R (R Z7337 u40 40) u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z756 u111 111),Z4732,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1744,(R Z5464 u106 106),Z1744,Z1744⟩,⟨Z2715,Z6442,Z2715,Z2715⟩,⟨Z3591,(R Z7536 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3854,(R (R Z7731 u64 64) u111 111),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z5031 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5666 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2922 57),(R (R Z6833 u40 40) u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4245 u23 23) u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,(R (R Z5260 u23 23) u87 87),Z1336,Z1336⟩,⟨Z2295,(R Z5778 u106 106),Z2295,Z2295⟩,⟨(R u124 Z3098 124),(R (R (R Z7131 u30 30) u40 40) u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4548,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1532 78),(R Z5375 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2573,(R Z6130 u30 30),Z2573,Z2573⟩,⟨Z3357,(R (R Z7417 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z833,(R (R Z4942 u15 15) u106 106),Z833,Z833⟩,⟨Z1802,Z5486,Z1802,Z1802⟩,⟨(R u117 Z2739 117),(R Z6538 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3674,(R (R Z7596 u30 30) u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3732,(R (R Z7651 u30 30) u64 64),(R u65 Z27 65)⟩,⟨Z917,(R Z4968 u15 15),Z917,Z917⟩,⟨(R u68 Z1860 68),Z5531,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),(R (R Z6632 u40 40) u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u86 Z257 86),Z3938,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u86 Z257 86)⟩,⟨(R u86 Z1128 86),(R (R Z5197 u23 23) u87 87),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2156,Z5703,Z2156,Z2156⟩,⟨(R u121 Z2945 121),(R (R Z6882 u64 64) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z526,Z4352,Z526,Z526⟩,⟨Z1373,(R (R Z5283 u23 23) u87 87),Z1373,Z1373⟩,⟨(R u78 Z2384 78),Z5813,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7196 u40 40) u104 104),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u78 Z690 78),Z4605,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1602 u96 96),Z5411,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2649,(R (R Z6270 u40 40) u104 104),Z2649,Z2649⟩,⟨Z3427,(R Z7457 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R (R (R Z7677 u40 40) u64 64) u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R Z4998 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z5552,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2833 117),(R Z6678 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z332 u87 87),(R Z4116 u15 15),(R (R (R Z7804 u40 40) u46 46) u104 104),(R Z332 u87 87)⟩,⟨(R u121 Z1268 121),(R (R Z5215 u23 23) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z5727,Z2213,Z2213⟩,⟨(R u57 Z3011 57),(R (R (R Z6995 u30 30) u40 40) u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4415,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1405 32),(R (R Z5302 u23 23) u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2426 u15 15),Z5838,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3244,(R (R Z7254 u30 30) u111 111),Z3244,Z3244⟩⟩,⟨⟨Z733,Z4689,Z733,Z733⟩,⟨(R u65 Z1694 65),Z5446,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2693,(R (R Z6378 u40 40) u104 104),Z2693,Z2693⟩,⟨Z3501,Z7499,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R Z7708 u46 46),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R (R Z5017 u15 15) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1976 u104 104),Z5582,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2906 u104 104),(R Z6783 u30 30),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z387,(R (R Z4220 u23 23) u87 87),(R (R (R (R Z7837 u40 40) u46 46) u104 104) u111 111),Z387⟩,⟨Z1315,(R (R Z5234 u23 23) u87 87),Z1315,Z1315⟩,⟨Z2253,Z5749,Z2253,Z2253⟩,⟨(R u124 Z3084 124),(R Z7072 u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z599,Z4512,Z599,Z599⟩,⟨(R Z1472 u30 30),(R Z5353 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2505 u104 104) u111 111),Z5958,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3317,(R (R Z7361 u30 30) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u32 Z778 32),(R (R (R Z4925 u15 15) u23 23) u87 87),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1762 u106 106),(R Z5469 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2725 53),(R Z6478 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3596,(R (R (R Z7554 u40 40) u104 104) u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3873,(R (R Z7737 u30 30) u46 46),(R u1 Z186 1)⟩,⟨(R u86 Z1107 86),(R Z5036 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2086 57),Z5679,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),(R Z6840 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z440,(R (R Z4249 u23 23) u87 87),Z440,Z440⟩,⟨Z1340,(R (R Z5264 u23 23) u87 87),Z1340,Z1340⟩,⟨(R Z2318 u46 46),(R Z5785 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 Z3102 124),(R Z7141 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z639,(R Z4557 u106 106),Z639,Z639⟩,⟨(R u78 Z1536 78),Z5383,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2584,(R (R Z6148 u40 40) u104 104),Z2584,Z2584⟩,⟨Z3375,(R Z7430 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R Z4948 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z5490,Z1813,Z1813⟩,⟨(R u117 Z2743 117),(R (R (R Z6548 u30 30) u40 40) u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3682,(R Z7615 u111 111),Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36869 ok36869)
