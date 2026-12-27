import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24312 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (node (lf 1035923583082487942) (lf 119859250413626) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 108858295500860) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 7674638252865355120666) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 1026926277217255488) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 126457662455886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698586323) (lf 7674674273965792755724) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 7969849213937586257956) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 1022421578413490188) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311374647448) (lf 8560289127390813863950) (lf 119311374647448) (lf 119311374647448)) (node (lf 3227907) (lf 990906273405468732) (lf 3227907) (lf 3227907))) (node (node (lf 120957017735316) (lf 102266661453876) (lf 120957017735316) (lf 120957017735316)) (node (lf 140200551866543) (lf 1022439171539320858) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241787937) (lf 7969687076654419230742) (lf 6241787937) (lf 6241787937)) (lf 3211577))) (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 116561118134336) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 1022425980218163268) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 6789140497428692369440) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731940491) (lf 113258624057422) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688749) (lf 1135023662652325972) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 6493929531958414721038) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 7305766428382346068006) (lf 16443547861) (lf 16443547861))) (node (node (lf 84023517546404981246148614) (lf 927836088755142700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511056563710483300376) (lf 124804099702798) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9224371956933029609626) (lf 8559982885914686996500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 8560289163674697580624) (lf 3244301) (lf 3244301))) (node (node (lf 6375563287) (lf 9371900851529957670964) (lf 6375563287) (lf 6375563287)) (node (lf 4362477601) (lf 1022408385884373028) (lf 4362477601) (lf 4362477601)) (node (lf 59930430971941) (lf 747680005542428694) (lf 59930430971941) (lf 59930430971941)) (lf 3195205))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 963886874261880908) (lf 12550774955) (lf 12550774955)) (node (lf 114912858267791) (lf 1022438076188426328) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 7969822190140798730272) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 14630821978) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 126458467762266) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9002984002601856041108) (lf 7010483402019495477262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072827) (lf 1044931877553012784) (lf 2072827) (lf 2072827))) (node (node (lf 10268893333) (lf 138550008840236) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 124804502355988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353243) (lf 747678906030800916) (lf 16980353243) (lf 16980353243)) (lf 3473695)) (node (node (lf 2617548835) (lf 12885426230) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1022424878693253158) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 8117396137233185439766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440975))) (node (node (node (lf 598041) (lf 1026919680013271092) (lf 598041) (lf 598041)) (node (lf 97318390243469) (lf 15435874380) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 6493929530858903093260) (lf 5436465225) (lf 5436465225)) (node (lf 958563) (lf 8191327234213792120864) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 1106032) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 16912449648) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 8560081961807954444302) (lf 135804250415255) (lf 135804250415255)) (node (lf 140203773386943) (lf 7674701319752812838968) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12550627467) (lf 116559910174766) (lf 12550627467) (lf 12550627467)) (node (lf 11658900736126696767540) (lf 1022425977131155478) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 140202699612375) (lf 936830091722719252) (lf 140202699612375) (lf 140202699612375)) (lf 3440943)) (node (node (lf 125906229502117) (lf 1144052852273938486) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 1044959919931719728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638249640) (lf 8191327228716233981974) (lf 15638249640) (lf 15638249640)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3178857) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 126456320278586) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 118753900298300) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 8560117997202043240474) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 12885991488) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 138552290541646) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 1044912086343712780) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 6789194543922755797030) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645083369476) (lf 102266124582956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65425170178103) (lf 1022435872064864268) (lf 65425170178103) (lf 65425170178103)) (node (lf 1794139) (lf 6789077440436839301140) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 7969885257028256448574) (lf 3482023) (lf 3482023))) (node (node (lf 2214813719) (lf 9298023803242437673012) (lf 2214813719) (lf 2214813719)) (node (lf 1581121) (lf 1022413883174158368) (lf 1581121) (lf 1581121)) (node (lf 729121) (lf 6493974572352735019030) (lf 729121) (lf 729121)) (lf 3359035))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 119859653066816) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 1022439174357893188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 747685503100567584) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 116555749425157) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 9372081013107238862932) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530437) (lf 7969669057857863204878) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 8560145025396877279270) (lf 8523800663) (lf 8523800663))) (node (node (lf 117657878806662) (lf 954857686519414828) (lf 117657878806662) (lf 117657878806662)) (node (lf 105565532881064) (lf 1022431474152505358) (lf 105565532881064) (lf 105565532881064)) (node (lf 6241869909) (lf 720657308266528788) (lf 6241869909) (lf 6241869909)) (lf 3424531)) (node (node (lf 6375530511) (lf 8486529193584326639668) (lf 6375530511) (lf 6375530511)) (node (lf 106115288670369) (lf 124805576097828) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076771388835266596) (lf 8560036930209727168534) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342661))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1135023662652096588) (lf 12550758563) (lf 12550758563)) (node (lf 122609439662223) (lf 1044959922884509788) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718415) (lf 990879885126238240) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 1035953267681312868) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1144034160576168026) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 8117288046444081840142) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 8560172052492199690288) (lf 2072701) (lf 2072701))) (node (node (lf 10805780629) (lf 11677384750) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 1022438071625023508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087639) (lf 7231916391796985692180) (lf 6376087639) (lf 6376087639)) (lf 3195173)) (node (node (lf 1351717) (lf 13825065014) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 1022438072832983078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 972859988790181910) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375445))) (node (node (node (lf 1253511) (lf 126452763508790) (lf 1253511) (lf 1253511)) (node (lf 792728653582860428) (lf 16912449612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418129) (lf 8559964867118130970636) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 8560036937906308562980) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 16912539772) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 16845135932) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 8560117990604973473806) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555359906676926) (lf 7969930289725995352120) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10805797013) (lf 119858445107246) (lf 10805797013) (lf 10805797013)) (node (lf 4362592311) (lf 1022438071759241238) (lf 4362592311) (lf 4362592311)) (node (lf 139652943790286) (lf 8560145015501272629268) (lf 139652943790286) (lf 139652943790286)) (lf 3211569)) (node (node (lf 8412526040113556504708) (lf 927843783054819386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 1022424879901212728) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 7231844337501482516506) (lf 909411) (lf 909411)) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3342697) (lf 548899) (lf 548899)) (node (lf 3825541157) (lf 138550948364346) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 122052435230780) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 7674701303260138422298) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 126452897726540) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 8412697198885266473044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8043744303020015894674) (lf 8560226075896518934540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 7010591501604692099110) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283283) (lf 105564659515436) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1022399588314824718) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357895706) (lf 7674521155976508391444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 8560262132181328658494) (lf 3178761) (lf 3178761))) (node (node (lf 2214780943) (lf 1135006070465986612) (lf 2214780943) (lf 2214780943)) (node (lf 35738222010417) (lf 1022421579755667488) (lf 35738222010417) (lf 35738222010417)) (node (lf 843875) (lf 7674566193072293806102) (lf 843875) (lf 843875)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1135012667536048192) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 1022438074980466758) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 792721499374354464) (lf 7584211047) (lf 7584211047))) (node (node (lf 927820697673220230) (lf 1035945571099918422) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 91882494649641645356941328) (lf 125358687682646) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510599237781) (lf 7010456380421731205134) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 828759092486406192) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410071) (lf 117659287601196) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 1044959917650018318) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 6125057704176870785044) (lf 68725718605909) (lf 68725718605909)) (lf 3277077)) (node (node (lf 10551960982613844475918) (lf 126455917625396) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 106115221553312) (lf 1022435873675477028) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307497435301) (lf 7969786155846221561878) (lf 130307497435301) (lf 130307497435301)) (lf 3342663))) (node (node (node (lf 1368199) (lf 810742494416699399) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 119854284357708) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 6789041407241773760524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210993) (lf 8560172043696106668064) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805715087) (lf 126452897808486) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 9298194966416557129828) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 747675607495917582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1139548161054703836) (lf 8191291214212866113584) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563942553) (lf 9298023799943902789678) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 1022405086409916438) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376054863) (lf 8560081965106489327636) (lf 6376054863) (lf 6376054863)) (lf 3211559)) (node (node (lf 88255274378863047984037892) (lf 14362001462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125357547602052) (lf 1022424879364341808) (lf 125357547602052) (lf 125357547602052)) (node (lf 57731273498697) (lf 7969849206241004863510) (lf 57731273498697) (lf 57731273498697)) (lf 3490133))) (node (node (node (lf 1384581) (lf 1105974) (lf 1384581) (lf 1384581)) (node (lf 1062944631225090188) (lf 116562057658446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027440272) (lf 6789122472035066576908) (lf 14027440272) (lf 14027440272)) (node (lf 2023669) (lf 7231952429390097743908) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 95669054717996) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1022401787203895308) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 7674701296663068655630) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523751489) (lf 8560289150480558047288) (lf 8523751489) (lf 8523751489))) (node (node (lf 14832328853) (lf 126455514972206) (lf 14832328853) (lf 14832328853)) (node (lf 4228341807) (lf 1022407285701640218) (lf 4228341807) (lf 4228341807)) (node (lf 6376071201) (lf 8560262109091584475156) (lf 6376071201) (lf 6376071201)) (lf 3375413)) (node (node (lf 56628540203047) (lf 8412643141396086767674) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575865442438) (lf 1022438074040942648) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 811051) (lf 8191075029336124031002) (lf 811051) (lf 811051)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 12885524544) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 1022424880303865918) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 7969930273233320935450) (lf 8389533805) (lf 8389533805))) (node (node (lf 42334217707533) (lf 622599) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 1026937270790029396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51133264076821) (lf 7231790287708884205582) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852433461) (lf 855775192826740774) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 94565516804140) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 1022408384407977998) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610245066907) (lf 6125012668180596998164) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 8117540284307098763344) (lf 3293449) (lf 3293449))) (node (node (lf 6375612431) (lf 113261777895476) (lf 6375612431) (lf 6375612431)) (node (lf 4362575905) (lf 1022435873407041568) (lf 4362575905) (lf 4362575905)) (node (lf 1892579) (lf 8560009908611962896406) (lf 1892579) (lf 1892579)) (lf 3309885))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 3959775267) (lf 954876376337989708) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644900102929465358) (lf 990906273875329104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 8191147090228696973344) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (node (lf 106114751783057) (lf 138552827412566) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510330671253) (lf 8117261024846317568014) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024123) (lf 882802288551755824) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 125355869110316) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 1022408384810631188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 7010501419716539875348) (lf 8389369933) (lf 8389369933)) (lf 3211543)) (node (node (lf 532513) (lf 138550545711156) (lf 532513) (lf 532513)) (node (lf 14161584323) (lf 1022418281623388198) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 828744798835245078) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457357))) (node (node (node (lf 204817) (lf 95666572230702) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 125351842578508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092016033906830) (lf 6051198665889813790732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161841) (lf 8117504229121800667168) (lf 7584161841) (lf 7584161841))) (node (node (lf 11879456909) (lf 1135033558995271782) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 15435956326) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 792711603769704462) (lf 119311441748119) (lf 119311441748119)) (node (lf 1139548161054703836) (lf 882806686598266936) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6107127819) (lf 8486430111093989425198) (lf 6107127819) (lf 6107127819)) (node (lf 68723839311925) (lf 1022418280549646358) (lf 68723839311925) (lf 68723839311925)) (node (lf 6376087639) (lf 7674674278363839266836) (lf 6376087639) (lf 6376087639)) (lf 3440941)) (node (node (lf 125906229436579) (lf 15435874358) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 1130517867491098672) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960214593576) (lf 7969885235038023893014) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473751))) (node (node (node (lf 756688309946728580) (lf 12483354682) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 26941189316623) (lf 9371927887421373104206) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933395) (lf 7969741114352389636108) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 882795691481989156) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 7084360466799689891884) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 1022413881831981068) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973401685) (lf 8560145012202737745934) (lf 5973401685) (lf 5973401685)) (node (lf 1024065) (lf 990896377800671292) (lf 1024065) (lf 1024065))) (node (node (lf 14832377997) (lf 138550143057966) (lf 14832377997) (lf 14832377997)) (node (lf 8523341871) (lf 1022424877887946778) (lf 8523341871) (lf 8523341871)) (node (lf 6241853521) (lf 6493947550754970746902) (lf 6241853521) (lf 6241853521)) (lf 3473719)) (node (node (lf 88859811120685952419553286) (lf 116560715481146) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 104461859536956) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 8191102050933888303130) (lf 1941731) (lf 1941731)) (lf 3424613))))) (node (node (node (node (node (lf 90119) (lf 3457383) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 9298140900131284402234) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 124807857881148) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 7969786158045244817434) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 105560632983557) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 9298194954321929224270) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916739) (lf 7969822179145682452492) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 8117423166527531106340) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122323) (lf 9297969755648862617644) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098979476296204436) (lf 1022424876948422668) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311374647448) (lf 6051207677487115059220) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260675) (lf 1044949469739221052) (lf 3260675) (lf 3260675))) (node (node (lf 120957017735308) (lf 9297996781644673400884) (lf 120957017735308) (lf 120957017735308)) (node (lf 105565935583406) (lf 1044959918455324698) (lf 105565935583406) (lf 105565935583406)) (node (lf 761889) (lf 8117261029244364079126) (lf 761889) (lf 761889)) (lf 3227961))) (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 963875880890449984) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1022431477776384068) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 738678303845810208) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988683) (lf 113258758275150) (lf 11610988683) (lf 11610988683)) (node (lf 62126769446959) (lf 1144030862041284692) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632900) (lf 7010438366023221690382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 7674701309857208188966) (lf 16443547829) (lf 16443547829))) (node (node (lf 83573018345606) (lf 113261241024556) (lf 83573018345606) (lf 83573018345606)) (node (lf 106115288703145) (lf 1022424877082640398) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224362949183415074970) (lf 6051252713483388846100) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260685)) (node (node (lf 4228079631) (lf 963869283820683316) (lf 4228079631) (lf 4228079631)) (node (lf 106115691389105) (lf 1022413883442593828) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 7010510428015306260502) (lf 57731139018789) (lf 57731139018789)) (lf 3227973))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 981901273039798348) (lf 11611234443) (lf 11611234443)) (node (lf 122609573945487) (lf 1022439175700070488) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718439) (lf 8560118000500578123808) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 14630838362) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 9298194960918998990938) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 7231844330904412749838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 7674701315354766327856) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 139649520484396) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998078618) (lf 1022424877485293588) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353237) (lf 7010510426915794632724) (lf 16980353237) (lf 16980353237)) (lf 3490079)) (node (node (lf 11208532131) (lf 126450682921014) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1022425978204897318) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 8560117995003019984918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457359))) (node (node (node (lf 598057) (lf 1035926879268028468) (lf 598057) (lf 598057)) (node (lf 130304007577765) (lf 917580) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965263) (lf 6789077436038792790028) (lf 7583965263) (lf 7583965263)) (node (lf 958547) (lf 8560262115688654241824) (lf 958547) (lf 958547))) (node (node (lf 7674638256168252850316) (lf 138547525812336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 17046683760) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 828740400788733966) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555360443678942) (lf 8117423177522647384120) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14698111115) (lf 963865985285799982) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696718380) (lf 1022431474689376278) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 140202699612367) (lf 990873288056471572) (lf 140202699612367) (lf 140202699612367)) (lf 3457327)) (node (node (lf 6641602578041397330052) (lf 864793390553235514) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 101161714024504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638233256) (lf 8560262110191096102934) (lf 15638233256) (lf 15638233256)) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3211625) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 12483166266) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 124809065988156) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 855768595756974106) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 12886007872) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 139651802185806) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 7674701295563557027852) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 7674638259462424887334) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981059645284720644) (lf 9297996777246626889772) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 1022438071088152588) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189211) (lf 675621311992741908) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 8560181067388035842110) (lf 3514795) (lf 3514795))) (node (node (lf 2214813711) (lf 981883680853688372) (lf 2214813711) (lf 2214813711)) (node (lf 35738356260913) (lf 1022418281220735008) (lf 35738356260913) (lf 35738356260913)) (node (lf 663585) (lf 6789122477532624715798) (lf 663585) (lf 663585)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 125357211287616) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 1044959921273897028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 7674593220167616217120) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 116555749425159) (lf 5301985295) (lf 5301985295)) (node (lf 91880723694654925561987088) (lf 981902374027870294) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330785989) (lf 8117243010447808053262) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800631) (lf 7969885243834116915238) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (node (lf 105565532881048) (lf 1022435872199081998) (lf 105565532881048) (lf 105565532881048)) (node (lf 6241869901) (lf 7674566191972782178324) (lf 6241869901) (lf 6241869901)) (lf 3178773)) (node (node (lf 6375858199) (lf 1026919678603984948) (lf 6375858199) (lf 6375858199)) (node (lf 106115624272048) (lf 1022424878559035428) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307766132933) (lf 6789194535126662774806) (lf 130307766132933) (lf 130307766132933)) (lf 3162439))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 1144030862041055308) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 1044959923018727518) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718383) (lf 1044923081459990560) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 125353386180708) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 138553095848026) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 8191075022739054264334) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566525) (lf 7674737344151785357360) (lf 8389566525) (lf 8389566525))) (node (node (lf 12416393365) (lf 7084387489496965791790) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026805) (lf 1022439171136667668) (lf 35738222026805) (lf 35738222026805)) (node (lf 6376087631) (lf 7674638249566820237332) (lf 6376087631) (lf 6376087631)) (lf 3260709)) (node (node (lf 55528894308389) (lf 1026937269984591926) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943860034904068) (lf 1044959919260631078) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 1044917583901851670) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829))) (node (node (node (lf 1384583) (lf 126452897726518) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907620) (lf 17046683724) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7583965257) (lf 6493947545257412608012) (lf 7583965257) (lf 7583965257)) (node (lf 811059) (lf 792723698397610020) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 17046741118) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 1022395190134030348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 855761998687207438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9408965512754617893054) (lf 8560226100085774745656) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805797005) (lf 1026916380069101614) (lf 10805797005) (lf 10805797005)) (node (lf 34638576148527) (lf 1022439171270885398) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376103969) (lf 7969930269934786052116) (lf 6376103969) (lf 6376103969)) (lf 3244337)) (node (node (lf 8412526040113757855876) (lf 102262098198586) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963883583311200390) (lf 1022425979412856888) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 909387) (lf 7674566195271317061658) (lf 909387) (lf 909387)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 139650460008506) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 124809468690492) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 7969849208440028119066) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 9060614220) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 981901274516242516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 6493920524759159963662) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 7674674288259443916838) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957909) (lf 9298023798844391161900) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 1022401787338113038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584816600607743361050) (lf 7969669061156398088212) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 7969930296323065118788) (lf 3211529) (lf 3211529))) (node (node (lf 4228128791) (lf 1144013269854945332) (lf 4228128791) (lf 4228128791)) (node (lf 4362575929) (lf 1022424878290599968) (lf 4362575929) (lf 4362575929)) (node (lf 811075) (lf 7969714098252183502870) (lf 811075) (lf 811075)) (lf 3522875))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 1144019866925006912) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 1022439174492110918) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 7305703374689027883040) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 117656804786262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526761) (lf 9298194958719975735382) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704738771141) (lf 7231817309306648477710) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 7674674293757002055728) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893719) (lf 119858310889516) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 1022399588717477908) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605901) (lf 6493992585651732906004) (lf 68725718605901) (lf 68725718605901)) (lf 3293461)) (node (node (lf 10551960982613441822734) (lf 12080513076) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4765294659) (lf 1022438072698765348) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 8117360108436166410262) (lf 134705543946405) (lf 134705543946405)) (lf 3375437))) (node (node (node (lf 1630343) (lf 810742499986800684) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 14630469708) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781587041621250719886) (lf 7674485122781442850828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194665) (lf 7674737335355692335136) (lf 7584194665) (lf 7584194665))) (node (node (lf 11879456911) (lf 15435874309) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 15301738596) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 7010510423617259749390) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105000128748) (lf 8560226095687728234544) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14564139161) (lf 9371810776238875213870) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 1022407285433204758) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 828743699323617300) (lf 778327) (lf 778327)) (lf 3309863)) (node (node (lf 88255274414891845003001860) (lf 14630469686) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276495052932) (lf 1022425978875985968) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807456308923179341512744) (lf 8117423158830949711894) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359063))) (node (node (node (lf 1253521) (lf 138547525812278) (lf 1253521) (lf 1253521)) (node (lf 1062946280693858444) (lf 117661569302606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712272) (lf 7674566187574735667212) (lf 1712272) (lf 1712272)) (node (lf 2007267) (lf 7674674287159932289060) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 9297942734051098345516) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1022405085738827788) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 7969849201842958352398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040449) (lf 882809985133166652) (lf 1040449) (lf 1040449))) (node (node (lf 14832328845) (lf 11677859886) (lf 14832328845) (lf 14832328845)) (node (lf 69823216705583) (lf 1022408385213284378) (lf 69823216705583) (lf 69823216705583)) (node (lf 778321) (lf 8560280123490093989908) (lf 778321) (lf 778321)) (lf 3424565)) (node (node (lf 88858040197222780681601030) (lf 927843785336537146) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 1044959920468590648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 8560009910810986151962) (lf 614443) (lf 614443)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 927847083871420480) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1022431477373730878) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 8191291202118238208026) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887652990688889487364) (lf 1105996) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 125358553464916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 7674512145478718750734) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 972868784883204134) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691192343) (lf 11543347244) (lf 3691192343) (lf 3691192343)) (node (lf 94298575369917379513745432) (lf 1022413881966198798) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 122610245001371) (lf 6493947549655459119124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 8191327260602071187536) (lf 3326217) (lf 3326217))) (node (node (lf 6375858209) (lf 8412670159695316156468) (lf 6375858209) (lf 6375858209)) (node (lf 35737953509409) (lf 1022438072430329888) (lf 35737953509409) (lf 35737953509409)) (node (lf 1859779) (lf 6789140491931134230550) (lf 1859779) (lf 1859779)) (lf 3350935))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 3959775243) (lf 981897974504865868) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929432590) (lf 1022438075651555408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 8560081971703559094304) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1135024762902249558) (lf 1140973581) (lf 1140973581)) (node (lf 106114751766697) (lf 139652339056726) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002018649834406084) (lf 8191048001141289992206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040507) (lf 936845484885508144) (lf 1040507) (lf 1040507))) (node (node (lf 3825475609) (lf 11543642156) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 1022413882368851988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718556749) (lf 7231862348601457147924) (lf 68725718556749) (lf 68725718556749)) (lf 3326231)) (node (node (lf 12953329817) (lf 139650057355316) (lf 12953329817) (lf 12953329817)) (node (lf 13624729795) (lf 91266109374502) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 7010591492808599076886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490125))) (node (node (node (lf 335889) (lf 11678048302) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 15301640268) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 6493920523659648335884) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 8191291205416773091360) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 917509) (lf 14026940557) (lf 14026940557)) (node (lf 837768498751226002) (lf 138553901154406) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 7674638246268285353998) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523604031) (lf 936849882932019256) (lf 8523604031) (lf 8523604031))) (node (node (lf 6107389979) (lf 927837188266770478) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311917) (lf 82470016352278) (lf 68723839311917) (lf 68723839311917)) (node (lf 6376087631) (lf 8560117993903508357140) (lf 6376087631) (lf 6376087631)) (lf 3457325)) (node (node (lf 99517413531813) (lf 917558) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 1022435874480783408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638249700) (lf 7969930271034297679894) (lf 15638249700) (lf 15638249700)) (lf 3490135))) (node (node (node (lf 1138699) (lf 105562176585792) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 1026933972255146062) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 8560036924712169029644) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 936838887815741476) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 810742496027377708) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 1022418279878557708) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691760790363645214744) (lf 8560226076996030562318) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 925761) (lf 999903577189630012) (lf 925761) (lf 925761))) (node (node (lf 14832279693) (lf 954862082686631988) (lf 14832279693) (lf 14832279693)) (node (lf 106115691405487) (lf 1022425977399590938) (lf 106115691405487) (lf 106115691405487)) (node (lf 761945) (lf 7010456384819777716246) (lf 761945) (lf 761945)) (lf 3506487)) (node (node (lf 783718705347707014) (lf 9371900854828492554298) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 138001460478012) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 8560036932408750424090) (lf 2056429) (lf 2056429)) (lf 3457381))))) (node (node (node (node (node (lf 155655) (lf 3506535) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 1026922977138868282) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 114355853721660) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 8560081968405024210970) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 105560632983559) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 13825343566) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 8560117989505461846028) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 7674728330355460833316) (lf 1859795) (lf 1859795))) (node (node (lf 10182836929063844724740) (lf 11543167020) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 1022425976460066828) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564376728) (lf 6124994653782087483412) (lf 14564376728) (lf 14564376728)) (node (lf 3293443) (lf 990910671452045372) (lf 3293443) (lf 3293443))) (node (node (lf 120956615032972) (lf 9371783757939645825076) (lf 120956615032972) (lf 120956615032972)) (node (lf 139650863194298) (lf 1022407286104293408) (lf 139650863194298) (lf 139650863194298)) (node (lf 729169) (lf 8191048005539336503318) (lf 729169) (lf 729169)) (lf 3277113))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 117660629778496) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 1022435875822960708) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 6494001599448057430048) (lf 8389501005) (lf 8389501005))) (node (node (lf 11611021453) (lf 13825515598) (lf 11611021453) (lf 11611021453)) (node (lf 62126769446957) (lf 138552693194836) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 7231799294908138962958) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 7969849215037097885734) (lf 16443416757) (lf 16443416757))) (node (node (lf 963853893275631750) (lf 7896161321232462676012) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115288703129) (lf 1022425976594284558) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956382669815962) (lf 6493974571253223391252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293453)) (node (node (lf 6375563279) (lf 117659824472116) (lf 6375563279) (lf 6375563279)) (node (lf 106115691389089) (lf 1022418281489170468) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304280644) (lf 7674593214670058078230) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260741))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 116555749425228) (lf 12550791339) (lf 12550791339)) (node (lf 122609439695047) (lf 1044959922616074328) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911055) (lf 936836688792485920) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 1135026961925505114) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912512144) (lf 14630649946) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 9003002018649834291348) (lf 7674566188674247294990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 7969849220534656024624) (lf 2056411) (lf 2056411))) (node (node (lf 12416393367) (lf 810743597954924590) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998013082) (lf 1022425976996937748) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138553297944788) (lf 8560036929110215540756) (lf 138553297944788) (lf 138553297944788)) (lf 3522847)) (node (node (lf 12013838499) (lf 622646) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 1022431475763118118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 855766396733718550) (lf 131407143297191) (lf 131407143297191)) (lf 3490127))) (node (node (node (lf 79791760605869320014184452) (lf 12080685108) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 138546787516492) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 7674521151578461880332) (lf 62127843418185) (lf 62127843418185)) (node (lf 958515) (lf 8560289137286418513952) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 139647037456496) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 1144052852273938544) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 7010591488410552565774) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555360443678910) (lf 8560145035292481929272) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698373275) (lf 117659421818926) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 972859989528608790) (lf 1564735) (lf 1564735)) (node (lf 140202699579599) (lf 1044916484390223892) (lf 140202699579599) (lf 140202699579599)) (lf 3506479)) (node (node (lf 8412490009117514285188) (lf 105565599039546) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486173379) (lf 124806918275128) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 8560289131788860375062) (lf 893003) (lf 893003)) (lf 3391835)))) (node (node (node (node (lf 548875) (lf 3228009) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 1135009369001164858) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 120952923586620) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 936833390257602586) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 1135012668274344000) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 963886876006727764) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 8560145011103226118156) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 8560081975002093977638) (lf 2007157) (lf 2007157))) (node (node (lf 12147925139) (lf 8412580083304722071596) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508519) (lf 1022439170599796748) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961290) (lf 7010438369321756573716) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 8117504245614475083838) (lf 3547567) (lf 3547567))) (node (node (lf 4228128795) (lf 98963563315252) (lf 4228128795) (lf 4228128795)) (node (lf 35738356228145) (lf 87967574491168) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986931216839938277408) (lf 7010483406417541988374) (lf 12986931216839938277408) (lf 12986931216839938277408)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 126456722931776) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1022431477910601798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 8560036935707285307424) (lf 16980484269) (lf 16980484269))) (node (node (lf 113811198713999) (lf 14228168788) (lf 113811198713999) (lf 113811198713999)) (node (lf 91882494582086001678942224) (lf 119861129461846) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237829) (lf 8559964868217642598414) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798679) (lf 8560181054193896308774) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 9298113870836938735660) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 1022438071222370318) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389369947) (lf 7969714097152671875092) (lf 8389369947) (lf 8389369947)) (lf 3195157)) (node (node (lf 10551960982613844508694) (lf 125356405981236) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 106115624272032) (lf 1022425978070679588) (lf 106115624272032) (lf 106115624272032)) (node (lf 130307766132901) (lf 7010555464011580047382) (lf 130307766132901) (lf 130307766132901)) (lf 3211591))) (node (node (node (lf 1171591) (lf 3506559) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 117655261069388) (lf 1417261) (lf 1417261)) (node (lf 131406606491791) (lf 5903597691702104670220) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211049) (lf 7674701306558673305632) (lf 7584211049) (lf 7584211049))) (node (node (lf 5436219409) (lf 15301910628) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 8560009904213916385294) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389369917) (lf 7969930285327948841008) (lf 8389369917) (lf 8389369917))) (node (node (lf 14563877013) (lf 102266258800686) (lf 14563877013) (lf 14563877013)) (node (lf 35738222026797) (lf 1044959918052671508) (lf 35738222026797) (lf 35738222026797)) (node (lf 8523604059) (lf 7969786154746709934100) (lf 8523604059) (lf 8523604059)) (lf 3309861)) (node (node (lf 55528894341157) (lf 1035944469373550646) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 96763667513392) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 7305766419586253045782) (lf 1908841) (lf 1908841)) (lf 3424597))) (node (node (node (lf 1187973) (lf 9060614198) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 1144052852273938508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712334) (lf 7010456379322219577356) (lf 1712334) (lf 1712334)) (node (lf 679987) (lf 828752495416639524) (lf 679987) (lf 679987))) (node (node (lf 82814444134824463330082835) (lf 17046757502) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025196665124454420) (lf 1022398488668962828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 936826793187835918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040509) (lf 8560262128882793775160) (lf 1040509) (lf 1040509))) (node (node (lf 14832378011) (lf 125356003328046) (lf 14832378011) (lf 14832378011)) (node (lf 4228341815) (lf 1044959918186889238) (lf 4228341815) (lf 4228341815)) (node (lf 6376071249) (lf 8191291198819703324692) (lf 6376071249) (lf 6376071249)) (lf 3260721)) (node (node (lf 1368103) (lf 12482871354) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 1022431476971077688) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909355) (lf 7969714100451206758426) (lf 909355) (lf 909355)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 9372080998813587701818) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 127550328954940) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 8117423161029972967450) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 622597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 119860995244116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369429) (lf 6789068429939049660430) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564565) (lf 8117396146029278461990) (lf 7852564565) (lf 7852564565))) (node (node (lf 14295670933) (lf 9371810775139363586092) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730988573316399126) (lf 1022405085873045518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 8191029990041315360788) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 8560226106682844512324) (lf 3227913) (lf 3227913))) (node (node (lf 6375612439) (lf 7822347327737772490804) (lf 6375612439) (lf 6375612439)) (node (lf 35738221944865) (lf 1022425977802244128) (lf 35738221944865) (lf 35738221944865)) (node (lf 811043) (lf 8117288050842128351254) (lf 811043) (lf 811043)) (lf 3244349))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 3154468899) (lf 138551351017536) (lf 3154468899) (lf 3154468899)) (node (lf 43435743043599) (lf 1044959921408114758) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 7674638256163890004000) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190414786694) (lf 14362001413) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 106114751783085) (lf 14362214486) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 7674539167076483022862) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783959) (lf 7969822198936891752496) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797333) (lf 9298140892434703007788) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 1022405086275698708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 6789140490831622602772) (lf 6241820749) (lf 6241820749)) (lf 3326229)) (node (node (lf 1318945) (lf 1135006070466281524) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 1022439172210409508) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229124) (lf 8191147084731138834454) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391821))) (node (node (node (lf 204807) (lf 11543814188) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 1135026961187029068) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 8559928838321111941132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695729) (lf 7969885240535582031904) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14026940559) (lf 15436128358) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 138553766936676) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 7674593210272011567118) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105000128732) (lf 8560280138883256778800) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1269787) (lf 927837185985052718) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1022408384944848918) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 7010591491709087449108) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 99517413499043) (lf 1035953265466703926) (lf 99517413499043) (lf 99517413499043)) (node (lf 125358554259588) (lf 936845486160740400) (lf 125358554259588) (lf 125358554259588)) (node (lf 13282128667113555558440) (lf 8191210135125922136086) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408215))) (node (node (node (lf 1384593) (lf 102263641997370) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 981897975981359182) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 7969714092754625363980) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 7969822192339821985828) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 9371729710346070769708) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 1022407284762116108) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 8117423154432903200782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024113) (lf 891817184522125372) (lf 1024113) (lf 1024113))) (node (node (lf 10805747853) (lf 1135002771931398190) (lf 10805747853) (lf 10805747853)) (node (lf 4228309039) (lf 84669039607834) (lf 4228309039) (lf 4228309039)) (node (lf 6376005665) (lf 8560289130689348747284) (lf 6376005665) (lf 6376005665)) (lf 3408183)) (node (node (lf 88859811084653856798556166) (lf 113262180548666) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 1130531062167699512) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 6494001596149522546714) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 113262583201856) (lf 11879653543) (lf 11879653543)) (node (lf 981897982089117834) (lf 1022439173955239998) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194605) (lf 8560226083593100328986) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797105876965343236) (lf 138547525812300) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 9298185950421209350228) (lf 1450033) (lf 1450033)) (node (lf 64327403610133) (lf 8559955861018387841038) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549845) (lf 990883183661121574) (lf 16980549845) (lf 16980549845))) (node (node (lf 3691175955) (lf 1135001672419475500) (lf 3691175955) (lf 3691175955)) (node (lf 11511025036863824265240) (lf 1022418280012775438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 6789095454835348815892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 8560262142076933308496) (lf 3178765) (lf 3178765))) (node (node (lf 1812127759) (lf 954862084565925940) (lf 1812127759) (lf 1812127759)) (node (lf 4362543153) (lf 1022439171941974048) (lf 4362543153) (lf 4362543153)) (node (lf 1859747) (lf 738672806287671318) (lf 1859747) (lf 1859747)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 113257214492748) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 1044959922079203408) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 828750296393383968) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 1035947770123173978) (lf 2214731791) (lf 2214731791)) (node (lf 106114751766673) (lf 1026940569324912730) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117540287063797563540) (lf 6125039686479826386958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007707) (lf 972874282441343024) (lf 1007707) (lf 1007707))) (node (node (lf 5972959257) (lf 1135001672419770412) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 1022418280415428628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053766869) (lf 7674584206371291693076) (lf 139103053766869) (lf 139103053766869)) (lf 3408159)) (node (node (lf 12953329809) (lf 9372080995515052818484) (lf 12953329809) (lf 12953329809)) (node (lf 14161600707) (lf 124805710315558) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7674674279463350894614) (lf 1892455) (lf 1892455)) (lf 3359055))) (node (node (node (lf 598033) (lf 1135002772669693998) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 1135032458745249868) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465229) (lf 7674512144379207122956) (lf 5436465229) (lf 5436465229)) (node (lf 7583965233) (lf 8560226086891635212320) (lf 7583965233) (lf 7583965233))) (node (node (lf 11879587985) (lf 1089648) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 7969786151448175050766) (lf 122610110881943) (lf 122610110881943)) (node (lf 115457101795695841518534718) (lf 972878680487854136) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627475) (lf 113261375242286) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 124804636573718) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376054863) (lf 855765297222090772) (lf 6376054863) (lf 6376054863)) (lf 3359023)) (node (node (lf 125905692598437) (lf 139646433361974) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 1022438073504071728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542568) (lf 8560226081394077073430) (lf 128108541542568) (lf 128108541542568)) (lf 3539287))) (node (node (node (lf 1006739467) (lf 954868683179196480) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 125358150811726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586627) (lf 7674638245168773726220) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 972867685371576356) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 7822230229749414133804) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 76972458213388) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441764505) (lf 8191327224318187470862) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 990899676335603772) (lf 3162371) (lf 3162371))) (node (node (lf 87971266199692) (lf 12080037940) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200686117051) (lf 1022431474957811738) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241853473) (lf 7231817313704694988822) (lf 6241853473) (lf 6241853473)) (lf 3522871)) (node (node (lf 8486285992611741450374) (lf 963872582355566650) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 107758783856700) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 6789194537325686030362) (lf 1941707) (lf 1941707)) (lf 3506533))))) (node (node (node (node (node (lf 548871) (lf 3539303) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 125356808634426) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 124808529051708) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 8191183115727181119514) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 105562176880704) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 1135020364117442638) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 882782497342455820) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 8560226089090658467876) (lf 1859763) (lf 1859763))) (node (node (lf 10182981044251920580612) (lf 7084387488397454164012) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930775) (lf 1022431474018287628) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564360344) (lf 6493929535256949604372) (lf 14564360344) (lf 14564360344)) (node (lf 3416479) (lf 7674737351848366751806) (lf 3416479) (lf 3416479))) (node (node (lf 120957017686156) (lf 105565196386356) (lf 120957017686156) (lf 120957017686156)) (node (lf 139650796044462) (lf 1022408385615937568) (lf 139650796044462) (lf 139650796044462)) (node (lf 5973352481) (lf 8559982887014198624278) (lf 5973352481) (lf 5973352481)) (lf 3309881))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 981890279399964736) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 1022438074846249028) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 6789149504627947126816) (lf 8389500973) (lf 8389500973))) (node (node (lf 774698310208405636) (lf 13825531982) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 139652204838996) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237843) (lf 7674521152677973508110) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023543) (lf 8117423167627042734118) (lf 2023543) (lf 2023543))) (node (node (lf 117657945956486) (lf 8043735273822407524396) (lf 117657945956486) (lf 117657945956486)) (node (lf 864792845361676440) (lf 936826794463068174) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 6789122476433113088020) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 4228046863) (lf 119858847760436) (lf 4228046863) (lf 4228046863)) (node (lf 106115691323553) (lf 90166597746724) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304280612) (lf 8117315072439892623382) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293509))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 14227767372) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 1022439175968505948) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 972865486348320800) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 1035953267547095140) (lf 5435957261) (lf 5435957261)) (node (lf 864788446778294416) (lf 1135026961187209306) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1761367) (lf 7969714093854136991758) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 7674728336952530599984) (lf 2056379) (lf 2056379))) (node (node (lf 14563877015) (lf 98967723868206) (lf 14563877015) (lf 14563877015)) (node (lf 1126002723126591642) (lf 1022431474555158548) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 6789194534027151147028) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 12013854883) (lf 139646433067062) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1022435873809694758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 936831191234347030) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539279))) (node (node (node (lf 1187975) (lf 102263641554998) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 139646433361996) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965261) (lf 7969669056758351577100) (lf 7583965261) (lf 7583965261)) (node (lf 974931) (lf 6789149506826970382372) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 16912523388) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 139654889193596) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 7674674275065304383502) (lf 135804653068439) (lf 135804653068439)) (node (lf 1148555360443547838) (lf 7674737348549831868472) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 981886983751221386) (lf 981880383795314734) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244535) (lf 1022435872735952918) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177982670) (lf 7674701299961603538964) (lf 122610177982670) (lf 122610177982670)) (lf 3522863)) (node (node (lf 8412526037914533249156) (lf 9298023806540972556346) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 1022421581366280248) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 7010483408616565243930) (lf 892971) (lf 892971)) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 1144016568390123578) (lf 3288670245) (lf 3288670245)) (node (lf 5167996939) (lf 124809334456380) (lf 5167996939) (lf 5167996939)) (node (lf 2056363) (lf 7231979445490303877146) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 119855827861580) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 117661971955796) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 7674728317161321299980) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 828753594928267302) (lf 8389566565) (lf 8389566565))) (node (node (lf 14295408787) (lf 8486367059599694495788) (lf 14295408787) (lf 14295408787)) (node (lf 30239992635415) (lf 1044959917515800588) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 7231799298206673846292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 8560226103384309628990) (lf 3383707) (lf 3383707))) (node (node (lf 6375612443) (lf 12080218164) (lf 6375612443) (lf 6375612443)) (node (lf 4362592305) (lf 124805307662368) (lf 4362592305) (lf 4362592305)) (node (lf 827491) (lf 7231844335302459260950) (lf 827491) (lf 827491)) (lf 3473723))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 12885819456) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1022435875957178438) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 6789194540624220913696) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 14228185172) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91882494649641645491159056) (lf 8486529212276024311894) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 134705007239381) (lf 5903651735997144842254) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986798647) (lf 8560226090190170095654) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797335) (lf 963864885774172204) (lf 2214797335) (lf 2214797335)) (node (lf 105565532782744) (lf 1022439170734014478) (lf 105565532782744) (lf 105565532782744)) (node (lf 51133398294605) (lf 8560009907512451268628) (lf 51133398294605) (lf 51133398294605)) (lf 3227925)) (node (node (lf 10551960982613844508686) (lf 9371972909123995729972) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 106115624206496) (lf 1022431475628900388) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108474179749) (lf 7674638250666331865110) (lf 128108474179749) (lf 128108474179749)) (lf 3293511))) (node (node (node (lf 1237127) (lf 810742499852582956) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 14362001484) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 6493893502061884063756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913457) (lf 7674728328156437577760) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731956877) (lf 15301927012) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 6789140487533087719438) (lf 52232641372183) (lf 52232641372183)) (node (lf 114852565098911132447113276) (lf 8117504237917893689392) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416458905) (lf 864786793483468846) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311931) (lf 1022401787874983958) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 8117360107336654782484) (lf 778331) (lf 778331)) (lf 3162407)) (node (node (lf 88253503491431971867082756) (lf 14227767350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 116561454579844) (lf 124806381404208) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243941) (lf 7674701301061115166742) (lf 62129454243941) (lf 62129454243941)) (lf 3473749))) (node (node (node (lf 1253509) (lf 1089590) (lf 1253509) (lf 1253509)) (node (lf 1062946280693907596) (lf 954876378217087054) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027440272) (lf 7674539165976971395084) (lf 14027440272) (lf 14027440272)) (node (lf 111830139851395718072385586) (lf 7010591500505180471332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 783720900679024684) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1022399588180606988) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1044913185855340558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040497) (lf 8560280143281303289912) (lf 1040497) (lf 1040497))) (node (node (lf 10403094669) (lf 1035923579323858990) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 1022405086678351898) (lf 69823216705591) (lf 69823216705591)) (node (lf 778329) (lf 8560226080294565445652) (lf 778329) (lf 778329)) (lf 3309873)) (node (node (lf 30239724199971) (lf 1135009369000869946) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035945575395639430) (lf 1022435875017654328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 8117288053041151606810) (lf 811083) (lf 811083)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 105560633081920) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 127558583386172) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 8560145018799807512602) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 1089612) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 9298140914424935563348) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076869) (lf 7010429358823966933006) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852564533) (lf 8560118003799113007142) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230218758660702340) (lf 981879282807177260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 1022407284896333838) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 8559964871516177481748) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 8560262135479863541828) (lf 3260681) (lf 3260681))) (node (node (lf 4228128783) (lf 927840486801653812) (lf 4228128783) (lf 4228128783)) (node (lf 4362575921) (lf 1022431475360464928) (lf 4362575921) (lf 4362575921)) (node (lf 1876195) (lf 8191075027137100775446) (lf 1876195) (lf 1876195)) (lf 3277117))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 139650862661696) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 1022435876628267088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 7969786161343779700768) (lf 8523735143) (lf 8523735143))) (node (node (lf 927837190347636870) (lf 14362386518) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106114751783081) (lf 1135024762163953750) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 7969687072256372719630) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 8560118009296671146032) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 1026915280557473836) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 1022407285298987028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 738671706776043540) (lf 8389369941) (lf 8389369941)) (lf 3162391)) (node (node (lf 270361) (lf 1144013269855240244) (lf 270361) (lf 270361)) (node (lf 13356277955) (lf 1044959919126413348) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 8560081966206000955414) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440973))) (node (node (node (lf 204805) (lf 837765197262700590) (lf 204805) (lf 204805)) (node (lf 90673421238059478307651620) (lf 1144034160575987788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125265038) (lf 5903624713299868942348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161873) (lf 7969930276531855818784) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805715085) (lf 15436144742) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 139653278580836) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 7969741115451901263886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105000063196) (lf 855785088431390776) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6107127827) (lf 11677564974) (lf 6107127827) (lf 6107127827)) (node (lf 35738221977645) (lf 1022413882503069718) (lf 35738221977645) (lf 35738221977645)) (node (lf 1040479) (lf 7231952420594004721684) (lf 1040479) (lf 1040479)) (lf 3375405)) (node (node (lf 125905692565667) (lf 15301640246) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 1022431476434206768) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 7969876227838769135638) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424599))) (node (node (node (lf 1384601) (lf 12483338298) (lf 1384601) (lf 1384601)) (node (lf 34637904994343) (lf 119860592590926) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107603027) (lf 8560009903114404757516) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 855774093315112996) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 6862999537914772619308) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 1022408384273760268) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 8191210130727875624974) (lf 1777753) (lf 1777753)) (node (lf 8389533761) (lf 972881979022753852) (lf 8389533761) (lf 8389533761))) (node (node (lf 14832378005) (lf 1144009971320356910) (lf 14832378005) (lf 14832378005)) (node (lf 8523341879) (lf 1022421579353014298) (lf 8523341879) (lf 8523341879)) (node (lf 778273) (lf 5903651740395191353366) (lf 778273) (lf 778273)) (lf 3424567)) (node (node (lf 88859811120682653817520134) (lf 954865383100809274) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 104460248924220) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 747682204565684250) (lf 1958125) (lf 1958125)) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 954868681635692608) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 1044959920871243838) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 8560289133987883630618) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797121270329483268) (lf 139647037456460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 35737416622125) (lf 14227996756) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995510293) (lf 5903633721598635327502) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 1044926379994873894) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838921751) (lf 8412643133699505373228) (lf 5838921751) (lf 5838921751)) (node (lf 11511056563710617518104) (lf 78071969841166) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9224371956933029675162) (lf 7674539170375017906196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 8560280156475442823248) (lf 3195149) (lf 3195149))) (node (node (lf 4228079639) (lf 116560312827956) (lf 4228079639) (lf 4228079639)) (node (lf 4362543137) (lf 1044959918857977888) (lf 4362543137) (lf 4362543137)) (node (lf 1876069) (lf 6494001593950499291158) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 13825065036) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945543) (lf 1130531063778312272) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735087) (lf 7674674284960909033504) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 119855828041818) (lf 3288473615) (lf 3288473615)) (node (lf 864788446912544936) (lf 125358956118106) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9003002018649834406036) (lf 6493974567954688507918) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007675) (lf 990888681219260464) (lf 1007675) (lf 1007675))) (node (node (lf 5973155865) (lf 1144008871808729132) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 81370504724500) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 6789149498030877360148) (lf 14832853205) (lf 14832853205)) (lf 3440927)) (node (node (lf 105563922038928) (lf 12482723894) (lf 105563922038928) (lf 105563922038928)) (node (lf 8338874188302428700867) (lf 1022421580158320678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 7969822184643240591382) (lf 57731273252903) (lf 57731273252903)) (lf 3408207))) (node (node (node (lf 335897) (lf 98964972421172) (lf 335897) (lf 335897)) (node (lf 95119232770189) (lf 126451354222668) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 8559955859918876213260) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225344864161882050265136) (lf 8117540257918819696672) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14027071633) (lf 917511) (lf 14027071633) (lf 14027071633)) (node (lf 33538661834773) (lf 9372081023002843512934) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441649815) (lf 8191147080333092323342) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310257855) (lf 1044936275599523896) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698111123) (lf 954858786031042606) (lf 14698111123) (lf 14698111123)) (node (lf 11658630518499585720364) (lf 1022424877619511318) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 122610245099727) (lf 882786895388966932) (lf 122610245099727) (lf 122610245099727)) (lf 3408175)) (node (node (lf 125906229469349) (lf 16912449590) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1022439173015715888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 8117540252421261557782) (lf 128108541542568) (lf 128108541542568)) (lf 3211609))) (node (node (node (lf 1812045835) (lf 981890280943468608) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 9298185947122674466894) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 8560081960708442816524) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 990882084149493796) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 8043591158634331406380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 124803965485068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564376788) (lf 8560262105793049591822) (lf 14564376788) (lf 14564376788)) (node (lf 3195139) (lf 972891874627551292) (lf 3195139) (lf 3195139))) (node (node (lf 990879889287708812) (lf 7084387492795500675124) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200686117039) (lf 1022438072027676698) (lf 140200686117039) (lf 140200686117039)) (node (lf 761937) (lf 7674539171474529533974) (lf 761937) (lf 761937)) (lf 3178809)) (node (node (lf 1035920284480454790) (lf 117660227125306) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 124807723647036) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 7010555466210603302938) (lf 1941675) (lf 1941675)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p24312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cde41b8736905320f4414866e91f325fc483835311f125fe1aa835d12fd1cb641c872c94932a5c294852b14912a5e52a8535152d3efe0a381228eef20d43bb482b906a20ac3374fbd90061e3a38fc8390e3d3ee60a880dd00f13ede06f80789f2b054c03c44c5890e0ef41f544bd897a19d42624f2781be11c23ebc6c30c963e523c9c6bd059e056c79c850f0e831e4c3ce87ec88771d0421d85850b1613540d887d7106a1cfa3a0c7c10f8620d441287d70e8213542c481b08bf71b0c35986430dc915463588f268a431b0434e85430da113ce2a889810a42269c2fd89b9131e14ac2794fa781ba06fa7c2c4d71ef320d43eb45fb8aa226047bc89bb0bfe17ec2fb8f848a4315444c08f79137617fc2fd85f70a4226e47c2c6f9130e0df47bfcfa70dc914862a889810a423de44dd85ff0bf626cc37d898706fa0d1428b8f3e903318cc22f85f5102a10da3e2c7f50f8915467bf89b90c5a24041198629135a163c4c789b30d7e18542fd85f70aa23de44dd86e90dc60d9435989b112fa18c41678f85134e10342fa8819104a1e3c79c4f859efe26e47bc89bb0bf617dc2a886e30cf617f42a0851c928f038403c455193663e147dc89a70a8e3dfc4dc862d120208cc31489ad0b1e263c4d986bf0c2a17ec7db85610ac626944cc86fb08ba102c4c385f510361fd43e28551087226c405586b31e9e251a7dcc98f0a563ee27ddc79d0f253ee64d98f851efe26e44c7840d0a8e18b448082330c5226b42c789b30d7e18547db85f5103220943f4815b0a213ede2fd86310c6a26c44a386b31e9e1bec4c34fb5856a0a4a7d9c2b5052d3e1e3bc8803904a200a7c1c5f51f0e1e3a217c58f0fee1ecc2d48255085d0d9e35f83671f053ec623d85490a193ebe35f815b0a9e14427d6c0e108e51ef642287bc9f1716447c54fab81a602c27c9c6090d0a148a793c11f06293c963638f25068e3c9c16b82d91f253cfe36386d50dae19dc79f47178e2e0192792c6c70c2209241258f248f0720cc3c14815902a20f43df47878fde1e1a7d4c47b09a53e9e33e83409f4b20642fa4f918d8e1a2416b82d91f221492795c6c7048a0dec1a247e3848a184a387c6c7048a0e0432583410cfa1baa36cc8450fc514867d086c70e1e269c2a081650a3e148433a85fd0db11c3e7d08f2b131e13ce20686bd09e61b1c7a589ad0c423e8c4cf876707861f8c38787b30852119c4d94fa38d3a150c36a4f2b9e5605947d14f2b8a4e3e843638f2b068e1a2428f8fa3934e14ac4c74f2b8a4e17fc3088f2b0a42267c29489a69f433dfc4dc4cf7815633da6eac11f1ba93dce0328f7306413e6e07a81289f3313e426942c38906121401842bf858601d415f44f39f3213cc7cd89a689e713cc2ac89a49f3313cc4d28f990ab2269a7ccc5470d8e3e640b285249f333e642ab89bb0a8e1b1c33d86e29f3313cc4d28557137619242ae899889e7155c4dd84f30c923e62279c55713761ad42a386c70dc513b6279867b09d93e7e0f88ea6882f105c20980308b8716442e14f9d8b3219141f486b70b953e6e20a8f998aaa26627cbc6b50dc53e561c086e49efb16642ce81fc885710ac7be87b30cd2204e38788130be93ca62fa827d102a20f43af47eb8fd63ca47a4470b8e161faa3f2c83d0fc93e4e20d8f91883200c23dcc59b0b3a00c23c5c8250f711d9e23b852f0a191c260e382028e0f1bb44dc44358b221e2c3c787070e121d7c3ff88190506170c21a85f48e1b1c343b348018b821d8441a88009f1f08dc13e4f8d84620a8413e432b865617d27c5c3d90b853e262fa87e91f0f209440c4f858dde26ea7c1c2cf06693e0611b82cf06793dfe37a89b289a311d42684f7d8a1a10ac7bdc7e3108a1eca7bcc6ef13653dde3f1884510751d8e41287629eeb01440fd86471ea53dce3c28717903e1c5a7b8c3b707d90c0e01f821b0386079a17cc2f90cee0c0a7b7c051043a0a140fd4f6d85a20d0272ac67d0d1213aa729ce531caa0fdc72b4f6b9ed6398c2028e569ed7101c2018e5c9ca70fe42018e529ed300f40a580788b8b16642e286129ecf070c0f24f658b2e166c1e84e519eca184c36281669c9f393c72883fd1cb9111622283bb07d5393e20284011c9d3d9636382410c253d8e0a98f6180a2087c03c4f5f8706192c1c24f5d842a0e4418d4f5b80a601e27acc6590cba39727abc5990d861acc3454f5582ea0c023a4c8390e91006602880189ea7086c02881c303fd3d461428200803307fc00c80788403014410e82008f5720dc3d541b3867a06cc3c5883d0e791e2635c86630a220cdc3f186650e1e20ec36746638d721e243c8870f0e1620ec3f5850f0a22198c2f286ce9e9f192c1bf86e49e9b0dc405581ae9e971b04314869b0da53d2635d86ab06ee1b727a3c82b106a1e327a2c7bb0bea1c2c40d4f43908a1e227a0c45d081610aa246c48d0a493cc63638f309e67163c34b86231e653cfe2ff83409e7b0b441804f3b8fc611dc1e1870f0f92128a2dac5970b693ce60ad833c9e6f1b14243855f082a147279ac83d0f153cce0e685a89e6309041a24f2f82b608dc287866d06790cae41e881486530cac03b83289e5b1af40ad83389e571a7436c4f298e162132793c5230d120d1a792c523091b123424780308aa3154420583d9086d3c8e0398077058d23c611b823311e1) (q (ReplayFast.packedGroup 6 0x405e168868aa02b09047b650138492092c1615011878610a21dcc3b9079d403e35986430dc5403634c882a85b7009c16d500b838a078a792c1651e4940261db83eaa00f188427c869508ea14d4802c3c3094610a43c587cea0071f6c40d50018c861acc2e585c71fff08842f14ffd824613c27fdc22103f53fe61e2879b00c93fde314869b0da13fd604684529fe720a44234ff18e16206a29ec69d0a793fbe1e18f389fdb022c0574feb81ea05140914fe982a614127f3c22d0bb93f961208346900b08b42f047ff882211ec3ff88050fca1f143ed8515087a067426b4fe38ede1c4a7f0c24506813c467bb85109cc7398c6f181931e213f7e04580b692ff18844bf4f398a5e3ce43b34f779eee1b3a7eec1210e6e1c0a7edc08b01610ae615c82b700f13f663148520902314ac20688109faf192c7cb4fd586fe3f4e32586e88a7b14f436a4fd18b4a3f3e25187d10ff93f3606a80b49f6319247cb4fa589b614127c6c47b0a6610342864f81844607aa7bfc4770822143215ec2bd057601e279cc4a30f9a1f9a797c02d02453cb607a812285631c4c3b782b09bd313b4275848b024525fe1e185a4908b08dc19e483d8456178241cc6490dc520de06980b4906b08c43fc44518c0a1142419c3b707dd20c641587e70a1d20be37e87028ecf10343b3443b8aaa10ea21ac641086910ae35e842a885f188c2174819881620620d9c6bf036520b61b88f2e904f08cc796408d809a0232412c5971bd11e4e1b68792891b1b1424642818b220a0240fc6c31efd207635f8f3886b70d6c4bf41fd80a207f2408c6bd1f610c9e0a28326901b18d47c647f586d63e023b3c6bd0ecd0ce635f83388b4b163c2d24105806a04120e8c03703a1074e01b81d2839f00dc0e743c780720f1a1e2c03907890f2601c83c8813700cc04d409d8066027204fc033013d0486023812083eb01240fa41f7809207da0f9c04903e5042e01a810a879700e41e541f9809207e2084c0350211041e01a810687bb012c1ee43df80960f7a1edc04b07b50f8e02583e287c3012c1f047b5907a1ed23e5c83d0f951ca642287288fa721143e94013903e004a3d2c81f0f491d2e40f874a8e47207c391476d903e1db2380c8330e011e8e419880c8f3b20cc3d1472f90661cba3bec79d0ef91d163ce87448fb71fd43ed47d18fea1f423ddc7f50f751d0e3fa87428ff320947d240ed906a03b23b9c8350ee51f3641a87cc8f5320d43fc479b8f361ea2407c79b10211ec63cd87b08fdf1fbc40747998fde1e623b7c7ef0edd1d4e3f787528e9b1fbc3a646ff90721bfa3d0c8390f411bf641b86fc8e9f20dc3a7466f906219ba40dc82f0cdd205e416866e8e53209c33745f5903a17d238dc81b0be91c6640b85f481db1ca407640658e360192389c71900c91c4638980648e071c4403240138e06004a382c70500251c0638080128dff1bfc0094fcb8786188434a842d012e09c40e485a8866b1afc19a433d8d7e0cf219bc6bf066d0cee35f833a8d9f1ae436746dd8d761b72288c6bd0a21145635e85148a1b1af4286450f8d7a143a289c6bd0a25169e2c785a68b53163c2d44fbf809e3efa7d5c04d1f55131602984c49f2f1b0c7cb470980a21c227bac21b1ee93e8e3608fa29ee3014c7b84f9b809e3e6a7b6c6c71ed9111602984449ecf086c7b34f4f8d863d3a0fdc05103f507fe02881fe8407014410143ef80a60fba1f9c05307e50fb602983ec87d7014c1f543f180a60fc2373c6c30dcd1b9636186e48dd31b0c37446e38d861b8a375c6c30dd5079601f81e48a3f1b1428f43498d8e0d22292c6c50a491476362851c8a471b1429146d58d821b521dfc59b077d02ce02680b2816f013405b45cb8b32172a092c04f024904a60278128824f013c09340b5809a02d2057c04d015d02c602680b0814f00ec0534117807a045a091c04f024516de2cb85b68b73165c2dc45c98b3217222e3c5990b8d078e01f81e283d700fc0f541e7807e079a0f4c03f03d10f4602083d0879f01041e743d380820f4a1eac04107a90d06363834086871b1c1a143458d8e0d121a3c6c7068d16ee2cb85ba8daf1b0436b46d38d821b4a368c6c10da1280e35c8a0299b300fc66c4f938d8a3e4a7bec0511ef93d960208f649e5b0d547964815902a17d2796c15b0cc63cb237ec6fd00253d1e7a38282811b02bc0468951811e184a479cfcb11e62544150891291e70a8c15288f29f9728c44ba829f12790ef61f7859b077a1a2a77fc489091600c2758ceb11c8a16147234eb18b16162477f40958c16182404a87b89c633ac471e839d1c613ac61cf83a11d613f260168025083937be0c38181010a029a501c6bd0d7e280a12bc623039a095a6f4c59d0c16079c1364d958b1e16445684d8f8816117421c4cd980d600840f34cc39986363c0ce8de8999337bc6ca819d19911dc666c839d19c517062c8863b0d5e07c42e042ed8d1e187c2c786b90fee1dc441d85a905da127c367475b904a1d6a7e3c06f00da06fa7e2c1f11d213f0e14e827c9f0710247c147c3904a1f0a7e0c03d0076005c00a818702fa145c0b3436784660d341b347598ff220d43ac4f478ec61e3a400cf470cdd0a0631d86af03e22004140475d908a1d7254bc2071795241e7bd84288ff720943fd471590661c540324285828a01e20fec28503f9) (ReplayFast.packedGroup 6 0x11e44fb8fd713b511e623b89db0fd611e435e86ab106111e634a8a04847308e44ce42038406150c4ed8f4b0d7a149c23c86ab0b4e3d24424884709d6421436986770d1a17ac3348477148a2a6420686210a220cac0aa822f068d17ae35e850d0bde103441582cb131913ae35e85ff0c2a18b42f4866908ee2914494840d0a220cac0aa823109d517a635e850f0a1a05542f7840d068e291452c82c90d2a20a22d3c5eb0c7e1444286815508ee13ae795895e88f32a8c3b38a66886f191435b83e90b8d080e4ed85430e16213435e852715c63d2431f89732092080a11dc1cd0d2e169a11cc6951355080e4d985e9153d04762f9833c8207142410140ed8a4e276c27589fd13c6056c82f86b913b613ac4fe89e302b60b3c1b687e90fce1fb43c587c31ef23eec40e83370bce17b42f9823b046608e40768543143615947f940ed8d92278c1678883110a149c50b845d1e82363c21484370176026c39087250f32150c1d9870106c6287c08e810308f203b24fec9db09d61ae44fe8ff1143615945118811142d3fc62938f7f210d27f63f38f790d72276c27589fd0aca150c7f949fd8fd21f0c4ed84eb0a12159c35a87d7129d1ae64ed84eb0a12411c51844eb8a12149c4b7903f09d61ae42b289fd02b6417a4fec9fd102227aa35cc5270a863fc2275c50912de40fc35e85270fda3eec820836d059e056c3fa881d046613ac7a786710da618b449d44eb8d7a23bc31686d30d1a1a7427586b912bd4106284896f141640fe1be903f20821b4a843c543143d421634f86d2a1070dc411b881ca103056c19d4ff19fe2056c4fb8f7f13e541fe0e682eaa0e711dc2874997931a416c4cb5071878616a2831c1e10601417e83185110aca28f2823c6f9208d40ce08a9032a08f080c51750438d6206b42c48fa8929f286c50b905b129d40f608f81b903593fce50f905114453fc6287851108ee10445374fd7859e0db47f94dd5881a3eba101cae104062b1267bc1f10aa119be3be866e8f071e0c1904ac9840625bc56489db06fa1c3c4b3837519ee1bac35a8aab20be375267bc70f12ce181c32483451fbe33dc53a4e078d6e1a2a4d1c6a30b69080e101906892c711dc08f86b109f23ea43ea87e5105217bc28647cb8d26189c83845e58f961f52101c96f13b6080c70385e49063282c54f86b988ee3fc22f2cfd50d721ad42f283650dcd1ae629386b908f620c235cc6b9134627f44b1835302b6198a2f2cfb10a4e28f450589b302b617948394e0792de0df46fcc6e70dd219f481e420392de080a65dc083006113ae33389732086282a101cfd509d6276c1018cbb10631ae441887ed1f76282c0ad87f512e532ee23d8ab49063149c286850f081a13f60ad89ea89d70df437486071ed9080e80786c30a4e276c7eb8f970d6a3ec430086e706fa20c4352820308fe13bc34584eb01ee048c0a08f710981080e4ed852710621a9425384fd0d160b4c16a8203024613d41f68029016e059c65d8d8582b6282a65dccbb1bf236140c8830b1be20e94703483194161ae4167815b208e20c2824c37b2091256e7a4907f0c7e256a83fc63d1e9141f60f082f892c727f44b1815b0fe941ee3588ab4a0f30504091496f92de2b827f9c7ed0e163eec426881d0bda3d223f5c15b0f26143c2f687ea8bd311dc35582cb0d3217a47f9850c95931bb4564507783c216da7f9c5eb0bde3fcc7a445e98d561f9c385882b109a17a47a4496f92de41a283ac6b70b9141ce1a987889f0f3e1c189507186ba1b3a837c5910d5e20aa836c2d1068541ae1b68a0ea0d31bb457148358c8220d2833c6a5022a1302832c24b0689418e288850f081a11ec5264a3d8822103451e45e58bca179c1b682cf02b60cf43a08faea09309147b641af86ea06bc5428565156a047c23d81ad2092143a830c0ab0c8209fa7f8c15b059e3fc282fc1291f3603dc1a1505d8d222a7a4b7c96f1589415e1678550a0ab01dc283496fa0aa149c4ed854512de415c57089db059e0db4293882712e6192c7a786b514c62ad449d8f8d047a0ad43f382930eee07b42a850578d7a415a4b7d05f141609d4293896f207e159432486e5103e19f433d861104820924125834302e205b40ae83af075a08a4160806d00ce01cc07080d30a0a00c422983b7098125be1ba905c90631af44af896f0d2211dc2c886af1061417e505903b12e541762b386b50dca181c1a28155150a10440d785110fd2162c3e18438a0ab4154562505b815619046c75003a006134a82cc11f0d623e6623a8f98a0ab0df4501852706fe276c82a897320af056c11b87f50f261e4423d870b1f5e10442068a3d0aca293282ac37d14153fc63c9850f0be23fc2829c61104dd411e11b87f50f261e4423b870b208e29ba546c47b08ee2a32828c11f0d6213e47d4504f823e1ac47d44439882202ac3208438a09b0b3c19b504b828e049a0d7c411015614440d790498e8a1fb2823c4111f5d411623d9043846e1e4a820c5f70bfe207a81fc6710cee1b9481ec607068140ee3258245103d40e60f88e98a06f054428350358d4a045425f50338d4a0bf2818c14f065d40be0398472a05b0b4417e4cfd9bc2064467e502b8286048a814c4951055409e3968710a04b0784811c62b0b7540860398506a03f18b4368501d869a08cc19c501b82a2141280cc2410681))) (q (ReplayFast.packedGroup 6 0x2096036807501b603844124c43972e16145cc4c338fde1c4a5b5c5990b36136c1f742ad84f20ab2564c5890b1630da0acc6fb02b12b1e1858b50950f00f45434abd976e2d341738bf2956f2e942d18be89557036c2394aa1987a19745f04a9981b611ba549c22503cd2a366198c43099a2daa543c0f1010a1ee253dc6730da10cde3f68fbb066d058e0b1815f006124b6351892c94df18ac2da484d828e2132274c41508a9138e27184e90d15299e10f81fe85af070c0f1424985ae09241a04a658b963fec2e34a4d8b76089c2da495588ce118c4aa47eb81a23fb2246c6890fd5092e308824904961232522c47b0a2928f61e185a4944f08940f54a238d6a1b9a50dc145024d1fae292841b1f21090e11f82430fd5285e06282ab01361c7c3b449fd8ff61fa22d2c5a5085227de3dd87fc93e7089c0f549eb84660cd24f3c1e10c5609aa4f1c47f0a0926ae16a810d05f92676139826f03aa090c0184997890214fc81a492d8c5641da3bec5c103e2201c3be8314924f265c493852d1259265e294853712691166236847301aa116207cc0f901ee1a2a4c6c2d704920d1a4c4c10512df0c6c3c38732926f0fd41d98107126e0f123aac5bf03e916de31585b687c316fc0fa83e10f621d524b5c74f03e609d405749678066031c381496390621c423b7c7b10e75115e08082e70936130417f899a88a3114422b42ad8e261dbc15648f991f21d1a393c3c50f361c9a4afc5e112b701dc282494f80e6141211ac0770469251649b8106897f19c433d84be926324ac27c8930926f1e6c39a447180ea11c2497c3fb0e2924a60708470924318b448cc69f0da1244e11685e2921704e407384cd024112a625484b30d1523e63a781f48de7033c37948f781f61a2a477c0e7020d22ae10d81fa915316bc2f1474d80c2017403181cf0e9a1ccc3928885820a220e004809a909b137c092484b873a0c82424c0e9020d211e21f84e507d520c6396810690531d3439947f3861607040fb47f180e611ba3f5c2d500611f8604180cf01611f6611181e68fa71a9408a82fd06021dc611281e48e8b037431f4701808201e21abc98912260d444f3434d93060d34481434b86ae0d2c48546f38106029a36ec6950d2e267a355c6a505861302334c035007200dc69d463f829e06fa2f5c14b060117a66178bc70b7e31122f2c499020d176638987ef0bb116360a2832e8abf26ec34c8aa686d308dc13f435b8382073a1acc26103c908e65a682e9176d080e47c835b069e0d6447b40ed81da150411c82030de61bb4518423981da145c4ed8f2b0a7e150410183690dda1aac5508975156e08e408f88491ef23e621b4c0ed0a2e276c1018f2b0a82157c4ad884b0f860da2101c0ed0a82080c8348ae489af0f5c26b43698dda0da454344fd8286049a076c0ed158908e61bc863f0db9080e10185410471134e0ce8cc0847303b41018a510a862a4c29381571e96276c4b38abd0c421a541e1823914ea159455584f908ea047c35884d30bca128a11cc45d0816416c27e8428840708e429f82030ac2158c29389db0df22a1c55b8aa114ca06e408f86b109f211747cc85eb0b190da6532905b12e9080e11c85630a2e080c3ec87c306d113f63de87b2847303b456386f901da08e2101c0ed13b613f411c8517023614fc101411b86fa046a27ec56112de289a1b4c15702360df44a74239958e2b245134203943e4164511411b86860d1433e86070dc903b629382030236150c27e811b1b0a03b40ac80ed0472080c2a1811b01da149c1b4450d8c4241c2275c7230e610da63f68fbb0fd21e2c7a58a0b203a0da4369869f136611f6166834b066d0da63168929123224dc23b840d0d2a3fbc1b484f90aca24ba1b4c6150c5a24a448c8921126e1174808423986d2276a11ac073058906be206842c8237046c07681598de62b8a0abc3812075046e10180ed0a4e276c0d7823902ae05642a186bd1e96046c2b28a8d0a1a10345228a4d14b2047c35884f90d2a3ea44b187d5059617a427585ff2109046e1b486bd0a12159c51e84c70d6a14343eb866908ee11f44af88ab1152291454c8a6f0156190482d81b90c4211743df87c70f861f1438d87b50e8a1fcc11a84290362163400983ff02361f8427d42398a4e417a0d7c20301da06bc0aa85430fce3de44ed82390aca2a3455a811f0d62134c35cc4f9153d08e67a587e70ee61fa44ed83890d7a14242b38a3d0d6a1f5c11c86d30cee1a7c7f283470652092c05b8389057e1fa43e187d312e61dc44cb83571242416c48c42398bfe1854316834705920b4438087c3132e0c643f58a6f14f6248411c86b88fd71f0c82d8a591232163c41a41af81da276c0d785650fda1d141b4903d156906be07689db0a4e06e428485670d6a1f5c0d789728fa73d2c3f387730fd21f0c3e986d30cee1a3434f8fe512e602ac4cb8a7b12420c6416586b88fa71f9c3b987e90f8617fc316834705920b4438080ab132e29bc53d892106321a6435c470192d623bc4a2869706321ae61ab907e8bdb03d409245eb8fa61fc22d3c9f308ba27aa101c509208e2b82076c0ed145d040e2c2842881db03b40818543040511e631686d28407080c293847909fb13f44fb8dd5148913f623b876709fa143a23cc2030a4e11e457142398d3208e2275c477131a3fbc4d544799e96) (q (ReplayFast.packedGroup 6 0x2c28a9c69f08f124862a089208a4b1814292514fa29e3d7c8a4506fa0de1e32794c5410daa19d433b8f288a4b121c2b08524a1df43bc30291489e5305942a083470c8b184429144ef807e00f418043e987d21adc3228a6489db164431d81f11e51122627784ed09120fb23f1c6c30c961f8a8a8c16520d9453e35a85610dcd45362b18838a297151c41c51498ac23e5a7f0c3811fc12b062948ac0a28f190c2e34f459e8a0a627f7c041007e16ea77fc4771fdd138e0298eff09c603fa52bc53b0a62295a8a2d0fb0d15450e01d803d02fd4506298907291eb14c447a513f85a20d1a38ac4050e2944f632087f8a277014402985caa27314c4560c55b1efd20364998ac103e2203289bc0e9020944ce2c891329037117c14c47d189461f4440d41af8a5e06ba19cc5f306710e6e1c8839b1c9544d603b85e2a217442c88c45138f1a144c2f7882aa2671ab441551318c861acc2e4512f8d7e1f9c3f6882b1f7617c419e512d83ae09aa88cc52f223144ae7328ccd03523662248c49102cd44a601f803b04d1297630d861714b9449e0168166a24b23dc0b350638d46418a891c0d9014d44866c981a9198d447e2ad8766a23b06646504245848a0d1288dc67b0a49446623b91189f971fec3c58fcaa23310342894ff58e521fda49fc229065d0a8e0c380d91bdd0a7e14f82a3127d0f9e02983e700612936303860b0c223fd214fc2a5053e25da47ac4770a250a8e15188f48fff29342f085b48b8718e41ec87ff0b8512460148490891b0cbc17f424b849612341a44313846e0b3c0f8831304fa445e3b187789437286c093814105f9444601880532221443e1688fe49e2310342998f109f0f1b5c36a85f70ce21b924f5c6af03e23e1c2e785c08c1b0b341a889ea8857103421544fb8c1a443a178c13909f5052e0a582f0931304dc4c447ff8ab61ffa1dec0530779206630d8818905b1afc416477d8d5e1df279cc4771e713fbe34a8feea223190c8884fb7809e3eda855c137215542ce20090b286b7081c1ad5115826a041a3aac20d0ea903b62a380eca0b7155482d50698dea41a24a8c14712a1436611390d89f9b110c7e645af844e16ba355c1110d5543160a090c49153089c4545113845a3ec2412c5f91049425e2fc909686b3088c1ac41fd843a07f23fac6bf0fe9409635190249eeb070c7ba4f67807e3d9a888c6b314c9443e47b809302cd43ee16a90fa8873156c21c510d84820df440f510b8e820cea7cac2291f29268e1e88029014d078e11181e292a31384092479d8d4216e2147c1e313460792123c247051e25422f2c0d508863f6a2d7c5af03cd0f1607481390bc9001e01c879d0e2a001c1e2510981a63fb2800d0010bb5441e2fb860704d5441601183d0a20708ac4a351018126024430950ff81c208ac16050fd81be11ca87dc2d3006143e611585e29157070c45550178c4a103429984289f6f050c7db46c78d8e405a20bc2d305aa105a87bc16102ba1ee287ac0d301190a66205842885230a64303829084ff18d413f50f38daa1b5c34f84f2a1e303447ed50ef890e158428e48ef825a23ba876c2e713490f8605880af086209d41f048f781fa23da875c42521d301f405d809ca1cf110c23750e5898e1412871c14d0a09438622487e0a1bf1ec4032427381aa09ca86ec4930a0d09ce22080b084d309a42ff82728d57009400f801700561aaa3b7c1210ede0f7a86dc151215d43662d785de9f63054c196483187be3ec41e447dfa0d22b8227dc4fb10621f7a86bc3df098e049a86ac3b7079d434e06384230139434603f809c94931ad42b28a48a19f08b403c50cd8902148a865c4432193035423750c7844e3d6a862c0ef0249430e32486e8925f012c49750c1802e007c03c50bf802a007403c42f585ea0bbc34548858e3e221285ec4270139136e07c90a885ef10fc26d83ea85e3045c17882f70d1542ee09a88488113021c0448612a17313742f642d784360b5a85bc075014e00a41e74963806a258a85ac0350272100c4b150b3876616fc1ee50b18d3a1b522f6c1470bd942be01d80d700f142b61fa83b307b60f147d8c7a10f59292632486ea948715947d8444b8896292429b85391485112e2968a48888f111c2258612a15703a41738104a153051c26e8124a14f1d4c0fb50a581ea3efa851c2070382074a850c62d213f19cc369509d899a2db284dc08b0f71425e3059096974b2d045d28be505d22cf284cc0bd1651425e13887d904dd42561728137020929862e78a60a127165c4d6507781fe1ee2838d07118560ff461e4a97a0ee2a5c5db435b85d20d6a848c731020d423e067908d810602ba845c03f007609c2844c07f01351f662cb859d0fb140760a684b10a0d26c680e89b0a10f0ba44cd507f861625ea5a0d07f16820b8c59b507f85ca0b9c5d445eb865217ac1975077842608345d05071880a10046115041a0821c4282fc0c301962c1a823c7150e221c84442c72d11094106396810aa07b00d401c8b4285e70bcc54942ad8cb60ab281dcb45099a2cca516c5cf145940762e789b2a0230fdc3884a938b2e16745494ff38b462e4a7f8c0c90561310e33c86850b32166c27884ef087e0fb2564cac918853f5e2f985129fa3165c2ce822703cd3ea631083c31fa13e467a08b929e93110c3f04f418b16308a660c58b1879) (ReplayFast.packedGroup 6 0x37e456c870901da07c474e47898d2614b4166815b0cc642042f38f1114c51b1e8da8ae082c305744d98ae1236a0e2429687cb10763d0c36c883f06ba1a4c834816106731af435186b50d66276c55a8ad9059611ec8994161905a282c1be89db1bf20dd40768ef882bb2b8419c878914161be451789db20d20b4447088dd06fa3db4303815d153e3ae47bc87b30dca1ad455a415d85a20df41a1815d02c209240188f6d0c1617fc14c811520c61f4c8098f3d06460f343638f57051e419c35a895e8f132b8419c893b0f1214b44134339867205548878d8486732b8419c8365202a282c3c4c36d13b50ce619c8a0b202a1be4834837d145d0d3e2068a628673456c29689e7145e0d3c33183390f11279e2968a63081a14443f68fbb22d22a7c0818ad313b6279c3fa8972a2d314b4531840d0a221fb47dd8299022a276c16787f5067a25cc834822f0c960ad47a787bd052619f43598f5306011fe655a8a8514862b8a0eac1d50ff1456e3128a62a29708a41605145a2ca24ea82bc36d20ad1ef64ed836507020dfc50587bd145d41960578fed20c94506240853f235144f61bb89da9f171ab47c5441b85321b14304841b2289447e1a890f2a0a319ec28c86e2a01b11dc806504d8b1e456a2efc5990b2e177a332c665067540c6310868f0a661b3a80bc58f0d7e08cc8b450038b1e1884205871a8777172c1dd83ea9f1b08f47c64ff1845a0cb27e2c29906020bf411290309f6b0f342614f8b8c723e2a7c6c64b1f693d161ba8fc4906b02140184815853200fc01e82fe891b0a64038803f007a01bc24647f983b219b67b391b10b9118de2c7863688c3118484141b786e215540db81b91e9914562c78621102a363a0dbc37102b610447a681b70f1e1fa47a244618cda14520dbc1b7015619042088371046e1afc2c787630f861fe441a9061050610e430b820908c23fc27a6c15b08223d3439e87e51e6a3d1628a866d108920d62c788349e731d8c7c74a798aaa29e275cc7e7228205541a148358c4620d2619c54f0205241e1288eb890370f0c7a247f9846e44f231bc3c30c4214d431b45ef8d6217ba35dc477078614bc252463788ba3d12216c40d0a5e11dc31083c30d76163c89687671dfe1fa43f387fb0f161fe43e6897f085a10a431b84a504261014063813918651a7e27c8ab885330a6437682990d3e1bbc57047b58c2e14a41e1840d0ece119c48347b38a9e414222fc47509f2117a352c5cf05011a8e4b98f4f145d117e35f82cf023e1ac48014299a3721a8c34f86a50ce20a645528ae114d2185c1e187b512f2192c3d98a8908be102c79c8acb0a5e447c7bd881a9e731b8c2b0900715711ece3d9840d229a2b2a3d9cae114861eca3dac69f0d4a0a6455286a314d20f0c8dc868d0ce21ed45448839148645342a38ab9159613e479c47b595c22a9453483c30c2e416c3df87b50a6a206a3d9cab908ce401a14cc2990f651ef61a7904c8f671a948d9453b8ab23e3214cc6f5202e46e45318ac50a761a8c30f8671229a2a1437c8299145e1ecc7a787bd2273416c4b950178d46187c8dc82dd0d1a19c423b85310dea236c46f8a63078644e43f487e70e161fec3c587cd108614344bf9017035e129425186cf080e084c063813904aa411a89cd1390ece452c54251b98d3e46de8348ae6a36b1be451751b38dea2a7a8d7c3c312fe195c80b46a38d4646bc37a8ad2a363089c2f151af8d461a7c56a51ad8e2e1e1418d51ab8b9e2b52081c7670fd21e2c20683c30c42040c77f4c339866175a896c76713fa1432227c649089d08fe11f912ca35310542b1851ca34f12ec0bb84c0a34b440489251a389d623ba8d0c08b02cd467e2a086d6887b1f0c21e519b818e42d2831c1150d4a40b2121c115204a466c83183cd0485258e073896294bb10343fc48f9840e23e2286c6950a1925fe34a897e8c33186452e423b8c4608ea22bc31708ad0f8610683e0a31f0c8c8c7519d856a0ec28cdc62b022a40940f0827120c60f3405190faa333188414c51978d663d3a8cac20503e91f7638687dc8dd31b9c37486710bee1b4a8c9c5f70bfe0a6a8a3c6b3228d464632c8bcca31f089c17c4f5f8dc63d7c373518d84460ec28c5c36d06793fbe167836d03120cf2314c6291fdd0a661e182989e8b102c7a2429988ba0a6240ac40b102946262fe85baa30f1c341414e558d861ad434584f51caa051c07c81228a270db42895185846e0cd28c1c62d0a4141f608a907ca3030edc1e8411d9e6a1f9408e4a6f8d4229ba48bc52d0a72245a08ec11d0a2945fe35f82330c3a1fe28bec45d1e1945ee1e084c291f3070447c81d2a2f3096c1318612a2ef0ec47b783ac8fa3163c1e187d08a4b14948a44e078b32381a400c2cf0679144e16786bd02b644bc2898800a237158c20a911b229945d607b81288bdf15642f7517387ce172a792c5411e493ece3258fb2a2e3059408d516f80e60b024f3c2b513cd45b635a8f4ea2d715047c34e07890e381a7ebc0f902513ef63fa8fbd0b81279e11e89e690033f5c19e45ef86da0b3c35f847702b644bc28a85f30bde200440e512f86da0b3c0ad912ea2d3188c38d51678eb2095a8b2c62d0dad458e7a187f6a2c31a7c36a513d882244f28afc6e50dce19242b3515d8c0e09ba8adc6170ff145667a19080a2af44040be515581a2)))) (q (q (ReplayFast.packedGroup 6 0x2f40648b1a8c8b00f43224a0b8b9e02da4f3c659016d24ee49d818903162c424d9c04d00a20a6a4b9c31116b1254e2cc859d043a07fa46ec8dd171524ee5a8819d162903c601e859d0b36022c0788030924316642ce822103fd1e0e09b8782922b01f450b48df96aa2db42df8b6091bb2b1c5c348db870e0eaa450c6730bf21b4c8db44d58b12309214fc29f09aa28ca416c82d1859209e4138b94905b30f42df8bc4904f2e1c2df8b9e8ff310042038c248fbf16642ce8a668fb730842d18bac8fa32ec424d8b368f972c0c584849b15d91f1e3518b9e8be317c45ed473f8c161a1c39f460d8476458c30647c5845a177a3e0c22b0bbd13462cb859d09a11ef65d78af508462eaa3d9cb03084a308a3c4cb89049e2e3a3bdcaff17fe108c6034765969e2c4c0c88b6e8e7f43dc1a3470d97522f3c1288afe8e132f745d9825116151b1e1e084c08d8b2ee42df8bea8d7316642cd84df07dd1aa65d085a317811a8e7f98b848c8b05d40b480948c7b17e484f46398d0e19cc17e451f8b3a166c28f42eb859a0d4c17545f19676126c5e845498bf219cc0bc86d08a3f058c7c944d592a60a8448a44d184460792262cbb30b46309a247c5990b2e176a23eccc1173d10b607a909a87770eec2c585891e31106e05b86f5083346ac56d43f38df602da1ddce5f0b0a39621bdc6ef016d0d9e35a848706550d3e32186b322750ce601f90c6843f087c0fd432b809e014c27a428391462284018424b890e1b143458e07048b166c1f6422f861607da0b2c0ef20f1056637786fb146d03b62a78557159902de531802f816e282c0178ac511c223740ac80b7141600bc56288e111ba08bc0768161127602dc505802f158a238446e8f2502ca44f48a88ae115c626cc29c85630f962a1442087c3048a44e2076c0b7141600bc56288e111ba092c7928ae10a7241a42b18a8508da03b48be424b816e282c0178ac511c22374117c1650495058605b8a0b005e2b140b081651e61058605b8a0b005e2b1447088dd02b33c9405b8a0b15c21b1c1be9068816f298c0b08a9f036200bc5628541016e06c40ac8ae30d7e00bc5628f371fee45945428ad3127618f41198636836714d48cc41b1816e1f7a0acc0b715c605640178ac50a822ad40b08a9f08ea1ae405b8ae30d521afc7fb8ad322c226cc1668a630d2a14d43e8416182c23e8c5704161816e41a20aec551222e0a0a05bc02f158a02dc4b9815d0ac6446c7e98155036105760178ac5016e25cc3259149156a154c4ed811f20f60b3c1b68a8502ba07b42a887790eea1dec4018f350fb63e2c7cc8ad9153e1acc351836702c224ea0aeca85005e2b1405b89730c96452455a89db023e057405481b302aa062c117853f14c611b427f86b908ba395c27e8dda845f2a140178ac50c96452455a89db023e238446e822f06fe28bc195851f0a46298c23686df083211741dd841b15b20fcc4d9832907b20c64773432b891e120409484ff0d72364c6ef8f270afe376a117c64b0dca0a6c33d8644836700bc56280b712e6192c8a48ab50aa6276c08f907b059e0db40d885fb05362b6411783d9067a1e343c88f790e8613542c481ac836300bc56280b712e6192c8a48ab50aa6276c08f836d06fe28bc0dc81ad0e7a3cd43de847d15c21504879415d82ba08cc49d85f1005e2b1405b89730c96452455a855313b60db40b08a9f08be417434c8ae1124226ca0b0ca85005e2b148c1853f14c611b4570845d0a723c341bf91b482bb2a140178ac5016e25cc3259149156a154c4ed811f20f60b3c1b681b302aa057431c8ad90d66172c1dd86a307ae06e426281b10a461cfc29f8f79067105760178ac5016e25cc3259149156a276c08f8553150a41ec35f8a6308da102c22e8d8f0a2a1f043e28ad31ef23d2c7cc8ae1153e14e4312853f18721c6a05bc02f158a08dc1b880b70f1e1d8c0ae85612292290c807862f150a2b64055828303e2276a0aec0b70f1a1ddc3c787c3005e2b1455a8161229a057454241618d66276c56c81f120ad02de1b8823704ea1afc0178ac502c22b643598643201e45348a48547150a19040558a6308da102c22e85151b1e2b4c3df87c70e1a0a0c0f685cb07d600a405b8b27065618947a58ae082c305844ed4339953e1ae426841618c760dc411b802f158a07c43fa815522362a1405582830eca1f140aed05b14c505663768ae0805f05740178a630a862a7c293816115c6153419c402f82ba3fdc569914502ba05645059161136607341a8859f049a0dec34e8a9f0a5239fc0f481eb005e00ac03b83d3022e141c77e8d6309363c120acc16115c615340ae88df11b63fdc569815912e608c41a789b30d2e0dec34e8a9f085a298a1bdc6d502b90d3e8b0815c82b305748b0815d1fee2b4c1268161136607341a7837b02b228ba1a7c15d1fee0584571913d049207a4741852b14c50ce67a5810315a505860ae8fa3153e14a40b0815d14c61d9c3f4878b069e2ad435c8eff06710d3e5318a9f14862a148cc83399e962b4a0b0c54b0a9205820aec15d0a9a152c2a487f882c32a145218ab482bb2b840ae89b302c224ec36390690a5a0ce41a98a0b04820df41a089db0cfa3d3c4b983750bf637e456c870901da3e7a19cc3890d2614b43c48a0b04820df41a0834513b619f40aa834f0a221f9c2fd83391e9e) (q (ReplayFast.packedGroup 6 0x1c7c39680ad06820de45e8858d17261dc4149838901921da40048b0302e60ac20cdc19b032e30a42f28b2285270de45e8858d1726032409a8341015a116c008871f006a182c2cb85f907420ac4293817305262c0c1378327121a027c04d88850d2e103c31085a48563160c613429397a2085c06482930c16165c2fc859902e62c0c5ff826f064e0e54158890e8f8b10c41ed477186f22f442c68b93026a00d43b580c90b1215dc6128c290f8a2dac6158c21042e24ba3b4c0db01aa2c0c59183270e8b01f404d400981920c9c04d800900fa298c5918bab1fda083c13a82aa8b1b0de45e88341015a004438f81010c121a142fc867302d605b45ff8b03184e130c3688253018a026c03e8b230bca147422543798682004439685970b3a0de4581803b010a0d645d58bff05d205ac5c98135020a039407387b9009e2d7a1bcc0110e3e16341bc8b2300fa026c12684d117561ce612a8bfe86f30de41a080110e5a0134045893f172604d408280e501ce1ee45af86db80de048a2c6c0c315090ef61448fec86830ef45c980110e3e2de41a08b030b1a24fc5e8458d818a0c9c84443bd96f204d436d434196f20d041de429380920a4a1a0c34117a2163436dcbff01d20044396810505ba0ba45498baa8b1b053c05680db007600443a4812d16be3d847db8bc1044a2eac5ff824f06b50d06056803b01d200443968229068204140968fb716bd0d062ce859706b20d021decb7901d200443968b93026a04141bcc2dd15260d065d582e917fd0a4e3ef8bc0815b3e440568bd10fbe2f04300860b06823064149827717a2308c33c86010bf219cc37286d30cba25dc376897486830e940568bd100221d243ef8bc1055e308c38f8341160615240bc8bff184e0e5c32e86cd14610d0604b83272112027c5bc87b302da309a193c5970b3a09341288771175502b600887490fbe2f04157871f015a2c8c1938b0300fa026c12684d106822eaa193c59d0b2e0d645d582290fbe2f0400887490e5a0404343867317fe0c04174835b049a448c0428b7901d2041409a812d17262d7c1d48326815b00443a487df17820abc1bc80ac871f0ba40824379809a08a4008871f0b2e167401f8a9303ca0d6416e824d16062214844812d16f210b45af40ad80221d243ef8bc1175602b4581834197fe09541ad40ad8de602b45ff42af9846165c2ce80cd0182031c5e88b2316060d643798bff175602b6126835a80231f7c01a8bc1009200445af812d15c602b438882af06f2308a157cbc100222d7c0968ae3006a0124056871101720abc58180c501860d021bcc0cd01960d065428bd0855f00ec5e0801116be04b4571803500921ce40568711020219e434286870cfe166433982af184a310c1de8c2112160c4460c874517a2032405f8b9316460134041816b20ed0abe5e0801116be04b4571803500921ce4056871102a643940a980e7025a04841888c190e8a16345e840ad96be16642cd80ad0f8a30ac1fd8c2107da10fc2208c2903522c8a056c5970b320de2008c011183202b41578bd0815b004460c81451782012401a86010c1616642cd829d04120e3c14a86db068202b406880d507da2e4c6118c21026a40421a0c1450022306436d8bc10412012401a85970b321da45c9813506811da60a2801115b2306236dc0b90b1b032456c8b92871f0e3c05c80c5017e2c0c8468b22871f2f04104801118322f0402480350b2e16641c783418e221fe41a0438f8c1604d409c8b93184a0e948528383227e0ca21bccfe720e10abe1d1858c80230d9400882af06f22282157c67903f31804372401197821da40fc8bd10412004461180cd071e19741574011978218041b281450cf2165c2cc86e511421b6c614801106833f9c61540118ff21d443d6859b108e30842df87550022435a0fcc3650cf218040fc86e5114107e61b28bc10ea2182c34385990b361b6c614858d07522e4c1a08ae31e821f1442381f918551636114858c83f330842df81f906de2822571c20d0f8a30aa56cc3a5037d1d161d187451646034c1448fed16f2062431f8b928e8b06443a28b92958b01241068710950b2e4c49fc14f0eff0ea449f431f81ba0c7c185830516be30642e8c1430ba10c7e3e0831e8ba30e9c0df431f9856165c2cc89d90637282c4eb4001841601242cb859d063600f42e88a8515b20c7c5c980dd02922b1418e877f0f0a1d3c0f9800103821c5c5d5822306b22c0c05d8b23009a01e218fc31b150a2b642e8820b0092165c2ce839f063e1dfc3c2874f03e600040e087171756030c1ac8b0295b317e4339813b172605dc61386d117fe1b344ef4a8586360c2c0b28b5e8ba3165c2cc8ad916be0c2c3e08c2b13ae17444ec431b862e2b4c18d830b16be2a1456cc7f90f8230aa542c31715a60c6c1828c19150a2e4c5718ad916862eac1738137207a082c0248f7295c702f40618b2316060a2404180b9015d2b66542839f17251fe63fc83fb158f1ae46104a85862e2b4c18d8b4317560b9c09b820b158e039408287330f0e2a141904ad38d0e19cc17e87d886372d0c09b820b1756070417381f30e9e1dfc542831a958b0b743ec8ac517552b1e185902b16bd2b161718bfe956b0a248464a9f82863e9a542c39317fd298e1798a9316860b7409a8104946f1b6c45042b1921a173c2e882b09467) (ReplayFast.packedGroup 6 0x17521e5c0bd0336091421f83cb017a066c122843f165e1ae42b88b2a87972cbc0ca8b108337066c1a4c4410489066e2fc8737069219cc0b986d100020f040268a870d0a130c30485e50a3a066c0aa803b01061ee407283270f8216742cb8359017a19e42cc84f50dd610c43aa853307962ccc5a58b3716722d142d185bf099e2aba299cb69032a311a1e5c05900ba00042cb849f020e1cac39887ab0f4a1f6c5488a9d0a660f2a3edc00107821f6c85986a88eab2db40ca87de8dd71cdc0418faa86e700041e087db0b7e1aa21a4c0830e6e0d247d542458b3209121a4c0830e6e1f0405c86790c02110c3fc83490ed61bac51b8c1e8693167439b859706b2020c218844308821fe405c818f064e000433c86010c161a1c2cc8b7316e22dec85981c10ed616fc3d786eb06922ddc504875311420dcc3aa47f98e6e02e45c0818d015e0a2460e473781921cdc51980cb17ae3d242bb8bde8fbf2e0c59885e518951ece1fb87168f070fec38b477198361dae14480ae877b034c1de47698fbe1c7a3a6c22d0e01040602781008e73425c0f447378192030c57c471f809601245e142b1856230c236dc0cb21311916622909d186918fe5dc897317cd1776041808b030917465cd857b173116961168f688b1b16644d890928a6f01ac2ef450b8cf218041d386e489930c2c4c4445b94fe247c1aa89f0873f050c7964395825a258a1a0c0df0346067458085d115dd0c7e1d2863e80033d9400042b1988213345b442af8d9a2e3a156ca8d055a13242658b60855b30bc2678b668337013c07a82ac800b29540ad89ee800300045a18005184a066c0bb85891725066e0008b43033603bc0a08341000a02b401e86850ce6309c25d851f073d066e5af8005055e309c1a080ad05620c7a056c6790d0a013c02984f0800b00140cd8b92800b00140288bc100d60d0405684dd16be0abc6138b6b184200045a186090d0a17e42cc867302d2148c36883950b7e177c6154005868202b426e8b5f055e309c0008b430bf219cc158845b022a043c0cd8b9302ea1914581909717fe1b4486580050f66135648b891c83370d0405684dd03362d7a22dc0011686103e0a68506860717e43398302873f17e408b891908950de62cb859908350d061bc8001168643145af82af184e30941a08f9302d215f45c94395917a14b446c437980022d0c8628b5f055e309c2c1901b17250d060008b43218a2d7c1578c27063f1a142fc867309760c0e368844a855f00041578b42856300045a1803d0a3e0abe0bb819b1725073e0268cba833700045a1818903222de40088b22820303bc3dc40f18bf229ea056c0ad0bf219cc3688609015a03c45818c29184e04045bc850b0d0a14740008b430b2e16742258115033607a45d58bff04aa245c49a419b80022d0c08a909701e330a40568c2700022d0c0ba80f0820300045a180ad184e30a40b480f18ad62e4a056cc2900022d0c0bb85771725004602680f0801316642cd83ee800b09541298bab09a22f42000c00100122fa4080821504222f445698baa80030004611800917d204dc0028b5f01ce02b4082873100221d2c157401181ce011c611800917d204dc01a85990b361cac39887370e2e41c41fb8c2107de131c090830b12422f02002c001184600245f48137006a013c00882b10e620c7c0028b23008a1c443a4819b17560b9c855810516f2039400781cf055a1ce458142ad8b3a166c01d883483370004611831f002200240028b2302021a1c33982fd001204045698bd1008a2fa409b80350b2e16741818fd103d22f04615824d055900161588731009e00245f48137000a2eac01f842d16f203a40cd8104800b0ac4398834117a20004611831f0022013c0048be9026e00d417390ab020a2de4002800f085a1c4401d8749160609440e74341809e00245f4813702022b4c5d582e7215604145bc80e50db610b218fc00917d202e406680c1018e032c5e88b2316062e4c18f808317820a1c05742b18002308c3a582b1055f033406082af17a22c8c5e08327843a0a1c7be42b1806a0004611801100122fa409b8717008a2c8c0258c210b32166c1f686b9089230942b68c288023100c1fb8ac7184900061588b9300122fa41cf800900022de40748be9026e02b408287330f0e004419042b180122fa4158831f12a62f02158cbd100022de4074800917d204dc05681050e661e1c008800917d204dc425429380fe031404d40ad8012066c5f4400180122fa40cd80011726002408086850d0e16742cd867305262c0c0568bab05fe2ffc84b825510a6213c0b68163184e130c47f88fd0a5e23ea056c2930012040430585970bf2167456980ad04de07a2149c00102d62e4a000c001018602f45818b23007601342f2842d185206545af400180122fa41cf800917d20044000819b85ca2ffa008c5970b32081410c85dd185500060048be9033630642cc859d00221c843ca876b05260ac40fe8bc1000209d48848b23033206446148b5f21721352158c00902021a1c33982ff17562fa409b868517a20ac41938b0302e6309c2618bff049e0d8c29b88fc864f00d4128809b110a2144005874d0e210ac630585f904d50a4e00481010b2e16745698bd1015a07a4181824d104a2f04155827504f23fb459140ad8012040431c401180121e0c5f440098022))) (q (ReplayFast.packedGroup 6 0x254c5c287c7170e2e3c17481051052428a090c6850d0e03fc004860902f215242918121033606745bf419b80020f0433986850986112a090c6850c1205e42918001078219cc2618549001e112c596409992762dba02dc2e913361f043e3400f807616742cd81ce8013040402c800107821a1430585f90ce6048406281c1063e310c004800f17a62e245ab8bdb099a469c02d8177167617c413780e7126e0264492405b8002066c5ee400f863e07046218009024202ec08080b900020f042cb85990f82092c0078953127e2d4458a8b99173e2e1c4138b95062213345c88aaf05121a8c7f682f302f9003e12581210176040405c800f064e0c6c58a400f84960c7c3e081c118860024080805900ba016c0008341127e2e645c38827172a0ecc26683df0ede1ebc00790a68683092c08080b906362d42125c31f0f8207046218009024202ec08080b90b32254c125834111be27621a0c9530f82310c004859913b227442f484cd055a439c592424b92a61f04621800911ba092c1e5834109a20f6c1ad830b060e2f0c5de8bbf099a0e4c1d38a2487b742841b9c5970b32106c5b643418b2e16641b98b6d11be0d04567437386e60d6a1e5c9530c7e0e3e1d38fa686e700041e0859706162f0c5e586a9099a2ac2125c9530f8205246218ad30012092c1b9800107821a1434385970ce62d9c5b68b3316a62d641a0845686e71a1400083c10ce613041ad8373023e2a3a1b9c0010b2e1f4424d8b4d2076168c558435b97de0c2c5e3424b8d0a00041e086730982165c2cc83730fa20d6c2f4824b18890dce343867305fe165c2cc89cb139a25ec1b98abc86b7000424d903b13a10c7e0e08121018a02ec0638101017200041e086850d0e19cc5cb8b6316522f5c61b8327178a0c6c5f6830b063e06fc0a484c1168e2b4c17f849b175e0b9c4bd431f8bf219cc28586d311421bb44ef431b829e0f2a0e0c121018a031c08081c1172e2f5c0a8877f0242031c0e080c517ae02ec5948327178a2d8c2cb8bed06161f0461e831b0242031c0628bd701762ca41938bc516c600041e085970b322fb418589d51386168c1e187bd139a1f6408a8ad28497168c4ea41c183823c9c000824b0242031405d8b1b06922f4c1d98b570382054402e86790d0a10c422184f517be1404267849307b642b43d684270e5a2f7447784b11675092e0e081210176165c2fc85990ce61f04125834916621b4c20d424b927e092c3e0895311be0d6c18f8b31164a16fc58c435b92a61a1c2cb803f007a20541ad83730d8a2d04430435b8d0e205401e803f17962af45f9830b10bd092e3e086870b2e16644a9893f04960c7c01f803d118e20544348863157a0d0600083c10b461aa455b830b16a50c7e02686790d0a3ee480d84f5088611c2125c0010b2e16645888b3116322c74185886b13aa21a42d18fb904462c5a0e0c121018a02ec08080b900020f042cb8599162a2e2402683490f820c9c5c3882703823e5401f87c7118d07065a8859917160c2c4ec419b884e125c520412182422c14577810115e600041e086090d0a19cc0cd817702d22c2c2918af1060612ec5b581a11619066e0908b0500121a1400083c10ce60484582819b161a2dac2608aef02022bcc33c86870bf219cc0e08af102da2c2c368844b1e6e092a0e0c0b9033e06745808aeb0692112458380b5019a0a2457c419b82422c1433c85990b36151c1f688390aae2282090caef03362bb407381c1068204840d48aea8243133c00083b302022bcc02c805d01721fac7ed843107b606ac3d88b010e760a340908af706160c7c57d434183422bc20e0c19b15de040457981c115d60d0458380cd15f20c9c57b835b15da2bbc00083c10d0a1a1c339814f02a22b4c57d87cb09822bd417f82e720fd0d6e57680e702022bcc02d80b9037e0e241d48ad315f62e942644341961a040457981c115d6110c79341c183362bb400083b315de0404579805d0172030405f8b0715f21f04587834106b60704585838f0b462bd456983cb875206fa1c7c001093e0f243cd873511dd0d6e57686870ce6053c0a88c4315a62bec17f90ed15e907060808af301822c1c05f81c115f10d060608b07017e2be40808af300020f043428673098e133458481510a02130c0e0c16d0381066e0cd8b0702022bcc0bb857f1615066e0808af303362bac05f8af902d207061a08af0833704045798aef01720044578804d029200f40cf81a116022c3422181bf02ee02d41bf851f0ad1040606180bd0202417c575819b15de07040c48af0838317940ca8b0c8337030c080873720be1f0458780bd15d60c9c57b8349160a16fc0cd804d085a07020cdc0010b2e166401f819b118d070608080c30e6e02f4575832715ee417c3e08b0f06922c142df860b0d0e16645788aff068e28241998b0105123f340c78b0c8337168c57a41018e6e032c05c819b0db601340418327180e2f1408081c116fa1dac0c68c1a838316742cb8359175e2a1c5a383cb06b50406065819b0b3a1cdc2cb8359175e1b6c1938bc50382013401d80830f72039402c80b90e8e1d2c398810116c61ae43b84101980e00ec080838f168d1ae602d80b9062225aa1e5c24d014d066e39b8953017a066c1e58b2500021cdc3e08b310b3a165c1ac8b170b46166458c85bf159d14ce02e805b0fde) (q (ReplayFast.packedGroup 6 0x3fd42d446f78112029a378c6bd14b91bae1be83ac8db727dc7994015802a1cfa28fc0150a3d090e00a82428d8b00548b946bb802a3c92271c01509c50f9e00a83e68547005415146b9802a4442354c0151f6d105e00a84168d37005487d4665802a3e520b1c01502c5198e00a91028c7f00544ce42b9802a0ae2314c0151bdd025600a8094857b005415e4627802a3ee2161c0150585183e00a87b88c0f00547b04605802a3d8a2f8c0151eb500c600a803080f3005403c45e98d0a45ec00045498d0a19ec34086751fad14c600a894683bb42dc0ee83d488bf154c22f444d80961132287c6bd201913ee1ba8cf6821b02fc08644f586e23d32277c5291865040e2948102847b183c11e402f86d600ba122c23304890bae34982ea89cf1a5435d44d38ab2413a264c0e9212912861bf8f8c801b0dfc006448d853240b222bc29913550bee14c82fa86030a6418042fd85320bf21b3c56106cd0f861fd83e0847b17fc526409d8532286a020c60909f5003611e8fb2800f00541158fb88007108c0038721013a000c0068040889b032c3d9442d831632aa1edc5f70bfa114a1cac8ed0dde23820cbc197034e36421b7c2091fc604321a0c76713fa25fa17fc29905fd0cde26e904a865b0514091812709ce03e218cc837089a43d2189c25305250abe00a90ce850b0ecc1fa83c8839f00cc0638712838b12d420741c1806a00cc62b409985320b541804071802a013c142406f8d2214c47bb88f480db0a641d182f905fa088c0e281e4808300e421183fd1ff100fe2fb860704e1005600a803d8dea02da017c6af06250056473802f10ca073c14c84ef0cfa1b4c2fb86e30dca00f401f8f3d05f2010414c84ef0cfa073c36985f70dca00f401f8f3d002a0e0a020c3a51f8100ee01d85850b1234aa01dcd6b0b1634b2017c2dd00de01c4196803b005e01bc01f80411f46141c03682e91cea39c424d88ac80db00ec01e803f008234d404c8d56807700bc0e0803d007e010417182e51a7600ec369869d119a22b41e18896807700fc01d803d18b2005403680710c5a0b04699825310a900be7d182af06320b9c0174319855e0c5c01e803f0082357c04c8d36855f0b740378071065a00fc0208ed91cda02660e0803d00e223342d185e301323b7c1748d5a839f0dec475419b83663dec560417f8c460aba0b0c4111f122b0204cc2e3013100663859016802f011c1ca4015802e00543648018802f005c44b402f915a01bc01e803f008239e469b849b0a0e39f200bc01500da00f401d803f0082239c00b8161039e0f0c0cd885510de0c640bf8877005e0be41b7833708e6119c64782551d090cde01d803f008239e47798c870746241a18cc3c300de00f401f804100e20cb443281cd1ce234ec1728e78839f239c0e088cc82c3239c0e088cd002a22240e788550de205820e7c889002e0f0c038806f065e00fc02081cf063221940e68e70839f00f401f82f8802f005c45641b1808e3f720bfd04905a2123200bc01500321a7400b40198dda239a00ac019002a23aa00bc06f007a010400b847f0a0a150c25e4017807a01042a184c2802b06c419b8f4f007a01040d884bd00de01b401d8017002a06fc0bf81cf02ce453c28241cf868206c60d885270a7e150c0ab8889039e21dc47388551182225c0ad82330c4e0d542a786630cca3c421e5c1a5033a365a1a4cccb0342327a0d8c15703620d221adce2105d238f20d8c8770a86239c37b81b08633219418c886e8693192c19b86e3007a010425e83891f8e055c0378505002e00542b0816722850d063eb8337807a0104338867b09850c6e6f384d31b19006e19b850e803323ac18d80190c9601bc00b8015115a21dc437812302ce452428188b7023e00f4020855309f22d946898dd70942117a00cc31b115a01bc283887700320fcc444401990de01bc0368017003601c41bf8fd51e9e17ec35a801911aa0fbc09288b71f1a11d427c885504660d0445283d91d5637641888f088683151c88d88c10a521e4a18fcf151e3a126c6b7431b82ae23aa157c58f10261d5c12b424b8d2a3ea2122c23b06a2459a0e7c2b52251070634d8628833708f4316908a82df014402686110c0a0a6a090c8292155043613c82aa81330b9c6b2405b8c4228f2004c10100020f0434286870b2e1674339800900b62d440bc817502d62da459984c301fe2d7424f800f162202fc04c8b5716da0d645a98f550b46421a04cc05b017e1f045ab405d887e091202dc009020202e4000860b0d0e17e4339805b02ea05bc0bd8b6f17361b445c7834700ba02645cb80c108422c5415789ef06662ad45c840998202002402d817500ba05bc04c859d0b2e0d6400083c102ea1f043e3868702de182c1a38b8f0bf219cc0bd86d10b320c9c0078349104e043450489a906a62b4202ec00900b605bc08081750d0a18240bd8523171202fc58a800f021e043402e8fd113ce2e7a02ec5f90ce61b445cd860b04d62e143c4892680b70024080805900ba00041e086850ce604840b58173166a2e6c26180e7093e041c39587ab00b62e2405f80cd162a2e5c1a485e5172a2e743f083b3099e1f1202dc101171e2cd4004800107821a1c2cb859d0ce60d645c2830100b50486004810100b200041e086850d0e165c2ce80ff001e048459a8b1501ce02fc5c483590f82) (ReplayFast.packedGroup 6 0x43410d889f061638b40c48dfa84370a4c697410d8736085408a82dd0926086c29f8173021a227c477830b0e6238b474f8c7b0e460324129809b00f6059a086c131008e0e6c10a8d451a5e359462f830b0192094c0198f5d235a1e14235876d1ade043423980d51939086e098839b042a045416e8493030e086c5558277006a227c477830b0e6238b4756844d1d5d09de6978d6f0b0235ca039c00b0736045416e849300e605f455582151eb204ec456838a80e70244005839b042a0b7424988b700e5086e029827680e70e6c819868908ae418c08a8d451a2e34bc6b28049019204ec0918fbf00e640d44cb8d7102e611cc0b38c5f1ade022c019825308060dbc64e4091801640cc33e811505f23dd47a988ab0b8e024410d82dd042a0e6c09884931149086e02881151a5e0a4410d829383123482148c27505260a340c98d688123002c819811505f20e6c10a845705ba124c45b809084ef04540c3821b0301091e272812884371a2408a829902e6021426183b70d35024645582751eea19f47a985c700a21a243438683022a345c4269067076e460434d85b1048e0224149400b8016024408a8d5b00a2124c81982f91dbe19f43448f7504363d4c1c2839d0b8e370c6428253018a214403d807d00fe1a6c6748e0907ca43c2048c291001607cc0288115092640cc22b82f90cfa1a241698f7504363d4c45585c704ea0e74048828d052623bc398872304ee0a94154839119121d14677427789260454455827500a21a2410d839d051a0a4c47787310eda3dd433e8f530b8e085414e82ab04ee1f2c1c6807f142e23bc3988723054e005c12990d108ca3c0a1c6c65d19210aae10d86890d0e1a0c0288115053205b481a84c302a217c41db80b90d360aac880824d0b623d9a149c2151aca317c64e839104a62452048c131042a0a7408a82dd0926024445088ef0e621ccc391878706420a941c68292873b05e41ce48a19ad2067c6904091822a0a640b6809109860edc0184293991a0a4c70b439da1b640d2148c21505220e744604291822a22820f9c051022a06f40dd82f9043601e2005c1f300161974775827781be40bc0df41f3873a2332005c291053a21bc08a82dd09260e2446a8d5b1d2e3b7c47787330f32002c7728fa310c20dfc01e897905420d8a005c8ef0e561d3c188827703e6067c0058e0902d6321412980c510a123561c488cd85220a7443782dd092604c446688a5914a23ba466c115052235141858fa3118f00f44ef4291822a0a44450c3851a2d0e2e32e8d6e870b050c22b812285230a7443782dd09260a441c481bb08ae048c45b8dc28523418c14888a107160e12450c39d05232284831829d118e370c74b838504ee0d94466829106da252a466c14301a206fa463c29d10de230616e88bd892622de09b88ad8216229639987870641228614e886f20c60b7424988a1070a0e7444f438585322fcc5fa8ee51b86050c1c2812702461ad407c48a1853a21bc16e8493114227041c5c38b1dbd22861c6889f826e25bc085489786f646da444c49321a916ce2a78a78896f16cc25b83d4910b098489148778092011465e486f90d621bc10b82091d2d21be4358e89041a3ada435c20b043208547464869841a086471348659c5a082c721486385ca0ba473748618dde46da38ac2190e29217e10e81fa86bf44dc19987330f320d7a406c9d3016e20344b44855816e214e2338463147d207635b84f0903335ec6f3819119610c6e18d81a3031a067c64f431b8636062c0c48ca28797206440e434990a60f2c1a44853995e35dc0d48df090a3468c04d484f82ee1b52001c3fd0005212e2958dd48cef19dc369455da01e282221ec1f10aba0f6421e47ff8bb63dc43ff48038c961b9232ac0d922950e0e1c185fa855f053c06f82ae84fb08dc31d836b0d5e1fd43c784350ec6200c13e86550b8115462cb862b0c2510f605586410aa205743bc85f30879182609c813d027e349a14bc6090c02114a048c08b01220a5a41ac035208d0bc626680e705e10f2e0c583ca905301dc8b74759839a095c3ac850c838f071c0ff4825823233240c48191197120766f8858b1c3520662b985771bd5205670c858b1bd9204e7078e11084631b2400c0d300f11ff63fe8e410b0a38fa3fec58b0b123ba2110c051044201e23fcc5470f691b6e34a8f3b22310b6e16d8166836706cc1e186da8fc308cc40047df8c6a18cc31889588fb71a5434c89ae8bff162c2c48f1a852b17fc2fb829507460a6a3ebc2550fa3168c49c45a78b4e119c23189e88f971f2c32e86591c391f2e70086571c091f162ff85f713651ef637786ba8f7703a40738d7a8bb3168c20085d88f7339dc76b82e71ab91ece16981e48eeb0b3c82b815b0ee91ec60f8863b06ea08dc1678f4710391e96055843a8eeb04743ba44bb8d163d9425d46bb9e961aec81f8fa301db2b5c5358aa7159a03b4081477f83ca0c8c8c64771913e119c472476f9aba354c1828d408ed7153c3da475588ee10341e1850d225a1d543fe856d0eaf1eec214475587863f3c28646bba07e23b435d4747844e08b417f473f86f6150c8db46dd8dea26da08bc6dd135a1a6454d40f3a19a148c07981168e770bec16981fa8e6f00cc06287168e4f16441ec88188e27434c21187268b5300d409a80c90e050b7e2c782e905be))))) (q (q (q (ReplayFast.packedGroup 6 0x33c03c41d983b2053c08a8181010a0cb4192831700163e8c1f483af10c21bd41bf837d13be25e45088635005e2b6c8a38fa5201d0fa608a8181010a07641968fa3064a19544308f4f07431ad4282439b9c6a195c71d43839aa2195c6a5432d822a0a6417c90330d120b4c26181e5079a113431442ef822a171c8194243864640ca0ecd0350d12045425e818703020c04121808503b10b4665f8d89035238e2121c11500ce18a20ecc483058607641e8422d9bfa380c6fa8d1b1c0235e463580490416039c8cd414f845a460c0a78913100a090c1a7829e845b08b4149cfa3043508b60a783250526278c116429f853e23a2116c80512260c9411681150532130c45482d1037a0bba168c11506020a8c168421b8dea1bec51a414f822a0a6481982f90d121e5a005c21b029e11fc7f4800a853f1bb4476400b829e120423f867b0d12086c08a829f0e7e002c7e281d5874a457a005c29f00160754402821a83ab053c00580898e7e190c34481150602075404485ad2361022634286810112455a14fc2930015053e10d829f0016053c116832f037a3e8c05c886085df08b408a829909861c0405c8394853f002c10d822d053a045414c839b053e244c4028153074219f416a82d305de07ec16884ad0a0a16ec1f485f708da299436285f10142038c045817c85a3045414c84c3030e0f34196429f8736002c10d822d1f460a7408a90670bc2244c44682d111060cbc034824307060a7a441c2d112260f3411685e1115204541d78325065a05f41c58386865b19f444180670659220e38090bf2276441c053439b8016086c1168fa3073620140a985050d6e0cbc323cf4f10c116ae37789428737002c10d822d022a419c7b285e11226191c2d583a10d060e6c44191568743002c7d1811511190e4637d83908437086c1d0474785321d1c7ab85e087cf34ac688819119350f9616982d50d360efc1f283e70acd223614c87470bc23d5c430444d80ce1a6a1cdc39b0bb611342f0439b8c8e0e6a441c67d0d06178c2f083cd0c8e136c044869a86df35646408ce706de36f23cac3971c611ae66848d270322325226dc64722750e86005811505f2089c3ca85e320fa3e8c1d0829d20c6178435c8883069e236a1d0c11505320be400588a9098614fc11387950bc616b42f090330d0e19f434190631f460a74323913b1106223480784db234a227c0be815121fa06fc068865d07423834676819d1b8d227e14c90330cfa045417c800b1152130c29f9063044e1e542f185ad0bc2191c3438683111a469480784db053a44ec4418fa3155605e432e83a11c1a39140c48dc687430e5c1d0488d9f462182441c3b102a21f460de80788f2f22a4261479584361e520eac67b069e075416147958016045483388a905f11ae637a88f2889b01ac1e6869a873719f489d869b076e0f347ff85ca871b1b0c32191010d710e2e361822d022a3d9445485e112260c041a786430b560f34880869a865b028434d4293822a40d425e868911520c0205cc5e1069e01e2005c29d022a124c05c832d0f96002c32c82dd071a0e2c07481090e621c8c189865d1e05002e32c829302f202e4196829d0f96002c08a82dd09260e2c07481090e661e641cd865d1e3e3c0c6ee86cd072e11341b1439b8cba0b74249811501720e2c196829d0f9603a408487330f320a4c0bc8f1f1e061b341cb839b06c51e168c18ff7014e009c0f2444d829e093c7438225215e01340ce8cfa8737013c05c82931e06002c0a7824f1d0e08941ce848508fe0492196c293017204540b6816b0cb20b74249838d071619740628f031e3e1b341cb825306c61e543cb872f0e46220c084429381720a4c00586591eb20a743e58aa1031e197414c8c3f089a0cb479042938172045424987850cb20b741c6838b1eb204d408587330f320a4c32e839b1e051e1605c8f5902e6196432e85831e3d1e0e18d8cb50edb06446bf4745838e1cde7a983008d5737740c98f0e8b8f08941804581853217a40a9805103860b0c17a85050d6e3d4a235c2990d563d9407c444d9c3a06246ee43a18dea28d21c8c6f511190a9612887d0853f0a7c37688f2817343f4005811505ba124c555817d017211cc06a82a51fd611341d08390889b160422642a585ba42e423582a50743196409a810b0e661e6414983a1032233bc1cd8c548743372c634839b8dea094c1b142a58cb2345c0c88c9c81732aac08a82dd09260e6c1d08473017203542e381c1089a0a9489545c78cb20a9a2c0c6590aee35d21d0c115155605f47f5800a87370454555846d0016124c221839b074211ae22683918cb236647258ccd18ee02fc1c8444d8cb234ba1d0c659074206442c48cfe874316246f1439b822a3fac0be42a5842e0a946638c9f080e005a152c217008a0a942038c751c8e364c1c8c25306df01f442842a785560a9c67f42ab833206446f242a98332064468a42a78ae23402152c2a502161cc438b8737017e3132152c139025a364a149c3970742392a148cc7118a20644631427780961e0a10dc6892065043620080168123460c7fb89a280e70b741c488bc80171964005906308ae01cc72180911b8606540c481911de2382467485e501163bac0b385810a2e3bba048cfbf02463bb481785871dd501ce22b90330016418c08a82dd092608541cd809100e6) (q (ReplayFast.packedGroup 6 0x2ee14c85f70c060bd42dd40b3822a22b405980bb022a0a4c00183a30122150c4308f4f0bf619f439b40b38526000c1d48087022a02442a180b3030a253c4308a4310a5061605e88ad09261524160824d0b1606120cbc6c303f20bd2059c29300060ea408a808702fa0244256853f05320ad482482950b6a02cc3e9814f804e00ac0b340b3852602442a1867d0c8d021e0488115052622b400180d9010e0e8c0b983a900e21e0c18d8197195d021e1498003022a22b40488543010e02cc05dc1fb11560b4c18040b387460ad4891802703fe027e2fd8860810f0a4c0018115115a03641d1809102e641b41d48543010e0b0413080710602218433e86e50c9225542d3831b06e22062043c2b52246021c14d864b10c1000e08a8293012212b425385430c7240cc341867d0006027c1d388611e9e1b9c37285f70631027e06982f90c7222b41d68289077a02cc16080a302f9000e14990330cfa04544568091095a000c0de81d5013e0a4c0018385074e02440b68179037a40cc169811505f222b41c484ad05ba124c0f981c10582093412d80bb029e359c0d18c9a817702ec1b7813702161cc43919089013601f465a40bb80b20e7405d8cf106be33b212dcc6f1916068c629409f8526000c08a88ad037a0244819867d095a027c0eac00703aa0b0481285e283ab136c41e409f8526000c08a88ad037a0e141d3809102da05e481982d305f2418c1c484ad0a860b7424981f303820b04126825b013e07540a790890e4a1e6432b86f506c6359204fc2dd04b619f404f88610dca19244aa83710b4d027e3dd81090e621c8c13190891026027a131c6571919096e06380c10cae31520e0c2b523260a3a001c29320660b4c33e82c90d06024429f854320c6045417c84570c7222b4256800b09260eb420b817d0006070417c88ad02ce0e1c01485e30bc216b41c641c185f218e414c82b5051601b42d691a480070eb47df8155017a45dc17c88ad05320b7412d81c104fa0754148826310c205541d683652262469432486e1000615dc6b64291a2ee0b04147894f0bee17241f38861075a0d9452180038fbe0fa44aa85a7108a1e3c3b18f8f0d720cb4105800284fb3efc0aa80bd1406130c08587310e46059c1c3807b22620a4404d824d0582253c37a8a4313be2b6c5088a8912f207c413e4291817a0a442c58394838302f40e0844d0986042c396857884b7096c1d64417875a098406c82c104b70dfc43040b3809a1a6c0698683058202cc131825b077f105c22383be8af3393c43b84bd0e211526027814700f1130e09b8135025a362a25ec86910c9120e2a1821a888b0ff41e4410d9a963b4c7638eb3021a36ba212cb4d0cae2d1a0c2c185089a1b1403e88510f2d0e566488c8f021a3192196cd0f0322326218ec04d10010c3e32b8ec885df162c1cd4277831638020ecc035080a005c5628d9e83ab317432b8c5e830b31cc32b8c76821b0864086414f9a3e195c69040c3888a451a048c14f012224b413b8115012207640ed814f125a460c14c81d5037606f40c286890cf611fc24080c3206507560488115029e24b40c380a503b2076c17781d5065a054c1d841d5822a02440a7892d030e02940ec81db03aa0bbc05181812306002c1d783b106ca3fac18b832510c21bd42f886c3228e00342c0841b118e2b544bc8adb1b6e3a3418789ea83b7076c19182f885df045413081d484ef045481a84bd09060f420ecc0912306086a0eac29906020be43448153030b130c8828078812307641498091206a1a240ea903281230a4c0ec809101a204542ee80af209202c40dd804d04ee061403c832308ae059c79b901a84ef03440dd804d05de01e20efc059018e3acc6d78e8b06160c72048c1d921fa076414981150122053c0058493072a077c81a868908fe152481988bd074a10942bc41df822a06140de81bb029e002c24990a503be17c445e838304ee0e94212c8a10e5e3b0c0d38dae84ef0454005814f0706223416e849303e622944378731113e1a020efc14f0016045414c82dd0926081419182430c520be4344888d03be130c212888d0066229439887230d021c548c088cd1d6604dc13b48cda1d6119400b8db28d03336c670868119410e560de8115075222b481982c10cfa1a247a79035072a189a446c0bb018e336a397c88d0e421cbc47786571b6d10966a58d4f084a324a2bccd4d1a9615e46a748c191de042c09c8db0917b002c3c24425884a1c56019804521d21c8439788a51a0e352c6a88d4702621c52456c22304520be2452c8ef021604dc6d546298c52316a450ccdb0cae338244fc723006a02ec4468daf025a09da446c65721d63b523c2cc7f0cae31f2314cc4f18fe31f463080c10d010e7605d80c7196907567d18115132e40d425f847f01870754430409183b202440dd80d701860bbe08a829905de0c8c34482f90986077c4d1409183b2035c08a809104361e140538301003a1a241ce40c3a17e029a048c1d901ae045414c82ef0d12130c048821a817b02f406180c701823132061cc730176331205ec0c3019602f462941d98c5207623cbcd910cae3662362ccc50cae3332314c075022a18a213bced304ee3b2a0ecc11503b2061a340c405002d065e0cb8e4c8b8f06440ca8cde889b34ac32b8d2e87d304ec0978d0883b30764149432d809a) (ReplayFast.packedGroup 6 0x192422a845108260fba048c22b0171022e88080308113093c49c408784220b9c45b408380a2087403c40738016366c1748db8805f0d6c17282e71c45002e17282e71b390016048854310c2001400186c30016050c09381230d6a11aa005c0890122022c2a1808304350016048854310c2022408a80910116021c068816d02f20134017853f0a86002c10d81bb023601cc1c18d4b18b6346c8c787010dea00142118d4880e7024400180890116021c24982dd0016150c017816d04360e2429f88c10e661e640398ebb1c021bd41b0815b159501ce005802f00060244044808b010e05b42a1821b00e60e942c2809e814311ec289409f9c0636c40cf8ec480e7002c04885430a7e00bc08a80030112022c043817902da086c08d809f20660eac17c868906fe419c45588a900e5027e063846918d61bd4002408b81aa11ca041c02f075e04540018089012214fc005837d06fe423c0be808b02ce0b542428747010501ce017886f0006002c16e849311821cb403984030272005c0ec8db680e700bc001800b00e63ad2044c089013e050c14981bd070a048c19190c0813f022487e80910a8621840178003001602cc0058091005e0224149816d013e0e940508dff034e35e204fc045001600bc048808902f205b4249811500060a4c04f888d075640cc17c837f0d1222ac833822d115206741c1886f1b6236bc07490b4816733742c28cda8143068c0ce8dac813f313c630819d18d502260178115010e022414983b11fd62aac0be40898122150c430802f022a0244043846d0006150c00584931486022437a8589118e2ae408f8db0811332fc6c48e37035238e421f8e3307f2027a043c02f0006024400581150532021c26086890526090c04180890bc1027e6928d891c6e0bc47194087801600bc00180910a860454255829307620ebc430837f0106220c3a340838736162c2c48ecc805f020c1148293064a0c747d681150526020c1d18003012214fc14c802f098219ec23f915f0e7d00be048854310c2020c14983a9016604540be80910956021c1d1832504520c5c001853f0a86002c2498feb071617ec3a285fb017a0a6405086b510661bd4071809f0c6a192422986111eda231c56d802f1421027e2b380bb013e04262bb85fe813f394c04f40e38dea25e205dc6570b0a398a050c5fb0d860f0400086e511ee19247b880a081670244255808701060a4c1d18325022a08a4001853f0a86036432a85f104c20c0404c867d10c202867fe915e810f020c14983250122150c15c86f511d1020e00180910a7e150c08a808301ba22b4819867d0d120a4c0dd83a7070a17c4278915f10c1020e8318003012214fc08a82930c7222b4819845705f21a241699067010605f4043907d02ce00a41e84087822a000c14990330d12419c17c82990cfa22a40488fad092614fc83186390d060b4c456808302fa115c8d080bd010e11341d6836502aa0b24005877f079a16c405982c11052019c34d9101070e048c317864901420f9c2d38955108a1e3c3b182a906d102ce14591a4810f45dc1d682f905320b740438577008217fc0509179234a16c43bf40a185161b841c34087814221dc25e8f6b010d028630481371c81021e01a904081071a0c06c826106b20b042d886f705160eb2001c0910a86000c817846d0a0a290c430400380060a4c048800b010e0134059808301420c8c19287d10526002c0488003010e02cc041811517b22f5c29f8543053238d40be808b214a36bc0c981951d863b44430837d0dbe4492050cc7d022a0134256853f20c6115c17c80a1037606f405d8493022a352c16e8eb3026e042c3998787070a07cc43581df021902ce043804d052602cc19183250fa20a4c05983250106021c04884ad094e14fc2a1811502fa022c0718913100a141435b810881c7000c00582ee8167020c043804d0526024429f811520c6115c17c80a1037606f405980bb844e01e2059c293022a024429f8003010e020c831845701420e140b68543001607cc437878507061f2c06386f50166119400240b380060a4c0058493002e01cc6d540a1a34205f2041c087022a0a4c04884ad094e150c37980cf204a076c0418325122617c443081db228e1d14250908e8107020c067804d022a18e481982f90d36099c12f80b10d0601341df408780060a4c048800b010e336c05d8323014202cc0b683a51c02068c76140b399b6038c71a8549016502860508cda8177336c22b80bb02da0e14700819d1b5d02ee71a8fbf016706446d740a182f205cc13b8e34810f000c1498091095a129c29f8543022a021c19183250166244c40285df0a0a1adc05d913b00f206f407180a10213218419185df017644ec14c86c30e8e403c1f282f5231102ce0018091095a002c08a82dd092602cc3c282ef070605b43e580e900fe0424398872321a60c3a059c0030122002c0bc82ee810f045414982f9010e06ec0de80b3044e01e437780b90ee102ce0438385012205b400580030f96228432b819d1b6d021e14983b100073eb408a8293115a000c192831d010d027e2268e5d1b2238ac1068016810f0a4c00183a30122150c43085fb100a04541498003074602442a183a9010e027c430817d064a12b425383a10bf61b9c0cb90b90f3a106c3558e5c813f0a4c00183a30122150c059809f1009))) (q (ReplayFast.packedGroup 6 0x6360c682f081eb03d467a8dd3033a385207ac0f51972067c65543bb933e13e44d2439d87760e746e8819d19e50e760cf81a31951042608483cc85bb162416e410982120e721e6c1091cc215cc72b43bb996e384c0d38d80873316241cc4313899213ac189439d8b0a15bc72d43998ade37c216ec5851bd500be16e802f110a098401381e2871b13e4523418d871a06340c48dce871b38440c98d7e870f45e4047435f84c2023a15fc917070d0ace15f82b286b744f41ad435d882a11b21add06b13b50d5e2c8845e8693320c633830b18f10cfe76e8e9b06163722196c96109f2259218cc6910d1e1a4c4cd43178b1231020acc159016d0b4616883ba81670f0c059421384261762168c57f0b0615ec72b42bf8af6160c72342b39e0a162472442ab8002109c2108b0685270a4c54a852b148d0a4e294853514a503d60d181a71b05022e0a781df01ea022a144c00108020fd461a427787e628ba133c5410a3d0996026805308a1097e0cd893884bb1a74283423f87660fd41ef422d8f560f7a103c51f089507ae29786da83af1ab42e1418f840e1fca0c3c55b09e9057e01584e282bb0dd40ae40cf8dea2852061c5570b6502ee18383051b4d02d61ae835113dd023e111808e8123185c30e8938811f0c8c0f5408581aa3fb2020c20306ad00a65308a5a8007438c8258003016a406c020802901b2010480780cf125213fc4af8091010a0cb44428fa304be057a014c8390cf2403c1af80291faa023a05ac0410006406c80784ff12be030c8478fd50525023e807808f2185029e3ca80a68007412c1af8041201e02d47ea8003107219e4014c94f0051000e05a800320360f3402080cf1faa403c27f895f017612b4257847914de057e37a8419013d000e27f901b000602d44ad82648187030c32c809f855644aa047c09f05120afc11a808e816b13fc24180b4819f0e0c7e98836816b033c0208277016a1c3c7af821b0ce2407a067c35f019d04360c78318819f13fc2418041201e406c4af835a81870b442e3911d1b69029e1c68e3081230d241778657031d01068718187012201044ad84ff211e033c0b9832d216205ac0018fb1233a086a020c091030e05cc27f81c10122030c0c380850d86029c891883d04ba43e42fd86430d661544350851b0082043419f84a8814f02440c3808502be253c053415f818602440c3808503821b0c1b7822d12be1a8431586b311ee08fc13340c38122061c0b984ff0382256c4a78091030e0cb47d1816b00060acc37080c30a36057c0eb821b04cb3ec41d841d7810a097413240c3830e02444a7816b09fe3e8c19686c303ae030c8a391310a0a0c5c0a983b10435075e2b38091030e253c27f8fa30d8602141b7832d05661b7c0eb86190dc20d7c0aa86f5043636541be837f1406077c50880e307260fbc3fa82370c6a3e0c22941d783821a8447b81d68567061c04884ff02d63e8c1b783990435075e12f81d704cd061e27f8fa3129e13fc1e8835f01221b0c1f286df04360dfc7f681870ac60acc1ce83cd094e12bc3454187a03602442b38517030d0f9627f800312b6406c10d8fb107590f464ad84ff07a2000c7d843d1a0361bac27f8483079b406c0c343bf8cae197476043a18a3212421cec0fb00060b6a1cdc375087909961328e50872b24ec3b24091812213fa177c2ef072a062c3b64395996a062465342c7994e339c1858cd481ff082c74f40918d8613dc7d18003072a12c425784ad0a7e253c4ad836f0526046c50185670c92412c80d817d1f620ec41d6829d058e0d941bf825d0146099404880ff0c2608b430c84090186038c37a83930c6a28446ca82370e3213b47bc8ab309a62b0a1ccc3af075a03643324395a036438c0c043938dea277a1c6c399072638ba1c5c89d0a5623121c3c91d0a5624d2163c2c706fe0b021c1c289106d0dbe034850486bf40bc282435b86b6160c046435b86be0d6a059ccc30166062c0c48ca486bf19741af436399b6196467d435f8cae3b521adcecf0cb23c7a177cd91198a06746f542c385de20942168cc8811b3d641cd40298c921b0c04f808d015e17f401483ef05850bc67268d91033e37aa155c2ab05e232b2196c085014d0c9628b8544838f3d4c0e382fe86470bf43d982f881ff1a1c34280fe86371a6c17e43199b3239940d08df2862f097413285c4861f01a428042f1832a3402177c8251b050b5687c913085a708ac18e42c38c92116422742b396d60a5a154c13b1ee50a6e10e81c684e317e43058270852b09741328612852317e4305826e851717f4829427d8bee4572133c2c304cd09de11a850484cf1a847da803084c7430485f816684bf1a842db425b932214b44c542459b723b5c1888e8e805f00bc6918d2705c634a2121c245048635841738e7a848b090c17282e31a79090e7398d5905d23b6a116c5e3200201dc7d241f9945a28aa05acf230a09023e069831d056602bc05a8029011e0fbc22741f3883a077e014912683b7173c4ec418f83b606240c78de483b7361c0ca8e1e83b300041348af9179e2f843eb8ba283ab173c12241c18ce617a20cbc1971dc2373c1858ea2832f065c6de83051b49065e18383111d25061618383111d29024606c810d004e028c0f18829012216e2086d123110a408a07fc0ff0c1d02ee4148504816732cc0c88d7c813f) (q (ReplayFast.packedGroup 6 0x425c15f825b002207a424280b521522c840c88b5c8053025400b800f014a070401490e3098e16742cd810f0062045428f84930bf219cc54c80a308621b4400a82bf018a096c05680b50ad62e3a062c5390a562b2a056c673002e17e43688001215a096c05a8c0316d6304a014c00f011202b41558028815b16742cd8017001e02940e0810f0062045428f80010bf219cc05186d1002a0afc2c18b97171e108405a825a814b02b40524089801e123c2c18b9e801f005c06281c1091e165c2ce859b001e3eb4080810f022a00c404480a303d1040600b800f018a123c6248101022201d42394111802e07042cb85f90b3a166c0f381e5022218fa080c01700020f04262826c801f000400b8095018a07042478c490802124c1e085970bf216742cd86731876043c08a803100f611a45b58c3107661c4c585800f01461b446078015052e2cb40f48433098a116a062c0171736040404a84ff2042415426380790002005c2ef8c49080200e42cc859d025605340a9814716922fc45b480e7043206c418581ff179102b61338292814b005c1034095802e0c5a020c0ad0a6e014c028804f002e16646248bc918620ac422a40298b32165c0148a591416297a00bc017012a40dc2a18041002e025480d8067014a010403480170d0a19e404a901b065640dc29f817700a60134300829703b20e3c3728568812b18f402e8040802f18f40208069012a4074282850700ce005c052c46f14860a7a00bc4930a6e014c144804f001201442cb80a5084a001466c8a97002e0dca052c53700a601442cc8464812b0104026804f012a05c41ca40959592010404a83d1014a0c940be405d815a14dc029804f00ba0de437a8645117502960208095153215142b1829e812b014c02786790d0a0cac1b782ad11710176056853700a6013c2cb85991166232c4688a0b0c89010602085f90ce61b4c30086790dc6225a020c0a5022602540bb8179127e2b4c1388ba50d0e0bfc00a85f90ce61b4c020850b082901062fc86730da6017419380e10f82000401c8a9f037e010410d80090256058a04ac0a50226031410181fd203a05ec0b887c104221f642688457056a3f3404a42118002165c138834b051e16246228b090fae2ec20fec0c5014a2b4c10186390712044c3e0805d05120c9c2fc85990b3a19cc00a8ba50da60eb40fe8211212e0d2c08089b9130224041aa82a884231f045698ba50c720174144832702e6163410842038bf219cc369827682c72ea41098c16818b029406283a30c7a19e43008446818b029431e816305e603120b1c0a50226080c1e88163014a165c2ce83590189044e052811302ee24fc11c850b0bf219cc3698ad3174a1a1c17e84148473044c0bc8177014a24fc569827101ba3c8c0df41138bf219cc36980a5047209dc127826f0fb2134408982bc84df029411c824f02f61f041a583791981093e3e08ad30c722e94127426b804a448a108cc17173e2fcc5db8b4d1706040422e821107c9093e2c6847c8473029433c860104ee0e8c223420381c21992062c2290d0e19cc2f540a58c7a02940bb80a5203a0314052848f05e6080c1bc85891889080e30585f904d600041e085970699029631e80a503b3182c2fc817904de1a1c2cb85990bb6080c18081d9054a11fc2cc85970bb60de401e82391205080e34385970b3a12440f440a5814a03161d88276814b123c1898b6b0ed203141018291014a11cc1bc847c818b17e45b582890c16165c135843d02fa03141a581d9217211ac1bc82a5169a2edc5878239041e093c41a443d84ee0ebc0b98277112e0dfc847843c862719e430085f90ce61b4c247837904ee225c6228b4d17c2305c3728589173e05b40bc83a517062c3c1898bf28923080c17e448380020f042cb85990ef6120c60b802914b10e2e1c5852d0a72223a242cc130002165c6258b0d0fae2ed2136c60b0b2e17e413687091271120e0008ba90b46305a154cbe501fe0aa2232c46511a10aa60008039171e0aa45f240898c1617e413580010782165c6078bdd18922ecc262808888ff093c1298af482c716742cd854502c605f2235c135025e2cca22ec13502762cf2193c46b064e1c7a1a6cb850f8e1e2449c434b84e200042cb845c854b00042cb8aff17520a9460b43178ba2160c18b428f8b12302a062c10117120314579422589ca049a101c001078217e42ce8225051d0106020820306960d32235c04b008a2c92234cc47187615d45cd4465905a162c413445d970a2e3c57987d7173d1166033847288ab16fc458444f8092011443b8cd50b0e335a226c2190416084473444478dca225a16ec2dd102910f619b8394877f33ac6e2819d1c1509161df8f030cb23aea0c2c185048a37141858e9881ff086407f4185848a0c1c1828da08177061405d8dc0883b342469f83111aa9106e20e841b1e3a1004789441d88061072216c137027634b220ec3fd080a3c5a20dc3ff080e3c52145c8631a720b8c6aa427da1420904316827d0516184a20cca5108ba29d212cc1cd0c46096220bc46d05a1105638389ba8827056444b86bb14250fbe36e89bc87d3163c40d43e788322b821c6c679071909de10d8276843f087c8bb43e5806a409c26443d18ce61a14363800087431a7c55240fd81fa0e821e6c1f9016d0e3633986870d0a12ea178c38d149d) (ReplayFast.packedGroup 6 0x106c22680b702c61c5c2318d6f0e62090c18f810a81273d2c5218643012643e483a4093a2ee053c23682dc80bb00f41b2837f0002009c0c0800912f20a745218acb059e08dc0fe90828013060401e8009159600240c0803d0002009c1bf837d06ca2ae40ad82cf023e156423d811d0e7a1f540d684d30afa0252004c3a703b200247d682d080130e9c1bf818306fa0e8c000818103b23e8c7a58027059e0d94293805d02aa057c0a78171043e01b4004832d05e221143c8870b1096076c556400980123e6c0aa86c3067e024c36f80fd016a1a3405980a1149e212c3f68fbb0fea2592059caad134e047c6df82e51a2501b67a5915300d90176059816500ba05f455582dd0ffa3ac40ad89a705ca00ea059c0b302b62ab408f85530316076e27c8a94831737846c9818b0b1632a42218dda81670b3c0598d811bda047c0ca8aad149e2a3c0818ab081670b741ea832d07320bc44228fcd0f221c2c42580b3152907667d184fe83070e9c1bf8001004e00f40c08567201e0b3c0ec8fa309fe11b40844181874e076c2b08563030214f427f8541082d06061bf8001004e00f40ed85610ac60a741b2818115722a244bc8aa50156190402087dd06d106061bf8001004e00f40ed8563074e0d9429f81e9046e0b3c14e8181030605540fe8844830712040c185230afe0d7404441fd8f1e1d8c8308a8883d30dfc0f2c03d12f1076e0ed81e5201e3d4401e802707460dfc1d3846d03d243bc29285410212429442a8a8912f202ac16341e9816e000c08441e58c923eb427441db86fe0ef488d883683b325e45448adb07362ae20c6c649223641448d4418182ca43bc0c040a18d6202820a9c0c51f7d04363f8815281a70d443ac409f82b6156c2088460804f276c1b283a706fe0e8c00080270c2e027a013c027013f231c7a589d6804f231c4ed86bf129208dc31a8027148627242aa80ab0a2a2712013c9db129218d414e8027138a119c32f882310421ea43f2897f1096273c29e89d2804f276c4a48635053a173432b81db201e190c3598027226207b48bb808b1f1e00ac4be875f02520b3479a884502aa3eb4177400186fa26fc01e8000811708740c6400186fa00043598a090dbe0e8c1d3808b14223d2c2ed809f141607fc502409f821a057c04f408b80021ad4338837f06fa049c4148479142100061be80011e962842000c37d0002403c504883906ca0dfc14e894d140e02dc4fa80ab0d4900061b283a706fa0dfc1d181d901a60594361829d0dc207a47a581f30a8207948a9862d011605f4000826103fa40bc89a82030252290c2d382431301080e015821f2262282405b81ff129a07c46fd8e2d03160a020ffc5cf140d07f6091812714863f220f2c16510523cb40f2812283e7459415141e986fa28420c0cf9b03010796135817c81a70dfc1be83a703ca28245088f4b0c8602dc0f48a432292034c4fa814f08c63eb404441e9816e27fc001811f13da119c7d68ddb0b123642069c21f05a9009e41b80d3015e11240138a6483cb0dfc1be894d0b7a3d441be83a7053a0d945088f4b140e16f42ed8a0b03e207920ecc37d03b221e20f2c2811c5a06446d441d987460dfc1d3836510e20d3c46b885b046e0b3c35781f10c7607643b0875f0eee3cd418a884500a201347f7819d197907661d683b106ca3f0a0e0c54306f6293c1f98a1914d6291c7a58a5b0b1e1a5481f89ed08be27120c1c1830302423c0b282c283631064233846314750636455873a82c725b4505897082bf0eb41de83b08167294c0598abe82a737a41f68f2f0911052e319863512b904fe05587630f8610e432e827e80df056c34882cd06a61b3c037883b0be64562056c6b10159044e11b90830cd61bc2000c00105290446000838681170004045410f80023952080c00102bd03ee00087e281f3000417a40f18002052a062c00101f102d6000868a815b164433784fa814b0ecc1ef40a395b60f6455c4095812a2b2a04ecce519a60c2c651409594222ae44ef904512f1024e049912103320654654409399fa3982044c2ef0706063200ac529002901768ba809c80870b3c8c540418aa64162018d16d229d00a609f842c802f1a5c16f40158d2a1d52007c09303e5002607d82da800319cc2fc80170012000403480150a0e070400781690da23e4c1c54015802e17e433986d100ba000600b801501e2000200ad0fd0011000600b851f0002003c00485970b3a112c0e0811502ea425c00a82ab09aa07a412d80b509050006004802902a2003c00b80010b2e16643e085df0a0e3f9c11381c1022a05d484b8031084e2bec57a8af915fe11fc17189008063005c2fc80290012054428381c102ea005433986d1022a425c28f85df044e1f04007825b09aa02d43864029802e147c33f838d0606003e00b85f90ce6123c368801706f23122004c01700020f042cb85990b3a003c035805100a614dc0048b9b104e2e7c46486a303ca428446c8539112100262c1800f00820024263836e801314dc0298289009e00240288043002e000401c8b69179230c4624812f041a0ecc2df8011845a1c0a007c00f002e165c2ce80890b9a02940e081150052004439c834a8023005c28f800f0bf219cc00886d101890046007856b00520224052801703820454087851f0b9a02542cb85f90b3a19cc36880150306)))) (q (q (ReplayFast.packedGroup 6 0x1a5c0a7c52f01e101be01d8a4b0b42142403740158226040c284814f0bce0054525803b00df29b452b806e802b053c2f380148027004c848414f829e11dc553414f82260b3434b858f0d7a054c0a7872882a7040c08987f702a6143455341539496054c01d8a6c82a70b341a982ec829f044c16681030d2e14247a1814f149600ec53683530c3e295c19a86cf138e20fc184877305d5053e3108015802a2a9a081ca6b029e2a9a078c0f10ae6040a0a7c9430c42044c0e6801482971bd4554405b954e29ac23b81130d2e10342978341049615b402d41139342044c4c9859f0fb614bc77f85730035044e2b789a10206264a088d04b02ca12fa04ac10d02160252086c10b0df62882085c7bd016d03f61bf8f86817315040c640b5807a284201dc62d210a459405a80b9207e0ca48c182410d8203f47f0834702da05cc0b8827d046a3eb4283803b0ffa3ac4084c2e5012503f63168676817302dc37780b881f741cc288840d148d02e605a86bb02b102d605a837b017218b48cf8acc817302d41bd9183154e459429380b506f602dc8c1855f14d6119c053c0f1014d02d68b2918307e602dc3168541016a2a5452386bd081a27e40498a21059a1b4c7a5867115363d3c4b08635046e41343c79082816b15041f98093016a294c50c81c1112a22644f6916d14863d2c4ab8a3f036e296a05ac6990a82149c05b8467017228042068f4b140e1ed405a85470ab902e634c85410a4e460c05b86bf08f23d2c33880b914522afc7a7858f12d218d411b8637017a29da05cc4670c3603c451580fd1e9e02e431a80fa81fb20445608ab1148629f207dc7e90fda3eec08940f1820615bc00d40c58b1e0f0c3ab871a817b290c4e9845f155902e6206896d00b6066c00d85cd02c6257421b832c816b173c02d40a79e962b5a04ac3f3143d02360a3805280f32924001406b800217ea004c009055d01a6004831a80cf00243a64053801214c2028c00921b5001e0048006809f00242d2404d8012198a011c0090e01008600482b8803f0024313401d80f2002622c80088037188404a4009816e002437788ec8013014c026802101e2006c00e88a70ac6159400480fd0046007c438811f1171007e035806900ce098c00f88c28047119c44d401f869e01440278dcf1afe36941bf815b0189006e004834f00a60134468887511460f6c13286490ac615942298547117e22cc204886d02b611ec44986ad148a44bc295868d00361b4c471401d814e01a403381bf0012014c00f801d009a21d4451888707b609942b1856502ce22fc0ad86f905ba238c290830e80430084053808c804303f41a78053009a01ac05a885b06fe3d3c05e87c50bc219c436980b90dea008401188d8817300f447140b580120d3c05580b911a221d443682cf0f620e6c05a40b981fa02ac0348067009a01ac2318cf1000202e41b140a78df6222a046c3f3110d008e2df8cf908663c3a010cf070cae3c2a004c00901f6216c010834f11ad0086010800910e203f4034806700a201ac0f88ea30cae02e47544021801203ec43880fd069e019c029801f003a008401188d110b207c405e82830c9208f440f400990e20d3c034806700a201ac1be8381058a00244688859110e07c40df81b91c4a0e5c714400980d60df4034832f069e17840338381058a013402781bf011a0e447948f4b1f46029c0fc80090a0e151c15340fd81fa0dd443840fd86ca03f442d80fb82de1f1407d40fd81fa042c084887482171bd443c80fd016e042c42e836b10e5042e1b2916b1f463d2c374889b118622bc3fc88ce82130dc442c40fd86ca1f1440186710da600f447440bd80a6014402680bc81e3114445340c59412219c0f88856817b334c75084331d4500261e68008816b22cc1b388be816728344da83511279028682d83710f7e3cd4422409389e6024c4c0803d137202844d68521133e0dec4dd80b30a82269c4c7815b03d6066c1dd8a43133102ce01e89b909e61b5a050c03d1e9626e204ac477081a401200dc15b08f60b3c1b680a10d96006a049c09306f61aec7d0409387e6261a044c15b10961d043f0406da05613f435a80c480bb054c270904a807f03bc092895109b203c2017c43f201100a60f681f11f3a2b6a013c7670fce1f3489682e909cd003e31283190d9d0026440887f10fa0d0443d400180120e9c0c0805d005e0dfc0008fa300523e5c2a3800f046e3d2c5218027059e1afc14e836508da0b44293803f016e29dc5298a95157e052c31b403f846e056c841878f0f221d8c385906100d900a652186b50dc2190c014402f80ba3e8c0c0800900ba000400782371e96290c013837f06fa0a741b2902120aa00bc0aa814f0fea1e3c3c887630e164184160915322ca079c2938173007e3e5c2a38a7700db212c8398a38805f103c0c0800900ba408452183a7000211bc00782371e96009c1d181f300da05f4293835f0126151c19b80890b1600bc4d38793030e11dc4ca40938796056c4d381b10485003e1bf800103020174049800f09ee3e8c0498f4b12c225a44ab81eb12d9024e0ad8968801f01740048a430d6a06041d1837f06fa0e9c0498f51001e1b84014c10d0211003e5218fa3001e0b740708a4308dd003e4ae8f4b106e077c00783d30bb611b47a586c3089e0b443fe817102e600a40888669017a) (q (ReplayFast.packedGroup 6 0x70c1468ffa809715f460640458f3e00e4025805d1812126c0228b3e80bb054486e804a80ab00445ad859107fe0ff420083f51812301460a8c0102a2037c110800906722eec5f1818f174d012e3cd873500222d6c02588ef167d012e3cf8039008b00445ad80470b2a164c0ba816915fa2dd403f80eb0df9008e0bb8c0c80230234011839f16ea03a40088bfd007e164427e84c7008a1eb411f8c0109be302424d8945025d0116011839f16ea03a40088bfd007216542c987a1025e302426f80551802127c0258c0d0dfe01fc0bc8afc80472e340b28b3f00222ff42c8802318120ffc2b8849b013630443cf879b0f561cd485d911516ea03947cd8247098e02946004023866e015a008c011180a008c5c685870aea04c46044023808a2dd40b28b3f00462f34574814309fa40ac016802b004a017c60a805d00ce2f8c034874b0b5e1cc4030405f89fa131c0a18165167e00d40118bcd0022301406685930b22163c10b84050cb6017c2e98c09101215b43d58c1107be08946004067804a00ac0168b3f15d201745f18069042a04ac2d78ba680c342ac5d3405d89163fc404c80f90d6e4362022c011180a0e7c8528045171900460088c0915d23efc02e802d09660f3a02bc577182100460118bcd007e01c45c6805700ce059459f8097028a2f8c03082150192012c1fc80110e2e131c39884f90252039488a40118b2616441fc8010812f059400e8f2d01b605f2033c03500662cfc57e814101b60072030cc01076e211c2b88c1080af081403b807500e22e340118bcd0b2a164c7968123024e05945ba802501ca03dc2638b3f00ae00d45f180670c0e30545dd8407009201842d48b1f01021bf2038c023179a00fc2ca859302861aa41cf80df040a2dd427e902b02ca131c01280e501ee2cfc01a805717c6019c3038c151776101c0248061163e02fc040882e80c3165413983e11801015e59f8025040a16442c78057182a089c1108ba717760b9c47c827504f202bc58f4057967e00942638b7515d2164c2c8840701ae202440587ab0e5a1d241ef83c5025630046068ba7096e0402011c02300c22f8c0388b8d02861aa40268205044630545d380571812035c4058749025602360b28b3e80af015c80d4071804601845f18071218a2cfc2c48c09011a17b4102822316ea025c5d340718046015c2c48c0880af051c046804d040a088c60a8057174d018611480e0804701845c68c05004601162c38c08804701845c6807117c6301401f85950b26051c0608c1504560b4c0118b1f01b2011457e803300fa032c09290c501ca2cfc00984930a05032e26e8199182103060a380cb007e16542c98219080a03045d38223003a0c7406c8b1f15fa0114019896700fa017c37e80e50249030610c803700be17b48628b75167e025e090812a80c301c45f180971812001c00f8061182a03fc1118ba72096015e01b85910b1e015c02f85330f5d025e06e814300e22f8c602803f0b2a16442018083003a2eec102822b0446012460a8ba701ae00dc404880f0fde01943a781cf018207d457e8b1f04ea4232038c22900e2301406e8b8d0266025c60441338aea04c619b8c1081c30384038412f87fe026a095c5950b1e0b9c0e940ef8afa2e3206bc5910b1e086420385d48137164c2c7849b0791025e60280dd0b0e2e32030c21d003d017e26f8c01009600fc02b83fb21bd01662c58c0480af164c2c884c709be30041fd83de80ab163c1428c0109be406a01fc055171a04bc5ad8135167e03bc09d8be3027a3024030812b15d2164c2c8858f218a00fc42684c7092612d4600883117f9015602a839f16b604b40b48b3e80ab01545f1813702622cfc0b28b5a80ab2dd402c8b3f025a2d6c09c8c0915d2015414c805c80ab2dd402c8b3f025a2d6c09c8c0901d2015c02a805f0b2a164c0a58afd01ae04cc404874f0dfa020458f809701362eea099d113182a018402f85910b1e04ca0a5cb7500b22cfc09c8c0922263054074805700aa018402f85950b2616442c7807f0dfe202c099c5d302963ec202cc05900ae01542ca859302ee05d46068afd00fe05945ad813301d6302437e871d217a054e0e28bfc829708a48c8411382ea2bf2081c16916e9026e2ca859103ea09d405780251f7d025e0688604812b1264477406f9a120b8c681405b95ae3fdc57340178d7a058200ac00f1546003c00a89fb012a052a007ca6b0336040c01d8ae7001e2b740898a6b0a5e11dc02d85cd02a62a2c21b853b1575003e23b8a6b0a5e044c34b83c300b6040c0378097094a00ec310858f0d7a173c04d8017001e1fec28682e115ca143c41f9030801f1a5c2cf858f1082205c00782cb13c1026e0b1805a812f090401d852f078618842068477049a173434b858f0d7a1f3c3e487fb0f163f2c36c850d035e10a42fb91190392072c04b807f018e0554134809b1fca3cc44c68721059219f43d187291ede17240af81638b9e1abc4ee415f8c42103429783c30852101456f91af0bad01be081803b14d6005450a806f0f9e1fec3c591af141d01be535811308ee14bc081803b002a28540a9876707861a5c2cf84a50946057c3db878b0f522104037850c82bf14bc1e18621081a15b4214415387861a5c2cf87e90fce1c2c3fd87cd10861434252806f85d2003a00acaa70226016c00a810300de) (ReplayFast.packedGroup 6 0x11e2b781ac800f0b9409b80e70616001c754821906421e043969094800f001c7528585032e43e40f090fe807f079401bc00b07520e9c7a58037007200ec0478044806f002c01483a9074e00ec7a5808f05f2218c049400b801600dc1bb83750d76079201bc0330017002c1d483a7006e0db401f8db9073e13f4795804e807f04640d38185050e338a01cc3a9074e0e1401c8184806f0ad415b83a9074e00dc17e848d064619f47a5880306da011c1ad4037801600a41bd809305d20ad41d4836d006e3d2c35d804f09fa3e040398311034e399c1438cce806f225c0ab80b4801700a41d4800b006e0b9401f848d02ae0ddc35d83ee807f0ea40058029006e0b9401f8f4f0cfa0bf4049403f8752002c014803705ca0ad415b835b007e0c8c7a5836d008f1bbc067403f86ee0db44c24037801600dc1cf84fd1e560db4027403780520c1c1d483a7030a00e401f80730125002e182830700520ea41d3803705ca011c00588ab0309011e06e839f205600ac012885f015e33440d18df6806f0ea4019848d012500ce1b68375129900a602583a700660e7c81580f70686009427e8029075200dc3b780dd060a3474199804f015e011c4a6404fa2da0d6c026c6ef1425012e1d38033073e40ac07b834300560ea41c284fd005200dc3b78d191a7e0ccc1ba894d056a45b40f1835b1a621bbc1718984808f0c1413d8c9480530ea41d380371a8600cc06e84fd20560e1401580250126008c0f182b5007602bc05b803d112e325c07180290bf602ac0f88a80806f00cc06e8143010500ce1d483a7006600e401f8047006e024c0378307033e069c68e8c95050e1faa023c3a9074e00e401f80458046024a01fc8ab056a0b5a01cc21d07520e9c04582f9038e0ad47b385fb1e96225a01bcd531aba0c1c6854033883a00cc6a1830b1a1900ce18383051a09007e05d801e805f0d0c16c902a80470a2c3dc401f9d4e02ec6e9830b1dc50046111801e8013008c01b8b3f001230240178057171a00e4606849900222bf40b5805516e900460048c09006e2cfc01c8c0d0932008c02b8b8d01be00bc0088b5b01ce00cc023803f0b2a164c2c8809500261cac03d807d0f562c7c139804d016100e60118057171a037c237843100123024017801116b600dc59f80e70066011c2ca85930b2205e457e803918020f8c3d686ff00fe05b45ba4039804610fc0278c10801300240228b1f2192008a004c023008a2c7c06a8009180200e457e801116b600dc59f80e70066011c2ca85930b2210c42218c11099e0f8c3d687af0dfe1d4c03f819516ea06ac5c6808517ee054413a828d003a46545dd40458012300401c8afd00222d6c01b8b3f01ce00cc01180470b2a164c2c8807d0e0a1bfc3a987ad009610c41f1804507ba015c08f8c1500c62e340fb815101be08845dd404b8046015c7938b8c801300445ad802300122ff41db82f71822012c0048bfd076e008c17b8c112192013e0088b5b00461104025c1a9163d01162c9859107f60f7201ccaab004500de01b800902a500de0088b5b181200dc6068177171a062402e403781de040c011801116b606840ce8c1121962c7a017c4c7004600245fe8011005e2d6a019c02300122ff401a803700662cfc5d38afd02ea2e3401c8c09008a12e4025402f89961334608802f180101160048bfd004600d459f8037174e00cc57e803918121644469801116b643541dc8c01103a133445a403981b6053425a81dd0039008e01180591719008e0048bfd00463024602801116b6011c01f85950b26054401c8b7501d6011457e8033018e01fc37f86fd0e56014458f80d1003a08140278711167e0fdc424888918010146008819d16b5013e2c9859500222d6c01c8b7501d6011457e8033008e01fc37f8751180a031c0118c09007e01d41028711009e101460a4045808a05d459f40458046302401c8b75008a124c02a84c712b6014202ac01116b6011c01f859501d600d42c9801301022c7c083872b0f5601ec2c881a118224554870804d88620f8c6004045804640dc604403982da30142bf8c0c8047161460240098b26163c01c800918120ffc09783c7167e01340048c090b1e164c01c83ff0792125c606812f167e05dc02b8b8c801300e42c9858f00be2e340a88061008a301402f8b8d02a2037c00e820500462cfc20083f500aa3054600875100120ce43a48be302562e9a02fc045180a015e008805716b501160118b3f0072164c2c783fd088a0f1c24f8423181a2bf40bc858b1719008e0118b8d0b26163c01c8045182a10041e3805f0791008e2c785930072011460a8401078e05d457e8427004501160a680390b26163c0228061a1ba0f2202fc01116b614d40c48c0d00bb05c45ba404d980a108c2108afd02f63032022c14d0b2a163c03183fd07ea3014600804d179a01145c6805501be1d4419c8749174e0744128811280af06240c8819516ea2c7c2f28c10808b05347d28056807300e40088b5b0f4e1e7c3a98045171a017403183ff07fa10041fa8c09180a3054600805f167e013c06a8191163d017e0088b5b008e16542c980e70dfa064403d8273163d013e0088b5b0b2a16440a6804f04422f8c1178bba80bb01145c6879b007200445ad8047007e06240c8819316ea2c7c5fb83bd179a03240328209042e083c5dd8c15174e))) (q (ReplayFast.packedGroup 6 0xb3400580011f460a4c52181c1081a008a00bc00900023e8c01d846d10aa005a007c00f15ad006e7a58fa3002a045c00082930076009448d40159e963e8c01d9085016e17dc0138015123624ac49c84670d2a1ed400d85470a9a24c47cb8942804f02dc0008a5308ce009c7d18a951e962afc34a858f00121bbc05e8acc804f02dc00480011f4600ec2368016802b002411980011f460a4c0ad854f01f61fb47dd8043138a00240ad82331f46153c000829301f61fb47dd8043016e3d2c4e787b513ad001e00480011f4600ec0038a95148e0054495400780763d2c0008009000e00a4017809306a2246c499854f004d00be01d8f4b000200240058177000e00a47d18293210a02dc2fb802f12361dac499402f816e1a542c7803314a6274c1e1846708be0db42178aad0eba1bbc566802f22da2032019c23308ee153c3c987b5138900a60198a5a800f002c0bb800700023d2c7d1803b016e1bbc01490850bee03b401785db21fa091200ac015139d00ce49c8abf002a275a017c5fb0d660e9433682f8805302dc0dd80071f46141c01485850cba3af2014cf4b016e001c01d800b012643f412289f302ee244c121400b80023e8c14980091e9600ec8b080b7022e002c00381bd00523afc32e84731e0100a688f891b126624ac3b5893880170a4c7a5800b223e246c4998025925603c449c400b8daa002c159902f04b900660e683af1cd60d9432c860c80233e0451383b080133e8c08589f91e96281c34a89ed0002053c5004001821602dc000800913ea02e402640098012000605b86ef0a8243cc7a58fa3021600ec00089f9121227b40d98a06800310c423680b708c618cc2a090f31f4600ec36480010816004402d8aa70366250a008c54121e60b3435f919f0bfa1b5433a852302aa147405b8f4b1f4600ec8b580fd0ac20d94478833d0f1e1e348268f791536275c0208ab0800315048799161016e3d2c01d891b14b629ac88f81cd22d639ec00089f3048900260048a3f01720dec5354009816e00ec0048923017216aa004d19f0bfa150436a86750a46055487982cd0c2a02dc35f8f4b0466447c004833b0dde1e3c7dd87fb0eb600442fa80191e66107c12c401994fa02e456b40118a8243cc8b080b71e9618d432686510476004407e896c802f1afc7a580910526005c51f8a7714e2248c53e840d04661ed480380c50a8e030c539862f1f2d005e1498f4b012218cc00c80171266097c49540178c661afc7a58233004a0fa400b854b157d009631986bf15362a54801870b1095005e3198f4b07d22afc21580170b2219840048acf04a61bbc5ea806b014d00661498a53148e246c52d854b082200647bf40239f5e1d04840402188f61dd200fc3eb0b95007616782370c7607c42e08fbd0efa201c0ce9186801f124c007401b8a5e006a00ac36d0111004e1d580070759002e00585830afe3912005ce490b163c02003c00b000e0e9c14e80130bf6231c7a5903f0076276c04989d9137e275c0ea89048027002c14e8011912e3d2c01d8fa3012602dc3778413128629ac56b8aa70466034a005c299000e0ea44ed8393109e22b400540078022001c0b481770292225c36491611f461b5c2fe80b701e61bbc566801500b5004600383a9074e05dc0b481650236004400f8013022a15ec2bf8197003a11c482a90c308860e7200ec0070292037400e4013874e0ea4003817702ca05a408d8011003e052400982230041004e1d3800702d205dc7c3811b07520594008801f02ea052400982bb004315fc029819680270e9c1d481850d9a001c0a4857b0afe065c00980330042014c2388079016500861a48e8104aa2502009c00702920082008c3a70bf63e1c00381650752080414d8f53056a0a1c8b682fb01ea00441df836d01690046366857b0166000c1ce400b9e96454c1914007874e001c12483a9091a002c00983450022217c0ab889702da3cfa008c007074e0ea4014800b091a009400983450cfa004412480dd030a042401780230446079c8058f4b056a41940f28897013a3d1405585fb0dca192401e8a82805f0e9c00883a9030a04246dd80e7025a0cc41c4816d020a007c39986cd0f320d82009c2490482004a012c3a7000e09241d4848d00164064009c1e3008900461cf802e800f002c1d483a7000e0adc15a8011016e225c37a916d1e9e28444a08ab909fa19f408f82fd1b8a0d44049401187520e9c7a5808f06460112003c037007e002c1d483a7000e225c2fd82011d2207c41d385fb007a2b6a003c03f001600a41d483a70712001c01c8011059e46143c68013004a22ac0118414804b03740c28e9902860e7c27e902b061a382c01280af19d600d477b84dd034a3bea01acbf9001200d424e9028806b021c73b82230039004e5fc8bfb001204dc01a85fb0402061474c8143073e13f4815806d00920c340f78e0b1492288c01280e50d1a455426e8225105633ac77b8ef5092a02041da8012802300442fd820120722822008c0dd008e008c11188ab0021011e4c186ed130900460c281430039001e01f800b00520ea41d383890022011c045838505f2001c6d181f1141217ec44b404785ca2602008c03f002204240144011859e002c01483a9074e0e24045838505f2001c6d1820b05ca04dc0da83210f021cb426488450f221d0c02380111ba1) (q (ReplayFast.packedGroup 5 0x45b455c8019059e3f542a380108007001400080031572003c56d800b0032277c167801480070014000800f15b6002c0018299002e290c544801900122b2c2b091490a4a121c08785f702aa277c7b887ff1f7a16d41f3400f8016005c0028001201e1acc2fd8f4f06ca25e44ef800f1572290c2b08a8900122b2a007c2cf046e17ec1b2900f0a8e190c35986b1023e003c5659083004211ec3c681ed1ef2135c2e5400f823e1ac42fd83650c861acc8a6801d15120f5c05585cb03da0572005c017000a0004318863515b6465c4bc4003800a00044ef80050002024c0018aa5002e0064166800f12f23f548b6837f1e9e151c55c85fb023e004456585631512028c29f81110015004608f815b08f60042007c0050002024c0018aa5002e0064166800f15721ac408f801515b6403c35986430a8e006c0f685cb07ae0074565908308f63e143c6401da29a1e94544401b846e024c166815d004202ac56591411511005627d801d03e200543bc400f800a000400b801914862a240048acb0a4a05540508a6880070014000801700320b3435f83310d32000c333847708ea2b2c55c80310ac214945218979201e0554544823713be2b6c422801d03e2194c21a4003800a000400b80190d7e000c55c8a4322da2a244bc800915961584292900f02aa277c56d906f1089000e0028001002e131c00189df001e0dfc2fd835715b5003e4ef85ef1596047c26384930d7e25e40568adb201e1acc3218563001e0e845b2845e80330db44ef4017800a000443040158cb23ce2007c127025201dc016802b03f6007a005c3f11b99001e0ab8860800b086c37d800500762442002c6fb043600545148a19000e024c0028a211e9613bc51540078df6086c00a8a29000e156c007800b13c9003e37d821b002a28a4003841114321af4319815b04660d44166800f221628ac7ec8a20802b1bec003863304363ca42a089e522c23fdc35f8233223e024c515800f08162862007c58f0c3a05fc38c86590f5208ea003c159000e086c37d8a1d017228a2003c54f0df6003c50e89e5000e056c0ac8a43218628941b2847b13820b3c08f8011823a1cf43ea9042800f086c01d8911046605642b28a2508f6001c29387931381001e11991611fee447c0498a2b059a42043c780071431003e10d86fb00173e8c50c8f4b021a1ed4515400980121e3c3f4809e801308dc09f40078eb61fec2c7823306a23ccc11d825704b2193c20f917e800302dc01d8f4b000e00540088093001200047d1800b152a294c4998abf04660d4400c829d0eb1002e00a8f4b1f461bbc005800f154d002e00480150126006c1a88233002e) (ReplayFast.packedGroup 3 0x16e1bd400b80050002000c508837d0bf62b6c0038ab9148645b454489790156046c4ef8fdf002609240f8837514ce334a003c0050002000c5088009000e25e2004c005000200245448017000628441be90c30ac62b2c35e8649221a250430e89df0bf62b6c1ba82a1046213b42068a688013001400080031422005c0049171000225e41be85fb15b62b2c0eb81f113bd002600280010006001c50840038016001400080170d7e003c56d800312f23f548b68f4f0a8e2ae435389df0032047c0048acb0ac62a24051843b015200344a082330e4e29a2004c0050002005c001897913be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24312 : (runProg 6 (evenMask 217) (s24312,get4 s24312 0) p24312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h60 h64 h78 h79 h91 h94 h100 h102 h112 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24312 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u91 91),(R (R Z5563 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R Z6541 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z7337,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4448,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1154,(R (R Z5744 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u121 Z2115 121),Z6833,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2940 121),Z7534,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z440,(R (R Z5085 u60 60) u124 124),Z440,Z440⟩,⟨(R Z1339 u94 94),Z5994,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7034,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3321,(R Z7755 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5337 u60 60) u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1594,Z6282,Z1594,Z1594⟩,⟨(R u48 Z2469 48),Z7183,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R (R Z5614 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z6602,Z1935,Z1935⟩,⟨(R u53 Z2759 53),Z7400,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4538 u120 120),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1186,(R Z5784 u120 120),Z1186,Z1186⟩,⟨Z2156,Z6905,Z2156,Z2156⟩,⟨(R u121 Z2980 121),Z7598,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z517,(R Z5144 u120 120),Z517,Z517⟩,⟨(R Z1420 u60 60),(R Z6062 u94 94),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2345,Z7066,Z2345,Z2345⟩,⟨Z3375,Z7840,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z718 15),Z5381,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u64 Z1626 64),Z6350,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2573,(R Z7217 u94 94),Z2573,Z2573⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5663 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2010,Z6674,Z2010,Z2010⟩,⟨(R u53 Z2822 53),Z7439,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4638 u60 60) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1231 u120 120),(R (R Z5829 u60 60) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2186,Z6937,Z2186,Z2186⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7650 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5190 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u94 94),(R Z6130 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2384 78),(R Z7097 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3464⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5440 u60 60) u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6418,Z1712,Z1712⟩,⟨Z2635,Z7244,Z2635,Z2635⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4290,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1114,(R (R (R Z5699 u60 60) u102 102) u124 124),Z1114,Z1114⟩,⟨(R u48 Z2035 48),Z6752,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2916 57),Z7480,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1296,(R (R (R Z5869 u60 60) u120 120) u124 124),Z1296,Z1296⟩,⟨Z2225,Z6980,Z2225,Z2225⟩,⟨Z3257,Z7699,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5274 u60 60) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1523 u14 14),Z6206,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2439,(R Z7131 u94 94),Z2439,Z2439⟩,Z3539⟩,⟨⟨Z908,(R Z5508 u91 91),Z908,Z908⟩,⟨Z1790,Z6486,Z1790,Z1790⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7284,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R Z5578 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R Z6549 u94 94),Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z7351,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4458 u60 60) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,(R (R Z5750 u60 60) u124 124),Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R Z6846 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z7567,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z5112 u60 60) u124 124),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1348,Z6010,Z1348,Z1348⟩,⟨Z2295,Z7042,Z2295,Z2295⟩,⟨Z3335,Z7777,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z706 15),Z5350,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1606,Z6302,Z1606,Z1606⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7190,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z5629 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,Z6618,Z1945,Z1945⟩,⟨(R u117 Z2784 117),(R Z7413 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,(R Z4573 u120 120),Z281,Z281⟩,⟨Z1202,Z5788,Z1202,Z1202⟩,⟨Z2164,Z6912,Z2164,Z2164⟩,⟨(R u57 Z3011 57),Z7603,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5153 u120 120),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1442 u91 91) u124 124),Z6078,(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,⟨(R u48 Z2349 48),(R Z7072 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3405⟩,⟨⟨(R u15 Z723 15),Z5403,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1649,(R Z6362 u94 94),Z1649,Z1649⟩,⟨Z2585,Z7225,Z2585,Z2585⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5670 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2021,Z6694,Z2021,Z2021⟩,⟨(R u117 Z2846 117),(R Z7449 u94 94),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4676,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R Z5834 u120 120),Z1235,Z1235⟩,⟨Z2194,Z6942,Z2194,Z2194⟩,⟨Z3158,Z7665,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1499,Z6154,Z1499,Z1499⟩,⟨(R u48 Z2402 48),Z7110,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3489⟩,⟨⟨Z864,(R (R (R Z5461 u60 60) u91 91) u124 124),Z864,Z864⟩,⟨Z1736,Z6434,Z1736,Z1736⟩,⟨Z2661,(R Z7252 u94 94),Z2661,Z2661⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4350 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),(R (R (R Z5705 u60 60) u102 102) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2046,Z6762,Z2046,Z2046⟩,⟨(R u57 Z2926 57),Z7499,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4724 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,(R Z5914 u94 94),Z1305,Z1305⟩,⟨Z2235,Z6990,Z2235,Z2235⟩,⟨(R Z3261 u128 128),Z7718,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5289 u60 60) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u15 Z1559 15),Z6218,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R (R Z2451 u79 79) u112 112),Z7143,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3546⟩,⟨⟨Z915,(R Z5521 u102 102),Z915,Z915⟩,⟨Z1808,Z6502,Z1808,Z1808⟩,⟨(R u53 Z2726 53),Z7299,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R (R Z5584 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),(R Z6557 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),Z7364,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4496 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,Z5762,Z1176,Z1176⟩,⟨Z2131,Z6872,Z2131,Z2131⟩,⟨(R u57 Z2952 57),Z7579,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z476,(R (R Z5124 u60 60) u124 124),Z476,Z476⟩,⟨Z1358,Z6034,Z1358,Z1358⟩,⟨Z2319,Z7047,Z2319,Z2319⟩,⟨Z3351,Z7789,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z710 15),(R Z5361 u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1617,Z6314,Z1617,Z1617⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7196,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z5648 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,Z6638,Z1977,Z1977⟩,⟨(R u53 Z2807 53),(R Z7424 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4604,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1208,(R (R Z5804 u60 60) u124 124),Z1208,Z1208⟩,⟨Z2175,Z6923,Z2175,Z2175⟩,⟨(R u57 Z3015 57),(R Z7633 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5162 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z6094,Z1447,Z1447⟩,⟨Z2354,Z7082,Z2354,Z2354⟩,Z3417⟩,⟨⟨(R u15 Z730 15),(R (R Z5409 u60 60) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6382,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2605,Z7233,Z2605,Z2605⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4127,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z5683 u102 102) u120 120),Z1088,Z1088⟩,⟨Z2025,Z6720,Z2025,Z2025⟩,⟨(R u64 Z2868 64),Z7466,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4696 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z5855,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,(R Z6961 u94 94),Z2210,Z2210⟩,⟨(R Z3205 u128 128),Z7675,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z5245,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,Z6174,Z1505,Z1505⟩,⟨(R u48 Z2406 48),Z7116,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3500⟩,⟨⟨Z887,(R (R (R Z5478 u60 60) u91 91) u124 124),Z887,Z887⟩,⟨(R (R Z1761 u100 100) u102 102),Z6462,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2669,Z7260,Z2669,Z2669⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4360 u60 60) u91 91) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1127 u94 94),(R (R Z5714 u60 60) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6782,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2930 121),Z7514,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5070 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z5966,Z1317,Z1317⟩,⟨Z2239,Z7003,Z2239,Z2239⟩,⟨(R u64 Z3273 64),Z7730,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5304 u60 60) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u15 Z1567 15),Z6238,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u48 Z2461 48),Z7165,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3563⟩,⟨⟨Z935,Z5536,Z935,Z935⟩,⟨(R Z1816 u100 100),Z6518,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u53 Z2732 53),Z7304,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5595 u60 60) u102 102) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z6570,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),Z7383,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z244,(R (R (R Z4503 u60 60) u102 102) u124 124),Z244,Z244⟩,⟨Z1180,(R Z5775 u120 120),Z1180,Z1180⟩,⟨Z2149,Z6893,Z2149,Z2149⟩,⟨(R u57 Z2956 57),(R Z7588 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z493,(R (R Z5134 u102 102) u120 120),Z493,Z493⟩,⟨Z1395,Z6050,Z1395,Z1395⟩,⟨Z2334,Z7055,Z2334,Z2334⟩,⟨Z3357,Z7833,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5370 u60 60) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u64 Z1622 64),Z6330,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7200,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5653 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2001,Z6657,Z2001,Z2001⟩,⟨(R u53 Z2818 53),Z7431,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,(R (R Z4612 u60 60) u124 124),Z334,Z334⟩,⟨Z1216,(R (R Z5814 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2180,Z6928,Z2180,Z2180⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7644 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5180 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1471,Z6118,Z1471,Z1471⟩,⟨(R u48 Z2362 48),Z7086,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3424⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5415 u60 60) u124 124),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u65 Z1694 65),Z6406,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R Z7238 u94 94),Z2610,Z2610⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4240 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,(R (R Z5694 u102 102) u120 120),Z1101,Z1101⟩,⟨Z2029,Z6734,Z2029,Z2029⟩,⟨(R u64 Z2877 64),Z7475,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4704,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R Z6972 u94 94),Z2219,Z2219⟩,⟨(R Z3209 u94 94),(R Z7689 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z614 15),Z5263,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1513,Z6190,Z1513,Z1513⟩,⟨(R u15 Z2414 15),Z7122,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3530⟩,⟨⟨Z899,(R (R (R Z5500 u60 60) u91 91) u124 124),Z899,Z899⟩,⟨Z1782,Z6472,Z1782,Z1782⟩,⟨(R Z2692 u60 60),Z7273,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3721⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R (R Z4412 u60 60) u124 124),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1135,Z5731,Z1135,Z1135⟩,⟨(R u57 Z2093 57),Z6813,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2936 121),(R Z7523 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z428 65),Z5075,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1335 u94 94),Z5982,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u48 Z2243 48),Z7007,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u64 (R u48 Z3280 48) 64),(R Z7737 u94 94),(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5310 u60 60) u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u15 Z1573 15),Z6262,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u48 Z2465 48),Z7176,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3577⟩,⟨⟨Z942,(R (R Z5548 u60 60) u124 124),Z942,Z942⟩,⟨(R u4 Z1827 4),(R Z6535 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z7329,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),Z5564,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),(R Z6542 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),Z7338,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4453 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,Z5745,Z1155,Z1155⟩,⟨(R u121 Z2117 121),Z6834,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2941 121),Z7535,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z450,Z5086,Z450,Z450⟩,⟨(R Z1340 u94 94),Z5998,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7039,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3323,(R Z7757 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5338,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1600 u79 79) u91 91),Z6286,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7184,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z5621 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z6606,Z1937,Z1937⟩,⟨(R u53 Z2760 53),(R Z7401 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4540 u120 120),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1191,(R Z5785 u120 120),Z1191,Z1191⟩,⟨Z2157,Z6908,Z2157,Z2157⟩,⟨(R u121 Z2981 121),Z7599,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5145 u60 60) u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1431,Z6070,Z1431,Z1431⟩,⟨Z2346,Z7068,Z2346,Z2346⟩,Z3376⟩,⟨⟨(R u15 Z719 15),(R Z5386 u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1637,Z6354,Z1637,Z1637⟩,⟨Z2576,Z7218,Z2576,Z2576⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R u117 Z1059 117),(R Z5664 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2012,Z6678,Z2012,Z2012⟩,⟨(R u117 Z2843 117),Z7442,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4640 u60 60) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1232 u120 120),Z5830,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2187,Z6938,Z2187,Z2187⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7654,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5191 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u94 94),Z6138,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2393 78),Z7098,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3465⟩,⟨⟨(R u65 Z840 65),(R (R Z5449 u91 91) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6422,Z1729,Z1729⟩,⟨Z2639,Z7246,Z2639,Z2639⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4294,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1115,(R (R (R (R Z5702 u60 60) u102 102) u120 120) u124 124),Z1115,Z1115⟩,⟨(R u48 Z2038 48),Z6753,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2917 57),Z7481,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z384,(R Z4716 u120 120),Z384,Z384⟩,⟨Z1299,(R (R (R Z5870 u60 60) u120 120) u124 124),Z1299,Z1299⟩,⟨Z2230,(R Z6982 u94 94),Z2230,Z2230⟩,⟨(R Z3258 u128 128),Z7701,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z634 78),(R Z5281 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1526 u14 14),Z6210,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2441,(R Z7133 u94 94),Z2441,Z2441⟩,Z3540⟩,⟨⟨Z911,(R Z5517 u120 120),Z911,Z911⟩,⟨Z1791,(R Z6493 u94 94),Z1791,Z1791⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7285,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3794,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),(R Z6550 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),(R Z7353 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4460 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,(R (R Z5751 u60 60) u124 124),Z1164,Z1164⟩,⟨(R u121 Z2125 121),Z6850,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),Z7572,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z466 u14 14),Z5113,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1349,Z6014,Z1349,Z1349⟩,⟨Z2299,(R Z7043 u94 94),Z2299,Z2299⟩,⟨Z3337,Z7780,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z707 15),(R Z5355 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1608,Z6306,Z1608,Z1608⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7191,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R Z5640 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,Z6622,Z1948,Z1948⟩,⟨(R u117 Z2786 117),Z7417,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4575 u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1203,(R Z5792 u120 120),Z1203,Z1203⟩,⟨Z2167,Z6913,Z2167,Z2167⟩,⟨(R u57 Z3012 57),Z7613,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z546,(R (R Z5154 u60 60) u124 124),Z546,Z546⟩,⟨(R (R Z1443 u91 91) u124 124),Z6082,(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨(R u48 Z2350 48),Z7076,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3412⟩,⟨⟨(R u15 Z724 15),(R Z5404 u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6370,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2598,Z7227,Z2598,Z2598⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5671 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2022,Z6702,Z2022,Z2022⟩,⟨(R u117 Z2847 117),(R Z7451 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4680 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R (R Z5835 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6943,Z2196,Z2196⟩,⟨(R u64 Z3171 64),Z7667,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u68 Z586 68),Z5222,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1501,Z6158,Z1501,Z1501⟩,⟨(R u48 Z2403 48),Z7112,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3493⟩,⟨⟨Z879,(R Z5467 u91 91),Z879,Z879⟩,⟨Z1738,Z6442,Z1738,Z1738⟩,⟨Z2665,(R Z7255 u94 94),Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4352 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),(R (R (R Z5706 u60 60) u102 102) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 Z2047 48),Z6767,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2927 57),(R Z7502 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4726 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,Z5954,Z1310,Z1310⟩,⟨Z2236,(R Z6992 u94 94),Z2236,Z2236⟩,⟨Z3263,Z7721,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z680 78),(R Z5299 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1564,Z6222,Z1564,Z1564⟩,⟨(R u48 Z2458 48),Z7158,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3547⟩,⟨⟨Z916,(R (R Z5528 u102 102) u120 120),Z916,Z916⟩,⟨(R Z1813 u100 100),Z6506,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u53 Z2728 53),Z7301,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R Z5585 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R Z6558 u94 94),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),Z7365,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4500 u102 102) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R Z5764 u120 120),Z1177,Z1177⟩,⟨Z2136,Z6889,Z2136,Z2136⟩,⟨(R u57 Z2953 57),Z7582,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z478 78),Z5125,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1363,Z6038,Z1363,Z1363⟩,⟨Z2320,Z7048,Z2320,Z2320⟩,⟨Z3352,Z7803,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z711 15),(R Z5362 u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u64 Z1619 64),Z6318,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7197,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5649 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,Z6642,Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z7427,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,(R Z4608 u120 120),Z330,Z330⟩,⟨Z1209,Z5809,Z1209,Z1209⟩,⟨Z2176,Z6924,Z2176,Z2176⟩,⟨(R u121 Z3036 121),Z7637,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5169 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,Z6102,Z1450,Z1450⟩,⟨Z2356,Z7083,Z2356,Z2356⟩,Z3418⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u1 Z1663 1),Z6386,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,Z7234,Z2606,Z2606⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4128,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R (R (R Z5684 u60 60) u102 102) u124 124),Z1090,Z1090⟩,⟨Z2026,Z6725,Z2026,Z2026⟩,⟨(R u64 Z2870 64),Z7468,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4697 u60 60) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z6962,Z2212,Z2212⟩,⟨(R (R Z3206 u94 94) u128 128),Z7676,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z5246,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,Z6178,Z1507,Z1507⟩,⟨(R u48 (R u15 Z2408 15) 48),(R Z7118 u94 94),(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,Z3505⟩,⟨⟨Z888,(R (R (R Z5485 u60 60) u91 91) u124 124),Z888,Z888⟩,⟨(R Z1762 u100 100),Z6466,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2689,Z7261,Z2689,Z2689⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4364 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),(R (R Z5722 u60 60) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z6787,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R u121 Z2932 121),Z7516,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5071,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5970,Z1328,Z1328⟩,⟨Z2240,Z7004,Z2240,Z2240⟩,⟨(R u64 (R u48 Z3274 48) 64),(R Z7733 u94 94),(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1568,Z6242,Z1568,Z1568⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7168,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3566⟩,⟨⟨Z938,(R Z5538 u120 120),Z938,Z938⟩,⟨Z1817,Z6526,Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z7305,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z5604 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6578,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),Z7385,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4504 u60 60) u102 102) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1181,(R (R Z5776 u60 60) u124 124),Z1181,Z1181⟩,⟨Z2151,Z6895,Z2151,Z2151⟩,⟨(R u121 Z2977 121),(R Z7592 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z499 15),(R (R (R Z5135 u60 60) u102 102) u124 124),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1415,Z6054,Z1415,Z1415⟩,⟨Z2336,Z7056,Z2336,Z2336⟩,⟨Z3359,Z7834,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z715 15),Z5376,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1623,Z6334,Z1623,Z1623⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7204,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5655 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2002,Z6658,Z2002,Z2002⟩,⟨(R u53 Z2819 53),Z7432,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4616,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1219,(R (R Z5815 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2183,Z6929,Z2183,Z2183⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7646 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,Z6122,Z1472,Z1472⟩,⟨Z2365,Z7087,Z2365,Z2365⟩,Z3430⟩,⟨⟨(R u78 Z796 78),(R (R Z5416 u60 60) u124 124),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1698 65),(R Z6409 u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z7239,Z2611,Z2611⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4244 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,(R (R (R Z5695 u60 60) u102 102) u124 124),Z1103,Z1103⟩,⟨Z2030,Z6736,Z2030,Z2030⟩,⟨Z2878,Z7476,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4709 u60 60) u120 120) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),(R (R Z5866 u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,Z6976,Z2220,Z2220⟩,⟨(R u64 Z3221 64),(R Z7691 u94 94),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z5264 u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1515,(R Z6193 u94 94),Z1515,Z1515⟩,⟨(R u15 Z2416 15),Z7126,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3531⟩,⟨⟨Z901,(R (R (R (R Z5503 u60 60) u91 91) u120 120) u124 124),Z901,Z901⟩,⟨Z1787,Z6474,Z1787,Z1787⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7278,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z3722⟩⟩,⟨⟨⟨Z175,(R Z4424 u102 102),Z175,Z175⟩,⟨Z1146,(R Z5739 u120 120),Z1146,Z1146⟩,⟨(R u57 Z2095 57),Z6816,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),(R Z7525 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5076 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),Z5986,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2266 u60 60),Z7025,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u64 (R u48 Z3284 48) 64),(R Z7738 u94 94),(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z5317 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1581,Z6266,Z1581,Z1581⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7179,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z3578⟩,⟨⟨(R Z964 u91 91),Z5550,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R Z6536 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z7330,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R Z5573 u120 120),Z970,Z970⟩,⟨(R u4 Z1837 4),(R Z6545 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z7341,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4455 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1160,Z1160⟩,⟨(R u121 Z2119 121),Z6837,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2942 121),Z7540,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5099 u60 60) u91 91) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1346,Z6002,Z1346,Z1346⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z7040,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3325,(R Z7759 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5339,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1602 u79 79) u91 91),Z6294,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7185,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R (R Z5622 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,Z6610,Z1939,Z1939⟩,⟨(R u53 Z2761 53),Z7411,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4542 u60 60) u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1197,(R (R Z5786 u60 60) u124 124),Z1197,Z1197⟩,⟨Z2161,Z6909,Z2161,Z2161⟩,⟨(R u121 Z2982 121),Z7600,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z543 u91 91),Z5148,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1432,Z6074,Z1432,Z1432⟩,⟨Z2347,Z7070,Z2347,Z2347⟩,Z3378⟩,⟨⟨(R u15 Z720 15),(R (R Z5387 u60 60) u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1638,Z6358,Z1638,Z1638⟩,⟨Z2581,Z7221,Z2581,Z2581⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5668 u102 102) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2014,Z6682,Z2014,Z2014⟩,⟨(R u117 Z2844 117),(R Z7447 u94 94),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4644,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1233 u120 120),(R (R (R Z5832 u60 60) u120 120) u124 124),(R Z1233 u120 120),(R Z1233 u120 120)⟩,⟨Z2188,Z6940,Z2188,Z2188⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7655,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5204 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u94 94),Z6142,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2395 u102 102) u112 112),Z7105,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3467⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5451 u60 60) u91 91) u102 102) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,Z6426,Z1734,Z1734⟩,⟨Z2658,(R Z7248 u94 94),Z2658,Z2658⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4302 u60 60) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,(R (R Z5703 u102 102) u120 120),Z1118,Z1118⟩,⟨Z2042,Z6758,Z2042,Z2042⟩,⟨(R u57 Z2918 57),Z7486,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,(R Z4720 u120 120),Z387,Z387⟩,⟨Z1300,(R Z5871 u120 120),Z1300,Z1300⟩,⟨Z2233,Z6983,Z2233,Z2233⟩,⟨(R Z3259 u128 128),Z7703,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5282 u60 60) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,Z6213,Z1553,Z1553⟩,⟨Z2444,(R Z7135 u94 94),Z2444,Z2444⟩,Z3542⟩,⟨⟨Z913,(R (R Z5518 u60 60) u124 124),Z913,Z913⟩,⟨Z1803,(R Z6494 u94 94),Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z7290,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R Z5582 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),(R Z6553 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R Z7356 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4464,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R Z5757 u120 120),Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6854,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,Z7576,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z472 78),Z5121,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1350,Z6018,Z1350,Z1350⟩,⟨Z2316,Z7044,Z2316,Z2316⟩,⟨Z3339,Z7783,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5359 u102 102) u120 120),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1611,(R Z6309 u94 94),Z1611,Z1611⟩,⟨(R u48 Z2476 48),Z7193,(R u48 Z2476 48),(R u48 Z2476 48)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R (R Z5644 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z6630,Z1949,Z1949⟩,⟨(R u117 Z2788 117),Z7421,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z317,(R (R Z4578 u60 60) u124 124),Z317,Z317⟩,⟨Z1205,(R (R Z5793 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2173,Z6915,Z2173,Z2173⟩,⟨(R u57 Z3013 57),Z7616,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z548 4),Z5155,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6086,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u48 Z2351 48),Z7077,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3413⟩,⟨⟨(R u15 Z728 15),(R (R Z5405 u60 60) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6374,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2599,Z7229,Z2599,Z2599⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R (R Z5676 u102 102) u120 120),Z1076,Z1076⟩,⟨Z2023,Z6716,Z2023,Z2023⟩,⟨(R u64 Z2864 64),Z7455,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4682 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R (R Z5836 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6944,Z2198,Z2198⟩,⟨(R u64 Z3174 64),Z7673,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5232 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1502,Z6162,Z1502,Z1502⟩,⟨(R u48 Z2404 48),Z7113,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3495⟩,⟨⟨Z882,(R Z5468 u91 91),Z882,Z882⟩,⟨Z1746,(R Z6453 u94 94),Z1746,Z1746⟩,⟨Z2666,Z7258,Z2666,Z2666⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4356 u91 91) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,(R Z5707 u102 102),Z1125,Z1125⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z6770,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2928 57),(R Z7512 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z410,(R (R Z4728 u60 60) u124 124),Z410,Z410⟩,⟨Z1313,Z5958,Z1313,Z1313⟩,⟨Z2237,(R Z6995 u94 94),Z2237,Z2237⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7725,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5300 u60 60) u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u15 Z1565 15),Z6226,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u48 Z2459 48),Z7160,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3548⟩,⟨⟨Z917,(R (R (R Z5529 u60 60) u102 102) u124 124),Z917,Z917⟩,⟨(R Z1814 u100 100),Z6510,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u53 Z2729 53),Z7302,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z5586,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),(R Z6561 u94 94),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2753,Z7366,Z2753,Z2753⟩⟩,⟨⟨Z225,(R (R (R Z4501 u60 60) u102 102) u124 124),Z225,Z225⟩,⟨Z1178,(R (R Z5765 u60 60) u124 124),Z1178,Z1178⟩,⟨Z2140,Z6890,Z2140,Z2140⟩,⟨(R u57 Z2954 57),Z7584,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z485 78),Z5126,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1367,Z6042,Z1367,Z1367⟩,⟨Z2321,Z7050,Z2321,Z2321⟩,⟨Z3353,Z7806,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z712 15),Z5363,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1620,Z6322,Z1620,Z1620⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7198,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z5650 u60 60) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1990,Z6646,Z1990,Z1990⟩,⟨(R u53 Z2810 53),Z7428,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4609 u60 60) u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1210,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1210,Z1210⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,⟨(R u121 Z3037 121),Z7638,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z557 4),Z5170,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1469,Z6110,Z1469,Z1469⟩,⟨(R u48 Z2359 48),Z7084,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3420⟩,⟨⟨Z758,(R Z5413 u120 120),Z758,Z758⟩,⟨(R u1 Z1674 1),Z6390,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2607,Z7235,Z2607,Z2607⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4178 u60 60) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,(R Z5685 u102 102),Z1093,Z1093⟩,⟨Z2027,Z6729,Z2027,Z2027⟩,⟨Z2872,Z7469,Z2872,Z2872⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4698 u60 60) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R Z5860 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2214,Z6965,Z2214,Z2214⟩,⟨(R (R Z3207 u94 94) u128 128),Z7683,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z599,(R Z5247 u102 102),Z599,Z599⟩,⟨Z1509,Z6182,Z1509,Z1509⟩,⟨(R u48 (R u15 Z2410 15) 48),Z7119,(R u48 (R u15 Z2410 15) 48),(R u48 (R u15 Z2410 15) 48)⟩,Z3506⟩,⟨⟨Z895,(R Z5494 u91 91),Z895,Z895⟩,⟨(R (R Z1764 u100 100) u102 102),Z6469,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2690 u60 60),Z7262,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4408 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R Z5728 u120 120),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6788,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),Z7517,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5072,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,Z5974,Z1329,Z1329⟩,⟨Z2241,Z7005,Z2241,Z2241⟩,⟨(R u64 (R u48 Z3278 48) 64),(R Z7734 u94 94),(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5308 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u15 Z1570 15),(R Z6253 u94 94),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u48 Z2463 48),Z7170,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3574⟩,⟨⟨Z940,(R (R Z5539 u60 60) u124 124),Z940,Z940⟩,⟨(R u4 Z1822 4),Z6528,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z7320,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R (R Z5605 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1919 u102 102),Z6590,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2757 53),Z7386,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4508 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1182,Z5777,Z1182,Z1182⟩,⟨Z2152,Z6899,Z2152,Z2152⟩,⟨(R u121 Z2978 121),(R Z7593 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u15 Z505 15),(R Z5136 u102 102),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1418 u60 60),Z6058,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2342,Z7057,Z2342,Z2342⟩,⟨Z3372,Z7835,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z716 15),(R Z5378 u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u64 Z1624 64),Z6338,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7205 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5659 u102 102) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2003,Z6666,Z2003,Z2003⟩,⟨(R u53 Z2820 53),(R Z7434 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4632,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1222,(R Z5824 u120 120),Z1222,Z1222⟩,⟨Z2184,Z6933,Z2184,Z2184⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7647 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5188 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,Z6126,Z1473,Z1473⟩,⟨Z2380,Z7089,Z2380,Z2380⟩,Z3462⟩,⟨⟨(R u78 Z798 78),Z5417,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1700 65),(R Z6410 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7242,Z2613,Z2613⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4248,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R Z5696 u102 102),Z1105,Z1105⟩,⟨(R u48 Z2032 48),Z6742,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u64 Z2879 64),Z7477,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,(R (R Z5867 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2222,Z6977,Z2222,Z2222⟩,⟨Z3237,(R Z7692 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5265 u60 60) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1518,(R Z6194 u94 94),Z1518,Z1518⟩,⟨(R u15 Z2419 15),(R Z7128 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3536⟩,⟨⟨Z903,(R (R Z5505 u91 91) u120 120),Z903,Z903⟩,⟨Z1788,Z6478,Z1788,Z1788⟩,⟨(R (R Z2715 u100 100) u120 120),Z7281,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4432,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R (R Z5740 u60 60) u124 124),Z1151,Z1151⟩,⟨(R u57 Z2100 57),Z6823,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2938 121),(R Z7526 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z431 65),Z5078,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u94 94),(R Z5989 u94 94),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2272,Z7028,Z2272,Z2272⟩,⟨Z3317,(R Z7744 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z5324 u60 60) u91 91) u124 124),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1583,Z6270,Z1583,Z1583⟩,⟨(R u48 Z2467 48),Z7180,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3579⟩,⟨⟨Z966,(R Z5555 u120 120),Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z6537 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z7332,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3792,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R Z5574 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z6546 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z7350,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4456 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R Z5748 u120 120),Z1161,Z1161⟩,⟨(R u121 Z2121 121),(R Z6840 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),Z7555,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z462 u14 14),Z5102,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1347,Z6006,Z1347,Z1347⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z7041,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3331,Z7776,Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5349 u60 60) u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6298,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u48 Z2472 48),Z7186,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z5628 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,Z6614,Z1942,Z1942⟩,⟨(R u53 Z2762 53),Z7412,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4544 u60 60) u124 124),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1198,(R (R Z5787 u60 60) u124 124),Z1198,Z1198⟩,⟨Z2163,Z6911,Z2163,Z2163⟩,⟨Z2999,Z7601,Z2999,Z2999⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5149,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1441 u91 91),Z6077,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2348,Z7071,Z2348,Z2348⟩,Z3380⟩,⟨⟨(R u15 Z722 15),(R (R Z5394 u60 60) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1640,(R Z6361 u94 94),Z1640,Z1640⟩,⟨Z2582,Z7223,Z2582,Z2582⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5669 u60 60) u102 102) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2016,Z6690,Z2016,Z2016⟩,⟨(R u117 Z2845 117),(R Z7448 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4674,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1234 u120 120),(R Z5833 u120 120),(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨Z2189,Z6941,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7661,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5205 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u94 94),Z6146,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2401,Z7107,Z2401,Z2401⟩,Z3488⟩,⟨⟨(R u65 Z851 65),(R (R Z5453 u91 91) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z6430,Z1735,Z1735⟩,⟨Z2660,(R Z7251 u94 94),Z2660,Z2660⟩,Z3688⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4316 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1121,(R (R Z5704 u102 102) u120 120),Z1121,Z1121⟩,⟨(R u48 Z2044 48),Z6759,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2921 57),Z7490,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4722 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R (R Z5872 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2234,Z6986,Z2234,Z2234⟩,⟨(R Z3260 u128 128),Z7712,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z5288 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1554,Z6214,Z1554,Z1554⟩,⟨(R (R Z2449 u79 79) u112 112),Z7139,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3543⟩,⟨⟨Z914,Z5519,Z914,Z914⟩,⟨Z1805,Z6498,Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z7298,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z5583 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1881 53),(R Z6554 u94 94),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2750 117),Z7362,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4484 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1174,(R (R Z5758 u60 60) u124 124),Z1174,Z1174⟩,⟨(R u121 Z2128 121),Z6857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R Z7578 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z473 78),Z5122,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1355,Z6022,Z1355,Z1355⟩,⟨Z2318,Z7045,Z2318,Z2318⟩,⟨Z3341,Z7785,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z5360 u60 60) u102 102) u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u64 Z1615 64),(R Z6310 u94 94),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7194,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R (R Z5647 u60 60) u120 120) u124 124),Z1023,Z1023⟩,⟨Z1950,Z6634,Z1950,Z1950⟩,⟨Z2806,Z7423,Z2806,Z2806⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4580 u60 60) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1207,Z5802,Z1207,Z1207⟩,⟨Z2174,Z6917,Z2174,Z2174⟩,⟨(R u57 Z3014 57),Z7621,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5161 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1445 u91 91) u124 124),Z6090,(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,⟨Z2353,Z7080,Z2353,Z2353⟩,Z3415⟩,⟨⟨(R u15 Z729 15),Z5407,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6378,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2602,Z7232,Z2602,Z2602⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4126,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1087,Z1087⟩,⟨Z2024,Z6719,Z2024,Z2024⟩,⟨Z2866,Z7462,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4684 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R (R Z5854 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6948,Z2207,Z2207⟩,⟨Z3183,Z7674,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z589 68),(R Z5243 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1504,Z6170,Z1504,Z1504⟩,⟨(R u48 (R u15 Z2405 15) 48),Z7114,(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,Z3498⟩,⟨⟨Z885,(R (R (R Z5470 u60 60) u91 91) u124 124),Z885,Z885⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6454 u94 94),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2667,Z7259,Z2667,Z2667⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),(R Z5713 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6773,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u57 Z2929 57),Z7513,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5069 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z5962,Z1316,Z1316⟩,⟨Z2238,(R Z6999 u94 94),Z2238,Z2238⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7728,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z5303 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,Z6234,Z1566,Z1566⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7161,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3550⟩,⟨⟨Z928,(R Z5530 u102 102),Z928,Z928⟩,⟨(R Z1815 u100 100),Z6514,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u53 Z2731 53),Z7303,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z5594 u102 102) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R Z6562 u94 94),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z7368,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,(R (R (R Z4502 u60 60) u102 102) u124 124),Z228,Z228⟩,⟨Z1179,Z5766,Z1179,Z1179⟩,⟨Z2147,Z6892,Z2147,Z2147⟩,⟨(R u57 Z2955 57),Z7586,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z490,(R Z5130 u102 102),Z490,Z490⟩,⟨Z1394,Z6046,Z1394,Z1394⟩,⟨Z2325,Z7051,Z2325,Z2325⟩,⟨Z3355,Z7810,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z713 15),(R Z5369 u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u64 Z1621 64),Z6326,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7199,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3602⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5651 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,Z6654,Z1998,Z1998⟩,⟨(R u53 Z2817 53),Z7429,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4610 u60 60) u124 124),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1213,(R Z5812 u120 120),Z1213,Z1213⟩,⟨Z2179,Z6927,Z2179,Z2179⟩,⟨(R u121 Z3039 121),Z7641,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5179 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1470,Z6114,Z1470,Z1470⟩,⟨(R u48 Z2360 48),(R Z7085 u94 94),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3422⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5414 u120 120),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u65 Z1689 65),Z6394,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z7236,Z2608,Z2608⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4200,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1098,(R Z5686 u102 102),Z1098,Z1098⟩,⟨Z2028,Z6733,Z2028,Z2028⟩,⟨(R u64 Z2876 64),Z7474,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4700 u60 60) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R (R Z5861 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,Z6966,Z2215,Z2215⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7688 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z612 15),(R (R (R Z5255 u60 60) u102 102) u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1511,Z6186,Z1511,Z1511⟩,⟨(R u48 (R u15 Z2411 15) 48),Z7120,(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,Z3527⟩,⟨⟨Z897,(R (R (R Z5496 u60 60) u91 91) u124 124),Z897,Z897⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨(R Z2691 u60 60),Z7267,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4410 u60 60) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1134,(R (R Z5729 u60 60) u124 124),Z1134,Z1134⟩,⟨(R u57 Z2089 57),Z6791,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),(R Z7522 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5074,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,Z5978,Z1330,Z1330⟩,⟨Z2242,Z7006,Z2242,Z2242⟩,⟨(R u64 Z3279 64),(R Z7736 u94 94),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u78 Z691 78),(R Z5309 u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u15 Z1572 15),Z6258,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7173,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3575⟩,⟨⟨Z941,(R Z5547 u120 120),Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z6533 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z7322 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z5613 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z6594,Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z7395,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4512 u102 102),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1184,(R (R (R Z5783 u60 60) u120 120) u124 124),Z1184,Z1184⟩,⟨Z2154,Z6902,Z2154,Z2154⟩,⟨(R u121 Z2979 121),(R Z7595 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z512 15),Z5142,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1419 u60 60),(R Z6061 u94 94),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2344,Z7062,Z2344,Z2344⟩,⟨Z3373,Z7838,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5379 u60 60) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u64 Z1625 64),Z6342,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2560,Z7215,Z2560,Z2560⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5660 u60 60) u102 102) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2008,Z6668,Z2008,Z2008⟩,⟨(R u53 Z2821 53),Z7438,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4636 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1230 u120 120),(R (R Z5825 u60 60) u124 124),(R Z1230 u120 120),(R Z1230 u120 120)⟩,⟨Z2185,Z6934,Z2185,Z2185⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7648 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5189 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,(R Z6129 u94 94),Z1485,Z1485⟩,⟨(R u78 Z2381 78),Z7096,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3463⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R (R (R Z5428 u60 60) u91 91) u124 124),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1706,Z6414,Z1706,Z1706⟩,⟨Z2623,Z7243,Z2623,Z2623⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4254 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1108,(R (R Z5698 u102 102) u120 120),Z1108,Z1108⟩,⟨Z2033,Z6746,Z2033,Z2033⟩,⟨Z2882,Z7479,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4711 u60 60) u120 120) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1294,Z5868,Z1294,Z1294⟩,⟨Z2224,Z6979,Z2224,Z2224⟩,⟨Z3256,(R Z7695 u94 94),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z632 78),(R Z5273 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1521 u14 14),Z6202,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2438,(R Z7129 u94 94),Z2438,Z2438⟩,Z3538⟩,⟨⟨Z905,(R (R (R Z5506 u60 60) u91 91) u124 124),Z905,Z905⟩,⟨Z1789,Z6482,Z1789,Z1789⟩,⟨(R (R Z2716 u100 100) u124 124),Z7283,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4440,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,Z5741,Z1153,Z1153⟩,⟨(R u121 Z2112 121),Z6827,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2939 121),(R Z7527 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z436,Z5080,Z436,Z436⟩,⟨Z1338,(R Z5990 u94 94),Z1338,Z1338⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7029,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3319,(R Z7754 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z700 78),Z5327,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1588,Z6278,Z1588,Z1588⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7182,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,Z3581⟩,⟨⟨(R Z967 u91 91),(R (R Z5556 u60 60) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R Z6538 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z7334,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24312 ok24312)
